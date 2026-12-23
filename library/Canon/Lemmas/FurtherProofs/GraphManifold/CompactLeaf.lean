/-
Taut foliations without compact leaves.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafTopology
import Canon.Lemmas.FurtherProofs.GraphManifold.TautReturn
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Topology.UrysohnsLemma

/-!
# Compact leaves and closed transversals

A compact leaf of a co-oriented foliation has an upper and a lower side, so there is a map of the
space to the circle that passes through `1` only on the leaf, and always upwards.  Along a closed
transversal that meets the leaf this map has positive degree.  A taut foliation of a space whose
maps to the circle have logarithms therefore has no compact leaf.

## Main results

* `exists_height`: a function that is positive above a compact leaf and negative below it.
* `exists_circleMap`: the map to the circle.
* `not_isCompact_of_isTopologicallyTaut`: taut foliations have no compact leaf.
-/

open Set Filter Topology Topology.Pseudogroup

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {C : Set (Leafwise F)}

open Leafwise

/-- Near a point of a compact union of leaves the union is the plaque through this point. -/
theorem eventually_mem_iff_of_isCompact (hC : IsCompact C) (ho : IsOpen C) {c : Y}
    (hc : of F c ∈ C) {φ : HeightChart Y} (hφ : φ ∈ F.charts) (hcφ : c ∈ φ.source) :
    ∀ᶠ w in 𝓝 c, of F w ∈ C ↔ (φ w).2 = (φ c).2 := by
  set P : Set (Leafwise F) := (of F).symm ⁻¹' {w | w ∈ φ.source ∧ (φ w).2 = (φ c).2}
  have hP : IsOpen P := isOpen_plaque hφ φ.open_source Subset.rfl (φ c).2
  have hK : IsClosed ((of F).symm '' (C \ P)) := ((hC.diff hP).image continuous_of_symm).isClosed
  have hcK : c ∉ (of F).symm '' (C \ P) := by
    rintro ⟨w, hw, rfl⟩
    exact hw.2 ⟨hcφ, rfl⟩
  filter_upwards [hK.isOpen_compl.mem_nhds hcK, ho c hc φ hφ hcφ] with w hw h
  refine ⟨fun hwC => by_contra fun hne => hw ⟨of F w, ⟨hwC, fun h' => hne h'.2⟩, rfl⟩, h⟩

omit [T2Space Y] in
/-- The charts of a coorientation tell the two sides of a plaque apart in the same way. -/
theorem IsCoorientation.eventually_sign_eq (hS : IsCoorientation F S) {φ ψ : HeightChart Y}
    (hφ : φ ∈ S) (hψ : ψ ∈ S) {c : Y} (hcφ : c ∈ φ.source) (hcψ : c ∈ ψ.source) :
    ∀ᶠ w in 𝓝 c, SignType.sign ((ψ w).2 0 - (ψ c).2 0) = SignType.sign ((φ w).2 0 - (φ c).2 0) := by
  obtain ⟨U, hU, hlt⟩ := hS.preserves φ hφ ψ hψ (φ c)
    ⟨φ.map_source hcφ, show φ.symm (φ c) ∈ ψ.source by rwa [φ.left_inv hcφ]⟩
  filter_upwards [(φ.continuousAt hcφ).eventually hU, φ.open_source.mem_nhds hcφ,
    eventually_snd_eq_iff (hS.subset_charts hφ) (hS.subset_charts hψ) hcφ hcψ] with w hw hwφ he
  have h1 := hlt _ (mem_of_mem_nhds hU) _ hw
  have h2 := hlt _ hw _ (mem_of_mem_nhds hU)
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv hwφ,
    φ.left_inv hcφ] at h1 h2
  rcases lt_trichotomy ((φ w).2 0) ((φ c).2 0) with h | h | h
  · rw [sign_neg (sub_neg.2 h), sign_neg (sub_neg.2 (h2 h))]
  · rw [he.1 (by ext i; rwa [Subsingleton.elim i 0]), h, sub_self, sub_self]
  · rw [sign_pos (sub_pos.2 h), sign_pos (sub_pos.2 (h1 h))]

/-- A compact union of leaves has a function that is positive above it and negative below it. -/
theorem exists_height [LocallyCompactSpace Y] (hS : IsCoorientation F S) (hC : IsCompact C)
    (ho : IsOpen C) :
    ∃ h : C(Y, ℝ), ∀ c, of F c ∈ C → ∀ φ ∈ S, c ∈ φ.source →
      ∀ᶠ w in 𝓝 c, SignType.sign (h w) = SignType.sign ((φ w).2 0 - (φ c).2 0) := by
  classical
  set K : Set Y := of F ⁻¹' C
  have hK : IsCompact K := by
    have := hC.image continuous_of_symm
    rwa [Equiv.image_symm_eq_preimage] at this
  choose φ hφ hcφ using fun c : Y => hS.exists_mem_source c
  set V : Y → Set Y := fun c => interior {w | w ∈ (φ c).source ∧
    (of F w ∈ C ↔ (φ c w).2 = (φ c c).2)}
  have hV : ∀ c ∈ K, c ∈ V c := fun c hc => mem_interior_iff_mem_nhds.2
    (inter_mem ((φ c).open_source.mem_nhds (hcφ c))
      (eventually_mem_iff_of_isCompact hC ho hc (hS.subset_charts (hφ c)) (hcφ c)))
  have hρ : ∀ c : K, ∃ ρ : C(Y, ℝ), ρ c = 1 ∧ tsupport ρ ⊆ V c ∧ ∀ w, 0 ≤ ρ w := fun c => by
    obtain ⟨ρ, h1, -, h2, h3⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_singleton (x := (c : Y))) isOpen_interior (singleton_subset_iff.2 (hV c c.2))
    exact ⟨ρ, h1 rfl, h2, fun w => (h3 w).1⟩
  choose ρ hρ1 hρV hρ0 using hρ
  let d : K → Y → ℝ := fun c w => (φ c w).2 0 - (φ c c).2 0
  have hcont : ∀ c : K, Continuous fun w => ρ c w * d c w := fun c =>
    continuous_of_tsupport fun w hw => by
      have hw' : w ∈ (φ c).source :=
        (interior_subset (hρV c (tsupport_mul_subset_left hw))).1
      have h1 : Continuous fun p : EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1) =>
        p.2 0 := by fun_prop
      have h2 : ContinuousAt (fun w => (φ c w).2 0) w :=
        h1.continuousAt.comp ((φ c).continuousAt hw')
      exact (ρ c).continuous.continuousAt.mul (h2.sub continuousAt_const)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun c hc => {w | 0 < ρ ⟨c, hc⟩ w})
    fun c hc => (isOpen_lt continuous_const (ρ ⟨c, hc⟩).continuous).mem_nhds (by simp [hρ1])
  refine ⟨⟨fun w => ∑ c ∈ t, ρ c w * d c w, continuous_finsetSum _ fun c _ => hcont c⟩,
    fun c₀ hc₀ ψ hψ hcψ => ?_⟩
  have hterm : ∀ c ∈ t, ∀ᶠ w in 𝓝 c₀,
      ρ c w = 0 ∨ SignType.sign (d c w) = SignType.sign ((ψ w).2 0 - (ψ c₀).2 0) := fun c _ => by
    by_cases h : c₀ ∈ V c
    · have h' := interior_subset h
      filter_upwards [hS.eventually_sign_eq hψ (hφ c) hcψ h'.1] with w hw
      right
      rw [← hw, h'.2.1 hc₀]
    · have h' : c₀ ∉ tsupport (ρ c) := fun h' => h (hρV c h')
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h'] with w hw
      exact Or.inl hw
  obtain ⟨c₁, hc₁, hpos⟩ := mem_iUnion₂.1 (ht hc₀)
  filter_upwards [(Finset.eventually_all t).2 hterm,
    (isOpen_lt continuous_const (ρ c₁).continuous).mem_nhds hpos] with w hw hw1
  have hd1 := (hw c₁ hc₁).resolve_left hw1.ne'
  show SignType.sign (∑ c ∈ t, ρ c w * d c w) = _
  rcases lt_trichotomy ((ψ w).2 0 - (ψ c₀).2 0) 0 with h | h | h
  · rw [sign_neg h] at hw hd1 ⊢
    refine sign_neg (Finset.sum_neg' (fun c hc => ?_)
      ⟨c₁, hc₁, mul_neg_of_pos_of_neg hw1 (sign_eq_neg_one_iff.1 hd1)⟩)
    rcases hw c hc with h' | h'
    · simp [h']
    · exact mul_nonpos_of_nonneg_of_nonpos (hρ0 c w) (sign_eq_neg_one_iff.1 h').le
  · rw [h, sign_zero] at hw ⊢
    refine sign_eq_zero_iff.2 (Finset.sum_eq_zero fun c hc => ?_)
    rcases hw c hc with h' | h'
    · simp [h']
    · simp [sign_eq_zero_iff.1 h']
  · rw [sign_pos h] at hw hd1 ⊢
    refine sign_pos (Finset.sum_pos' (fun c hc => ?_)
      ⟨c₁, hc₁, mul_pos hw1 (sign_eq_one_iff.1 hd1)⟩)
    rcases hw c hc with h' | h'
    · simp [h']
    · exact mul_nonneg (hρ0 c w) (sign_eq_one_iff.1 h').le

/-- A continuous function that crosses zero only upwards has at most one zero. -/
theorem not_exists_lt_of_crosses_up {b : ℝ → ℝ} (hb : Continuous b)
    (hup : ∀ t, b t = 0 → ∀ᶠ s in 𝓝 t, (t < s → 0 < b s) ∧ (s < t → b s < 0)) {t u : ℝ}
    (ht : b t = 0) (hu : b u = 0) : ¬ t < u := fun htu => by
  obtain ⟨p, hp, htp, hpu⟩ : ∃ p, 0 < b p ∧ t < p ∧ p < u := by
    have h := ((hup t ht).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT htu)
    obtain ⟨p, hp, hpI⟩ := h.exists
    exact ⟨p, hp.1 hpI.1, hpI⟩
  obtain ⟨v, ⟨⟨hpv, hvu⟩, hv⟩, hmin⟩ :=
    (isCompact_Icc.inter_right (isClosed_singleton.preimage hb)).exists_isLeast
      (s := Icc p u ∩ b ⁻¹' {0}) ⟨u, ⟨hpu.le, le_rfl⟩, hu⟩
  have hpv' : p < v := hpv.lt_of_ne fun h => hp.ne' (h ▸ hv)
  obtain ⟨s, hs, hsI⟩ := (((hup v hv).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT hpv')).exists
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hsI.1.le hb.continuousOn
    ⟨(hs.2 hsI.2).le, hp.le⟩
  exact (hr.2.trans_lt hsI.2).not_ge (hmin ⟨⟨hr.1, hr.2.trans (hsI.2.le.trans hvu)⟩, hr0⟩)

/-- A compact union of leaves is the preimage of `1` for a map to the circle that passes through
`1` upwards. -/
theorem exists_circleMap [LocallyCompactSpace Y] (hS : IsCoorientation F S) (hC : IsCompact C)
    (ho : IsOpen C) :
    ∃ (θ : C(Y, Circle)) (ψ h : C(Y, ℝ)), (∀ w, 0 ≤ ψ w) ∧ (∀ w, θ w = 1 → of F w ∈ C) ∧
      (∀ w, 0 < h w → 0 < ψ w ∧ θ w = Circle.exp (ψ w)) ∧
      (∀ w, h w < 0 → 0 < ψ w ∧ θ w = Circle.exp (-ψ w)) ∧
      ∀ c, of F c ∈ C → θ c = 1 ∧ ψ c = 0 ∧ ∀ φ ∈ S, c ∈ φ.source →
        ∀ᶠ w in 𝓝 c, SignType.sign (h w) = SignType.sign ((φ w).2 0 - (φ c).2 0) := by
  obtain ⟨h, hh⟩ := exists_height hS hC ho
  have hK : IsCompact (of F ⁻¹' C) := by
    have := hC.image continuous_of_symm
    rwa [Equiv.image_symm_eq_preimage] at this
  have h0 : ∀ c, of F c ∈ C → h c = 0 := fun c hc => by
    obtain ⟨φ, hφ, hcφ⟩ := hS.exists_mem_source c
    simpa using (hh c hc φ hφ hcφ).self_of_nhds
  have hN : of F ⁻¹' C ⊆ interior {w | h w = 0 → of F w ∈ C} := fun c hc => by
    obtain ⟨φ, hφ, hcφ⟩ := hS.exists_mem_source c
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hh c hc φ hφ hcφ, ho c hc φ (hS.subset_charts hφ) hcφ] with w hw hwC hw0
    rw [hw0, sign_zero, eq_comm, sign_eq_zero_iff, sub_eq_zero] at hw
    exact hwC (by ext i; rwa [Subsingleton.elim i 0])
  obtain ⟨f, hf1, -, hfN, hf⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_interior hN
  let ψ : C(Y, ℝ) := ⟨fun w => Real.pi * min 1 (1 - f w + |h w|), by fun_prop⟩
  have hψ0 : ∀ w, 0 ≤ ψ w := fun w => mul_nonneg Real.pi_pos.le
    (le_min zero_le_one (add_nonneg (sub_nonneg.2 (hf w).2) (abs_nonneg _)))
  have hψ1 : ∀ w, h w ≠ 0 → 0 < ψ w := fun w hw => mul_pos Real.pi_pos
    (lt_min zero_lt_one (add_pos_of_nonneg_of_pos (sub_nonneg.2 (hf w).2) (abs_pos.2 hw)))
  have hψC : ∀ w, of F w ∈ C → ψ w = 0 := fun w hw => by
    simp [ψ, h0 w hw, show f w = 1 from hf1 hw]
  have hψπ : ∀ w, h w = 0 → of F w ∉ C → ψ w = Real.pi := fun w hw hwC => by
    have : f w = 0 := image_eq_zero_of_notMem_tsupport fun h' => hwC (interior_subset (hfN h') hw)
    simp [ψ, hw, this]
  have hexp : Circle.exp Real.pi = Circle.exp (-Real.pi) :=
    Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  classical
  let θ : C(Y, Circle) := ⟨fun w => if 0 ≤ h w then Circle.exp (ψ w) else Circle.exp (-ψ w),
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_const h.continuous fun w hw => by
      by_cases hwC : of F w ∈ C
      · rw [hψC w hwC, neg_zero]
      · rw [hψπ w hw.symm hwC, hexp]⟩
  have hθ : ∀ w, 0 ≤ h w → θ w = Circle.exp (ψ w) := fun w hw => if_pos hw
  have hθ' : ∀ w, h w < 0 → θ w = Circle.exp (-ψ w) := fun w hw => if_neg hw.not_ge
  have hπ : ∀ w, ψ w ≤ Real.pi := fun w =>
    (mul_le_mul_of_nonneg_left (min_le_left _ _) Real.pi_pos.le).trans_eq (mul_one _)
  have hone : ∀ r : ℝ, 0 < r → r ≤ Real.pi → Circle.exp r ≠ 1 := fun r h1 h2 h3 => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h3.trans Circle.exp_zero.symm)
    rw [zero_add] at hm
    have h4 : (0 : ℝ) < m := by
      by_contra hm'
      nlinarith [Real.pi_pos, not_lt.1 hm']
    have h5 : (m : ℝ) < 1 := by
      by_contra hm'
      nlinarith [Real.pi_pos, not_lt.1 hm']
    have h6 : 0 < m := by exact_mod_cast h4
    have h7 : m < 1 := by exact_mod_cast h5
    omega
  refine ⟨θ, ψ, h, hψ0, fun w hw => by_contra fun hwC => ?_,
    fun w hw => ⟨hψ1 w hw.ne', hθ w hw.le⟩, fun w hw => ⟨hψ1 w hw.ne, hθ' w hw⟩, fun c hc =>
    ⟨by rw [hθ c (h0 c hc).ge, hψC c hc, Circle.exp_zero], hψC c hc, hh c hc⟩⟩
  rcases lt_trichotomy (h w) 0 with h1 | h1 | h1
  · rw [hθ' w h1, Circle.exp_neg, inv_eq_one] at hw
    exact hone _ (hψ1 w h1.ne) (hπ w) hw
  · rw [hθ w h1.ge, hψπ w h1 hwC] at hw
    exact hone _ Real.pi_pos le_rfl hw
  · rw [hθ w h1.le] at hw
    exact hone _ (hψ1 w h1.ne') (hπ w) hw

/-- **No compact leaf.**  A taut co-oriented foliation has no compact leaf if the maps of the space
to the circle have logarithms. -/
theorem not_isCompact_of_isTopologicallyTaut [LocallyCompactSpace Y] (hS : IsCoorientation F S)
    (hF : IsTopologicallyTaut F) (hY : ∀ u : C(Y, Circle), Bruschlinsky.IsNull u) (ho : IsOpen C)
    (hne : C.Nonempty) : ¬ IsCompact C := fun hC => by
  obtain ⟨θ, ψ, h, hψ, hθC, hup, hdown, hloc⟩ := exists_circleMap hS hC ho
  obtain ⟨a, ha⟩ := hY θ
  obtain ⟨y, hy⟩ := hne
  obtain ⟨γ₀, hγ₀, t₀, ht₀⟩ := hF ((of F).symm y)
  obtain ⟨γ₁, hγ₁, ⟨t₁, ht₁⟩, -⟩ := hγ₀.exists_through ht₀
  -- a curve through the union of leaves that crosses upwards and returns
  obtain ⟨γ, hγ, t, u, htu, htC, hut, hγup⟩ : ∃ γ : ℝ → Y, Continuous γ ∧ ∃ t u, t < u ∧
      of F (γ t) ∈ C ∧ γ u = γ t ∧ CrossesUpward S γ := by
    rcases hγ₁.crossesUpward_or hS.subset_charts hS.exists_mem_source hS.preserves with h1 | h1
    · exact ⟨γ₁, hγ₁.1, t₁, t₁ + 1, by linarith, by rw [ht₁]; exact hy, hγ₁.2.1 t₁, h1⟩
    · refine ⟨fun s => γ₁ (-s), hγ₁.1.comp continuous_neg, -t₁, -t₁ + 1, by linarith, ?_, ?_, h1⟩
      · simpa [ht₁] using hy
      · simpa [sub_eq_neg_add] using hγ₁.2.1.sub_eq t₁
  refine not_exists_lt_of_crosses_up (b := fun s => a (γ s) - a (γ t)) (by fun_prop)
    (fun s hs => ?_) (sub_self _) (by simp only [hut, sub_self]) htu
  have hexp : ∀ r, Circle.exp (a (γ r) - a (γ t)) = θ (γ r) := fun r => by
    rw [Circle.exp_sub, ← ha, ← ha, (hloc _ htC).1, div_one]
  have hsC : of F (γ s) ∈ C := hθC _ (by rw [← hexp, hs, Circle.exp_zero])
  obtain ⟨φ, hφ, hsφ⟩ := hS.exists_mem_source (γ s)
  obtain ⟨-, hψs, hsgn⟩ := hloc _ hsC
  obtain ⟨δ, hδ, hm⟩ := hγup s φ hφ hsφ
  have hsmall : ∀ᶠ r in 𝓝 s, |a (γ r) - a (γ t)| < Real.pi ∧ ψ (γ r) < Real.pi :=
    (((by fun_prop : Continuous fun r => |a (γ r) - a (γ t)|).continuousAt.eventually
      (gt_mem_nhds (by simp [hs, Real.pi_pos]))).and
      ((by fun_prop : Continuous fun r => ψ (γ r)).continuousAt.eventually
        (gt_mem_nhds (by simp [hψs, Real.pi_pos]))))
  have heq : ∀ x y : ℝ, |x| < Real.pi → |y| < Real.pi → Circle.exp x = Circle.exp y → x = y :=
    fun x y hx hy hxy => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hxy
      rw [abs_lt] at hx hy
      have h4 : (m : ℝ) < 1 := by
        by_contra hm'
        nlinarith [Real.pi_pos, not_lt.1 hm']
      have h5 : (-1 : ℝ) < m := by
        by_contra hm'
        nlinarith [Real.pi_pos, not_lt.1 hm']
      have h6 : m < 1 := by exact_mod_cast h4
      have h7 : -1 < m := by exact_mod_cast h5
      obtain rfl : m = 0 := by omega
      simpa using hm
  filter_upwards [hγ.continuousAt.eventually (hsgn φ hφ hsφ), hsmall,
    Ioo_mem_nhds (show s - δ < s by linarith) (show s < s + δ by linarith)] with r hr hr1 hrI
  have hsI : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  refine ⟨fun hsr => ?_, fun hrs => ?_⟩
  · rw [sign_pos (sub_pos.2 (hm hsI hrI hsr)), sign_eq_one_iff] at hr
    obtain ⟨h1, h2⟩ := hup _ hr
    rw [← hexp] at h2
    rw [heq _ _ hr1.1 (by rw [abs_of_pos h1]; exact hr1.2) h2]
    exact h1
  · rw [sign_neg (sub_neg.2 (hm hrI hsI hrs)), sign_eq_neg_one_iff] at hr
    obtain ⟨h1, h2⟩ := hdown _ hr
    rw [← hexp] at h2
    rw [heq _ _ hr1.1 (by rw [abs_neg, abs_of_pos h1]; exact hr1.2) h2]
    exact neg_lt_zero.2 h1

end FurtherProofs.GraphManifold
