/-
A coordinate across the surface of a trisection.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.LocallyTrisected
import Canon.Lemmas.HandleCalculus.AdaptedBall.Rays
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A coordinate across the surface

The last two coordinates of the trisection charts, added up with a partition of unity, give a
function to the plane which near the surface takes each piece to its sector, since the sectors
are convex cones, and which is submersive at the surface.

## Main results

* `HandleCalculus.IsLocallyTrisected.exists_planeCoordinate`: the function.
-/

open Set Function Metric Filter Topology Trisection Trisection.SphereTrisection
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

section Cone

/-- The signed distance from a line through the origin is additive. -/
theorem side_sum_smul {ι : Type*} (s : Finset ι) (a : ι → ℝ) (w : ι → EuclideanSpace ℝ (Fin 2))
    (c : Fin 3) : side c (∑ i ∈ s, a i • w i) = ∑ i ∈ s, a i * side c (w i) := by
  simp only [side, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A positive combination of points that lie in the same sectors lies in the same sectors. -/
theorem sum_smul_mem_sector_iff {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    {w : ι → EuclideanSpace ℝ (Fin 2)} (ha : ∀ i ∈ s, 0 ≤ a i) (hs : 0 < ∑ i ∈ s, a i)
    {P : Fin 3 → Prop} (hw : ∀ i ∈ s, a i ≠ 0 → ∀ c, w i ∈ sector c ↔ P c) (c : Fin 3) :
    ∑ i ∈ s, a i • w i ∈ sector c ↔ P c := by
  obtain ⟨i₀, hi₀, hpos⟩ := (Finset.sum_pos_iff_of_nonneg ha).1 hs
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (mem_sector_iff _ _).1 h
    rw [side_sum_smul] at h1 h2
    by_contra hP
    obtain ⟨d, hd⟩ := exists_mem_sector (w i₀)
    have hPd : P d := (hw i₀ hi₀ hpos.ne' d).1 hd
    have hout : ∀ i ∈ s, a i ≠ 0 → w i ∈ sector d ∧ w i ∉ sector c := fun i hi h0 =>
      ⟨(hw i hi h0 d).2 hPd, fun h => hP ((hw i hi h0 c).1 h)⟩
    have hsum : ∀ v, side c v + side (c + 1) v + side (c + 2) v = 0 := fun v => by
      have := side_sum v
      fin_cases c <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at * <;>
        linarith
    have key : ∀ i ∈ s, a i ≠ 0 →
        (d = c + 1 → 0 < side (c + 1) (w i)) ∧ (d = c + 2 → side c (w i) < 0) := by
      intro i hi h0
      obtain ⟨hin, hnot⟩ := hout i hi h0
      rw [mem_sector_iff] at hin hnot
      have := hsum (w i)
      constructor <;> rintro rfl
      · rw [show c + 1 + 1 = c + 2 by fin_cases c <;> rfl] at hin
        by_contra hle
        exact hnot ⟨by linarith [hin.2], not_lt.1 hle⟩
      · rw [show c + 2 + 1 = c by fin_cases c <;> rfl] at hin
        by_contra hle
        exact hnot ⟨not_lt.1 hle, by linarith [hin.1]⟩
    have hne : d ≠ c := by
      rintro rfl
      exact hP hPd
    rcases (show d = c + 1 ∨ d = c + 2 by fin_cases c <;> fin_cases d <;> simp_all) with hd' | hd'
    · refine h2.not_gt (Finset.sum_pos' (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩)
      · rcases eq_or_ne (a i) 0 with h0 | h0
        · simp [h0]
        · exact mul_nonneg (ha i hi) ((key i hi h0).1 hd').le
      · exact mul_pos hpos ((key i₀ hi₀ hpos.ne').1 hd')
    · refine h1.not_gt (Finset.sum_neg' (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩)
      · rcases eq_or_ne (a i) 0 with h0 | h0
        · simp [h0]
        · exact mul_nonpos_of_nonneg_of_nonpos (ha i hi) ((key i hi h0).2 hd').le
      · exact mul_neg_of_pos_of_neg hpos ((key i₀ hi₀ hpos.ne').2 hd')
  · intro hP
    rw [mem_sector_iff, side_sum_smul, side_sum_smul]
    refine ⟨Finset.sum_nonneg fun i hi => ?_, Finset.sum_nonpos fun i hi => ?_⟩ <;>
      rcases eq_or_ne (a i) 0 with h0 | h0
    · simp [h0]
    · exact mul_nonneg (ha i hi) ((mem_sector_iff _ _).1 ((hw i hi h0 c).2 hP)).1
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos (ha i hi)
        ((mem_sector_iff _ _).1 ((hw i hi h0 c).2 hP)).2

/-- The rays `0` and `1` span the plane. -/
theorem exists_eq_add_rayDir (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ a b : ℝ, v = a • rayDir 0 + b • rayDir 1 := by
  obtain ⟨h1, h2, -, -⟩ := sin_cos_third
  refine ⟨v 0 + v 1 / √3, 2 * v 1 / √3, PiLp.ext fun i => ?_⟩
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  fin_cases i <;> simp [rayDir, polar, startAngle, h1, h2] <;> field_simp <;> ring

/-- A limit of the values, divided by the times, of a curve along a ray is on the ray. -/
theorem eq_smul_rayDir_of_hasDerivAt {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {L : EuclideanSpace ℝ (Fin 2)} (hγ : HasDerivAt γ L 0) (h0 : γ 0 = 0) (c : Fin 3)
    {σ : ℝ → ℝ} {m : ℝ} (hm : Tendsto σ (𝓝[>] 0) (𝓝 m))
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ s, σ t * t ≤ s ∧ γ t = s • rayDir c) :
    ∃ s, m ≤ s ∧ L = s • rayDir c := by
  have hlim : Tendsto (fun t => t⁻¹ • γ t) (𝓝[>] 0) (𝓝 L) := by
    refine ((hasDerivAt_iff_tendsto_slope_zero.1 hγ).mono_left (nhdsGT_le_nhdsNE 0)).congr
      fun t => ?_
    simp [h0]
  set r := rayDir c
  have hr : inner ℝ r r = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_rayDir]; norm_num
  refine ⟨inner ℝ r L, le_of_tendsto_of_tendsto hm (tendsto_const_nhds.inner hlim) ?_, ?_⟩
  · filter_upwards [h, self_mem_nhdsWithin] with t ⟨s, hs, e⟩ (ht : 0 < t)
    rw [e, smul_smul, inner_smul_right, hr, mul_one, ← div_eq_inv_mul, le_div_iff₀ ht]
    exact hs
  · have h0' : Tendsto (fun t => t⁻¹ • γ t - inner ℝ r (t⁻¹ • γ t) • r) (𝓝[>] 0)
        (𝓝 (L - inner ℝ r L • r)) :=
      hlim.sub ((tendsto_const_nhds.inner hlim).smul_const r)
    have hz : (fun t => t⁻¹ • γ t - inner ℝ r (t⁻¹ • γ t) • r) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [h] with t ⟨s, _, e⟩
      rw [e, smul_smul, inner_smul_right, hr, mul_one, sub_self]
    exact sub_eq_zero.1 (tendsto_nhds_unique h0' (tendsto_const_nhds.congr' hz.symm))

end Cone

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {T : Fin 3 → Set M}

/-- A locally trisected compact manifold has, near the surface, a submersion to the plane which
takes the pieces to the sectors. -/
theorem IsLocallyTrisected.exists_planeCoordinate (hT : IsLocallyTrisected T)
    (hS : IsClosed (⋂ c, T c)) :
    ∃ (W : TopologicalSpace.Opens M) (p : M → EuclideanSpace ℝ (Fin 2)) (δ : ℝ),
      ⋂ c, T c ⊆ W ∧ ContMDiff (𝓡 4) (𝓡 2) ∞ p ∧
      (∀ x ∈ W, ∀ c, p x ∈ sector c ↔ x ∈ T c) ∧
      (∀ x ∈ ⋂ c, T c, Surjective (mfderiv (𝓡 4) (𝓡 2) p x)) ∧
      0 < δ ∧ IsCompact {x | x ∈ W ∧ ∀ l, |p x l| ≤ δ} := by
  classical
  set S := ⋂ c, T c with hSdef
  choose φ hφ hφ0 using fun x : S => hT.exists_chart x x.2
  have hUo : ∀ i : S, IsOpen (range (φ i)) := fun i => (hφ i).1.isOpen_range
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) hS _ hUo
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, hφ0 _⟩
  let inv : S → M → EuclideanSpace ℝ (Fin 4) := fun i =>
    ((hφ i).1.toOpenPartialHomeomorph (φ i)).symm
  have hinv : ∀ i, ∀ z, inv i (φ i z) = z := fun i z =>
    (hφ i).1.toOpenPartialHomeomorph_left_inv
  let w : S → M → EuclideanSpace ℝ (Fin 2) := fun i x => (splitPlane (inv i x)).2
  have hinvs : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (inv i) (range (φ i)) := by
    intro i y hy
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨Θ, hz, he⟩ := (hφ i).2.1 z
    have hΘ : φ i z ∈ Θ.target := by rw [he hz]; exact Θ.map_source hz
    refine ((Θ.contMDiffOn_invFun.contMDiffAt (Θ.open_target.mem_nhds hΘ)).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [Θ.open_target.mem_nhds hΘ] with x hx
    have h1 : φ i (Θ.symm x) = x := (he (Θ.map_target hx)).trans (Θ.right_inv hx)
    conv_lhs => rw [← h1]
    exact hinv i _
  have hws : ∀ i, ContMDiffOn (𝓡 4) (𝓡 2) ∞ (w i) (range (φ i)) := fun i =>
    (contDiff_snd.comp splitPlane.contDiff).contMDiff.comp_contMDiffOn (hinvs i)
  let p : M → EuclideanSpace ℝ (Fin 2) := fun x => ∑ᶠ i, ρ i x • w i x
  have hp : ContMDiff (𝓡 4) (𝓡 2) ∞ p := hρ.contMDiff_finsum_smul hUo hws
  -- the terms at a point
  have hp' : ∀ x, p x = ∑ i ∈ ρ.fintsupport x, ρ i x • w i x := fun x => by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    rw [Finset.mem_coe, SmoothPartitionOfUnity.mem_fintsupport_iff]
    exact subset_tsupport _ (left_ne_zero_of_smul hi)
  have hρ' : ∀ x, ∑ᶠ i, ρ i x = ∑ i ∈ ρ.fintsupport x, ρ i x := fun x =>
    finsum_eq_sum_of_support_subset _ fun i hi => by
      rw [Finset.mem_coe, SmoothPartitionOfUnity.mem_fintsupport_iff]
      exact subset_tsupport _ hi
  have hterm : ∀ i x, ρ i x ≠ 0 → ∀ c, w i x ∈ sector c ↔ x ∈ T c := fun i x h c => by
    obtain ⟨z, rfl⟩ := hρ i (subset_tsupport _ h)
    show (splitPlane (inv i (φ i z))).2 ∈ sector c ↔ _
    rw [hinv, ← mem_sectorBlock_iff, ← (hφ i).2.2 c, mem_preimage]
  -- the neighbourhood where the weights do not vanish
  let W₀ : Set M := {x | 0 < ∑ᶠ i, ρ i x}
  have hW₀o : IsOpen W₀ := isOpen_lt continuous_const ρ.contMDiff_sum.continuous
  have hSW₀ : S ⊆ W₀ := fun x hx => by
    show 0 < ∑ᶠ i, ρ i x
    rw [ρ.sum_eq_one hx]; exact one_pos
  have hpT : ∀ x ∈ W₀, ∀ c, p x ∈ sector c ↔ x ∈ T c := fun x hx c => by
    rw [hp']
    exact sum_smul_mem_sector_iff _ (fun i _ => ρ.nonneg i x) (by rw [← hρ']; exact hx)
      (fun i _ h c' => hterm i x h c') c
  have hp0 : ∀ x ∈ W₀, (p x = 0 ↔ x ∈ S) := fun x hx => by
    rw [← mem_sector_inter_iff, hSdef, mem_iInter, hpT x hx, hpT x hx, hpT x hx]
    exact ⟨fun h c => by fin_cases c; exacts [h.1, h.2.1, h.2.2], fun h => ⟨h 0, h 1, h 2⟩⟩
  obtain ⟨W, hWo, hSW, hWW₀⟩ := normal_exists_closure_subset hS hW₀o hSW₀
  have hfr : IsCompact (frontier W) := isClosed_frontier.isCompact
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ x ∈ frontier W, δ ≤ ‖p x‖ := by
    rcases (frontier W).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨x, hx, hmin⟩ := hfr.exists_isMinOn hne hp.continuous.norm.continuousOn
      refine ⟨‖p x‖, norm_pos_iff.2 fun h0 => ?_, fun y hy => hmin hy⟩
      have hxS := (hp0 x (hWW₀ (frontier_subset_closure hx))).1 h0
      exact hx.2 (hWo.interior_eq.symm ▸ hSW hxS)
  refine ⟨⟨W, hWo⟩, p, δ / 2, hSW, hp, fun x hx => hpT x (hWW₀ (subset_closure hx)),
    fun x hx => ?_, half_pos hδ, ?_⟩
  · -- the differential reaches the rays
    obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < ρ i x := ρ.exists_pos_of_mem hx
    obtain ⟨z, hz⟩ := hρ i₀ (subset_tsupport _ hi₀.ne')
    have hz0 : (splitPlane z).2 = 0 := by
      rw [← (hφ i₀).apply_mem_iInter_iff, hz]; exact hx
    have hray : ∀ c, ∃ s : ℝ, 0 < s ∧
        s • rayDir c ∈ range (mfderiv (𝓡 4) (𝓡 2) p x) := by
      intro c
      let v := splitPlane.symm (0, rayDir c)
      let β : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => z + t • v
      have hβ : HasDerivAt β v 0 := by
        simpa [β] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      have hβ0 : β 0 = z := by simp [β]
      let L := mfderiv (𝓡 4) (𝓡 2) p x (mfderiv (𝓡 4) (𝓡 4) (φ i₀) z v)
      have hγ : HasDerivAt (p ∘ φ i₀ ∘ β) L 0 := by
        have hd : MDifferentiableAt (𝓡 4) (𝓡 2) (p ∘ φ i₀) z :=
          ((hp.comp (hφ i₀).2.1.contMDiff).contMDiffAt).mdifferentiableAt (by simp)
        have h1 := (mdifferentiableAt_iff_differentiableAt.1 hd).hasFDerivAt
        have h2 : fderiv ℝ (p ∘ φ i₀) z v = L := by
          rw [← mfderiv_eq_fderiv, mfderiv_comp z (hp.mdifferentiableAt (by simp))
            ((hφ i₀).2.1.contMDiff.mdifferentiableAt (by simp))]
          show mfderiv (𝓡 4) (𝓡 2) p (φ i₀ z) (mfderiv (𝓡 4) (𝓡 4) (φ i₀) z v) = _
          rw [hz]
          rfl
        rw [← h2]
        rw [← hβ0] at h1
        have := h1.comp_hasDerivAt 0 hβ
        simpa [hβ0, Function.comp_def] using this
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ s, ρ i₀ (φ i₀ (β t)) * t ≤ s ∧
          (p ∘ φ i₀ ∘ β) t = s • rayDir c := by
        have hc : ContinuousAt (φ i₀ ∘ β) 0 :=
          (hφ i₀).1.continuous.continuousAt.comp hβ.continuousAt
        have hW' : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ i₀ (β t) ∈ W₀ :=
          nhdsWithin_le_nhds (hc.preimage_mem_nhds (hW₀o.mem_nhds (by
            simpa [hβ0, hz] using hSW₀ hx)))
        filter_upwards [hW', self_mem_nhdsWithin] with t htW (ht : 0 < t)
        set y := φ i₀ (β t) with hy
        have hwy : w i₀ y = t • rayDir c := by
          show (splitPlane (inv i₀ y)).2 = _
          rw [hy, hinv, map_add, Prod.snd_add, hz0, zero_add, map_smul, Prod.smul_snd]
          simp [v]
        have hyT : ∀ d, y ∈ T d ↔ t • rayDir c ∈ sector d := fun d => by
          rw [hy, ← mem_preimage, (hφ i₀).2.2 d, mem_sectorBlock_iff, map_add, Prod.snd_add,
            hz0, zero_add, map_smul, Prod.smul_snd]
          simp [v]
        have hall : ∀ i, ρ i y ≠ 0 → ∃ s : ℝ, 0 ≤ s ∧ w i y = s • rayDir c := fun i hi => by
          have hmem := smul_rayDir_mem_ray c ht.le
          exact mem_ray.1 ⟨(hterm i y hi _).2 ((hyT _).2 hmem.1),
            (hterm i y hi _).2 ((hyT _).2 hmem.2)⟩
        choose! s hs0 hs using hall
        refine ⟨∑ i ∈ ρ.fintsupport y, ρ i y * s i, ?_, ?_⟩
        · rcases eq_or_ne (ρ i₀ y) 0 with h0 | h0
          · rw [h0, zero_mul]
            exact Finset.sum_nonneg fun i _ => by
              rcases eq_or_ne (ρ i y) 0 with h | h
              · simp [h]
              · exact mul_nonneg (ρ.nonneg i y) (hs0 i h)
          · have hst : t = s i₀ := by
              have := congrArg (fun u => inner ℝ (rayDir c) u) (hwy.symm.trans (hs i₀ h0))
              simpa [inner_smul_right, real_inner_self_eq_norm_sq, norm_rayDir] using this
            rw [hst]
            refine Finset.single_le_sum (f := fun i => ρ i y * s i) (fun i _ => ?_) ?_
            · rcases eq_or_ne (ρ i y) 0 with h | h
              · simp [h]
              · exact mul_nonneg (ρ.nonneg i y) (hs0 i h)
            · rw [SmoothPartitionOfUnity.mem_fintsupport_iff]
              exact subset_tsupport _ h0
        · show p y = _
          rw [hp', Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases eq_or_ne (ρ i y) 0 with h | h
          · simp [h]
          · rw [hs i h, smul_smul]
      have hγ0 : (p ∘ φ i₀ ∘ β) 0 = 0 := by
        show p (φ i₀ (β 0)) = 0
        rw [hβ0, hz, hp0 x (hSW₀ hx)]; exact hx
      have hσ : Tendsto (fun t => ρ i₀ (φ i₀ (β t))) (𝓝[>] 0) (𝓝 (ρ i₀ x)) := by
        have := (((ρ i₀).contMDiff.continuous.comp (hφ i₀).1.continuous).continuousAt.comp
          hβ.continuousAt).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [hβ0, hz, Function.comp_def] using this
      obtain ⟨s, hs, hL⟩ := eq_smul_rayDir_of_hasDerivAt hγ hγ0 c hσ hev
      exact ⟨s, hi₀.trans_le hs, _, hL⟩
    intro u
    obtain ⟨a, b, rfl⟩ := exists_eq_add_rayDir u
    obtain ⟨s, hs, v, hv⟩ := hray 0
    obtain ⟨s', hs', v', hv'⟩ := hray 1
    refine ⟨(a / s) • v + (b / s') • v', ?_⟩
    have hk : ∀ (a s : ℝ), s ≠ 0 → ∀ r : EuclideanSpace ℝ (Fin 2), (a / s) • (s • r) = a • r :=
      fun a s hs r => by rw [smul_smul, div_mul_cancel₀ _ hs]
    rw [map_add, map_smul, map_smul, hv, hv']
    exact congrArg₂ (fun u u' : EuclideanSpace ℝ (Fin 2) => u + u') (hk _ _ hs.ne' _)
      (hk _ _ hs'.ne' _)
  · have he : {x | x ∈ W ∧ ∀ l, |p x l| ≤ δ / 2} =
        {x | x ∈ closure W ∧ ∀ l, |p x l| ≤ δ / 2} := by
      refine Subset.antisymm (fun x hx => ⟨subset_closure hx.1, hx.2⟩) fun x hx => ⟨?_, hx.2⟩
      by_contra hxW
      have h1 := hδle x ⟨hx.1, fun h => hxW (interior_subset h)⟩
      have h2 : ‖p x‖ ^ 2 ≤ δ ^ 2 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        nlinarith [hx.2 0, hx.2 1, abs_nonneg (p x 0), abs_nonneg (p x 1),
          Real.norm_eq_abs (p x 0), Real.norm_eq_abs (p x 1), norm_nonneg (p x 0),
          norm_nonneg (p x 1)]
      nlinarith
    show IsCompact {x | x ∈ W ∧ ∀ l, |p x l| ≤ δ / 2}
    rw [he]
    refine (isClosed_closure.inter (?_ : IsClosed {x | ∀ l, |p x l| ≤ δ / 2})).isCompact
    simp only [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le
      (((PiLp.continuous_apply 2 _ l).comp hp.continuous).abs) continuous_const

end HandleCalculus
