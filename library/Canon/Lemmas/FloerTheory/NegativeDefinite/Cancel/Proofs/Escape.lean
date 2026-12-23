/-
After a push along the axis every orbit climbs out of the slab.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.Box
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.Time

/-!
# The orbits of the pushed field

Near the axis of a pair the field is pushed along the axis, so that there the coordinate along it
falls.  An orbit that comes close to the axis leaves the box where the growing coordinates are
large or at the outer end of the axis, and from there it follows the old field to the upper level.
The other orbits are old ones and climb there by themselves.

## Main results

* `FloerTheory.NegativeDefinite.IsPairBox.exists_exit`: orbits leave the box.
* `FloerTheory.NegativeDefinite.IsPairBox.reach_up`: they all reach the upper level.
-/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology

namespace FloerTheory.NegativeDefinite

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]

/-- The part of the boundary of a thin box through which orbits leave it. -/
def exitSet (ε : Fin (n + 1) → ℝ) (u₀ u₁ R r : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {y | y ∈ pairBox ε u₀ u₁ R ∧ part (-1) ε y ≤ r ∧ (part 1 ε y = R ∨ y 0 = u₀)}

/-- Flows of two fields agree on an orbit piece in an open set on which the fields agree. -/
theorem flow_eq_of_eqOn {X Y : M → EuclideanSpace ℝ (Fin (n + 1))} {φ ψ : ℝ → M → M}
    (hφ : IsFlowOf φ X) (hψ : IsFlowOf ψ Y)
    (hY : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 (n + 1)) M))
    {U : Set M} (hU : IsOpen U) (hXY : EqOn Y X U) {x : M} {T : ℝ} (hT : 0 ≤ T)
    (hin : ∀ t ∈ Icc 0 T, φ t x ∈ U) : ψ T x = φ T x := by
  have hc : Continuous fun t => φ t x :=
    hφ.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ₀, hδ₀, h₀⟩ :=
    Metric.mem_nhds_iff.1 ((hU.preimage hc).mem_nhds (hin 0 ⟨le_rfl, hT⟩))
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    Metric.mem_nhds_iff.1 ((hU.preimage hc).mem_nhds (hin T ⟨hT, le_rfl⟩))
  refine hφ.eqOn_of_forall_eq hψ hY (a := -δ₀) (b := T + δ₁) ⟨by linarith, by linarith⟩
    (fun t ht => hXY ?_) ⟨by linarith, by linarith⟩
  by_cases h : t < 0
  · exact h₀ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1])
  by_cases h' : T < t
  · exact h₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])
  exact hin t ⟨not_lt.1 h, not_lt.1 h'⟩

namespace IsPairBox

variable {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin (n + 1))} {φ : ℝ → M → M} {O : Set M}
  {b c : ℝ} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))} {σ : ℝ → ℝ}
  {ε : Fin (n + 1) → ℝ} {u₀ u₁ R : ℝ} {Y : M → EuclideanSpace ℝ (Fin (n + 1))}
  {ψ : ℝ → M → M} {β : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}

omit [T2Space M] in
/-- The levels are crossed upwards. -/
theorem isFlowCut_level (h : IsPairBox f X φ O b c e σ ε u₀ u₁ R) {l : ℝ} (hl : l = b ∨ l = c) :
    IsFlowCut X fun z => f z - l :=
  ⟨h.contMDiff_height.sub contMDiff_const, fun z hz => by
    have hd : differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (fun z => f z - l) z (X z) =
        differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f z (X z) :=
      h.isFlowOf.differential_eq_of_hasDerivAt (h.contMDiff_height.sub contMDiff_const) (by
        have h' := ((h.isFlowOf.hasDerivAt_comp
          (h.contMDiff_height.mdifferentiable (by simp)) z) 0).sub_const l
        simpa [h.isFlowOf.map_zero] using h')
    rw [hd]
    refine h.rise_level z ?_
    rcases hl with rfl | rfl
    exacts [.inl (sub_eq_zero.1 hz), .inr (sub_eq_zero.1 hz)]⟩

/-- An orbit in the thin box leaves it through the exit. -/
theorem exists_exit (h : IsPairBox f X φ O b c e σ ε u₀ u₁ R) (hψ : IsFlowOf ψ Y)
    (hβ : Continuous β) (hβ0 : ∀ y, 0 ≤ β y)
    (hfield : ∀ y ∈ e.target, differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm y
      (pairVel σ ε y - β y • EuclideanSpace.single 0 1) = Y (e.symm y))
    {r δ : ℝ} (hδ : 0 < δ)
    (hdrive : ∀ y ∈ pairBox ε u₀ u₁ R, part 1 ε y = 0 → part (-1) ε y ≤ δ → σ (y 0) < β y)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ pairBox ε u₀ u₁ R)
    (hyr : part (-1) ε y ≤ r) :
    ∃ t, 0 ≤ t ∧ ∃ z ∈ exitSet ε u₀ u₁ R r, ψ t (e.symm y) = e.symm z := by
  by_contra! hno
  set x := e.symm y
  set B := pairBox ε u₀ u₁ R ∩ {z | part (-1) ε z ≤ r}
  have hBc : IsCompact B := (isCompact_pairBox h.sign).inter_right
    (isClosed_le continuous_part continuous_const)
  have hBt : B ⊆ e.target := inter_subset_left.trans h.box_subset
  have hcx : Continuous fun t => ψ t x :=
    hψ.continuous.comp (continuous_id.prodMk continuous_const)
  set w := fun q => e (ψ q x)
  have hder : ∀ q, ψ q x ∈ e.source → ∀ l, HasDerivAt (fun q => w q l)
      (pairVel σ ε (w q) l - if l = 0 then β (w q) else 0) q := fun q hq l =>
    (hasDerivAt_coord hψ h.mem_atlas hfield hq l).congr_deriv (by simp [w, PiLp.single_apply])
  have hparts : ∀ q, ψ q x ∈ e.source → ∀ s,
      HasDerivAt (fun q => part s ε (w q)) (2 * s * part s ε (w q)) q := fun q hq s =>
    hasDerivAt_part fun l hl => (hder q hq l).congr_deriv (by simp [pairVel_apply hl, hl])
  have hall : ∀ T, 0 ≤ T → ψ T x ∈ e.symm '' B := by
    intro T hT
    refine (IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      (((hBc.image_of_continuousOn (e.continuousOn_symm.mono hBt)).isClosed.preimage hcx).inter
        isClosed_Icc) ?_ fun s hs => ?_) (right_mem_Icc.2 hT)
    · simp only [mem_preimage, hψ.map_zero]
      exact ⟨y, ⟨hy, hyr⟩, rfl⟩
    obtain ⟨z, hz, hsz⟩ := hs.1
    have hsz : e.symm z = ψ s x := hsz
    have hnot : ¬(part 1 ε z = R ∨ z 0 = u₀) := fun hz' =>
      hno s hs.2.1 z ⟨hz.1, hz.2, hz'⟩ hsz.symm
    rw [not_or] at hnot
    have hsrc : ψ s x ∈ e.source := hsz ▸ e.map_target (hBt hz)
    have hws : w s = z := by
      simp only [w, ← hsz]
      exact e.right_inv (hBt hz)
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 ((e.open_source.preimage hcx).mem_nhds hsrc)
    have hmem : ∀ q ∈ Ico s (s + d), ψ q x ∈ e.source := fun q hq =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
    have h1 : ∀ᶠ q in 𝓝[>] s, part 1 ε (w q) < R :=
      ((hparts s hsrc 1).continuousAt.eventually (eventually_lt_nhds (by
        simp only [hws]; exact lt_of_le_of_ne hz.1.2.1 hnot.1))).filter_mono nhdsWithin_le_nhds
    have h0 : ∀ᶠ q in 𝓝[>] s, u₀ < w q 0 :=
      ((hder s hsrc 0).continuousAt.eventually (eventually_gt_nhds (by
        simp only [hws]; exact lt_of_le_of_ne hz.1.1.1 (Ne.symm hnot.2)))).filter_mono
        nhdsWithin_le_nhds
    have hu : ∀ᶠ q in 𝓝[>] s, w q 0 ≤ u₁ := by
      rcases hz.1.1.2.eq_or_lt with e' | e'
      · have hneg : (pairVel σ ε (w s) 0 - if (0 : Fin (n + 1)) = 0 then β (w s) else 0) < 0 := by
          simp only [hws, pairVel_apply_zero, e', if_true]
          linarith [hβ0 z, h.speed_neg u₁ ⟨by linarith [h.left_lt, h.right_pos], le_rfl⟩
            (Or.inr h.right_pos)]
        have hs0 : w s 0 = u₁ := by rw [hws, e']
        filter_upwards [((hasDerivAt_iff_tendsto_slope.1 (hder s hsrc 0)).mono_left
            (nhdsWithin_mono s fun q (hq : s < q) => (hq.ne' : q ≠ s))).eventually
            (eventually_lt_nhds hneg), self_mem_nhdsWithin] with q hq (hsq : s < q)
        rw [slope_def_field, hs0] at hq
        rcases div_neg_iff.1 hq with h' | h' <;> linarith [h'.1, h'.2]
      · exact (((hder s hsrc 0).continuousAt.eventually (eventually_lt_nhds (by
          simp only [hws]; exact e'))).filter_mono nhdsWithin_le_nhds).mono fun q hq => hq.le
    filter_upwards [h1, h0, hu, Ioo_mem_nhdsGT (show s < s + d by linarith)] with q h1 h0 hu hq
    have hlow : part (-1) ε (w q) ≤ part (-1) ε z := by
      rw [eq_exp_mul (v := fun q => part (-1) ε (w q)) (k := 2 * -1) (a := s) (b := q)
        (fun q' hq' => hparts q' (hmem q' ⟨hq'.1, hq'.2.trans_lt hq.2⟩) (-1))
        ⟨hq.1.le, le_rfl⟩, hws]
      exact mul_le_of_le_one_left part_nonneg (Real.exp_le_one_iff.2 (by linarith [hq.1]))
    exact ⟨w q, ⟨⟨⟨h0.le, hu⟩, h1.le, hlow.trans hz.1.2.2⟩, hlow.trans hz.2⟩,
      e.left_inv (hmem q ⟨hq.1.le, hq.2⟩)⟩
  have hw : ∀ q, 0 ≤ q → ψ q x ∈ e.source ∧ w q ∈ B := by
    intro q hq
    obtain ⟨z, hz, hzq⟩ := hall q hq
    refine ⟨hzq ▸ e.map_target (hBt hz), ?_⟩
    simp only [w, ← hzq]
    rwa [e.right_inv (hBt hz)]
  have hexp : ∀ s q, 0 ≤ q → part s ε (w q) = Real.exp (2 * s * q) * part s ε (w 0) := by
    intro s q hq
    have h' := eq_exp_mul (v := fun q => part s ε (w q)) (k := 2 * s) (a := 0) (b := q)
      (fun q' hq' => hparts q' (hw q' hq'.1).1 s) ⟨hq, le_rfl⟩
    simpa using h'
  -- the growing part vanishes
  have hzero : part 1 ε (w 0) = 0 := by
    by_contra hne
    have hpos : 0 < part 1 ε (w 0) := lt_of_le_of_ne part_nonneg (Ne.symm hne)
    obtain ⟨q, hq, hq'⟩ := (((Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 * 1 by norm_num))).atTop_mul_const
      hpos).eventually (eventually_gt_atTop R) |>.and (eventually_ge_atTop (0 : ℝ))).exists
    have := (hw q hq').2.1.2.1
    rw [hexp 1 q hq'] at this
    simp only [comp_apply, id] at hq
    linarith
  obtain ⟨T₀, hT₀, hT₀'⟩ : ∃ T₀, 0 ≤ T₀ ∧ part (-1) ε (w T₀) ≤ δ := by
    have ht : Tendsto (fun q => Real.exp (2 * -1 * q) * part (-1) ε (w 0)) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (show (2 * -1 : ℝ) < 0 by norm_num))).mul_const
        (part (-1) ε (w 0)))
    obtain ⟨q, hq, hq'⟩ :=
      ((ht.eventually (eventually_le_nhds hδ)).and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨q, hq', by rwa [hexp (-1) q hq']⟩
  set C := B ∩ {z | part 1 ε z = 0 ∧ part (-1) ε z ≤ δ}
  have hwC : ∀ q, T₀ ≤ q → w q ∈ C := fun q hq => by
    have hq0 := hT₀.trans hq
    refine ⟨(hw q hq0).2, by rw [hexp 1 q hq0, hzero, mul_zero], le_trans ?_ hT₀'⟩
    rw [hexp (-1) q hq0, hexp (-1) T₀ hT₀]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) part_nonneg
  have hCc : IsCompact C := hBc.inter_right
    ((isClosed_eq continuous_part continuous_const).inter
      (isClosed_le continuous_part continuous_const))
  obtain ⟨z₀, hz₀, hmin⟩ := hCc.exists_isMinOn ⟨_, hwC T₀ le_rfl⟩
    (f := fun z => β z - σ (z 0))
    (hβ.sub (h.continuous_speed.comp (by fun_prop))).continuousOn
  set m := β z₀ - σ (z₀ 0)
  have hm : 0 < m := sub_pos.2 (hdrive z₀ hz₀.1.1 hz₀.2.1 hz₀.2.2)
  set T := T₀ + (u₁ - u₀) / m + 1
  have hT : T₀ ≤ T := by
    have : 0 ≤ (u₁ - u₀) / m := div_nonneg (by linarith [h.left_lt, h.right_pos]) hm.le
    linarith
  have hd0 : ∀ q, T₀ ≤ q → HasDerivAt (fun q => w q 0) (σ (w q 0) - β (w q)) q := fun q hq =>
    (hder q (hw q (hT₀.trans hq)).1 0).congr_deriv (by simp [pairVel_apply_zero])
  have hle := (convex_Icc T₀ T).image_sub_le_mul_sub_of_deriv_le (f := fun q => w q 0) (C := -m)
    (fun q hq => (hd0 q hq.1).continuousAt.continuousWithinAt)
    (fun q hq => (hd0 q (interior_subset hq).1).differentiableAt.differentiableWithinAt)
    (fun q hq => by
      rw [(hd0 q (interior_subset hq).1).deriv]
      linarith [show m ≤ β (w q) - σ (w q 0) from hmin (hwC q (interior_subset hq).1)])
    T₀ ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩ hT
  have hlo := (hw T (hT₀.trans hT)).2.1.1.1
  have hhi := (hw T₀ hT₀).2.1.1.2
  have e' : -m * (T - T₀) = -(u₁ - u₀) - m := by
    simp only [T]
    field_simp
    ring
  linarith

/-- **All orbits climb out.**  If the field is changed only in the thin box, where it pushes
along the axis, and the exit reaches the upper level without meeting the change, then so does
every orbit of the slab. -/
theorem reach_up [CompactSpace M] (h : IsPairBox f X φ O b c e σ ε u₀ u₁ R) (hψ : IsFlowOf ψ Y)
    (hY : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 (n + 1)) M))
    (hβ : Continuous β) (hβ0 : ∀ y, 0 ≤ β y)
    (hfield : ∀ y ∈ e.target, differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm y
      (pairVel σ ε y - β y • EuclideanSpace.single 0 1) = Y (e.symm y))
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hKc : IsCompact K) {r δ : ℝ} (hr : 0 < r)
    (hK : ∀ y ∈ K, y ∈ pairBox ε u₀ u₁ R ∧ part (-1) ε y ≤ r)
    (hout : ∀ x ∉ e.symm '' K, Y x = X x) (hδ : 0 < δ)
    (hdrive : ∀ y ∈ pairBox ε u₀ u₁ R, part 1 ε y = 0 → part (-1) ε y ≤ δ → σ (y 0) < β y)
    (hclear : ∀ y ∈ exitSet ε u₀ u₁ R r, ∃ T, 0 ≤ T ∧ c < f (φ T (e.symm y)) ∧
      ∀ t ∈ Icc 0 T, φ t (e.symm y) ∉ e.symm '' K)
    {x : M} (hx : x ∈ O) : ∃ t, 0 ≤ t ∧ c < f (ψ t x) := by
  by_contra! hno
  have hKt : K ⊆ e.target := fun y hy => h.box_subset (hK y hy).1
  have hU : IsOpen (e.symm '' K)ᶜ :=
    (hKc.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed.isOpen_compl
  by_cases hmeet : ∃ t, 0 ≤ t ∧
      ψ t x ∈ e.symm '' (pairBox ε u₀ u₁ R ∩ {z | part (-1) ε z ≤ r})
  · obtain ⟨t, ht, y, hy, hty⟩ := hmeet
    obtain ⟨t', ht', z, hz, htz⟩ := h.exists_exit hψ hβ hβ0 hfield hδ hdrive hy.1 hy.2
    obtain ⟨T, hT, hTc, hav⟩ := hclear z hz
    have he := flow_eq_of_eqOn h.isFlowOf hψ hY hU (fun w hw => hout w hw) hT hav
    have e' : ψ (T + (t' + t)) x = φ T (e.symm z) := by
      rw [hψ.map_add T, hψ.map_add t', ← hty, htz, he]
    linarith [e' ▸ hno (T + (t' + t)) (by linarith)]
  push Not at hmeet
  -- the orbit is one of the old field
  have hsame : ∀ t, 0 ≤ t → φ t x = ψ t x := fun t ht => by
    refine flow_eq_of_eqOn hψ h.isFlowOf h.contMDiff_field hU (fun w hw => (hout w hw).symm) ht
      fun s hs hs' => hmeet s hs.1 ?_
    obtain ⟨y, hy, e'⟩ := hs'
    exact ⟨y, hK y hy, e'⟩
  have hb : ∀ t, 0 ≤ t → b < f (φ t x) := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [h.isFlowOf.map_zero]; exact (h.mem_Ioo x hx).1
    · exact sub_pos.1 ((h.isFlowCut_level (.inl rfl)).pos_of_lt h.isFlowOf (s := 0)
        (by rw [h.isFlowOf.map_zero]; linarith [(h.mem_Ioo x hx).1]) ht)
  have hc : ∀ t, 0 ≤ t → f (φ t x) < c := fun t ht => by
    refine lt_of_le_of_ne (hsame t ht ▸ hno t ht) fun e' => ?_
    have := (h.isFlowCut_level (.inr rfl)).pos_of_lt h.isFlowOf (s := t) (t := t + 1) (x := x)
      (sub_nonneg.2 e'.ge) (lt_add_one t)
    linarith [hsame (t + 1) (by linarith) ▸ hno (t + 1) (by linarith)]
  have hcx : Continuous fun t => φ t x :=
    h.isFlowOf.continuous.comp (continuous_id.prodMk continuous_const)
  have hO : ∀ t, 0 ≤ t → φ t x ∈ O := by
    intro t ht
    suffices hsub : (fun s => φ s x) '' Icc 0 t ⊆ O from hsub ⟨t, right_mem_Icc.2 ht, rfl⟩
    refine (isPreconnected_Icc.image _ hcx.continuousOn).subset_left_of_subset_union h.isOpen
      isClosed_closure.isOpen_compl (disjoint_left.2 fun z hz hz' => hz' (subset_closure hz)) ?_
      ⟨x, ⟨0, left_mem_Icc.2 ht, h.isFlowOf.map_zero x⟩, hx⟩
    rintro _ ⟨s, hs, rfl⟩
    by_cases hcl : φ s x ∈ closure O
    · exact Or.inl (h.mem_of_mem_closure _ hcl ⟨hb s hs.1, hc s hs.1⟩)
    · exact Or.inr hcl
  set B₀ := {y : EuclideanSpace ℝ (Fin (n + 1)) | y 0 ∈ Ioo u₀ u₁ ∧ part 1 ε y < R ∧
    part (-1) ε y < min r R}
  have hB₀ : B₀ ⊆ pairBox ε u₀ u₁ R ∩ {z | part (-1) ε z ≤ r} := fun y hy =>
    ⟨⟨Ioo_subset_Icc_self hy.1, hy.2.1.le, hy.2.2.le.trans (min_le_right _ _)⟩,
      hy.2.2.le.trans (min_le_left _ _)⟩
  have hV : IsOpen (e.symm '' B₀) := e.isOpen_image_symm_of_subset_target
    ((isOpen_Ioo.preimage (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
      y 0)).inter ((isOpen_lt continuous_part continuous_const).inter
        (isOpen_lt continuous_part continuous_const)))
    (hB₀.trans (inter_subset_left.trans h.box_subset))
  have hrest : ∀ u : ℝ, u = -1 ∨ u = 0 → e.symm (EuclideanSpace.single 0 u) ∈ e.symm '' B₀ :=
    fun u hu => ⟨_, ⟨by rcases hu with rfl | rfl <;> constructor <;> simp <;>
      linarith [h.left_lt, h.right_pos],
      (part_single u).trans_lt h.radius_pos, (part_single u).trans_lt (lt_min hr h.radius_pos)⟩,
      rfl⟩
  obtain ⟨t, ht, hleave⟩ := exists_time_notMem h.contMDiff_height h.isFlowOf h.contMDiff_field
    (C := closure O \ e.symm '' B₀) (isClosed_closure.sdiff hV) (fun w hw => by
      have hwI : f w ∈ Icc b c := closure_minimal (t := f ⁻¹' Icc b c) (fun v hv => Ioo_subset_Icc_self (h.mem_Ioo v hv))
        (isClosed_Icc.preimage h.contMDiff_height.continuous) hw.1
      rcases hwI.1.eq_or_lt with hwb | hwb
      · exact h.rise_level w (.inl hwb.symm)
      rcases hwI.2.eq_or_lt with hwc | hwc
      · exact h.rise_level w (.inr hwc)
      exact h.rise w (h.mem_of_mem_closure w hw.1 ⟨hwb, hwc⟩)
        (fun e' => hw.2 (e' ▸ hrest _ (.inl rfl))) fun e' => hw.2 (e' ▸ hrest _ (.inr rfl))) x
  exact hleave ⟨subset_closure (hO t ht), fun ⟨y, hy, e'⟩ =>
    hmeet t ht ⟨y, hB₀ hy, e'.trans (hsame t ht)⟩⟩

end IsPairBox

end FloerTheory.NegativeDefinite
