/-
The top of the product as a chart of the surface at the crossing, and maps twisted in a chart.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingSetup

/-!
# The chart at the top of the product

Near the crossing the top of the product of a tame compression body is in the surface and away
from the faces of the slabs, so square coordinates are a chart there.  A homeomorphism of the
plane fixed outside a disc acts on a surface through a chart.

## Main results

* `FloerTheory.BorderedUniqueness.IsTameCompressionBody.exists_topChart`: **the chart**.
* `FloerTheory.BorderedUniqueness.exists_chartTwist`: **the twist**.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Topology Filter BorderedFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A homeomorphism of the plane fixed outside a disc of a chart acts on the space. -/
theorem exists_chartTwist {X : Type*} [TopologicalSpace X] [T2Space X]
    (c : OpenPartialHomeomorph X ℂ) (hc : c.target = ball 0 1) (Φ : ℂ ≃ₜ ℂ) {ρ : ℝ} (hρ : ρ < 1)
    (hΦ : ∀ z, ρ ≤ ‖z‖ → Φ z = z) :
    ∃ ψ : X ≃ₜ X, (∀ z ∈ ball (0 : ℂ) 1, ψ (c.symm z) = c.symm (Φ z)) ∧
      ∀ x ∉ c.source, ψ x = x := by
  classical
  set K := c.symm '' closedBall 0 ρ
  have hK : IsClosed K := ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
    (c.continuousOn_symm.mono (hc ▸ closedBall_subset_ball hρ))).isClosed
  have hKs : K ⊆ c.source := image_subset_iff.2 fun z hz =>
    c.map_target (hc ▸ closedBall_subset_ball hρ hz)
  have hsymm : ∀ z, ρ ≤ ‖z‖ → Φ.symm z = z := fun z hz => by
    conv_lhs => rw [← hΦ z hz]
    exact Φ.symm_apply_apply z
  have hin : ∀ (Ψ : ℂ ≃ₜ ℂ), (∀ z, ρ ≤ ‖z‖ → Ψ z = z) → ∀ z ∈ ball (0 : ℂ) 1,
      Ψ z ∈ ball (0 : ℂ) 1 := fun Ψ hΨ z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    by_contra h
    rw [not_lt] at h
    have e := hΨ _ (hρ.le.trans h)
    rw [Ψ.injective e] at h
    exact hz.not_ge h
  let f : (ℂ ≃ₜ ℂ) → X → X := fun Ψ x => if x ∈ c.source then c.symm (Ψ (c x)) else x
  have hfix : ∀ (Ψ : ℂ ≃ₜ ℂ), (∀ z, ρ ≤ ‖z‖ → Ψ z = z) → ∀ x ∉ K, f Ψ x = x := fun Ψ hΨ x hx => by
    by_cases hs : x ∈ c.source
    · have hn : ρ ≤ ‖c x‖ := le_of_lt (not_le.1 fun h =>
        hx ⟨c x, mem_closedBall_zero_iff.2 h, c.left_inv hs⟩)
      simp only [f, if_pos hs, hΨ _ hn, c.left_inv hs]
    · exact if_neg hs
  have hcont : ∀ (Ψ : ℂ ≃ₜ ℂ), (∀ z, ρ ≤ ‖z‖ → Ψ z = z) → Continuous (f Ψ) := fun Ψ hΨ => by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hs : x ∈ c.source
    · refine (ContinuousOn.continuousAt ?_ (c.open_source.mem_nhds hs))
      refine (c.continuousOn_symm.comp (Ψ.continuous.comp_continuousOn c.continuousOn)
        fun y hy => ?_).congr fun y hy => if_pos hy
      rw [hc]
      exact hin Ψ hΨ _ (hc ▸ c.map_source hy)
    · refine continuousAt_id.congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hs (hKs h)] with y hy
      exact (hfix Ψ hΨ y hy).symm
  have hinv : ∀ (Ψ Ψ' : ℂ ≃ₜ ℂ), (∀ z, ρ ≤ ‖z‖ → Ψ z = z) → (∀ z, Ψ' (Ψ z) = z) →
      ∀ x, f Ψ' (f Ψ x) = x := fun Ψ Ψ' hΨ h x => by
    by_cases hs : x ∈ c.source
    · have hb := hin Ψ hΨ _ (hc ▸ c.map_source hs)
      have hs' : c.symm (Ψ (c x)) ∈ c.source := c.map_target (hc ▸ hb)
      simp only [f, if_pos hs, if_pos hs', c.right_inv (hc ▸ hb), h, c.left_inv hs]
    · simp only [f, if_neg hs]
  refine ⟨{ toFun := f Φ, invFun := f Φ.symm, left_inv := hinv Φ Φ.symm hΦ Φ.symm_apply_apply,
            right_inv := hinv Φ.symm Φ hsymm Φ.apply_symm_apply,
            continuous_toFun := hcont Φ hΦ, continuous_invFun := hcont Φ.symm hsymm },
    fun z hz => ?_, fun x hx => if_neg hx⟩
  show f Φ (c.symm z) = _
  simp only [f, if_pos (c.map_target (hc ▸ hz)), c.right_inv (hc ▸ hz)]

variable {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M} {g : ℕ}
  {C U : Set M} {a : Fin g → Circle → M} {l : Fin 2 → Circle → M}
  {e : Fin g → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M} {P : (ℝ × ℝ) × ℝ → M}

omit [T2Space M] in
/-- The coordinates of points of the middle squares of one side agree. -/
theorem eq_of_top_eq (hφ : IsBorderedStructure bd φ) (hB : IsTameCompressionBody bd φ C U a l e P)
    {x y : ℝ × ℝ} (hx : ‖x‖ < 1 / 2) (hy : ‖y‖ ≤ 1 / 2) (h : P (x, 1) = P (y, 1)) : x = y := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨-, i, j, hij⟩ : (1 : ℝ) = 1 ∧ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)) := by
    obtain ⟨h2, h3⟩ := (hB.apply_eq_iff x y 1 h1 1 h1).1 h
    exact ⟨h2, (hφ.apply_eq_iff x y).1 h3⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff, abs_lt, abs_lt] at hx
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff, abs_le, abs_le] at hy
  have key : ∀ (n : ℤ) (u v : ℝ), u = v + n → -1 < u - v → u - v < 1 → u = v :=
    fun n u v e h2 h3 => by
      have e1 : (-1 : ℝ) < n := by linarith
      have e2 : (n : ℝ) < 1 := by linarith
      have e1' : -1 < n := by exact_mod_cast e1
      have e2' : n < 1 := by exact_mod_cast e2
      obtain rfl : n = 0 := by omega
      simpa using e
  exact Prod.ext (key i _ _ (congrArg Prod.fst hij :) (by linarith [hx.1.1, hy.1.2])
      (by linarith [hx.1.2, hy.1.1]))
    (key j _ _ (congrArg Prod.snd hij :) (by linarith [hx.2.1, hy.2.2])
      (by linarith [hx.2.2, hy.2.1]))

/-- **The chart at the top of the product**: the width of the bands the faces miss and the chart
over the middle square. -/
theorem IsTameCompressionBody.exists_topChart (hφ : IsBorderedStructure bd φ)
    (hB : IsTameCompressionBody bd φ C U a l e P) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧
      (∀ i w (x : ℝ × ℝ), ‖x‖ ≤ 1 / 2 → e i w = P (x, 1) → δ < |x.1| ∧ δ < |x.2|) ∧
      ∃ T : OpenPartialHomeomorph ℂ ↥(C ∩ U), T.source = ball 0 δ ∧
        ∀ z ∈ ball (0 : ℂ) δ, (T z : M) = P (squareMap z, 1) := by
  classical
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hPc : Continuous fun x : ℝ × ℝ => P (x, 1) :=
    hB.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => ⟨mem_univ _, h1⟩
  have hcl : IsClosed (⋃ i, range (e i)) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hB.slab_isEmbedding i).1.continuous).isClosed
  set F := closedBall (0 : ℝ × ℝ) (1 / 2) ∩ (fun x => P (x, 1)) ⁻¹' ⋃ i, range (e i)
  have hF : IsCompact F := (isCompact_closedBall _ _).inter_right (hcl.preimage hPc)
  set f : ℝ × ℝ → ℝ := fun x => min |x.1| |x.2|
  have hax : ∀ x ∈ F, 0 < f x := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (show P (x, 1) ∈ ⋃ i, range (e i) from hx.2)
    refine lt_min (abs_pos.2 fun h => ?_) (abs_pos.2 fun h => ?_)
    · refine disjoint_left.1 (hB.slab_loop i 0) hi ⟨Circle.exp (2 * π * x.2), ?_⟩
      rw [← hB.apply_axis]
      exact congrArg (fun y => P (y, (1 : ℝ))) (Prod.ext h.symm rfl)
    · refine disjoint_left.1 (hB.slab_loop i 1) hi ⟨Circle.exp (2 * π * x.1), ?_⟩
      rw [← hB.apply_axis]
      exact congrArg (fun y => P (y, (1 : ℝ))) (Prod.ext rfl h.symm)
  obtain ⟨ε, hε, hεF⟩ := Metric.mem_nhds_iff.1 ((hF.image (f := f)
    (by fun_prop)).isClosed.isOpen_compl.mem_nhds (show (0 : ℝ) ∉ f '' F from
      fun ⟨x, hx, h⟩ => (hax x hx).ne' h))
  have hfε : ∀ x ∈ F, ε ≤ f x := fun x hx => not_lt.1 fun h => hεF (show f x ∈ ball 0 ε by
    rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (hax x hx)]) ⟨x, hx, rfl⟩
  set δ := min (ε / 2) (1 / 16)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ8 : δ ≤ 1 / 16 := min_le_right _ _
  have hface : ∀ i w (x : ℝ × ℝ), ‖x‖ ≤ 1 / 2 → e i w = P (x, 1) → δ < |x.1| ∧ δ < |x.2| := by
    intro i w x hx he
    have := hfε x ⟨mem_closedBall_zero_iff.2 hx, mem_iUnion.2 ⟨i, ⟨w, he⟩⟩⟩
    exact ⟨hδε.trans_le (this.trans (min_le_left _ _)),
      hδε.trans_le (this.trans (min_le_right _ _))⟩
  have hoff : ∀ z : ℂ, ‖z‖ ≤ δ → P (squareMap z, 1) ∉ ⋃ i, range (e i) := fun z hz hm => by
    obtain ⟨i, w, hw⟩ := mem_iUnion.1 hm
    have hn := norm_squareMap z
    have := hface i w _ (by linarith) hw
    linarith [this.1, norm_fst_le (squareMap z), Real.norm_eq_abs (squareMap z).1]
  have hmem : ∀ z : ℂ, ‖z‖ ≤ δ → P (squareMap z, 1) ∈ C ∩ U := fun z hz => by
    refine ⟨(hB.image_eq.le ⟨(squareMap z, 1), ⟨mem_univ _, h1⟩, rfl⟩).1, ?_⟩
    rcases (hB.top_iff (squareMap z) 1 h1).2 rfl with h | ⟨i, w, -, hw⟩
    · exact h
    · exact (hoff z hz (mem_iUnion.2 ⟨i, w, hw⟩)).elim
  set Q : ℂ → M := fun z => P (squareMap z, 1)
  have hQc : Continuous Q := hPc.comp squareMap.continuous
  have hinj : InjOn Q (closedBall 0 δ) := fun z hz w hw h =>
    squareMap.injective (eq_of_top_eq hφ hB
      (by rw [norm_squareMap]; linarith [mem_closedBall_zero_iff.1 hz])
      (by rw [norm_squareMap]; linarith [mem_closedBall_zero_iff.1 hw]) h)
  have hopen : IsOpen (Subtype.val ⁻¹' (Q '' ball 0 δ) : Set ↥(C ∩ U)) := by
    set Z := P '' ((closedBall (0 : ℝ × ℝ) (1 / 2) \ squareMap '' ball 0 δ) ×ˢ {1}) ∪
      ⋃ i, range (e i)
    have hZ : IsClosed Z := by
      refine IsClosed.union (IsCompact.isClosed (IsCompact.image_of_continuousOn
        (((isCompact_closedBall _ _).diff (squareMap.isOpenMap _ isOpen_ball)).prod
          isCompact_singleton) (hB.continuousOn.mono fun q hq => ⟨mem_univ _, ?_⟩))) hcl
      rw [mem_singleton_iff.1 hq.2]
      exact h1
    convert hZ.isOpen_compl.preimage (continuous_subtype_val (p := fun x => x ∈ C ∩ U)) using 1
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨z, hz, rfl⟩ (⟨⟨y, r⟩, ⟨⟨hy, hyn⟩, hr⟩, hq⟩ | hm)
      · obtain rfl : r = 1 := hr
        refine hyn ⟨z, hz, (eq_of_top_eq hφ hB ?_ (mem_closedBall_zero_iff.1 hy) hq.symm)⟩
        rw [norm_squareMap]
        linarith [mem_ball_zero_iff.1 hz]
      · exact hoff z (mem_ball_zero_iff.1 hz).le hm
    · intro hn
      simp only [mem_preimage, mem_compl_iff, Z, mem_union, not_or] at hn
      obtain ⟨⟨y, r⟩, ⟨-, hr⟩, rfl⟩ := hB.image_eq.ge
        (show x ∈ C \ ⋃ i, e i '' {w | |(w.2 : ℝ)| < 1} from ⟨hx.1, fun hm => hn.2 (by
          obtain ⟨i, w, -, hw⟩ := mem_iUnion.1 hm
          exact mem_iUnion.2 ⟨i, w, hw⟩)⟩)
      obtain rfl : r = 1 := (hB.top_iff y r hr).1 (.inl hx.2)
      obtain ⟨w, hw, i, j, hij⟩ := exists_torusCoord_eq y
      have hwn : ‖torusCoord w‖ ≤ 1 / 2 := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_abs_torusCoord]
        linarith
      have he : P (y, 1) = P (torusCoord w, 1) :=
        (hB.apply_eq_iff _ _ 1 h1 1 h1).2 ⟨rfl, (hφ.apply_eq_iff _ _).2 ⟨i, j, hij⟩⟩
      have hin : torusCoord w ∈ squareMap '' ball 0 δ := by
        by_contra hin
        exact hn.1 ⟨(torusCoord w, 1), ⟨⟨mem_closedBall_zero_iff.2 hwn, hin⟩, rfl⟩, he.symm⟩
      obtain ⟨z, hz, hzw⟩ := hin
      exact ⟨z, hz, by show P (squareMap z, 1) = P (y, 1); rw [hzw, he]⟩
  have h0 : ‖(0 : ℂ)‖ ≤ δ := by simp [hδ.le]
  let inv : M → ℂ := invFunOn Q (closedBall 0 δ)
  have hinv : ∀ z ∈ closedBall (0 : ℂ) δ, inv (Q z) = z := fun z hz =>
    hinj.leftInvOn_invFunOn hz
  have hcomp : Q '' closedBall 0 δ ⊇ Q '' ball 0 δ := image_mono ball_subset_closedBall
  refine ⟨δ, hδ, by linarith, hface,
    { toFun := fun z => if h : ‖z‖ ≤ δ then ⟨Q z, hmem z h⟩ else ⟨Q 0, hmem 0 h0⟩
      invFun := fun y => inv y
      source := ball 0 δ
      target := Subtype.val ⁻¹' (Q '' ball 0 δ)
      map_source' := fun z hz => by
        rw [dif_pos (mem_ball_zero_iff.1 hz).le]
        exact mem_image_of_mem Q hz
      map_target' := by
        rintro ⟨_, hy⟩ ⟨z, hz, rfl⟩
        rw [hinv z (ball_subset_closedBall hz)]
        exact hz
      left_inv' := fun z hz => by
        rw [dif_pos (mem_ball_zero_iff.1 hz).le]
        exact hinv z (ball_subset_closedBall hz)
      right_inv' := by
        rintro ⟨_, hy⟩ ⟨z, hz, rfl⟩
        simp only [hinv z (ball_subset_closedBall hz)]
        rw [dif_pos (mem_ball_zero_iff.1 hz).le]
      open_source := isOpen_ball
      open_target := hopen
      continuousOn_toFun := by
        refine Topology.IsInducing.subtypeVal.continuousOn_iff.2
          (hQc.continuousOn.congr fun z hz => ?_)
        show ((dite _ _ _ : ↥(C ∩ U)) : M) = Q z
        rw [dif_pos (mem_ball_zero_iff.1 hz).le]
      continuousOn_invFun := (Jordan.continuousOn_invFunOn (isCompact_closedBall _ _)
        hQc.continuousOn hinj).comp continuous_subtype_val.continuousOn fun y hy => hcomp hy },
    rfl, fun z hz => ?_⟩
  show ((dite _ _ _ : ↥(C ∩ U)) : M) = Q z
  rw [dif_pos (mem_ball_zero_iff.1 hz).le]

end FloerTheory.BorderedUniqueness

end
