import Canon.Lemmas.Bordism.Higher.NonemptyFibre
import Canon.Lemmas.Bordism.Higher.Trivialisation
import Canon.Lemmas.Links2.FramedLevelSet
import Canon.Lemmas.Links2.Proofs.TangleGeneral.LevelEquation
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The side to which a framing turns the gradient

Let the members of a family of framed tangles be framed level sets of an equation, with planes that
contain the fixed axes. Carried back along the framing, the last axis of space becomes a multiple of
the gradient of the equation at the first time. The multiples have one sign on the whole family: on
each member because its frames end with a constant frame, and from member to member because the
parameters are connected.

## Main results

* `Published2.Links.LevelTangle.IsLevelFamily.inner_axisLift_pos_or_neg`: the sign is constant.
* `Published2.Links.LevelTangle.IsLevelFamily.unitLift_zero`: the carried axis at the first time.
-/

open Set Function HigherBord HigherTangle TangleGeneral TangleGeneral.Values unitInterval
open TangleGeneral.Values.Equation (point)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Published2.Links.LevelTangle

variable {j n l : ℕ} {K : Fin (j + 1 + n) → ℕ}

/-- Two families of vectors pair to an invertible matrix when the first one spans a plane of its
number and the second one detects the vectors of the plane. -/
theorem det_inner_ne_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c : ℕ}
    {w b : Fin c → V} (hw : Module.finrank ℝ (Submodule.span ℝ (range w)) = c)
    (hb : ∀ v ∈ Submodule.span ℝ (range w), (∀ k, ⟪v, b k⟫ = 0) → v = 0) :
    (Matrix.of fun i k => ⟪w i, b k⟫).det ≠ 0 := by
  intro h
  obtain ⟨y, hy, h1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have hli : LinearIndependent ℝ w :=
    linearIndependent_iff_card_eq_finrank_span.2 (by rw [Fintype.card_fin]; exact hw.symm)
  refine hy (funext fun i => Fintype.linearIndependent_iff.1 hli y (hb _ (Submodule.sum_mem _
    fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))) fun k => ?_) i)
  have h2 := congrFun h1 k
  simpa [Matrix.vecMul, dotProduct, sum_inner, inner_smul_left] using h2

/-- A continuous function without zeros on a connected space has values of one sign. -/
theorem mul_pos_of_forall_ne_zero {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {g : X → ℝ} (hg : Continuous g) (h : ∀ t, g t ≠ 0) (t t' : X) : 0 < g t * g t' := by
  refine lt_of_le_of_ne (not_lt.1 fun h1 => ?_) (mul_ne_zero (h t) (h t')).symm
  have h2 : (0 : ℝ) ∈ range g := by
    rcases mul_neg_iff.1 h1 with h2 | h2
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨t', h2.2.le⟩ ⟨t, h2.1.le⟩
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨t, h2.1.le⟩ ⟨t', h2.2.le⟩
  obtain ⟨r, hr⟩ := h2
  exact h r hr

/-- The projection of a family of tangles to its parameters is open. -/
theorem isOpenMap_parameter (τ : PBordSimplex 0 n (j + 1 + n) K l) :
    IsOpenMap fun q : Points τ.M => q.1.2 := by
  rintro _ ⟨O, hO, rfl⟩
  have hc : Continuous fun x : Total 0 (j + 1 + n) l => (planeVector x.2.1, x.2.2) :=
    (continuous_planeVector.comp (by fun_prop)).prodMk (by fun_prop)
  obtain ⟨W, hW, hWO⟩ := Total.isInducing_toAmbient.isOpen_iff.1 (hO.preimage hc)
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨q, hq, rfl⟩
  have h1 : ∀ x : Total 0 (j + 1 + n) l, x.toAmbient ∈ W ↔ (planeVector x.2.1, x.2.2) ∈ O :=
    fun x => Set.ext_iff.1 hWO x
  refine Filter.mem_of_superset (τ.setOf_exists_mem_mem_nhds (x := (_, _, q.1.2)) q.2 hW
    ((h1 _).2 ?_)) ?_
  · rw [show planeVector (fun i => q.1.1 (Sum.inr i)) = q.1.1 from planeVector_coords q.1.1]
    exact hq
  · rintro s ⟨x, hx, hxW, rfl⟩
    exact ⟨⟨(planeVector x.2.1, x.2.2), (mem_iff_mem_fibre x).1 hx⟩, (h1 x).1 hxW, rfl⟩

/-- A family of tangles with one nonempty member has no empty member. -/
theorem nonempty_fibre (τ : PBordSimplex 0 n (j + 1 + n) K l) (q : Points τ.M) (s : ExtSimplex l) :
    (fibre τ.M s).Nonempty := by
  obtain ⟨Θ, -, h, -⟩ := τ.exists_trivialization s
  obtain ⟨y, hy, -⟩ := h ⟨_, q.2, rfl⟩
  exact ⟨planeVector y.2.1, (mem_iff_mem_fibre (M := τ.M) (y.1, y.2.1, s)).1 hy⟩

section Axes

variable {τ : TangSimplex 0 (j + 1) n K l}

/-- The fixed axes and the carried axis. -/
def carriedAxes (τ : TangSimplex 0 (j + 1) n K l) (q : Points τ.M) (t : I)
    (k : Fin (0 + (j + 1))) : Space j n :=
  if h : (k : ℕ) < j then planeVector (Pi.single (fixedAxis ⟨k, h⟩) 1) else axisLift τ q t

/-- The last of them is the carried axis. -/
theorem carriedAxes_lastIndex (q : Points τ.M) (t : I) :
    carriedAxes τ q t (lastIndex j) = axisLift τ q t :=
  dif_neg (lt_irrefl j)

/-- The inner products with the other ones are coordinates. -/
theorem inner_carriedAxes (q : Points τ.M) (t : I) (a : Fin j) (v : Space j n) :
    ⟪v, carriedAxes τ q t ⟨a, by omega⟩⟫ = coords v (fixedAxis a) := by
  rw [carriedAxes, dif_pos a.2, real_inner_comm, inner_planeVector]
  simp [Pi.single_apply]

variable (hB : ∀ q t, fixedPlane j n ≤ (plane τ q t).range)
include hB

/-- They are continuous in the time. -/
theorem continuous_carriedAxes (q : Points τ.M) (k : Fin (0 + (j + 1))) :
    Continuous fun t => carriedAxes τ q t k := by
  unfold carriedAxes
  split_ifs with h
  · exact continuous_const
  · exact continuous_axisLift_right hB q

/-- They detect the vectors of the plane. -/
theorem eq_zero_of_inner_carriedAxes (q : Points τ.M) (t : I) {v : Space j n}
    (hv : v ∈ (plane τ q t).range) (h : ∀ k, ⟪v, carriedAxes τ q t k⟫ = 0) : v = 0 := by
  have h1 : v ∈ (plane τ q t).rangeᗮ := by
    rw [range_plane hB, ← Submodule.inf_orthogonal]
    refine ⟨mem_orthogonal_fixedPlane.2 fun a => ?_,
      Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_⟩
    · rw [← h ⟨a, by omega⟩]
      exact (inner_carriedAxes q t a v).symm
    · rw [← h (lastIndex j), carriedAxes_lastIndex]
  exact inner_self_eq_zero.1 (h1 v hv)

end Axes

namespace IsLevelFamily

variable {τ : TangSimplex 0 (j + 1) n K l} {f : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  (h : IsLevelFamily f τ) (hB : ∀ q t, fixedPlane j n ≤ (plane τ q t).range)
include h hB

/-- At the first time the carried axis is a multiple of the gradient. -/
theorem exists_axisLift_zero (q : Points τ.M) : ∃ c : ℝ, axisLift τ q 0 = c • gradVector f q.1 := by
  have h1 : (plane τ q 0).range = fixedPlane j n ⊔ ℝ ∙ gradVector f q.1 :=
    eq_sup_span (hB q 0) (finrank_plane q 0)
      ((h.range_plane_zero q).symm ▸ planeGradient_mem_orthogonal h.1 q.1.2 q.1.1)
      (gradVector_mem_orthogonal q.1) (h.gradVector_ne_zero q)
  obtain ⟨h2, h3⟩ := axisLift_mem hB q 0
  rw [h1] at h2
  obtain ⟨b, hb, y, hy, h4⟩ := Submodule.mem_sup.1 h2
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have h5 : b ∈ (fixedPlane j n)ᗮ := by
    rw [eq_sub_of_add_eq h4]
    exact Submodule.sub_mem _ h3 (Submodule.smul_mem _ _ (gradVector_mem_orthogonal q.1))
  exact ⟨c, by rw [← h4, inner_self_eq_zero.1 (h5 b hb), zero_add]⟩

/-- The multiples have one sign on each member, because the frames of the member end with a constant
frame. -/
theorem axisLift_zero_mul_pos {s : ExtSimplex l} (x y : fibre τ.M s) {c d : ℝ}
    (hc : axisLift τ ⟨(x, s), x.2⟩ 0 = c • gradVector f (x, s))
    (hd : axisLift τ ⟨(y, s), y.2⟩ 0 = d • gradVector f (y, s)) : 0 < c * d := by
  obtain ⟨w, h0, h1, h2⟩ := (h.2 s).exists_homotopy
  let D : fibre τ.M s → I → ℝ := fun x t =>
    (Matrix.of fun i k => ⟪w (x, t) i, carriedAxes τ ⟨(x, s), x.2⟩ t k⟫).det
  have hD0 : ∀ x t, D x t ≠ 0 := fun x t => by
    have h3 : Submodule.span ℝ (range (w (x, t))) = (plane τ ⟨(x, s), x.2⟩ t).range := (h2 x t).symm
    refine det_inner_ne_zero (by rw [h3, finrank_plane, finrank_fixedPlane, zero_add])
      fun v hv hvb => ?_
    exact eq_zero_of_inner_carriedAxes hB _ t (h3 ▸ hv) hvb
  have hDc : ∀ x, Continuous (D x) := fun x =>
    Continuous.matrix_det (continuous_matrix fun i k => ((continuous_apply i).comp
      (w.continuous.comp (continuous_const.prodMk continuous_id))).inner
        (continuous_carriedAxes hB _ k))
  have hD1 : D x 1 = D y 1 := by
    simp only [D, carriedAxes, h1 x y, axisLift_one hB]
  have hD : ∀ (x : fibre τ.M s) (c : ℝ), axisLift τ ⟨(x, s), x.2⟩ 0 = c • gradVector f (x, s) →
      D x 0 = c := fun x c hc => by
    have h3 : ∀ i k, fderiv ℝ (levelMap f s) x (w (x, 0) i) k =
        (Pi.single i 1 : Fin (0 + (j + 1)) → ℝ) k := fun i k => by
      rw [h0 x i, ← FramedLevelSet.normalFrame_symm_apply ((h.2 s).surjective x x.2),
        LinearEquiv.symm_apply_apply]
    simp only [fderiv_levelMap_apply h.1] at h3
    have h4 : ∀ i (a : Fin j), ⟪w (x, 0) i, carriedAxes τ ⟨(x, s), x.2⟩ 0 ⟨a, by omega⟩⟫ =
        (Pi.single i 1 : Fin (0 + (j + 1)) → ℝ) ⟨a, by omega⟩ := fun i a => by
      rw [inner_carriedAxes, ← h3 i ⟨a, by omega⟩, dif_pos a.2]
    have h5 : ⟪gradVector f (x, s), w (x, 0) (lastIndex j)⟫ = 1 := by
      have h6 := h3 (lastIndex j) (lastIndex j)
      rw [dif_neg (show ¬ (lastIndex j : ℕ) < j from lt_irrefl j), Pi.single_eq_same] at h6
      rw [gradVector, inner_planeVector, ← h6]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold planeGradient
      split_ifs with hb
      · exact mul_comm _ _
      · have h7 := h4 (lastIndex j) ⟨b, not_le.1 hb⟩
        rw [inner_carriedAxes, Pi.single_eq_of_ne (Fin.ne_of_val_ne (not_le.1 hb).ne)] at h7
        rw [show b = fixedAxis ⟨b, not_le.1 hb⟩ from Fin.ext rfl, h7, zero_mul, zero_mul]
    have h6 : ∀ i k, k ≠ lastIndex j → ⟪w (x, 0) i, carriedAxes τ ⟨(x, s), x.2⟩ 0 k⟫ =
        (Pi.single i 1 : Fin (0 + (j + 1)) → ℝ) k := fun i k hk =>
      h4 i ⟨k, not_not.1 fun h => hk (eq_lastIndex h)⟩
    refine (Matrix.det_of_isUpperTriangular fun i k hk => ?_).trans
      ((Finset.prod_eq_single (lastIndex j) (fun i _ hi => ?_) fun h =>
        (h (Finset.mem_univ _)).elim).trans ?_)
    · refine (h6 i k fun h => ?_).trans (Pi.single_eq_of_ne hk.ne _)
      have h7 : (k : ℕ) < i := hk
      have h8 : (k : ℕ) = j := congrArg Fin.val h
      omega
    · exact (h6 i i hi).trans (Pi.single_eq_same _ _)
    · show ⟪w (x, 0) (lastIndex j), carriedAxes τ ⟨(x, s), x.2⟩ 0 (lastIndex j)⟫ = c
      rw [carriedAxes_lastIndex, hc, inner_smul_right, real_inner_comm, h5, mul_one]
  have h3 := mul_pos_of_forall_ne_zero (hDc x) (hD0 x) 0 1
  have h4 := mul_pos_of_forall_ne_zero (hDc y) (hD0 y) 0 1
  rw [hD x c hc] at h3
  rw [hD y d hd, ← hD1] at h4
  nlinarith [mul_pos h3 h4, sq_nonneg (D x 1)]

/-- **The framing turns the gradient to the last axis, or to its opposite, on the whole family.** -/
theorem inner_axisLift_pos_or_neg : (∀ q, 0 < ⟪gradVector f q.1, axisLift τ q 0⟫) ∨
    ∀ q, ⟪gradVector f q.1, axisLift τ q 0⟫ < 0 := by
  set o := fun q => ⟪gradVector f q.1, axisLift τ q 0⟫ with ho
  have hoc : Continuous o := ((continuous_gradVector h.1).comp continuous_subtype_val).inner
    ((continuous_axisLift hB).comp (f := fun q => (q, 0)) (by fun_prop))
  have hmul : ∀ q q', q.1.2 = q'.1.2 → 0 < o q * o q' := by
    rintro ⟨⟨x, s⟩, hx⟩ ⟨⟨y, s'⟩, hy⟩ hs
    obtain rfl : s = s' := hs
    obtain ⟨c, hc⟩ := h.exists_axisLift_zero hB ⟨(x, s), hx⟩
    obtain ⟨d, hd⟩ := h.exists_axisLift_zero hB ⟨(y, s), hy⟩
    have h1 := h.axisLift_zero_mul_pos hB ⟨x, hx⟩ ⟨y, hy⟩ hc hd
    have h2 := real_inner_self_pos.2 (h.gradVector_ne_zero ⟨(x, s), hx⟩)
    have h3 := real_inner_self_pos.2 (h.gradVector_ne_zero ⟨(y, s), hy⟩)
    simp only [ho, hc, hd, inner_smul_right]
    nlinarith [mul_pos h1 (mul_pos h2 h3)]
  have := ExtSimplex.preconnectedSpace l
  rcases isEmpty_or_nonempty (Points τ.M) with hM | ⟨⟨q₀⟩⟩
  · exact Or.inl hM.elim
  let S : Set (ExtSimplex l) := (fun q => q.1.2) '' {q | 0 < o q}
  have hS : Sᶜ = (fun q => q.1.2) '' {q | o q < 0} := by
    ext s
    constructor
    · intro hs
      obtain ⟨x, hx⟩ := nonempty_fibre τ.toPBordSimplex q₀ s
      have h1 := hmul ⟨(x, s), hx⟩ ⟨(x, s), hx⟩ rfl
      exact ⟨⟨(x, s), hx⟩, (mul_self_pos.1 h1).lt_of_le (not_lt.1 fun h => hs ⟨_, h, rfl⟩), rfl⟩
    · rintro ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
      exact (hmul q' q h).not_gt (mul_neg_of_pos_of_neg hq' hq)
  have hopen := isOpenMap_parameter τ.toPBordSimplex
  rcases isClopen_iff.1 (show IsClopen S from
    ⟨isOpen_compl_iff.1 (hS ▸ hopen _ (isOpen_lt hoc continuous_const)),
      hopen _ (isOpen_lt continuous_const hoc)⟩) with h | h
  · refine Or.inr fun q => ?_
    obtain ⟨q', hq', h1⟩ : q.1.2 ∈ (fun q => q.1.2) '' {q | o q < 0} := by
      rw [← hS, h, compl_empty]
      trivial
    exact neg_of_mul_pos_right (hmul q' q h1) (le_of_lt hq')
  · refine Or.inl fun q => ?_
    obtain ⟨q', hq', h1⟩ : q.1.2 ∈ S := h ▸ mem_univ _
    exact (pos_iff_pos_of_mul_pos (hmul q' q h1)).1 hq'

/-- At the first time the carried axis of length one is the gradient of length one, up to the
sign. -/
theorem unitLift_zero {ε : ℝ} (hε : |ε| = 1) (q : Points τ.M)
    (hpos : 0 < ε * ⟪gradVector f q.1, axisLift τ q 0⟫) :
    unitLift τ q 0 = (ε * ‖gradVector f q.1‖⁻¹) • gradVector f q.1 := by
  obtain ⟨c, hc⟩ := h.exists_axisLift_zero hB q
  have h1 : 0 < ε * c := by
    rw [hc, inner_smul_right, ← mul_assoc] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).2 (real_inner_self_pos.2 (h.gradVector_ne_zero q))
  have h2 : |c| = ε * c := by rw [← abs_of_pos h1, abs_mul, hε, one_mul]
  have h3 : c ≠ 0 := by
    rintro rfl
    simp at h1
  have h4 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have h5 : ε ≠ 0 := by
    rintro rfl
    simp at h1
  rw [unitLift, hc, norm_smul, Real.norm_eq_abs, h2, smul_smul]
  congr 1
  field_simp
  rw [sq, h4]

end IsLevelFamily

end Published2.Links.LevelTangle
