/-
Equations of the links of a cube.
-/
import Canon.Lemmas.Manifold.EquationSystem.Exists
import Canon.Lemmas.Manifold.EquationTime
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.FurtherProofs.SingularCube.Changes

/-!
# Equations of the links of a cube

The links of a cube agree off disjoint balls, and in each ball they are one of three pictures.  They
have equations which are the given equations of the pictures in the balls and which agree off the
balls, up to factors and conjugation.  Away from the balls they may be given.

## Main result

* `FurtherProofs.SingularCube.IsSaddleCube.exists_cubeEquations`
-/

open Filter Function Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace FurtherProofs.SingularCube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {N : ℕ}
  {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}

namespace IsSaddleCube

variable (h : IsSaddleCube L φ)
include h

/-- The inverse of a ball of a cube. -/
private theorem invFunOn_apply (i : Fin N) {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ < 2) :
    invFunOn (φ i) (ball 0 2) (φ i q) = q :=
  ((h.injOn i).mono ball_subset_closedBall).leftInvOn_invFunOn (mem_ball_zero_iff.2 hq)

private theorem isLocalDiffeomorphAt_invFunOn (i : Fin N) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ‖q‖ < 2) : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (invFunOn (φ i) (ball 0 2)) (φ i q) :=
  Manifold.isLocalDiffeomorphAt_invFunOn isOpen_ball ((h.injOn i).mono ball_subset_closedBall)
    (mem_ball_zero_iff.2 hq) (h.isLocalDiffeomorph i q)

/-- Equations of the pictures in the balls are a system of local equations. -/
private theorem isEquationSystem {S : Set Y} {P : Fin N → Set (EuclideanSpace ℝ (Fin 3))}
    {g : Fin N → EuclideanSpace ℝ (Fin 3) → ℂ}
    (hg : ∀ i, IsEquation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (P i) (g i)) {r : ℝ} (hr : r ≤ 2)
    (hS : ∀ i q, ‖q‖ < r → (φ i q ∈ S ↔ q ∈ P i)) :
    IsEquationSystem (𝓡 3) S (fun i => φ i '' ball 0 r)
      fun i => g i ∘ invFunOn (φ i) (ball 0 2) where
  isOpen i := (h.isLocalDiffeomorph i).isOpenMap _ isOpen_ball
  contMDiffOn i := by
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_ball_zero_iff] at hq
    exact ((hg i).contMDiff.contMDiffAt.comp _
      (h.isLocalDiffeomorphAt_invFunOn i (hq.trans_le hr)).contMDiffAt).contMDiffWithinAt
  eq_zero_iff {i x} := by
    rintro ⟨q, hq, rfl⟩
    rw [mem_ball_zero_iff] at hq
    rw [comp_apply, h.invFunOn_apply i (hq.trans_le hr), (hg i).eq_zero_iff, hS i q hq]
  surjective {i x} := by
    rintro ⟨q, hq, rfl⟩ hqS
    rw [mem_ball_zero_iff] at hq
    have h1 := h.isLocalDiffeomorphAt_invFunOn i (hq.trans_le hr)
    rw [mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) _
      ((hg i).contMDiff.mdifferentiableAt (by simp)) (h1.contMDiffAt.mdifferentiableAt (by simp))]
    refine ((hg i).surjective _ ?_).comp (h1.mfderivToContinuousLinearEquiv (by simp)).surjective
    rwa [h.invFunOn_apply i (hq.trans_le hr), ← hS i q hq]
  isConformalAt {i j x} hi hj := by
    obtain rfl : i = j := by
      by_contra hij
      have hs : ball (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ closedBall 0 2 :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall hr)
      exact disjoint_left.1 (h.disjoint hij) (image_mono hs hi) (image_mono hs hj)
    exact .refl _ _

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]

/-- **Equations of the links of a cube**, which depend on the pictures only in the balls.  Near the
closed set `C`, away from the balls, they are the given ones. -/
theorem exists_cubeEquations (T : SaddleEquations) {v₀ : Fin N → Fin 3} {ι : Type*} {V : ι → Set Y}
    {f : ι → Y → ℂ} (hf : IsEquationSystem (𝓡 3) (L v₀) V f) {C : Set Y} (hC : IsClosed C)
    (hCφ : ∀ i, Disjoint C (φ i '' closedBall 0 2)) (hCV : L v₀ ∩ C ⊆ ⋃ k, V k) :
    ∃ Z : CubeEquations T L φ, ∀ v k, ∀ y ∈ V k ∩ C,
      IsConformalAt (𝓡 3) (Z.equation v) (f k) y := by
  set ψ := fun i => invFunOn (φ i) (ball 0 2)
  have hφ (i) : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (φ i) :=
    (h.isLocalDiffeomorph i).contMDiff
  have hB (r : ℝ) : IsClosed (⋃ i, φ i '' closedBall 0 r) :=
    isClosed_iUnion_of_finite fun i =>
      ((isCompact_closedBall 0 r).image (hφ i).continuous).isClosed
  have h1 {r s : ℝ} (hrs : r < s) (i : Fin N) : φ i '' closedBall 0 r ⊆ φ i '' ball 0 s :=
    image_mono (closedBall_subset_ball hrs)
  have hT (v : Fin N → Fin 3) {r : ℝ} (hr : r ≤ 2) :=
    h.isEquationSystem (S := L v) (fun i => T.isEquation_still (v i)) hr
      fun i q hq => h.mem_iff v i (hq.le.trans hr)
  -- an equation of one of the links, which is used off the balls for all of them
  have hV : IsEquationSystem (𝓡 3) (L v₀)
      (Sum.elim (fun i => φ i '' ball 0 2) fun k => V k \ ⋃ i, φ i '' closedBall 0 2)
      (Sum.elim (fun i => T.still (v₀ i) ∘ ψ i) f) := by
    have h0 {i k x} (hx : x ∈ φ i '' ball 0 2) (hx' : x ∈ V k \ ⋃ i, φ i '' closedBall 0 2) :
        False := hx'.2 (mem_iUnion.2 ⟨i, image_mono ball_subset_closedBall hx⟩)
    exact
    { isOpen := Sum.rec (hT v₀ le_rfl).isOpen fun k => (hf.isOpen k).sdiff (hB 2)
      contMDiffOn := Sum.rec (hT v₀ le_rfl).contMDiffOn
        fun k => (hf.contMDiffOn k).mono sdiff_subset
      eq_zero_iff := fun {o x} => o.rec (fun _ => (hT v₀ le_rfl).eq_zero_iff)
        fun _ hx => hf.eq_zero_iff hx.1
      surjective := fun {o x} => o.rec (fun _ => (hT v₀ le_rfl).surjective)
        fun _ hx => hf.surjective hx.1
      isConformalAt := fun {o o' x} => o.rec
        (fun _ => o'.rec (fun _ => (hT v₀ le_rfl).isConformalAt) fun _ hx hx' => (h0 hx hx').elim)
        fun _ => o'.rec (fun _ hx hx' => (h0 hx' hx).elim)
          fun _ hx hx' => hf.isConformalAt hx.1 hx'.1 }
  obtain ⟨ζ, hζ, hζV⟩ := (h.exists_isEquation v₀).choose_spec.exists_isConformalAt
    ((hB (7 / 4)).union hC) hV (by
      rintro x ⟨hx, hx' | hx'⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
        exact mem_iUnion.2 ⟨.inl i, h1 (by norm_num) i hi⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 (hCV ⟨hx, hx'⟩)
        exact mem_iUnion.2 ⟨.inr k, hk, fun h2 =>
          (mem_iUnion.1 h2).elim fun i hi => disjoint_left.1 (hCφ i) hx' hi⟩)
  have h2 (v : Fin N → Fin 3) (i : Fin N) {q : EuclideanSpace ℝ (Fin 3)} (hq : 1 ≤ ‖q‖)
      (hq' : ‖q‖ ≤ 7 / 4) : IsConformalAt (𝓡 3) ζ (T.still (v i) ∘ ψ i) (φ i q) := by
    have hq2 : ‖q‖ < 2 := by linarith
    refine IsConformalAt.trans (g := T.still (v₀ i) ∘ ψ i)
      (hζV (.inl i) _ ⟨⟨q, mem_ball_zero_iff.2 hq2, rfl⟩,
        .inl (mem_iUnion.2 ⟨i, q, mem_closedBall_zero_iff.2 hq', rfl⟩)⟩)
        (.comp_of_eventually (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ?_ ?_)
    · filter_upwards [((hT v₀ le_rfl).isOpen i).mem_nhds ⟨q, mem_ball_zero_iff.2 hq2, rfl⟩]
      rintro _ ⟨p, hp, rfl⟩
      exact (h.isLocalDiffeomorphAt_invFunOn i (mem_ball_zero_iff.1 hp)).contMDiffAt
    · exact T.isConformalAt_still _ _ (hq.trans_eq (congrArg norm (h.invFunOn_apply i hq2).symm))
  -- local equations of the other links
  let U : Option (Fin N) → Set Y := fun o =>
    o.elim (⋃ i, φ i '' closedBall 0 1)ᶜ fun i => φ i '' ball 0 (7 / 4)
  have hr : (7 / 4 : ℝ) ≤ 2 := by norm_num
  have h3 (v : Fin N → Fin 3) {x : Y} (i : Fin N) (hx : x ∈ U none) (hx' : x ∈ U (some i)) :
      IsConformalAt (𝓡 3) ζ (T.still (v i) ∘ ψ i) x := by
    obtain ⟨q, hq, rfl⟩ := hx'
    refine h2 v i (not_lt.1 fun h1 => hx ?_) (mem_ball_zero_iff.1 hq).le
    exact mem_iUnion.2 ⟨i, q, mem_closedBall_zero_iff.2 h1.le, rfl⟩
  have h4 (v : Fin N → Fin 3) : IsEquationSystem (𝓡 3) (L v) U
      fun o => o.elim ζ fun i => T.still (v i) ∘ ψ i :=
    { isOpen := Option.rec (hB 1).isOpen_compl (hT v hr).isOpen
      contMDiffOn := Option.rec hζ.contMDiff.contMDiffOn (hT v hr).contMDiffOn
      eq_zero_iff := fun {o x} => o.rec
        (fun hx => (hζ.eq_zero_iff x).trans (h.mem_iff_of_notMem v₀ v hx))
        fun _ => (hT v hr).eq_zero_iff
      surjective := fun {o x} => o.rec
        (fun hx hx' => hζ.surjective x ((h.mem_iff_of_notMem v₀ v hx).2 hx'))
        fun _ => (hT v hr).surjective
      isConformalAt := fun {o o' x} => o.rec
        (o'.rec (fun _ _ => .refl _ _) fun i hx hx' => h3 v i hx hx')
        fun i => o'.rec (fun hx hx' => (h3 v i hx' hx).symm) fun _ => (hT v hr).isConformalAt }
  choose ξ hξ hξT using fun v => (h.exists_isEquation v).choose_spec.exists_isConformalAt
    isClosed_univ (h4 v) fun x _ => by
      by_cases hx : x ∈ ⋃ i, φ i '' closedBall 0 1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨some i, h1 (by norm_num) i hi⟩
      · exact mem_iUnion.2 ⟨none, hx⟩
  have h5 (v : Fin N → Fin 3) {y : Y} (hy : y ∉ ⋃ i, φ i '' ball 0 1) :
      IsConformalAt (𝓡 3) (ξ v) ζ y := by
    by_cases hy' : y ∈ ⋃ i, φ i '' closedBall 0 1
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hy'
      rw [mem_closedBall_zero_iff] at hq
      have hq' : 1 ≤ ‖q‖ := not_lt.1 fun h1 =>
        hy (mem_iUnion.2 ⟨i, q, mem_ball_zero_iff.2 h1, rfl⟩)
      exact (hξT v (some i) _ ⟨⟨q, mem_ball_zero_iff.2 (by linarith), rfl⟩, trivial⟩).trans
        (h2 v i hq' (by linarith)).symm
    · exact hξT v none y ⟨hy', trivial⟩
  refine ⟨{
    equation := ξ
    isEquation := hξ
    isConformalAt_ball := fun v i q hq => by
      have hq' : q ∈ ball 0 (7 / 4) := mem_ball_zero_iff.2 (by linarith)
      refine ((hξT v (some i) (φ i q) ⟨⟨q, hq', rfl⟩, trivial⟩).comp (hφ i)).trans
        ⟨fun _ => 1, .of_forall fun _ => contMDiffAt_const, one_ne_zero, .inl ?_⟩
      filter_upwards [isOpen_ball.mem_nhds hq'] with p hp
      rw [one_mul]
      exact congrArg (T.still (v i)) (h.invFunOn_apply i ((mem_ball_zero_iff.1 hp).trans_le hr))
    isConformalAt := fun v w y hy => (h5 v hy).trans (h5 w hy).symm }, fun v k y hy => ?_⟩
  have hy' (r : ℝ) (hr : r ≤ 2) : y ∉ ⋃ i, φ i '' closedBall 0 r := fun h2 =>
    (mem_iUnion.1 h2).elim fun i hi =>
      disjoint_left.1 (hCφ i) hy.2 (image_mono (closedBall_subset_closedBall hr) hi)
  exact (h5 v fun h2 => hy' 1 (by norm_num)
    (iUnion_mono (fun i => image_mono ball_subset_closedBall) h2)).trans
      (hζV (.inr k) y ⟨⟨hy.1, hy' 2 le_rfl⟩, .inr hy.2⟩)

end IsSaddleCube

end FurtherProofs.SingularCube
