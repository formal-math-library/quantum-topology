/-
Gauge invariance of the Reidemeister torsion of a flat connection.
-/
import Canon.Lemmas.Gauge.CohomologyInvariance
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Torsion
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Frames

/-!
# Gauge invariance of the Reidemeister torsion

Let the functions `u` and `w`, inverse to each other, conjugate the connection `A` to the
connection `A' = u A w + u dw` (`Gauge.Conjugates`); for a gauge transformation `g` carrying `A`
to `A'` these are `g⁻¹` and `g`.  Conjugation `s ↦ u s w` carries the parallel sections of the
adjoint bundle of `A` to those of `A'`, a system of frames of `A` on a triangulation to a system
of frames of `A'` with the same transition matrices, and the comparison of the covariant
derivative complex with the cochains of the triangulation to the same comparison for `A'`.  So
the harmonic cocycles of a basis of the cohomology of `A` are those of its image under the
isomorphism `H^q(M, d_A) ≃ H^q(M, d_{A'})`, and the torsion of `A'` in the image bases is the
torsion of `A`.

## Main results

* `Gauge.Conjugates.mem_parallelSections`: conjugation carries parallel sections to parallel
  sections.
* `Gauge.Conjugates.covariantExtDeriv_conjForm_apply`: `d_{A'} (u η w) = u (d_A η) w` at a point
  at which `η` is differentiable.
* `Gauge.Conjugates.isFrameSystem`, `Gauge.Conjugates.isDeRhamCocycle`,
  `Gauge.Conjugates.isHarmonicBasis`: frames, comparison and harmonic cocycles are carried along.
* `Gauge.Conjugates.isReidemeisterTorsion`, `Gauge.IsReidemeisterTorsion.of_carries`: the
  torsion of `A'` in the image bases is that of `A`.
-/

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {k : ℕ}

/-- A smooth map to a normed space, read in the chart at `x`, is smooth at the coordinates of
`x` within the range of the model. -/
theorem contDiffWithinAt_comp_extChartAt_symm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L : M → F} (hL : ContMDiff I 𝓘(ℝ, F) ∞ L) (x : M) :
    ContDiffWithinAt ℝ ∞ (L ∘ (extChartAt I x).symm) (Set.range I) (extChartAt I x x) := by
  have h1 := contMDiffOn_extChartAt_symm (I := I) (n := ∞) x
  have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (L ∘ (extChartAt I x).symm)
      (extChartAt I x).target := hL.comp_contMDiffOn h1
  have h3 : ContDiffOn ℝ ∞ (L ∘ (extChartAt I x).symm) (extChartAt I x).target :=
    contMDiffOn_iff_contDiffOn.mp h2
  exact (h3 _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
    (extChartAt_target_mem_nhdsWithin x)

/-- Applying a continuous linear map depending smoothly on the point to a form that is smooth at
`x` gives a form that is smooth at `x`: the statement in the chart at `x`, within the range of the
model. -/
theorem contDiffWithinAt_formInChart_clm_comp {L : M → V →L[ℝ] W}
    (hL : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ L) {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    {x : M}
    (hη : ContDiffWithinAt ℝ ∞ (formInChartB I x η) (Set.range I) (extChartAt I x x)) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x fun y => (L y).compContinuousAlternatingMap (η y))
      (Set.range I) (extChartAt I x x) := by
  rw [formInChart_clm_comp]
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W
    (Fin k)).isBoundedBilinearMap.contDiff.comp_contDiffWithinAt
      ((contDiffWithinAt_comp_extChartAt_symm hL x).prodMk hη)

end Manifold

namespace Gauge

open IsReidemeisterTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  {u w : M → 𝔸} {A A' : Connection I M G}

/-- If `u` and `w` conjugate `A` to `A'`, conjugation `s ↦ u s w` carries the parallel sections
of the adjoint bundle of `A` over a set to parallel sections of `A'` over the same set. -/
theorem Conjugates.mem_parallelSections (h : Conjugates u w A A') {U : Set M} {s : M → 𝔸}
    (hs : s ∈ parallelSections A U) : (fun x => u x * s x * w x) ∈ parallelSections A' U := by
  intro x
  refine ⟨fun hx => by simp [(hs x).1 hx], fun hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (hs x).2 hx
  have hux : MDifferentiableAt I 𝓘(ℝ, 𝔸) u x := (h.contMDiff_left x).mdifferentiableAt (by simp)
  have hwx : MDifferentiableAt I 𝓘(ℝ, 𝔸) w x := (h.contMDiff_right x).mdifferentiableAt (by simp)
  have husw := (hux.hasMFDerivAt.mul' h2.hasMFDerivAt).mul' hwx.hasMFDerivAt
  have hfun : (fun y => u y * s y * w y) = u * s * w := rfl
  refine ⟨h.mem_span x _ h1, hfun ▸ husw.mdifferentiableAt, fun v => ?_⟩
  have hd : NormedSpace.fromTangentSpace (u x * s x * w x)
      (mfderiv I 𝓘(ℝ, 𝔸) (fun y => u y * s y * w y) x v) =
      u x * s x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x v) +
        (u x * NormedSpace.fromTangentSpace (s x) (mfderiv I 𝓘(ℝ, 𝔸) s x v) +
          NormedSpace.fromTangentSpace (u x) (mfderiv I 𝓘(ℝ, 𝔸) u x v) * s x) * w x := by
    rw [hfun, husw.mfderiv]
    rfl
  have hcomm : u x * s x * w x * A' x ![v] - A' x ![v] * (u x * s x * w x) =
      u x * s x * w x * (u x * A x ![v] * w x +
          u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x v)) -
        (u x * A x ![v] * w x +
          u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x v)) *
            (u x * s x * w x) := by
    have := mul_sub_mul_eq_of_commute_sub (h.carries x v (u x * s x * w x))
    rw [← neg_sub, this, neg_sub]
  beta_reduce
  rw [hd, h3 v, hcomm, mfderiv_eq_neg_mul_mfderiv_mul hux hwx h.mul_eq_one h.mul_eq_one' v]
  generalize NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x v) = dw
  have hc1 : ∀ X : 𝔸, w x * (u x * X) = X := fun X => by
    rw [← mul_assoc, h.mul_eq_one' x, one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_assoc, hc1]
  abel

/-- If `u` and `w` conjugate `A` to `A'` and back, conjugation `s ↦ u s w` carries a system of
frames of `A` on a triangulation, orthonormal for a bilinear form that conjugation preserves on
the Lie algebra, to a system of frames of `A'` with the same transition matrices. -/
theorem Conjugates.isFrameSystem (h : Conjugates u w A A') (h' : Conjugates w u A' A)
    {B : LinearMap.BilinForm ℝ 𝔸}
    (hB : ∀ x, ∀ X ∈ Submodule.span ℝ (lieAlgebra G), ∀ Y ∈ Submodule.span ℝ (lieAlgebra G),
      B (u x * X * w x) (u x * Y * w x) = B X Y)
    {T : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hF : IsFrameSystem A B T e g) :
    IsFrameSystem A' B T (fun s i x => u x * e s i x * w x) g := by
  obtain ⟨he, hg⟩ := hF
  -- conjugation by `u` and `w`, and back, as linear maps on functions
  let Φ : (M → 𝔸) →ₗ[ℝ] (M → 𝔸) :=
    { toFun := fun f x => u x * f x * w x
      map_add' := fun f f' => by funext x; simp [mul_add, add_mul]
      map_smul' := fun c f => by funext x; simp }
  let Ψ : (M → 𝔸) →ₗ[ℝ] (M → 𝔸) :=
    { toFun := fun f x => w x * f x * u x
      map_add' := fun f f' => by funext x; simp [mul_add, add_mul]
      map_smul' := fun c f => by funext x; simp }
  have hΦΨ : ∀ f, Φ (Ψ f) = f := by
    intro f
    funext x
    change u x * (w x * f x * u x) * w x = f x
    rw [← mul_assoc, ← mul_assoc, h.mul_eq_one x, one_mul, mul_assoc, h.mul_eq_one x, mul_one]
  have hΨΦ : ∀ f, Ψ (Φ f) = f := by
    intro f
    funext x
    change w x * (u x * f x * w x) * u x = f x
    rw [← mul_assoc, ← mul_assoc, h.mul_eq_one' x, one_mul, mul_assoc, h.mul_eq_one' x, mul_one]
  have hmap : ∀ U : Set M, (parallelSections A U).map Φ = parallelSections A' U := by
    intro U
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      exact h.mem_parallelSections hf
    · intro f hf
      exact ⟨Ψ f, h'.mem_parallelSections hf, hΦΨ f⟩
  refine ⟨fun s hs => ?_, fun s hs s' hs' hsub x hx j => ?_⟩
  · obtain ⟨hli, hspan, horth⟩ := he s hs
    refine ⟨hli.map' Φ (LinearMap.ker_eq_bot_of_inverse (g := Ψ) (LinearMap.ext hΨΦ)), ?_,
      fun x hx i j => ?_⟩
    · rw [← hmap, ← hspan, Submodule.map_span, ← Set.range_comp]
      rfl
    · have hmem : ∀ l, e s l x ∈ Submodule.span ℝ (lieAlgebra G) := fun l =>
        (((hspan ▸ Submodule.subset_span ⟨l, rfl⟩ :
          e s l ∈ parallelSections A (openStarB T s)) x).2 hx).1
      rw [hB x _ (hmem i) _ (hmem j), horth x hx i j]
  · change u x * e s j x * w x = ∑ i, g s s' i j • (u x * e s' i x * w x)
    rw [hg s hs s' hs' hsub x hx j, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc]

/-- Gauge covariance of the covariant exterior derivative at a point: if `u` and `w` conjugate
`A` to `A'`, then `d_{A'} (u η w) = u (d_A η) w` at every point at which the form `η`, read in
the chart at that point, is differentiable. -/
theorem Conjugates.covariantExtDeriv_conjForm_apply (h : Conjugates u w A A') {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} {x : M}
    (hη : DifferentiableWithinAt ℝ (Manifold.formInChartB I x η) (Set.range I)
      (extChartAt I x x)) :
    A'.covariantExtDeriv (conjForm u w η) x = conjForm u w (A.covariantExtDeriv η) x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hux : MDifferentiableAt I 𝓘(ℝ, 𝔸) u x := (h.contMDiff_left x).mdifferentiableAt (by simp)
  have hwx : MDifferentiableAt I 𝓘(ℝ, 𝔸) w x := (h.contMDiff_right x).mdifferentiableAt (by simp)
  have hL : ContMDiff I 𝓘(ℝ, 𝔸 →L[ℝ] 𝔸) ∞ fun y => ContinuousLinearMap.mul ℝ 𝔸 (u y) :=
    (ContinuousLinearMap.mul ℝ 𝔸).contMDiff.comp h.contMDiff_left
  have hη₁ : DifferentiableWithinAt ℝ (Manifold.formInChartB I x fun y =>
      (ContinuousLinearMap.mul ℝ 𝔸 (u y)).compContinuousAlternatingMap (η y)) (Set.range I)
      (extChartAt I x x) := by
    rw [Manifold.formInChart_clm_comp]
    exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E 𝔸 𝔸
      (Fin k)).isBoundedBilinearMap.differentiableAt _ |>.comp_differentiableWithinAt _
        (((Manifold.contDiffWithinAt_comp_extChartAt_symm hL x).differentiableWithinAt
          (by simp)).prodMk hη)
  have h1 := Manifold.extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ 𝔸) hux hη v
  have h2 := Manifold.extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ 𝔸).flip hwx hη₁ v
  have e1 : Manifold.extDeriv I (conjForm u w η) x v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • (u x * η x (Fin.removeNth i v) *
          NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i))) +
        (∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
            (-(u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i)) * u x) *
              η x (Fin.removeNth i v)) +
          u x * Manifold.extDeriv I η x v) * w x := by
    refine h2.trans ?_
    refine congrArg₂ (· + ·) rfl (congrArg (fun X : 𝔸 => X * w x) (h1.trans ?_))
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
    rw [← mfderiv_eq_neg_mul_mfderiv_mul hux hwx h.mul_eq_one h.mul_eq_one' (v i)]
    rfl
  have e2 : Manifold.wedgeOne I (commutator 𝔸) A'.toFun (conjForm u w η) x v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        ((u x * A x ![v i] * w x +
            u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i))) *
          (u x * η x (Fin.removeNth i v) * w x) -
        u x * η x (Fin.removeNth i v) * w x * (u x * A x ![v i] * w x +
          u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i)))) := by
    refine (Manifold.wedgeOne_apply (commutator 𝔸) A'.toFun (conjForm u w η) x v).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [commutator_apply_apply, conjForm_apply]
    exact congrArg (fun X : 𝔸 => (-1 : ℤ) ^ (i : ℕ) • X)
      (mul_sub_mul_eq_of_commute_sub (h.carries x (v i) _))
  have e3 : conjForm u w (A.covariantExtDeriv η) x v =
      u x * (Manifold.extDeriv I η x v + ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        (A x ![v i] * η x (Fin.removeNth i v) - η x (Fin.removeNth i v) * A x ![v i])) * w x := by
    rw [conjForm_apply]
    refine congrArg (fun X : 𝔸 => u x * X * w x) ?_
    exact congrArg (fun X : 𝔸 => Manifold.extDeriv I η x v + X)
      (Manifold.wedgeOne_apply (commutator 𝔸) A.toFun η x v)
  refine (congrArg₂ (fun X Y : 𝔸 => X + Y) e1 e2).trans (Eq.trans ?_ e3.symm)
  exact conj_sum_identity Finset.univ (fun i : Fin (k + 1) => (-1 : ℤ) ^ (i : ℕ)) (u x) (w x)
    (h.mul_eq_one' x) (fun i => A x ![v i])
    (fun i => NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i)))
    (fun i => η x (Fin.removeNth i v)) (Manifold.extDeriv I η x v)

omit [IsManifold I ∞ M] in
/-- The form `u η w` of a finite sum of forms is the sum of the forms `u η w`. -/
theorem conjForm_sum (u w : M → 𝔸) {k : ℕ} {ι : Type*} (s : Finset ι)
    (η : ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    conjForm u w (∑ i ∈ s, η i) = ∑ i ∈ s, conjForm u w (η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conjForm_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, conjForm_add, ih]

/-- If `u` and `w` conjugate `A` to `A'`, the form `u θ w` is smooth at a point, read in the chart
at that point, when `θ` is. -/
theorem Conjugates.contDiffWithinAt_formInChart_conjForm (h : Conjugates u w A A') {k : ℕ}
    {θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} {x : M}
    (hθ : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x θ) (Set.range I) (extChartAt I x x)) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x (conjForm u w θ)) (Set.range I)
      (extChartAt I x x) :=
  Manifold.contDiffWithinAt_formInChart_clm_comp
    ((ContinuousLinearMap.mul ℝ 𝔸).flip.contMDiff.comp h.contMDiff_right)
    (Manifold.contDiffWithinAt_formInChart_clm_comp
      ((ContinuousLinearMap.mul ℝ 𝔸).contMDiff.comp h.contMDiff_left) hθ)

/-- If `u` and `w` conjugate `A` to `A'`, a cochain of a triangulation that corresponds to a
family of forms `η`, for the connection `A` and the frames `e`, corresponds to the family of the
forms `u η w`, for the connection `A'` and the frames `u e w`. -/
theorem Conjugates.isDeRhamCocycle (h : Conjugates u w A A') {T : TriangulationB M}
    {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸} (p : ℕ) :
    ∀ (q : ℕ) {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
      {c : Finset (Fin T.numVertices) → Fin r → ℝ}, IsDeRhamCocycle A T e p q η c →
      IsDeRhamCocycle A' T (fun s i x => u x * e s i x * w x) p q
        (fun s => conjForm u w (η s)) c := by
  induction p with
  | zero =>
    intro q η c hη s hs hcard x hx
    rw [conjForm_apply, hη s hs hcard x hx, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, smul_mul_assoc]
  | succ p ih =>
    rintro q η c ⟨θ, hθ, hrec⟩
    refine ⟨fun s => conjForm u w (θ s), fun s hs hcard x hx => ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hθ s hs hcard x hx
      refine ⟨h.contDiffWithinAt_formInChart_conjForm h1, fun v => ?_, ?_⟩
      · rw [conjForm_apply]
        exact h.mem_span x _ (h2 v)
      · rw [h.covariantExtDeriv_conjForm_apply (h1.differentiableWithinAt (by simp))]
        exact congrArg (fun ζ : TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸 =>
          ((ContinuousLinearMap.mul ℝ 𝔸).flip (w x)).compContinuousAlternatingMap
            ((ContinuousLinearMap.mul ℝ 𝔸 (u x)).compContinuousAlternatingMap ζ)) h3
    · have h0 : (fun s : Finset (Fin T.numVertices) => conjForm u w
          (∑ v ∈ s, (-1 : ℝ) ^ (s.filter (· < v)).card • θ (s.erase v))) =
          fun s => ∑ v ∈ s, (-1 : ℝ) ^ (s.filter (· < v)).card • conjForm u w (θ (s.erase v)) := by
        funext s
        rw [conjForm_sum]
        exact Finset.sum_congr rfl fun v _ => conjForm_smul u w _ _
      rw [← h0]
      exact ih (q + 1) hrec

/-- If `u` and `w` conjugate `A` to `A'` and back, the harmonic cocycles of bases of the
cohomology of `A`, in a system of frames `e`, are the harmonic cocycles of the images of these
bases under the isomorphism of the cohomologies, in the system of frames `u e w`. -/
theorem Conjugates.isHarmonicBasis (h : Conjugates u w A A') (h' : Conjugates w u A' A)
    {T : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    {k : ℕ → ℕ} {b : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)}
    {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ}
    (hZ : IsHarmonicBasis A T e g b Z) :
    IsHarmonicBasis A' T (fun s i x => u x * e s i x * w x) g
      (fun q => (b q).map (h.cohomologyEquiv h' q)) Z := by
  intro q
  obtain ⟨h1, h2⟩ := hZ q
  refine ⟨h1, fun j => ?_⟩
  obtain ⟨η, hη, hc⟩ := h2 j
  refine ⟨h.kerMap q η, ?_, h.isDeRhamCocycle q 0 hc⟩
  rw [Module.Basis.map_apply, ← hη]
  rfl

/-- The image of the image of a basis of the cohomology, under the isomorphism of the
cohomologies and the isomorphism back, is the basis. -/
theorem Conjugates.map_map_cohomologyEquiv (h : Conjugates u w A A') (h' : Conjugates w u A' A)
    {k : ℕ → ℕ} (b : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) :
    (fun q => ((b q).map (h.cohomologyEquiv h' q)).map (h'.cohomologyEquiv h q)) = b := by
  funext q
  refine Module.Basis.eq_of_apply_eq fun j => ?_
  rw [Module.Basis.map_apply, Module.Basis.map_apply]
  exact (h.cohomologyEquiv h' q).symm_apply_apply (b q j)

section Matrix

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} {A A' : Connection I M G}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
  {u w : M → Matrix (Fin n) (Fin n) ℂ} {k : ℕ → ℕ}
  {b : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}

/-- **Gauge invariance of the torsion.**  If `u`, with values in the group, and `w` conjugate
the connection `A` to the flat connection `A'` and back, and `t` is the torsion of `A` for the
invariant inner product `B`, in the bases `b` of its cohomology, then `t` is the torsion of `A'`
for `B` in the images of these bases under the isomorphism of the cohomologies, computed on the
same triangulation.  The frames are conjugated and stay orthonormal, as `B` is invariant, and
the transition matrices and the harmonic cocycles, hence the cochain complexes and the
Laplacians, do not change. -/
theorem Conjugates.isReidemeisterTorsion (h : Conjugates u w A A') (h' : Conjugates w u A' A)
    (hu : ∀ x, u x ∈ G) (hflat : A'.IsFlat) (ht : IsReidemeisterTorsion A B b t) :
    IsReidemeisterTorsion A' B (fun q => (b q).map (h.cohomologyEquiv h' q)) t := by
  obtain ⟨hG, hc, hB, -, r, T, e, g, Z, hF, hZ, hdet, hval⟩ := ht
  have hw : ∀ x, w x = star (u x) := fun x =>
    left_inv_eq_right_inv (h.mul_eq_one' x) (Matrix.mem_unitaryGroup_iff.1 (hG (hu x)))
  refine ⟨hG, hc, hB, hflat, r, T, _, g, Z,
    h.isFrameSystem h' (fun x X hX Y hY => ?_) hF, h.isHarmonicBasis h' hZ, hdet, hval⟩
  rw [hw x]
  exact hB.2.2 (u x) (hu x) X hX Y hY

/-- **Gauge invariance of the torsion.**  If the gauge transformation `g` carries the connection
`A` to the flat connection `A'`, where `G` is a group, and `t` is the torsion of `A` in the bases
`b` of its cohomology, then `t` is the torsion of `A'` in the images of these bases under the
isomorphism `H^q(M, d_A) ≃ H^q(M, d_{A'})` induced by `η ↦ g⁻¹ η g`. -/
theorem IsReidemeisterTorsion.of_carries (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G)
    {g : GaugeTransformation I M G} (hg : g.Carries A A') (hflat : A'.IsFlat)
    (ht : IsReidemeisterTorsion A B b t) :
    IsReidemeisterTorsion A' B (fun q => (b q).map (g.twistedCohomologyEquiv hG hg q)) t :=
  (g.conjugates hG hg).isReidemeisterTorsion (g.conjugates_symm hG hg) g.inverse_mem' hflat ht

/-- Gauge invariance of the torsion, both ways: if the gauge transformation `g` carries the
flat connection `A` to the flat connection `A'`, where `G` is a group, the torsion of `A` in
bases of its cohomology is the torsion of `A'` in the image bases. -/
theorem isReidemeisterTorsion_iff_of_carries (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G)
    {g : GaugeTransformation I M G} (hg : g.Carries A A') (hflat : A.IsFlat)
    (hflat' : A'.IsFlat) :
    IsReidemeisterTorsion A B b t ↔
      IsReidemeisterTorsion A' B (fun q => (b q).map (g.twistedCohomologyEquiv hG hg q)) t := by
  refine ⟨fun ht => ht.of_carries hG hg hflat', fun ht => ?_⟩
  have h := (g.conjugates_symm hG hg).isReidemeisterTorsion (g.conjugates hG hg) g.mem' hflat ht
  have hb := (g.conjugates hG hg).map_map_cohomologyEquiv (g.conjugates_symm hG hg) b
  exact hb ▸ h

/-- Gauge invariance of the torsion when the cohomology vanishes: if the gauge transformation
`g` carries `A` to the flat connection `A'`, where `G` is a group, and `t` is the torsion of `A`
in the empty bases of its cohomology, then `t` is the torsion of `A'` in the empty bases of its
cohomology. -/
theorem IsReidemeisterTorsion.of_carries_of_fin_zero
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) {g : GaugeTransformation I M G}
    (hg : g.Carries A A') (hflat : A'.IsFlat)
    {b : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)}
    (b' : ∀ q, Module.Basis (Fin 0) ℝ (A'.twistedCohomology q))
    (ht : IsReidemeisterTorsion A B b t) : IsReidemeisterTorsion A' B b' t :=
  basis_fin_zero_eq (fun q => (b q).map (g.twistedCohomologyEquiv hG hg q)) b' ▸
    ht.of_carries hG hg hflat

end Matrix

end Gauge

end
