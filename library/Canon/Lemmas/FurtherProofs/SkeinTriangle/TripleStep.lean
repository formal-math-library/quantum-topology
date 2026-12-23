/-
The three changes of a crossing in the quotient of the three-torus, as a bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.PrescribedMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderPart
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusBallEquation
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSliceForms
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSliceFrame
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleSurface

/-!
# Three changes in the quotient of the three-torus

The product of a circle and a sphere, with the cone angle `π` along four fibres, is the quotient of
the flat three-torus by a half turn.  It contains a ball which shows the picture of a crossing.
When the picture is changed three times, one after the other, the fibres trace out a surface in the
line times the product.  There is a bundle over the orbifold with the cone angle `π` along this
surface which is the cylinder over the flat bundle of the quotient, except in the ball during the
changes.

## Main definition

* `FurtherProofs.SkeinTriangle.IsTripleStep`: this bundle.

## Main result

* `FurtherProofs.SkeinTriangle.exists_tripleStep`: it exists.
-/

open scoped Manifold ContDiff
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace

/-- The slice lies over the product of a circle and a sphere. -/
private def sliceEquiv : torusSlice.Slice ≃ₜ CircleSphere := Homeomorph.refl CircleSphere

/-- The cylinder over the slice lies over the line times the product. -/
private def cylinderEquiv : ℝ × torusSlice.Slice ≃ₜ ℝ × CircleSphere :=
  Homeomorph.refl (ℝ × CircleSphere)

/-- The torus is the branched double cover for the equation of the four fixed circles. -/
private theorem isRootAt_slice (y : Cover (𝓡 3) torusSlice.Slice) :
    IsRootAt (𝓡 3) (𝓡 3) (sliceEquiv ∘ (proj : _ → torusSlice.Slice)) torusEquation torusRoot y :=
  isRootAt_torusFold y

/-- The frames of the cylinder over the slice are positive. -/
private theorem det_cylinder_pos {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3}
    (hS : S.IsOriented torusOrientation) {y : Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × torusSlice.Slice)}
    (hy : y ∈ regular) :
    0 < (torusSlice.frame.cylinder.cover.derivMatrix S.cylinder (cylinderEquiv ∘ proj) y).det := by
  have h1 := InstantonKnot.MetricFrame.derivMatrix_prodMap torusSlice.frame.cover S (p := y)
    (r := (proj : _ → torusSlice.Slice)) (contMDiff_torusFold.mdifferentiable (by simp) _)
  refine lt_of_lt_of_eq ?_ (congrArg Matrix.det h1).symm
  rw [InstantonKnot.det_cylinderTurn]
  exact det_derivMatrix_torusSlice_pos hS hy.2

/-- **The bundle of three changes** in the ball `B`, at the times `τ 2`, `τ 1` and `τ 0`.  It is the
cylinder over the flat bundle of the quotient off the ball, before the changes and after them.  Off
one sphere it consists of functions and self-dual two-forms. -/
structure IsTripleStep (Q : SaddleEquations) (B : EuclideanSpace ℝ (Fin 3) → CircleSphere)
    (S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3) (τ : Fin 3 → ℝ)
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
    {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} (G : QuaternionBundle R)
    (j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)) : Prop where
  isPositiveOver : R.IsPositiveOver S.cylinder
  apply_eq (p : ℝ × torusSlice.Slice) : j p = p
  source_eq : j.source = {p | p.1 ∈ Icc (τ 2) (τ 0 + 1) → p.2 ∉ B '' closedBall 0 1}
  isIdentification : torusSlice.bundle.cylinder.toMetricBundle.IsIdentification G.toMetricBundle j
  agreesAlong (O : Set (ℝ × CircleSphere)) (hO : IsOpen O) : (∀ p ∈ O, p.2.1 ≠ -1) →
    R.selfDualAlgebra.AgreesAlong G.toMetricBundle
      (OpenPartialHomeomorph.ofSet (X := ConeManifold D) O hO)
  isConformalAt {t : ℝ} {y : CircleSphere} {k : D.Index} : y ∉ B '' closedBall 0 1 →
    (t, y) ∈ D.source k → IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation k)
      (torusEquation ∘ Prod.snd) (t, y)
  isConformalAt_moving {i : Fin 3} {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)} {k : D.Index} :
    (∀ l, (i < l → τ l + 1 < t) ∧ (l < i → t < τ l)) → ‖q‖ < 3 / 2 → (t, B q) ∈ D.source k →
      IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (fun x => D.equation k (x.1, B x.2))
        (fun x => Q.moving (i : ℕ) (x.1 - τ i, x.2)) (t, q)

/-- **The bundle of three changes** exists. -/
theorem exists_tripleStep {B : EuclideanSpace ℝ (Fin 3) → CircleSphere} (hB : IsTorusBall B)
    {Q : SaddleEquations} (hBQ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
    {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} (hS : S.IsOriented torusOrientation)
    {τ : Fin 3 → ℝ} (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0) :
    ∃ (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere))
      (R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (G : QuaternionBundle R) (j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)),
      IsTripleStep Q B S τ G j := by
  obtain ⟨D, h1, h2⟩ := exists_tripleSurface hB.isLocalDiffeomorph hB.injective
    isEquation_torusEquation hBQ h₁ h₀
  obtain ⟨T₀, hT₀⟩ := ConeManifold.exists_isPositiveOver D S.cylinder
  -- the part of the orbifold which is the cylinder
  let A : Set (ℝ × CircleSphere) := {p | ∃ k, p ∈ D.source k ∧
    IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation k) (torusEquation ∘ Prod.snd) p}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun p ⟨k, hk, h⟩ => by
    filter_upwards [(D.isEquationSystem.isOpen k).mem_nhds hk, h.eventually] with y h₁ h₂
      using ⟨k, h₁, h₂⟩
  let C : Set (ConeManifold D) :=
    {p : ℝ × CircleSphere | p.1 ∈ Ioo (τ 2) (τ 0 + 1) → p.2 ∉ B '' ball 0 1}
  have hC : IsClosed C := (congrArg IsClosed (ext fun p => not_and)).mp
    (isOpen_Ioo.prod (hB.isLocalDiffeomorph.isOpenMap _ isOpen_ball)).isClosed_compl
  have hCA : C ⊆ A := fun p hp => by
    obtain ⟨k, hk⟩ := D.exists_mem_source p
    exact ⟨k, hk, h1 p.1 p.2 k hp hk⟩
  have hj := hT₀.isPositive_part (q := cylinderEquiv) (fun y hy => det_cylinder_pos hS hy) hA
    fun x ⟨k, hk, h⟩ => ConeManifold.isLocalDiffeomorphAt_cylinder isSharp_torusSlice sliceEquiv
      (isRootAt_slice (lift x.2)) rfl (ψ := id)
        ((Diffeomorph.refl _ (ℝ × CircleSphere) ∞).isLocalDiffeomorph x) hk h
  let V : Set (ℝ × torusSlice.Slice) :=
    {p : ℝ × CircleSphere | p.1 ∈ Icc (τ 2) (τ 0 + 1) → p.2 ∉ B '' closedBall 0 1}
  have hV : IsOpen V := (congrArg IsOpen (ext fun p => not_and)).mp
    (isClosed_Icc.prod ((isCompact_closedBall 0 1).image
      hB.isLocalDiffeomorph.contMDiff.continuous).isClosed).isOpen_compl
  let P : Set (ConeManifold D) := {p : ℝ × CircleSphere | p.2.1 ≠ -1}
  have hO : IsOpen {y : CircleSphere | y.1 ≠ -1} := isOpen_ne.preimage continuous_fst
  have hP : IsOpen P := hO.preimage continuous_snd
  have hPC : P ∪ C = univ := eq_univ_of_forall fun p => or_iff_not_imp_left.2 fun h _ ⟨q, _, hq⟩ =>
    h fun h' => hB.fst_ne q (hq ▸ h')
  have hVC (p) (hp : p ∈ V) : p ∈ C := fun h h' =>
    hp (Ioo_subset_Icc_self h) (image_mono ball_subset_closedBall h')
  obtain ⟨R, G, h3, h4, h5⟩ := exists_joinedBundle_isIdentification hj hP hC
    (fun x hx => ⟨hCA hx, trivial⟩) hPC hO (agreesAlong_torusSlice hO fun _ h => h)
      (fun _ _ h => h) hV fun _ _ => hVC _
  refine ⟨D, R, G, _, hT₀.of_isPositive h3, fun _ => rfl, ?_, h4, fun O hO hOP => ?_,
    fun hy hk => h1 _ _ _ (fun _ h => hy (image_mono ball_subset_closedBall h)) hk,
    fun hi _ hk => h2 _ _ _ _ hi hk⟩
  · exact ext fun p => ⟨fun h => h.2, fun h => ⟨⟨trivial, hCA (hVC p h)⟩, h⟩⟩
  · exact h5.of_eqOn (j' := .ofSet (X := ConeManifold D) O hO) hOP fun _ _ => rfl

end FurtherProofs.SkeinTriangle
