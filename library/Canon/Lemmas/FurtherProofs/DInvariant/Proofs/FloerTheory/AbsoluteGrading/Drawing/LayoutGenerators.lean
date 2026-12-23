import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.CrossingLassos
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.SurfaceLift

/-!
# The generators of a layout

The lassos of the sides, moved by the products of the left lassos, and the loops across the
circles give a homomorphism from the free group of a surface with one hole to the group of the
surface less the basepoint at the image of the summit.  It carries the sides to loops of the plane
of the layout, the surface word to the far circle, and each first generator to the class of its
circle run backwards.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.sideLasso`: the lasso of a side,
  moved.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.generators`: the homomorphism.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.generators_sideWord`: the sides.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.generators_surfaceRelator`: the
  surface word.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.representsLoop_generators`: the
  circles. -/

noncomputable section

open Set FloerAnalysis HeegaardFloer.CurveFamily FundamentalGroup

open FurtherProofs.DInvariant.Surface.Johnson (genA genB)

open scoped Manifold ContDiff Topology unitInterval Real

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} [NeZero n]
  {z : S} {D : Set S} {a b : Fin n → Circle → S} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (L : LineLayout z D a b stem β)

/-- The lasso of a side, moved by the span of the left sides up to its circle. -/
def sideLasso (k : Fin (n * 2)) : L.Lassos :=
  (L.spanA (finProdFinEquiv.symm k).1)⁻¹ * L.lasso k * L.spanA (finProdFinEquiv.symm k).1

/-- The span of the left sides grows by the moved lassos on the right. -/
theorem spanA_mul_sideLasso {i j : Fin n} (h : j.val = i.val + 1) :
    L.spanA i * L.sideLasso (sideA j) = L.spanA j := by
  rw [sideLasso, symm_sideA, ← L.spanA_succ h]
  group

/-- The first moved lasso is the first span. -/
theorem sideLasso_zero : L.sideLasso (sideA 0) = L.spanA 0 := by
  rw [sideLasso, symm_sideA, spanA_zero]
  group

variable {τ : Fin n → ℝ} (h : ∀ i, L.IsUpperPoint i (τ i))

/-- **The generators**: the moved lassos of the left sides and the moved loops across the
circles. -/
def generators : FreeGroup (Fin n ⊕ Fin n) →* FundamentalGroup ↥({z}ᶜ : Set S) L.origin :=
  surfaceLift (fun i => L.lassoHom (L.spanA i)) (fun i => L.lassoHom (L.lasso (sideA i)))
    fun i => crossing (h i)

/-- The first generators. -/
theorem generators_genA (i : Fin n) :
    L.generators h (genA i) = L.lassoHom (L.sideLasso (sideA i)) := by
  rw [generators, surfaceLift_genA, sideLasso, symm_sideA, map_mul, map_mul, map_inv]

/-- **The sides are loops of the plane.** -/
theorem generators_sideWord (k : Fin (n * 2)) :
    L.generators h (sideWord k) = L.lassoHom (L.sideLasso k) := by
  obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k
  · rw [sideWord_sideA, L.generators_genA h]
  · rw [generators, surfaceLift_sideB (Q := fun i => L.lassoHom (L.lasso (sideB i)))
      (fun i => crossing_conj (h i)), sideLasso, symm_sideB, map_mul, map_mul, map_inv]

/-- **The surface word is the far circle.** -/
theorem generators_surfaceRelator :
    L.generators h (Surface.surfaceRelator n) = L.lassoHom L.outerSpan := by
  obtain ⟨t, ht⟩ : ∃ t : Fin n, ∀ i, i ≤ t :=
    ⟨⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) one_pos⟩, fun i =>
      Fin.le_def.2 (show (i : ℕ) ≤ n - 1 from Nat.le_sub_one_of_lt i.2)⟩
  rw [generators, surfaceLift_surfaceRelator (Q := fun i => L.lassoHom (L.lasso (sideB i)))
    (B := fun i => L.lassoHom (L.spanB i)) (fun i => crossing_conj (h i)) (by rw [spanA_zero])
    (by rw [spanB_zero]) (fun i j hij => by rw [← map_mul, L.spanA_succ hij])
    (fun i j hij => by rw [← map_mul, L.spanB_succ hij]) ht, L.outerSpan_eq ht, map_mul]

/-- A loop at the end of an approach, moved to the base, represents what it represents there. -/
theorem representsLoop_approach {p : ↥({z}ᶜ : Set S)} (A : Path.Homotopic.Quotient L.origin p)
    (l : Path.Homotopic.Quotient p p) {γ : C(Circle, ↥({z}ᶜ : Set S))}
    (hl : RepresentsLoop (fromPath l) γ) :
    RepresentsLoop (fromPath ((A.trans l).trans A.symm)) γ := by
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective A
  refine (representsLoop_mulEquivOfPath_iff q).1 ?_
  convert hl using 1
  rw [fundamentalGroupMulEquivOfPath_apply]
  show (Path.Homotopic.Quotient.mk q.symm).trans
    ((((Path.Homotopic.Quotient.mk q).trans l).trans (Path.Homotopic.Quotient.mk q).symm).trans
      (Path.Homotopic.Quotient.mk q)) = l
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- A lasso of a left side represents its circle backwards. -/
theorem representsLoop_lasso_sideA {i : Fin n} {τ : ℝ} (hi : L.IsUpperPoint i τ) :
    RepresentsLoop (L.lassoHom (L.lasso (sideA i))) (L.circleBack i) := by
  rw [map_lasso_sideA hi]
  exact L.representsLoop_approach _ _ (L.representsLoop_circleAt_symm i τ)

/-- **The first generators are the circles run backwards.** -/
theorem representsLoop_generators (i : Fin n) :
    RepresentsLoop (L.generators h (genA i)) (L.circleBack i) := by
  rw [L.generators_genA h, sideLasso, symm_sideA, map_mul, map_mul, map_inv]
  simpa using (L.representsLoop_lasso_sideA (h i)).conj (L.lassoHom (L.spanA i))⁻¹

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout
