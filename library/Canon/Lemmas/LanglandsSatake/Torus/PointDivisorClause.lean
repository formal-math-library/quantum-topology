import Canon.LanglandsSatake.Torus.PointDivisor
import Canon.Lemmas.LanglandsSatake.Torus.GrassmannianFibre

/-!
# Divisors on the rational fibres of the Beilinson–Drinfeld Grassmannian of a torus

The divisor of a point with values in `k` identifies the points over a rational tuple with the
divisors supported on its entries.

## Main results

* `LanglandsSatake.pointDivisor_clause`: existence, uniqueness, support and bijectivity.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace LanglandsSatake

open AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] {I : Type u} [Finite I] [SmoothOfRelativeDimension 1 X.hom]
  [IsIntegral X.left] [IsLocallyNoetherian X.left] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The divisor of a point is the divisor of its class on the curve. -/
theorem isPointDivisor_iff (a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k))
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) :
    Torus.IsPointDivisor a D ↔ IsTorusDivisor (curveClass a) D :=
  Iff.rfl

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left]
  [IsLocallyNoetherian X.left] [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The projection of a point is a rational tuple exactly when the point lies over the tuple. -/
theorem proj_eq_iff (a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I) :
    ((proj X (torusScheme k M) I).app (CommAlgCat.of k k) a).down = toUnit _ ≫ x ↔
      pointTuple a = x := by
  have h : algSpecBaseIso.hom =
      toUnit ((algSpec (CommRingCat.of k)).rightOp.obj (CommAlgCat.of k k)).unop :=
    (toUnit_unique _ _)
  rw [← h]
  exact (Iso.inv_comp_eq _).symm

/-- **Divisors on the rational fibre of the Grassmannian over a tuple**: each point has exactly
one divisor, it is supported on the entries, and each such divisor has exactly one point. -/
theorem pointDivisor_clause (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I) :
    (∀ a : {a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k) //
        ((proj X (torusScheme k M) I).app (CommAlgCat.of k k) a).down = toUnit _ ≫ x},
      (∃! D, Torus.IsPointDivisor a.1 D) ∧
        ∀ D, Torus.IsPointDivisor a.1 D → D ∈ entryDivisors M x) ∧
    ∀ D ∈ entryDivisors M x,
      ∃! a : {a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k) //
          ((proj X (torusScheme k M) I).app (CommAlgCat.of k k) a).down = toUnit _ ≫ x},
        Torus.IsPointDivisor a.1 D := by
  refine ⟨fun a => ⟨(existsUnique_congr fun D => isPointDivisor_iff a.1 D).2
    (existsUnique_isTorusDivisor_point a.1), fun D hD => (proj_eq_iff a.1 x).1 a.2 ▸
      mem_entryDivisors_of_isTorusDivisor_point a.1 D ((isPointDivisor_iff a.1 D).1 hD)⟩,
    fun D hD => ?_⟩
  obtain ⟨b, hb, huniq⟩ := existsUnique_point_isTorusDivisor x D hD
  exact ⟨⟨b.1, (proj_eq_iff b.1 x).2 b.2⟩, (isPointDivisor_iff b.1 D).2 hb, fun a ha =>
    Subtype.ext (congrArg (fun c => c.1)
      (huniq ⟨a.1, (proj_eq_iff a.1 x).1 a.2⟩ ((isPointDivisor_iff a.1 D).1 ha)))⟩

end LanglandsSatake
