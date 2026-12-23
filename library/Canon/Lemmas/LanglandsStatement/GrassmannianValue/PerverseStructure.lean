import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.ChartDimension
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Components
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.CoveredPerverse

/-!
# The structure crystal on the Grassmannian of the trivial group is perverse

For the trivial group the Grassmannian of `n + 1` points of a curve is a gerbe on the power of the
curve.  So the structure crystal is perverse there after the shift by the number of points.

## Main results

* `LanglandsStatement.isPerverse_grassmannianGerbe`: crystals with homology in degree `-(n + 1)`
  alone at the charts.
* `LanglandsStatement.isPerverse_freeSheaf_grassmannianGerbe`: the structure crystal.
-/

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {n : ℕ}
  {l : ℤ} (hl : l = -(n + 1 : ℤ))

include hl

/-- **For the trivial group a crystal with homology in degree `-(n + 1)` alone is perverse** on the
Grassmannian of `n + 1` points. -/
theorem isPerverse_grassmannianGerbe
    {N : (Prestack.QCoh (grassmannianGerbe k k X n).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ d y, IsSmoothQuasiFiniteChart _ d y → ∀ m ≠ l, ValueVanishes _ N y m) :
    IsPerverse (grassmannianGerbe k k X n) N := by
  obtain ⟨a, f, hf, ha⟩ := TrivialGroupChain.exists_etaleCover_grassmannianGerbe (X := X) (n := n)
    (isUnit_iff_ne_zero.2 (two_ne_zero (α := k)))
  refine isPerverse_of_isEtaleCover hf ha (fun d y hy m hm => h d y hy m ?_) fun y hy m hm =>
    h _ y hy m (by push_cast at hm; omega)
  have := LanglandsTheory.Grassmannian.dimension_le_of_chart hy
  have hm : -(d : ℤ) < m := hm
  omega

/-- **The crystal `O[-(n + 1)]` is perverse.** -/
theorem isPerverse_freeSheaf_grassmannianGerbe :
    IsPerverse (grassmannianGerbe k k X n) (Prestack.freeSheaf _ l) :=
  isPerverse_grassmannianGerbe hl fun _ _ hy m hm =>
    have := hy.1.isDomain
    (Prestack.homologyVanishes_freeSheaf_iff _ l hy.1.discrete m).2 hm

end LanglandsStatement
