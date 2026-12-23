/-
The empty web has dual families.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.DualFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyFoam

/-!
# The empty brick web

The empty web has one colouring, of degree zero, and the empty foam pairs to one with itself.

* `GlFoam.hasDualFamilies_empty`, `GlFoam.Brick.hasDualFamilies_web_zero`: its families.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open Witness

/-- The empty web is evaluated to `1`. -/
theorem moyEvaluation_empty (N : ℕ) : PlaneWeb.empty.moyEvaluation N = 1 := by
  classical
  have : IsEmpty (Fin PlaneWeb.empty.numEdges) := Fin.isEmpty
  have h : ∀ c : Fin PlaneWeb.empty.numEdges → Finset (Fin N), PlaneWeb.empty.IsColouring c :=
    fun c => ⟨fun e => e.elim0, fun e => e.elim0, fun e => e.elim0, fun p i =>
      ⟨fun ⟨e, _⟩ => e.elim0, fun ⟨e, _⟩ => e.elim0⟩⟩
  rw [PlaneWeb.moyEvaluation, PlaneWeb.colourings, Finset.filter_true_of_mem fun c _ => h c]
  simp [PlaneWeb.colouringDegree, PlaneWeb.bichromeRotation, LaurentPolynomial.T_zero]

/-- The empty foam pairs to `1` with itself. -/
theorem polynomialValue_emptyBetween_stack (N : ℕ) (k : Type) [CommRing k] :
    (emptyBetween.stack emptyBetween).toDecoratedFoam.polynomialValue N k = 1 := by
  refine Subtype.ext ?_
  show MvPolynomial.map (Int.castRingHom k) (DecoratedFoam.integralValue _ N).1 = 1
  rw [DecoratedFoam.integralValue_eq _ N (FoamBetween.isClosed_stack emptyBetween emptyBetween) 1
    ((map_one (algebraMap (MvPolynomial (Fin N) ℤ) _)).trans
      (evaluation_of_numTriangles_eq_zero _ rfl N).symm)]
  exact map_one _

/-- The empty foam has degree `0`. -/
theorem degree_emptyBetween (N : ℕ) : emptyBetween.toDecoratedFoam.degree N = 0 := by
  have : IsEmpty (Triangulation.Facet emptyBetween.vertex) := ⟨by rintro ⟨t⟩; exact t.elim0⟩
  have : IsEmpty (Fin emptyBetween.numTriangles) := ⟨fun t => t.elim0⟩
  simp [DecoratedFoam.degree, Foam.degree, Triangulation.points, finsum_of_isEmpty,
    Finset.univ_eq_empty]

/-- **The empty web has dual families**: the empty foam, both ways. -/
theorem hasDualFamilies_empty (N : ℕ) : HasDualFamilies N PlaneWeb.empty := by
  have hmem : Finsupp.single emptyBetween (1 : SymPoly N ℚ) ∈
      foamSpanPart N PlaneWeb.empty PlaneWeb.empty 0 :=
    Submodule.subset_span ⟨1, 0, emptyBetween, MvPolynomial.isHomogeneous_one _ _,
      by rintro ⟨t⟩; exact t.elim0, by simp [degree_emptyBetween], rfl⟩
  refine ⟨1, fun _ => 0, fun _ => Finsupp.single emptyBetween 1,
    fun _ => Finsupp.single emptyBetween 1, fun _ => hmem, fun _ => by simpa using hmem, ?_, ?_⟩
  · simp [foamPairing, polynomialValue_emptyBetween_stack]
  · simp [moyEvaluation_empty, LaurentPolynomial.T_zero]

namespace Brick

/-- The web of the height zero has dual families. -/
theorem hasDualFamilies_web_zero (N : ℕ) : HasDualFamilies N (web 0) :=
  web_zero ▸ hasDualFamilies_empty N

end Brick

end GlFoam
