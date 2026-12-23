import Canon.Lemmas.LanglandsTheory.Grassmannian.PerverseSuspension
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.PerverseStructure
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PerverseDegree
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts

/-!
# The degree in which the structure crystal is perverse

For the trivial group the Grassmannian of `n + 1` points of a curve is a gerbe on the power of the
curve, so it has charts of dimension `n + 1`, and the structure crystal is perverse there in degree
`-(n + 1)` alone.

## Main results

* `LanglandsStatement.exists_chart_grassmannianGerbe`: a chart of dimension `n + 1`.
* `LanglandsStatement.isPerverse_grassmannianGerbe_iff`: the degree of a perverse crystal.
* `LanglandsStatement.isPerverse_iff_of_isShift_freeSheaf`,
  `LanglandsStatement.exists_isShift_isPerverse_iff`,
  `LanglandsStatement.isPerverse_freeSheaf_grassmannianGerbe_iff`: the structure crystal and its
  shifts.
-/

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry

namespace LanglandsStatement

open DerivedGeometry MainEquivalence.PerverseExamples

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {n : ℕ}
  (x : testScheme (CommAlgCat.of k k) ⟶ X)

include x

/-- For the trivial group the Grassmannian of `n + 1` points has a chart of dimension `n + 1`, as
the power of the curve has. -/
theorem exists_chart_grassmannianGerbe :
    ∃ y, IsSmoothQuasiFiniteChart (grassmannianGerbe k k X n) (n + 1) y := by
  let Y := grassmannianGerbe k k X n
  obtain ⟨a, f, hf, ha⟩ := TrivialGroupChain.exists_etaleCover_grassmannianGerbe (X := X) (n := n)
    (isUnit_iff_ne_zero.2 (two_ne_zero (α := k)))
  let b : Y.obj := ⟨TrivialGroupChain.grassmannianPoint fun _ => x,
    TrivialGroupChain.hasBaseChanges_grassmannianPoint _⟩
  obtain ⟨c, i, j, -, -, hs⟩ := ha b
  have hk : Nontrivial (Y.p.obj b) := inferInstanceAs (Nontrivial k)
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Y.p.obj b)) := inferInstance
  obtain ⟨r, -⟩ := hs q
  have : Nontrivial (Y.p.obj c) := r.nontrivial
  have : Nontrivial (Y.p.obj a) := (Y.p.map i).hom.toRingHom.domain_nontrivial
  exact exists_chart_of_isEtaleCover hf ha

variable {l m : ℤ} {N : (Prestack.QCoh (grassmannianGerbe k k X n).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **The degree of a perverse crystal**: a crystal with homology in one degree alone is perverse
exactly if that degree is `-(n + 1)`. -/
theorem isPerverse_grassmannianGerbe_iff
    (hv : ∀ {d y}, IsSmoothQuasiFiniteChart _ d y → ∀ i, ValueVanishes _ N y i ↔ i ≠ l) :
    IsPerverse (grassmannianGerbe k k X n) N ↔ l = -(n + 1 : ℤ) := by
  refine ⟨fun hp => ?_, fun hl => isPerverse_grassmannianGerbe hl fun d y hy i => (hv hy i).2⟩
  obtain ⟨y, hy⟩ := exists_chart_grassmannianGerbe (n := n) x
  have hl : l ≤ -(n + 1 : ℤ) := by
    by_contra h
    exact (hv hy l).1 (hp.2 _ y hy l (by change -((n + 1 : ℕ) : ℤ) < l; push_cast; omega)) rfl
  by_contra hne
  have hst := (SheafSuspensions.qcoh_stable_colimits (grassmannianGerbe k k X n).deRham).1
  have := hst.quasicategory
  obtain ⟨G, hG⟩ := InfinityCat.exists_isSuspension hst N
  have hGc : G ∈ perverseCoconnective (grassmannianGerbe k k X n) := fun d z hz i hi => by
    have hd := LanglandsTheory.Grassmannian.dimension_le_of_chart hz
    have hi : -(d : ℤ) < i := hi
    have := (valueVanishes_iff_of_isSuspension hG z (i - 1)).2 ((hv hz (i - 1)).2 (by omega))
    rwa [sub_add_cancel] at this
  exact (hv hy l).1 (LanglandsTheory.Grassmannian.valueVanishes_of_isZero (InfinityCat.isZero_hoObj
    (LanglandsTheory.Grassmannian.isZeroVertex_of_isPerverse_of_isSuspension hp hG hGc)) y l) rfl

/-- **The shift of `O[l]` by `m` is perverse exactly for `l + m = -(n + 1)`.** -/
theorem isPerverse_iff_of_isShift_freeSheaf
    (hN : InfinityCat.IsShift _ m (Prestack.freeSheaf _ l) N) :
    IsPerverse (grassmannianGerbe k k X n) N ↔ l + m = -(n + 1 : ℤ) := by
  refine isPerverse_grassmannianGerbe_iff x fun {d y} hy i => ?_
  have := hy.1.isDomain
  rw [valueVanishes_iff_of_isShift hN]
  exact (Prestack.homologyVanishes_freeSheaf_iff _ l hy.1.discrete _).trans (by omega)

/-- **Some shift of `O[l]` by `m` is perverse exactly for `l + m = -(n + 1)`.** -/
theorem exists_isShift_isPerverse_iff :
    (∃ N, InfinityCat.IsShift _ m (Prestack.freeSheaf _ l) N ∧
      IsPerverse (grassmannianGerbe k k X n) N) ↔ l + m = -(n + 1 : ℤ) := by
  refine ⟨fun ⟨N, hN, h⟩ => (isPerverse_iff_of_isShift_freeSheaf x hN).1 h, fun h => ?_⟩
  obtain ⟨N, hN⟩ := SatakeTheory.DerivedFoundations.exists_isShift
    (SheafSuspensions.qcoh_stable_colimits (grassmannianGerbe k k X n).deRham).1 m
    (Prestack.freeSheaf _ l)
  have hN := (hN N).2 ⟨Iso.refl _⟩
  exact ⟨N, hN, (isPerverse_iff_of_isShift_freeSheaf x hN).2 h⟩

/-- **The crystal `O[l]` is perverse exactly for `l = -(n + 1)`.** -/
theorem isPerverse_freeSheaf_grassmannianGerbe_iff :
    IsPerverse (grassmannianGerbe k k X n) (Prestack.freeSheaf _ l) ↔ l = -(n + 1 : ℤ) := by
  rw [isPerverse_iff_of_isShift_freeSheaf x (m := 0) ⟨Iso.refl _⟩, add_zero]

end LanglandsStatement
