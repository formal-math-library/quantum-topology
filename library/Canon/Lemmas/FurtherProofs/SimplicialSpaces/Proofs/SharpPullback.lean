/-
Fibre products of sharp maps of simplicial sets are homotopy fibre products.
-/
import Canon.CobordismProgram.Descent.Proofs.Fibre
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting

/-!
# Fibre products of sharp maps

A sharp map extends to one of Kan complexes, which is replaced by a Kan fibration. The base changes
of both are weakly equivalent.

## Main results

* `CobordismProgram.Descent.IsSharp.isHomotopyPullback`: the fibre product of a sharp map and any
  map is their homotopy fibre product.
-/

universe u

open CategoryTheory Simplicial Limits HomotopicalAlgebra HigherCat
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex baseChange.map)
open CobordismSingularities.Pullback

namespace CobordismProgram.Descent

variable {R B P W X A : SSet.{u}}

/-- A sharp map and a Kan fibration replacing it have weakly equivalent base changes. -/
theorem IsSharp.isWeakEquivalence_map {q : R ⟶ B} (hq : IsSharp q) (b : A ⟶ B)
    {r : P ⟶ B} [Fibration r] (i : R ⟶ P) (h : i ≫ r = q) (hi : SSet.anodyneExtensions i) :
    IsWeakEquivalence (baseChange.map b i h) := by
  obtain ⟨Q, s, t, hst, hs, ht⟩ := exists_anodyne_fibration b
  have : Mono s := Canon.mono_of_anodyneExtensions hs
  refine ((isSharp_of_fibration r).isWeakEquivalence_reindex_of_anodyne s hst hs).of_comp_right ?_
  rw [show baseChange.map b i h ≫ reindex s hst r =
    reindex s hst q ≫ baseChange.map t i h from rfl]
  exact (hq.isWeakEquivalence_reindex_of_anodyne s hst hs).comp
    (isWeakEquivalence_map_of_anodyne t i h hi)

/-- **The fibre product of a sharp map and any map is their homotopy fibre product.** -/
theorem IsSharp.isHomotopyPullback {q : X ⟶ B} (hq : IsSharp q) {k : W ⟶ X} {t : W ⟶ A}
    {a : A ⟶ B} (h : IsPullback k t q a) : IsHomotopyPullback k t q a := by
  obtain ⟨K, R', j, k₀, q', w, hK, hq', hext⟩ := hq.exists_isExtension_kanComplex
  obtain ⟨P, i, r, hir, hi, hr⟩ := exists_anodyne_fibration q'
  obtain ⟨A', s, a', hsa, hs, ha'⟩ := exists_anodyne_fibration (a ≫ j)
  have : SSet.KanComplex P := kanComplex_of_fibration r
  have : SSet.KanComplex A' := kanComplex_of_fibration a'
  have : Mono s := Canon.mono_of_anodyneExtensions hs
  let φ : W ⟶ (baseChange.complex a q : SSet.{u}) := (isPullback a q).lift k t h.w
  have hφ : IsIso φ := inferInstanceAs (IsIso (h.isoIsPullback _ _ (isPullback a q)).hom)
  have hω : IsWeakEquivalence (φ ≫ pairMap k₀ j w a ≫ baseChange.map (a ≫ j) i hir ≫
      reindex s hsa r) :=
    (isWeakEquivalence_of_isIso φ).comp ((hext.pair a).comp
      ((hq'.isWeakEquivalence_map (a ≫ j) i hir hi).comp
        ((isSharp_of_fibration r).isWeakEquivalence_reindex_of_anodyne s hsa hs)))
  have hk : φ ≫ toSource a q = k := (isPullback a q).lift_fst _ _ _
  have ht : φ ≫ Descent.toBase a q = t := (isPullback a q).lift_snd _ _ _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence hω
    (hext.total.comp (IsWeakEquivalence.of_anodyneExtensions hi))
    (IsWeakEquivalence.of_anodyneExtensions hs) hext.base ?_ ?_ ?_ hsa.symm h.w
    (isPullback a' r).w).2 (isHomotopyPullback_of_isPullback_of_fibration_left (isPullback a' r))
  · rw [← hk]
    rfl
  · rw [← ht]
    rfl
  · rw [Category.assoc, hir, w]

end CobordismProgram.Descent
