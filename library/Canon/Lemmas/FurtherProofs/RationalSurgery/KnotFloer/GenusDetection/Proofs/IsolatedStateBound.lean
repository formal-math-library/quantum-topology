/-
An isolated generator whose level is bounded below by the genus detects the genus.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.IsolatedStateGrid
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.LevelBound
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.SignedLevels

/-!
# An isolated generator at the genus

Let `-n` be levels on the generators of a doubly pointed diagram of a knot in the three-sphere,
normalised at an isolated generator by `n x₀ = 0`.  The signed count of the generators by powers
`t ^ (c - n x)`, with `c` the absolute level of `x₀`, is symmetric in `t`, and hat grid homology
is not zero at `c`, so `c` is at most the genus.  If the symmetry forces `c` to be at least the
genus, the grid homology at the genus is not zero.

## Main results

* `FloerAnalysis.Grid.sum_negOnePow_mul_zpow_level`: the symmetry of a hat complex of a knot.
* `FloerAnalysis.Grid.nontrivial_gridHomology_genus_of_isolated`: detection of the genus.
-/

open Set HeegaardFloer GridConcordance
open HeegaardFloer.ClassMaslov (cornerSign)
open Grid (Diagram)
open Metric (sphere)
open scoped Manifold ContDiff DirectSum LaurentPolynomial

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis _root_.FloerAnalysis.Grid
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The signed count of the generators of a hat complex of a knot by powers of their levels is
symmetric. -/
theorem sum_negOnePow_mul_zpow_level {C : GridConcordance.FilteredComplex} [Fintype C.Generator]
    (h : IsHatKnotComplex K C) {t : ℚ} (ht : t ≠ 0) :
    (∑ g, ((C.maslov g).negOnePow : ℚ) * t ^ C.level g) =
      ∑ g, ((C.maslov g).negOnePow : ℚ) * t ^ (-C.level g) := by
  obtain ⟨-, hinv, -⟩ := h.isNormalizedAlexanderPolynomial
  have h' := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 t ht)) hinv
  simp only [FilteredComplex.eulerCharacteristic, finsum_eq_sum_of_fintype, zsmul_eq_mul, map_sum,
    map_mul, map_intCast, LaurentPolynomial.invert_T, LaurentPolynomial.eval₂_T,
    Units.val_zpow_eq_zpow_val, Units.val_mk0] at h'
  exact h'.symm

/-- **An isolated generator whose level is at least the genus detects the genus**: hat grid
homology over the field with two elements is not zero at the genus. -/
theorem nontrivial_gridHomology_genus_of_isolated (D : PointedDiagram)
    (hk : D.k = 1) (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (A : AnalyticData D)
    (x₀ : D.Generator)
    (hout : ∀ (y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x₀ : SymmetricProductSpace D.Surface D.d) y)
      (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      (∀ m, f (D.w m) = 0) → ¬ ∀ m, f (z m) = 0)
    (hin : ∀ (x : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) x₀)
      (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      (∀ m, f (D.w m) = 0) → ¬ ∀ m, f (z m) = 0)
    [Fintype D.Generator] {σ τ : D.Generator → Fin D.d → Circle}
    {ρ : D.Generator → Equiv.Perm (Fin D.d)}
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (τ x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x)
    (n : D.Generator → ℤ) (hn : D.IsLevel (Set.finite_range z).toFinset fun x => -n x)
    (hn₀ : n x₀ = 0)
    (hbound : ∀ c : ℤ,
      IsUnit (∑ x, (cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ)) →
      (∀ t : ℚ, t ≠ 0 →
        ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) * t ^ (c - n x) =
          ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) * t ^ (-(c - n x))) →
      (Knot.genus K : ℤ) ≤ c)
    {l : ℕ} (G : Diagram l) (hG : G.Presents K) (i : Fin l) :
    Nontrivial (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d
      fun _ => ((Knot.genus K : ℤ) : ℚ)) := by
  obtain ⟨C, e, hC, hM, hL, hmem⟩ := exists_isHatKnotComplex_of_isolated D hk z hK A x₀ hout hin
  have := Fintype.ofFinite C.Generator
  have hj := BP.classesJoin_of_isKnotDiagramOf K hK
  set c := C.level (e.symm x₀)
  have hdiff : ∀ x, C.level (e.symm x) = c - n x := fun x => by
    obtain ⟨φ, m₀, m, -, hm₀, hm, -⟩ := hj x₀ x
    have h : c - C.level (e.symm x) = -n x₀ - -n x :=
      (hL x₀ x φ m₀ m hm₀ hm).trans (hn x₀ x φ m₀ m hm₀ hm).symm
    linarith
  obtain ⟨ε, hε⟩ := exists_negOnePow_maslov_eq_cornerSign hj e hM
  have hsign : ∀ x, ((C.maslov (e.symm x)).negOnePow : ℚ) =
      ((ε : ℤ) : ℚ) * ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) := fun x => by
    rw [hε x _ _ _ (hσ x) (hρ x)]
    simp
  have hgenus : (Knot.genus K : ℤ) ≤ c := by
    refine hbound c (sum_cornerSign_mul_level_eq hC hj e hM hσ hρ x₀ n fun x => ?_).1 fun t ht => ?_
    · rw [hdiff x]
      ring
    · have h := sum_negOnePow_mul_zpow_level hC ht
      rw [← e.symm.sum_comp, ← e.symm.sum_comp] at h
      simp only [hsign, hdiff, mul_assoc, ← Finset.mul_sum] at h
      exact mul_left_cancel₀ (by exact_mod_cast ε.ne_zero) h
  obtain ⟨d, hd⟩ := (mem_levelSupport_iff_gridHomology hC hG i c).1 hmem
  have hle : c ≤ (Knot.genus K : ℤ) := le_genus_of_mem_levelSupport hC hmem
  rw [le_antisymm hgenus hle]
  exact (DirectSum.of_injective
    (β := fun d : ℤ => G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (c : ℚ)) d).nontrivial

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid

end
