/-
Homology classes of the associated graded complex of a filtered chain complex.
-/
import Canon.Algebra.Homology.SpectralSequence.Filtered.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Homology of the pieces of a filtered chain complex in the simplest cases

For a filtration `F` of a chain complex `A` of modules:

* `ChainComplex.Filtration.subsingleton_homology_subcomplex`: `H_n(F_pA) = 0` when
  `(F_pA)_n = 0`;
* `ChainComplex.Filtration.subsingleton_gr_of_eq`: `(E⁰_pA)_n = 0` when
  `(F_{p-1}A)_n = (F_pA)_n`;
* `ChainComplex.Filtration.grHomologyIso`: `H_n(E⁰_pA) ≅ (E⁰_pA)_n` when `E⁰_pA` vanishes in
  the degrees `n + 1` and `n - 1`;
* `ChainComplex.Filtration.exists_gr_homology_add_self_ne_zero`: in that case a chain of
  `(F_pA)_n` whose double is not in `(F_{p-1}A)_n` gives a class `x ∈ H_n(E⁰_pA)` with
  `x + x ≠ 0`.
-/

universe v u

open CategoryTheory

noncomputable section

namespace ChainComplex.Filtration

variable {R : Type u} [Ring R] {A : ChainComplex (ModuleCat.{v} R) ℤ} (F : A.Filtration)

/-- `H_n(F_pA) = 0` when `(F_pA)_n = 0`. -/
theorem subsingleton_homology_subcomplex {p n : ℤ} (h : F.piece p n = ⊥) :
    Subsingleton ((F.subcomplex p).homology n) := by
  have key : ∀ x : F.piece p n, x = 0 := fun x =>
    Subtype.ext ((Submodule.mem_bot R).1 (by rw [← h]; exact x.2))
  have hs : Subsingleton ((F.subcomplex p).X n) := ⟨fun x y => (key x).trans (key y).symm⟩
  exact ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂
    ((F.subcomplex p).sc n)
    (show Limits.IsZero ((F.subcomplex p).X n) from ModuleCat.isZero_of_subsingleton _))

/-- `(E⁰_pA)_n = 0` when `(F_{p-1}A)_n = (F_pA)_n`. -/
theorem subsingleton_gr_of_eq {p n : ℤ} (h : F.piece (p - 1) n = F.piece p n) :
    Subsingleton ((F.gr p).X n) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ => ?_)
  rw [Submodule.mem_comap, h]
  exact x.2

/-- `H_n(E⁰_pA) ≅ (E⁰_pA)_n` when `E⁰_pA` vanishes in the degrees `n + 1` and `n - 1`. -/
def grHomologyIso (p n : ℤ) [Subsingleton ((F.gr p).X (n + 1))]
    [Subsingleton ((F.gr p).X (n - 1))] : (F.gr p).homology n ≅ (F.gr p).X n :=
  ((F.gr p).isoHomologyπ (n + 1) n (by simp)
      (ModuleCat.hom_ext (LinearMap.ext fun y => by
        rw [Subsingleton.elim y 0, map_zero, map_zero]))).symm ≪≫
    (F.gr p).iCyclesIso n (n - 1) (by simp)
      (ModuleCat.hom_ext (LinearMap.ext fun y => Subsingleton.elim _ _))

/-- When `E⁰_pA` vanishes in the degrees `n + 1` and `n - 1`, a chain `y` of `(F_pA)_n` whose
double is not in `(F_{p-1}A)_n` gives a class `x ∈ H_n(E⁰_pA)` with `x + x ≠ 0`. -/
theorem exists_gr_homology_add_self_ne_zero (p n : ℤ) [Subsingleton ((F.gr p).X (n + 1))]
    [Subsingleton ((F.gr p).X (n - 1))] (y : F.piece p n)
    (hy : (y : A.X n) + y ∉ F.piece (p - 1) n) :
    ∃ x : (F.gr p).homology n, x + x ≠ 0 := by
  refine ⟨(F.grHomologyIso p n).inv.hom (Submodule.Quotient.mk y), fun h => hy ?_⟩
  have h1 : (F.grHomologyIso p n).hom.hom ((F.grHomologyIso p n).inv.hom
      (Submodule.Quotient.mk y)) = Submodule.Quotient.mk y :=
    (F.grHomologyIso p n).inv_hom_id_apply _
  have h2 := congrArg (F.grHomologyIso p n).hom.hom h
  rw [map_add, h1, map_zero] at h2
  have h3 : (Submodule.Quotient.mk (y + y) :
      F.piece p n ⧸ (F.piece (p - 1) n).comap (F.piece p n).subtype) = 0 := h2
  have h4 : y + y ∈ (F.piece (p - 1) n).comap (F.piece p n).subtype :=
    (Submodule.Quotient.mk_eq_zero _).1 h3
  exact h4

end ChainComplex.Filtration
