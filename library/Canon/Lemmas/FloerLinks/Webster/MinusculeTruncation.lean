/-
Truncations of projective complexes when the homological dimension is finite.
-/
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.TruncGEHomology
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Projective complexes cut to finite length

In an abelian category in which the homological dimension is at most `d`, read through an exact
functor that preserves and reflects projective objects, a complex of projectives without
cohomology below the degree `a` is quasi-isomorphic to its canonical truncation above `a - d`,
which again consists of projectives.

## Main results

* `FloerLinks.Webster.projective_opcycles`, `projective_truncGE_X`
* `FloerLinks.Webster.quasiIso_πTruncGE_of_exactAt`
-/

universe v u v' u'

open CategoryTheory Limits

namespace FloerLinks.Webster

variable {C : Type u} [Category.{v} C] [Abelian C] (R : CochainComplex C ℤ)

/-- Where a complex is exact, its opcycles sit in a short exact sequence with those of the next
degree. -/
theorem shortExact_opcycles (i j : ℤ) (hij : i + 1 = j) (h : R.ExactAt i) :
    (ShortComplex.mk (R.fromOpcycles i j) (R.pOpcycles j) (by
      rw [← cancel_epi (R.pOpcycles i), HomologicalComplex.p_fromOpcycles_assoc,
        HomologicalComplex.d_pOpcycles, comp_zero])).ShortExact := by
  have hnext : (ComplexShape.up ℤ).next i = j := by simp [hij]
  have hprev : (ComplexShape.up ℤ).prev j = i := by simp [← hij]
  have hmono : Mono (R.fromOpcycles i j) := by
    subst hnext
    exact ShortComplex.Exact.mono_fromOpcycles h
  have hd : ShortComplex.Exact (ShortComplex.mk (R.d i j) (R.pOpcycles j) (R.d_pOpcycles i j)) :=
    ShortComplex.exact_of_g_is_cokernel _ (R.opcyclesIsCokernel i j hprev)
  refine { exact := ?_, mono_f := hmono, epi_g := inferInstance }
  let S₁ := ShortComplex.mk (R.d i j) (R.pOpcycles j) (R.d_pOpcycles i j)
  let S₂ := ShortComplex.mk (R.fromOpcycles i j) (R.pOpcycles j) (by
    rw [← cancel_epi (R.pOpcycles i), HomologicalComplex.p_fromOpcycles_assoc,
      HomologicalComplex.d_pOpcycles, comp_zero])
  let φ : S₁ ⟶ S₂ := { τ₁ := R.pOpcycles i, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 hd

variable {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Going down along a part without cohomology, the homological dimension of the opcycles
drops by one at each step. -/
theorem hasProjectiveDimensionLT_opcycles {a : ℤ} {d : ℕ}
    (hex : ∀ i, i < a → R.ExactAt i) (hproj : ∀ i, Projective (F.obj (R.X i)))
    (hdim : ∀ X : C, HasProjectiveDimensionLT (F.obj X) (d + 1)) :
    ∀ (n : ℕ), n ≤ d → HasProjectiveDimensionLT (F.obj (R.opcycles (a - n))) (d + 1 - n) := by
  intro n
  induction n with
  | zero => exact fun _ => hdim _
  | succ n ih =>
    intro hn
    have h3 : HasProjectiveDimensionLT (F.obj (R.opcycles (a - n))) (d - n + 1) := by
      rw [← show d + 1 - n = d - n + 1 by omega]
      exact ih (by omega)
    have hS := (shortExact_opcycles R (a - (n + 1 : ℕ)) (a - n) (by omega)
      (hex _ (by omega))).map_of_exact F
    have := hproj (a - n)
    have h2 : HasProjectiveDimensionLT (F.obj (R.X (a - n))) (d - n) :=
      hasProjectiveDimensionLT_of_ge _ 1 _ (by omega)
    rw [show d + 1 - (n + 1) = d - n by omega]
    exact hS.hasProjectiveDimensionLT_X₁ (d - n) h2 h3

/-- The opcycles `d` steps below the lowest cohomology are projective. -/
theorem projective_opcycles {a : ℤ} {d : ℕ}
    (hex : ∀ i, i < a → R.ExactAt i) (hproj : ∀ i, Projective (F.obj (R.X i)))
    (hdim : ∀ X : C, HasProjectiveDimensionLT (F.obj X) (d + 1))
    (hrefl : ∀ X : C, Projective (F.obj X) → Projective X) :
    Projective (R.opcycles (a - d)) := by
  have h : HasProjectiveDimensionLT (F.obj (R.opcycles (a - d))) 1 := by
    rw [show 1 = d + 1 - d by omega]
    exact hasProjectiveDimensionLT_opcycles R F hex hproj hdim d le_rfl
  exact hrefl _ (projective_iff_hasProjectiveDimensionLT_one.2 h)

/-- The truncation above `m` of a complex of projectives with projective opcycles at `m` consists
of projectives. -/
theorem projective_truncGE_X {m : ℤ} (hproj : ∀ i, Projective (R.X i))
    (hm : Projective (R.opcycles m)) (i : ℤ) : Projective ((R.truncGE m).X i) := by
  rcases lt_trichotomy i m with hi | hi | hi
  · exact (CochainComplex.isZero_of_isStrictlyGE (R.truncGE m) m i hi).projective
  · subst hi
    exact Projective.of_iso (R.truncGEXIsoOpcycles i).symm hm
  · exact Projective.of_iso (R.truncGEXIso m i hi).symm (hproj i)

/-- A complex without cohomology below `m` maps quasi-isomorphically to its truncation above
`m`. -/
theorem quasiIso_πTruncGE_of_exactAt {m : ℤ} (hex : ∀ i, i < m → R.ExactAt i) :
    QuasiIso (R.πTruncGE m) := by
  refine ⟨fun i => ?_⟩
  rcases lt_or_ge i m with hi | hi
  · rw [quasiIsoAt_iff_exactAt _ _ (hex i hi)]
    exact CochainComplex.exactAt_of_isGE (R.truncGE m) m i hi
  · exact R.quasiIsoAt_πTruncGE m i hi

end FloerLinks.Webster
