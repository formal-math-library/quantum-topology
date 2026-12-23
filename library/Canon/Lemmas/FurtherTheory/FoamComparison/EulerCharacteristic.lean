/-
The Euler characteristic of the homology of a complex of vector spaces.
-/
import Canon.Lemmas.FoamCategories.Complexes.StateSplitting
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Euler characteristic of homology

Mathlib defines the Euler characteristic of a graded space, and those of a complex and of its
homology.  For a complex of finite-dimensional spaces, almost all of them zero, the last two agree;
for a complex that is split into summands both are the signed sum of the dimensions of these.

* `FurtherTheory.FoamComparison.homologyEulerChar_eq_eulerChar`: **Euler–Poincaré**.
* `FurtherTheory.FoamComparison.homologyEulerChar_of_splitting`: the signed sum over the summands.
* `FurtherTheory.FoamComparison.eulerChar_shift`: the Euler characteristic of a shifted space.
-/

open CategoryTheory MatrixFactorization

universe u v w

namespace FurtherTheory.FoamComparison

variable {k : Type u} [Field k]

/-- The dimension of a space is that of its homology and the ranks of the maps to and from it. -/
theorem finrank_homology_add (S : ShortComplex (ModuleCat.{v} k)) [FiniteDimensional k S.X₁]
    [FiniteDimensional k S.X₂] :
    Module.finrank k S.homology + Module.finrank k (LinearMap.range S.f.hom) +
      Module.finrank k (LinearMap.range S.g.hom) = Module.finrank k S.X₂ := by
  have h₂ := Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  have h₃ := LinearMap.finrank_range_add_finrank_ker S.moduleCatToCycles
  have h₄ := LinearMap.finrank_range_add_finrank_ker S.f.hom
  have h₅ := LinearMap.finrank_range_add_finrank_ker S.g.hom
  have h₆ : LinearMap.ker S.moduleCatToCycles = LinearMap.ker S.f.hom :=
    LinearMap.ker_codRestrict _ _ _
  rw [h₆] at h₃
  rw [S.moduleCatHomologyIso.toLinearEquiv.finrank_eq]
  change Module.finrank k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) + _ + _ = _
  omega

/-- **Euler–Poincaré.**  A complex of finite-dimensional spaces, almost all of them zero, has the
Euler characteristic of its homology. -/
theorem homologyEulerChar_eq_eulerChar (M : CochainComplex (ModuleCat.{v} k) ℤ)
    (hf : ∀ i, FiniteDimensional k (M.X i)) (hM : (GradedObject.finrankSupport M.X).Finite) :
    M.homologyEulerChar = M.eulerChar := by
  let r : ℤ → ℤ → ℤ := fun a b => Module.finrank k (LinearMap.range (M.d a b).hom)
  have hH : ∀ i, (Module.finrank k (M.X i) : ℤ) =
      Module.finrank k (M.homology i) + r (i - 1) (i - 1 + 1) + r i (i + 1) := fun i => by
    have e := (M.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)).toLinearEquiv.finrank_eq
    have : FiniteDimensional k (M.sc' (i - 1) i (i + 1)).X₁ := hf _
    have : FiniteDimensional k (M.sc' (i - 1) i (i + 1)).X₂ := hf _
    have h := finrank_homology_add (M.sc' (i - 1) i (i + 1))
    rw [e, sub_add_cancel]
    exact (congrArg Nat.cast h.symm).trans (by push_cast; rfl)
  have hpos : ∀ a b, 0 ≤ r a b := fun _ _ => Nat.cast_nonneg _
  let a : ℤ → ℤ := fun i => (i.negOnePow : ℤ) * r i (i + 1)
  have ha : (Function.support a).Finite := hM.subset fun i hi h0 => hi <| by
    have h := hH i
    have h1 := hpos (i - 1) (i - 1 + 1)
    have h2 := hpos i (i + 1)
    have h3 : r i (i + 1) = 0 := by
      rw [show Module.finrank k (M.X i) = 0 from h0] at h
      omega
    simp only [a, h3, mul_zero]
  have hh : (Function.support fun i : ℤ =>
      (i.negOnePow : ℤ) * (Module.finrank k (M.homology i) : ℤ)).Finite :=
    hM.subset fun i hi h0 => hi <| by
      have h := hH i
      have h1 := hpos (i - 1) (i - 1 + 1)
      have h2 := hpos i (i + 1)
      have h3 : (Module.finrank k (M.homology i) : ℤ) = 0 := by
        rw [show Module.finrank k (M.X i) = 0 from h0] at h
        omega
      simp only [h3, mul_zero]
  have key : ∀ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (M.X i) : ℤ) =
      (i.negOnePow : ℤ) * (Module.finrank k (M.homology i) : ℤ) + (a i - a (i - 1)) := fun i => by
    have hs : ((i - 1).negOnePow : ℤ) = -(i.negOnePow : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg]
    simp only [a, hs]
    rw [hH]
    ring
  have ha' : (Function.support fun i => a (i - 1)).Finite :=
    ha.preimage (f := fun i => i - 1) fun x _ y _ h => by simpa using h
  refine Eq.symm ((finsum_congr key).trans ?_)
  rw [finsum_add_distrib hh ((ha.union ha').subset (Function.support_sub _ _)),
    finsum_sub_distrib ha ha', show ∑ᶠ i, a (i - 1) = ∑ᶠ i, a i from
      finsum_comp_equiv (Equiv.subRight (1 : ℤ)), sub_self, add_zero]
  rfl

/-- The Euler characteristic of the homology of a complex that is split into finite-dimensional
summands is the signed sum of their dimensions. -/
theorem homologyEulerChar_of_splitting {M : CochainComplex (ModuleCat.{v} k) ℤ} {T : Type}
    [Fintype T] (A : Splitting M T) (hA : ∀ t, FiniteDimensional k (A.obj t)) :
    M.homologyEulerChar =
      ∑ t, ((A.deg t).negOnePow : ℤ) * (Module.finrank k (A.obj t) : ℤ) := by
  classical
  let e : ∀ i, M.X i ≃ₗ[k] ∀ t, PLift (A.deg t = i) → A.obj t := A.piEquiv
    (fun i t h => by
      have : Unique (PLift (A.deg t = i)) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
      exact (LinearEquiv.funUnique (PLift (A.deg t = i)) k (A.obj t)).symm)
    (fun i t h => by
      have : IsEmpty (PLift (A.deg t = i)) := ⟨fun x => h x.down⟩
      infer_instance)
  have hd : ∀ i, (Module.finrank k (M.X i) : ℤ) =
      ∑ t, if i = A.deg t then (Module.finrank k (A.obj t) : ℤ) else 0 := fun i => by
    rw [(e i).finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · have : Unique (PLift (A.deg t = i)) := ⟨⟨⟨h.symm⟩⟩, fun _ => rfl⟩
      rw [(LinearEquiv.funUnique (PLift (A.deg t = i)) k (A.obj t)).finrank_eq]
    · have : IsEmpty (PLift (A.deg t = i)) := ⟨fun x => h x.down.symm⟩
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have hfin : (GradedObject.finrankSupport M.X).Finite :=
    (Set.finite_range A.deg).subset fun i hi => by
      by_contra h
      exact hi (Nat.cast_injective (R := ℤ) ((hd i).trans (Finset.sum_eq_zero fun t _ =>
        if_neg fun ht => h ⟨t, ht.symm⟩)))
  have hs : ∀ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (M.X i) : ℤ) =
      ∑ t, if i = A.deg t then ((A.deg t).negOnePow : ℤ) * (Module.finrank k (A.obj t) : ℤ)
        else 0 := fun i => by
    rw [hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  rw [homologyEulerChar_eq_eulerChar M (fun i => (e i).symm.finiteDimensional) hfin]
  refine (finsum_congr hs).trans ((finsum_sum_comm Finset.univ (fun (i : ℤ) t =>
    if i = A.deg t then ((A.deg t).negOnePow : ℤ) * (Module.finrank k (A.obj t) : ℤ) else 0)
      fun t _ => (Set.finite_singleton (A.deg t)).subset fun i hi =>
        by_contra fun h => hi (if_neg h)).trans ?_)
  exact Finset.sum_congr rfl fun t _ => (finsum_eq_single _ (A.deg t) fun i hi => if_neg hi).trans
    (if_pos rfl)

/-- A graded space that is another one in degrees moved by `a` has its Euler characteristic, up to
the sign of `a`. -/
theorem eulerChar_shift {X : ℤ → ModuleCat.{v} k} {Y : ℤ → ModuleCat.{w} k} (a : ℤ)
    (h : ∀ i, Nonempty (X i ≃ₗ[k] Y (i + a))) :
    GradedObject.eulerChar (ComplexShape.up ℤ) Y =
      (a.negOnePow : ℤ) * GradedObject.eulerChar (ComplexShape.up ℤ) X := by
  have hs : ∀ i : ℤ, ((i + a).negOnePow : ℤ) * (Module.finrank k (Y (i + a)) : ℤ) =
      (a.negOnePow : ℤ) * ((i.negOnePow : ℤ) * (Module.finrank k (X i) : ℤ)) := fun i => by
    rw [(h i).some.finrank_eq, Int.negOnePow_add]
    push_cast
    ring
  exact (finsum_comp_equiv (Equiv.addRight a)).symm.trans ((finsum_congr hs).trans
    (smul_finsum (a.negOnePow : ℤ) _).symm)

end FurtherTheory.FoamComparison
