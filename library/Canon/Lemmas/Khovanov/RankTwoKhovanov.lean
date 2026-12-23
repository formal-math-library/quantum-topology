/-
Khovanov homology as the homology of the rank two complex at h = t = 0.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.RankTwoHomology
import Canon.Lemmas.Khovanov.Incidence
import Mathlib.Algebra.DirectSum.Module

/-!
# The homology of the rank two complex at `h = t = 0`

At `h = t = 0` and with the standard signs the differential of the rank two complex is Khovanov's,
which keeps the quantum degree, so the homology in each place is the direct sum over the quantum
degrees of Khovanov homology.

## Main results

* `KhovanovB.RankTwo.nonempty_khovanovHomologyEquiv`: the direct sum decomposition.
-/

open scoped DirectSum

namespace KhovanovB

open Diagram

universe u

namespace RankTwo

variable {R : Type u} [CommRing R] {D : PD}

/-- The Khovanov differential commutes with the projection to one degree. -/
theorem differential_indicator (hD : D.IsPlanar) (f : EnhancedState D → R) (q : ℤ) :
    differential R D (fun x => if x.qDegree = q then f x else 0) =
      fun y => if y.qDegree = q then differential R D f y else 0 := by
  funext y
  rw [differential_apply, differential_apply]
  split_ifs with hy
  · refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · by_cases h0 : incidence D x y = 0
      · simp [h0]
      · exact absurd ((incidence_ne_zero hD h0).2.symm.trans hy) hx
  · refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · by_cases h0 : incidence D x y = 0
      · simp [h0]
      · exact absurd ((incidence_ne_zero hD h0).2.trans hx) hy
    · exact zero_mul _

/-- The homology of the Khovanov differential on the chains of one height is the direct sum of
the bracket homology over the degrees. -/
theorem nonempty_heightHomologyEquiv (hD : D.IsPlanar) (i n : ℤ) :
    Nonempty ((↥(LinearMap.ker (differential R D) ⊓
        Submodule.span R (Pi.basisFun R (EnhancedState D) '' {x | x.height - n = i})) ⧸
      ((Submodule.span R (Pi.basisFun R (EnhancedState D) ''
          {x | x.height - n = i - 1})).map (differential R D)).comap
        (LinearMap.ker (differential R D) ⊓
          Submodule.span R (Pi.basisFun R (EnhancedState D) ''
            {x | x.height - n = i})).subtype) ≃ₗ[R]
      ⨁ q : ℤ, bracketHomology R D (i + n) q) := by
  set P : ℤ → Submodule R (EnhancedState D → R) := fun i =>
    Submodule.span R (Pi.basisFun R (EnhancedState D) '' {x | x.height - n = i})
  set d := differential R D
  have hle : ∀ q, LinearMap.ker d ⊓ bracketPiece R D (i + n) q ≤ LinearMap.ker d ⊓ P i :=
    fun q f hf => ⟨hf.1, mem_span_of_height_eq fun x hx => (hf.2 x hx).1⟩
  have hproj : ∀ (q a : ℤ) (f : EnhancedState D → R), (∀ x, f x ≠ 0 → x.height = a) →
      (fun x => if x.qDegree = q then f x else 0) ∈ bracketPiece R D a q := fun q a f hf x hx => by
    by_cases hq : x.qDegree = q
    · exact ⟨hf x (by simpa [hq] using hx), hq⟩
    · exact absurd (if_neg hq) hx
  let π : ∀ q, ↥(LinearMap.ker d ⊓ P i) →ₗ[R]
      ↥(LinearMap.ker d ⊓ bracketPiece R D (i + n) q) := fun q =>
    { toFun := fun f => ⟨fun x => if x.qDegree = q then f.1 x else 0, by
        refine ⟨LinearMap.mem_ker.2 ?_, hproj q _ f.1 fun x hx => height_eq_of_mem_span f.2.2 hx⟩
        rw [differential_indicator hD, LinearMap.mem_ker.1 f.2.1]
        funext y
        simp⟩
      map_add' := fun f g => by
        ext x
        by_cases hx : x.qDegree = q <;> simp [hx]
      map_smul' := fun r f => by
        ext x
        by_cases hx : x.qDegree = q <;> simp [hx] }
  let into : ∀ q, bracketHomology R D (i + n) q →ₗ[R]
      (↥(LinearMap.ker d ⊓ P i) ⧸ ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype) :=
    fun q => Submodule.mapQ _ _ (Submodule.inclusion (hle q)) (by
      rintro f ⟨w, hw, hwf⟩
      exact ⟨w, mem_span_of_height_eq fun x hx => (hw x hx).1.trans (by ring), hwf⟩)
  let out : ∀ q, (↥(LinearMap.ker d ⊓ P i) ⧸
      ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype) →ₗ[R]
      bracketHomology R D (i + n) q :=
    fun q => Submodule.mapQ _ _ (π q) (by
      rintro f ⟨w, hw, hwf⟩
      refine ⟨fun x => if x.qDegree = q then w x else 0,
        hproj q _ w fun x hx => (height_eq_of_mem_span hw hx).trans (by ring), ?_⟩
      exact (differential_indicator hD w q).trans (funext fun y => by rw [hwf]; rfl))
  refine ⟨(LinearEquiv.ofBijective (DirectSum.toModule R ℤ _ into) ⟨?_, fun z => ?_⟩).symm⟩
  · have key : ∀ p q (a : bracketHomology R D (i + n) p),
        out q (into p a) = if h : p = q then h ▸ a else 0 := fun p q a => by
      induction a using Submodule.Quotient.induction_on with | H f => ?_
      by_cases hpq : p = q
      · subst hpq
        rw [dif_pos rfl]
        refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun x => ?_))
        show (if x.qDegree = p then f.1 x else 0) = f.1 x
        split_ifs with hx
        · rfl
        · exact (by_contra fun hne => hx (f.2.2 x (Ne.symm hne)).2)
      · rw [dif_neg hpq]
        refine (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun x => ?_))).trans
          (Submodule.Quotient.mk_zero _)
        show (if x.qDegree = q then f.1 x else 0) = 0
        split_ifs with hx
        · exact by_contra fun hne => hpq ((f.2.2 x hne).2.symm.trans hx)
        · rfl
    have comp : ∀ q, out q ∘ₗ DirectSum.toModule R ℤ _ into = DirectSum.component R ℤ _ q :=
      fun q => DirectSum.linearMap_ext _ fun p => LinearMap.ext fun a => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
          LinearMap.comp_apply]
        refine (key p q a).trans (Eq.trans ?_ (DirectSum.component.of R q p a).symm)
        by_cases hpq : p = q
        · subst hpq; rw [dif_pos rfl]
        · rw [dif_neg hpq]
    intro z w hzw
    refine DirectSum.ext_component R fun q => ?_
    rw [← comp q, LinearMap.comp_apply, LinearMap.comp_apply, hzw]
  · induction z using Submodule.Quotient.induction_on with | H f => ?_
    refine ⟨∑ q ∈ Finset.univ.image (fun x : EnhancedState D => x.qDegree),
      DirectSum.lof R ℤ _ q (Submodule.Quotient.mk (π q f)), ?_⟩
    rw [map_sum]
    refine (Finset.sum_congr rfl fun q _ => DirectSum.toModule_lof R q _).trans ?_
    have hsum : (∑ q ∈ Finset.univ.image (fun x : EnhancedState D => x.qDegree),
        Submodule.inclusion (hle q) (π q f)) = f := by
      refine Subtype.ext (funext fun x => ?_)
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      show ∑ q ∈ _, (if x.qDegree = q then f.1 x else 0) = f.1 x
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ x))]
    refine Eq.trans ?_ (congrArg (Submodule.Quotient.mk (p := ((P (i - 1)).map d).comap
      (LinearMap.ker d ⊓ P i).subtype)) hsum)
    exact (map_sum (Submodule.mkQ _) _ _).symm

/-- At `h = t = 0` with the standard signs the homology in place `i` of the rank two complex is
the direct sum over `j` of Khovanov homology in bidegree `(i, j)`. -/
theorem nonempty_khovanovHomologyEquiv (o : D.Orientation) (hσ : IsSignAssignment D edgeSign)
    (i : ℤ) :
    Nonempty ((rankTwoComplex (0 : R) 0 D o edgeSign hσ).homology i ≃ₗ[R]
      ⨁ j : ℤ, homology R D o i j) := by
  set n : ℤ := ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)
  obtain ⟨hP, hd, ⟨iso⟩⟩ := nonempty_piecesIso (0 : R) 0 edgeSign hσ o
  have hkh : (Matrix.of (rankTwoIncidence (0 : R) 0 D edgeSign hσ)).vecMulLinear =
      differential R D := by
    unfold differential
    congr
    funext x y
    exact rankTwoIncidence_zero_zero hσ x y
  obtain ⟨e⟩ := nonempty_heightHomologyEquiv (R := R) D.isPlanar i n
  let p : ℤ := ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℤ)
  let shift : ℤ ≃ ℤ :=
    { toFun := fun k => k + p - 2 * n
      invFun := fun j => j - p + 2 * n
      left_inv := fun k => by ring
      right_inv := fun j => by ring }
  let g : ∀ j : ℤ, bracketHomology R D (i + n) (shift.symm j) ≃ₗ[R] homology R D o i j :=
    fun j => LinearEquiv.refl R _
  have pieces := ModuleComplex.ofPiecesHomologyEquiv
    (Matrix.of (rankTwoIncidence (0 : R) 0 D edgeSign hσ)).vecMulLinear
    (fun i => Submodule.span R (Pi.basisFun R (EnhancedState D) '' {x | x.height - n = i})) hP hd i
  have quot : (↥(LinearMap.ker (Matrix.of (rankTwoIncidence (0 : R) 0 D edgeSign hσ)).vecMulLinear ⊓
      Submodule.span R (Pi.basisFun R (EnhancedState D) '' {x | x.height - n = i})) ⧸
    ((Submodule.span R (Pi.basisFun R (EnhancedState D) '' {x | x.height - n = i - 1})).map
        (Matrix.of (rankTwoIncidence (0 : R) 0 D edgeSign hσ)).vecMulLinear).comap
      (LinearMap.ker (Matrix.of (rankTwoIncidence (0 : R) 0 D edgeSign hσ)).vecMulLinear ⊓
        Submodule.span R (Pi.basisFun R (EnhancedState D) ''
          {x | x.height - n = i})).subtype) ≃ₗ[R]
      ⨁ q : ℤ, bracketHomology R D (i + n) q := by
    rw [hkh]
    exact e
  exact ⟨(((CategoryTheory.Iso.toLinearEquiv (HomologicalComplex.homologyMapIso iso i)).trans
    pieces).trans quot).trans ((DirectSum.lequivCongrLeft R shift).trans
      (DFinsupp.mapRange.linearEquiv g))⟩

end RankTwo

end KhovanovB
