/-
Morphisms with shifts in the category `K_w`.
-/
import Canon.Lemmas.FurtherTheorems.TangleMovieMap.ArcComplex
import Canon.FurtherTheorems.TangleMovieMap.Shift
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Morphisms with shifts in `K_w`

A morphism `A ⟶ B⟨p⟩{q}` and a morphism `B ⟶ C⟨p'⟩{q'}` have a composite `A ⟶ C⟨p + p'⟩{q + q'}`.
For complexes with one term these are homomorphisms of factorizations up to homotopy, and the
composite is that of the maps of modules.

## Main definitions

* `FurtherTheorems.TangleMovieMap.ofHom`: a homomorphism of factorizations as a morphism with a shift.

## Main results

* `FurtherTheorems.TangleMovieMap.comp_eq`: the composite of two morphisms with shifts.
* `FurtherTheorems.TangleMovieMap.zsmul_id_shift_ne_zero`: the complex of the empty diagram is not zero.
* `FurtherTheorems.TangleMovieMap.exists_comp_ofHom`: the composite for complexes with one term.
-/

open CategoryTheory MatrixFactorization KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleMovieMap

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool}

/-- The composite of two morphisms with shifts. -/
theorem comp_eq {A B C : Kw n ε} {s t : ZMod 2 × ℤ} (φ : ShiftedHom A B s) (ψ : ShiftedHom B C t) :
    φ.comp ψ rfl = φ ≫ (Kw.shift s).map ψ ≫
      (Functor.mapHomotopyCategoryCompIso (Kw.termShiftAdd t s) _).hom.app C :=
  congrArg (fun e => φ ≫ (Kw.shift s).map ψ ≫ e.inv.app C)
    (shiftFunctorAdd'_eq_shiftFunctorAdd (Kw n ε) t s)

/-- The identity as a morphism with the shift zero. -/
theorem mk₀_eq (A : Kw n ε) : ShiftedHom.mk₀ (0 : ZMod 2 × ℤ) rfl (𝟙 A) =
    (Kw.ofComplex n ε).map ((Functor.mapHomologicalComplexIdIso _ _).inv.app _ ≫
      (NatTrans.mapHomologicalComplex Kw.termShiftZero.inv _).app A.as) := by
  have h : shiftFunctorZero' (Kw n ε) (0 : ZMod 2 × ℤ) rfl = shiftFunctorZero _ _ := by
    ext1
    exact Category.id_comp _
  exact (congrArg (fun e => 𝟙 A ≫ e.inv.app A) h).trans (Category.id_comp _)

/-- No multiple of the identity is zero on the complex, with the shift zero, of a diagram without
crossings, arcs and circles. -/
theorem zsmul_id_shift_ne_zero {D : TangleB.PD a b} (o : D.Orientation) (m : Marking D)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) (hP : complex.pieces n D o m = []) {s : ZMod 2 × ℤ}
    (hs : s = 0) {k : ℤ} (hk : k ≠ 0) :
    k • 𝟙 ((Kw.shift s).obj ((Kw.ofComplex n ε).obj (complex n D o m ε hε))) ≠ 0 := by
  subst hs
  exact fun h => Arc.zsmul_id_complex_ne_zero o m hε hP hk
    (Arc.zsmul_id_eq_zero_of_iso ((shiftFunctorZero (Kw n ε) (ZMod 2 × ℤ)).app _) h)

/-- The composite of two homomorphisms of factorizations with shifts. -/
theorem exists_comp_eq {ι : Type} {w : MvPolynomial ι ℚ} {A B C : GradedFactorization ι n w}
    {s t : ZMod 2 × ℤ} (u : A ⟶ Kw.shiftFactorization s B) (v : B ⟶ Kw.shiftFactorization t C) :
    ∃ x : A ⟶ Kw.shiftFactorization (t + s) C, (toHmfAll ι n w).map u ≫
        (Kw.termShift ι n w s).map ((toHmfAll ι n w).map v) ≫
        (Kw.termShiftAdd t s).hom.app ((toHmfAll ι n w).obj C) = (toHmfAll ι n w).map x ∧
      ∀ m, x.1 m = v.1 (u.1 m) :=
  ⟨u ≫ (Kw.factorizationShift ι n w s).map v ≫ _, rfl, fun _ => rfl⟩

section OneTerm

/-- A factorization, as a complex with this one term in cohomological degree `0`. -/
noncomputable def ofTerm (n : ℕ) (ε : Fin a ⊕ Fin b → Bool) :
    GradedFactorization (Fin a ⊕ Fin b) n (boundaryPotential n ε) ⥤ Kw n ε :=
  toHmfAll _ n _ ⋙ HomologicalComplex.single _ _ 0 ⋙ Kw.ofComplex n ε

variable {M N P : GradedFactorization (Fin a ⊕ Fin b) n (boundaryPotential n ε)}
  {s t : ZMod 2 × ℤ}

/-- The shift of a complex with one term. -/
noncomputable def shiftOfTermIso (s : ZMod 2 × ℤ)
    (M : GradedFactorization (Fin a ⊕ Fin b) n (boundaryPotential n ε)) :
    (ofTerm n ε).obj (Kw.shiftFactorization s M) ≅ (Kw.shift s).obj ((ofTerm n ε).obj M) :=
  (Kw.ofComplex n ε).mapIso ((HomologicalComplex.singleMapHomologicalComplex
    (Kw.termShift _ n _ s) (ComplexShape.up ℤ) 0).symm.app ((toHmfAll _ n _).obj M))

/-- A homomorphism to a shift of a factorization, as a morphism with a shift. -/
noncomputable def ofHom (u : M ⟶ Kw.shiftFactorization s N) :
    ShiftedHom ((ofTerm n ε).obj M) ((ofTerm n ε).obj N) s :=
  (ofTerm n ε).map u ≫ (shiftOfTermIso s N).hom

/-- Every morphism with a shift between complexes with one term comes from a homomorphism. -/
theorem exists_ofHom_eq (φ : ShiftedHom ((ofTerm n ε).obj M) ((ofTerm n ε).obj N) s) :
    ∃ u : M ⟶ Kw.shiftFactorization s N, ofHom u = φ := by
  obtain ⟨u, hu⟩ := (Arc.toComplexes _ n _).map_surjective
    (Y := Kw.shiftFactorization s N) (φ ≫ (shiftOfTermIso s N).inv)
  exact ⟨u, (congrArg (· ≫ _) hu).trans ((Category.assoc _ _ _).trans
    ((congrArg (φ ≫ ·) (shiftOfTermIso s N).inv_hom_id).trans (Category.comp_id φ)))⟩

/-- The morphism is zero exactly when the homomorphism is homotopic to zero. -/
theorem ofHom_eq_zero_iff (u : M ⟶ Kw.shiftFactorization s N) :
    ofHom u = 0 ↔ GradedFactorization.Homotopic u 0 :=
  (Preadditive.IsIso.comp_right_eq_zero ((ofTerm n ε).map u) (shiftOfTermIso s N).hom).trans
    (Arc.toComplexes_map_eq_zero_iff u)

/-- The composite with shifts is that of the maps of the modules. -/
theorem exists_comp_ofHom (u : M ⟶ Kw.shiftFactorization s N) (v : N ⟶ Kw.shiftFactorization t P) :
    ∃ x : M ⟶ Kw.shiftFactorization (t + s) P, (ofHom u).comp (ofHom v) rfl = ofHom x ∧
      ∀ m, x.1 m = v.1 (u.1 m) := by
  obtain ⟨x, hx, h⟩ := exists_comp_eq u v
  refine ⟨x, (comp_eq _ _).trans ?_, h⟩
  refine congrArg (Kw.ofComplex n ε).map (HomologicalComplex.from_single_hom_ext ?_)
  rw [← hx]
  exact rfl

end OneTerm

end FurtherTheorems.TangleMovieMap
