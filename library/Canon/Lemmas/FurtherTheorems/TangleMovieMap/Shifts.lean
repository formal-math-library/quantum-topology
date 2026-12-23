/-
Composites of morphisms of `K_w` on chains.
-/
import Canon.FurtherTheorems.TangleMovieMap

/-!
# Composites of morphisms with shifts

Morphisms of the category `K_w` between the complexes of marked tangle diagrams, with shifts of
parity and degree, are composed on chains: no shift changes the module of a factorization.

## Main results

* `FurtherTheorems.TangleMovieMap.isClass_id`: the identity.
* `FurtherTheorems.TangleMovieMap.isClass_comp`: composites.
-/

open CategoryTheory MatrixFactorization FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleMovieMap

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {M N P : MarkedCode ε} {s t r : ZMod 2 × ℤ}

/-- The identity of the complex of a diagram is the class of the identity of its chains. -/
theorem isClass_id (M : MarkedCode ε) (h : s = 0) :
    IsClass (ShiftedHom.mk₀ s h (𝟙 (M.complex n))) LinearMap.id := by
  subst h
  let x : (M.complex n).as ⟶ ((Kw.shift 0).obj (M.complex n)).as :=
    (NatTrans.mapHomologicalComplex Kw.termShiftZero.inv _).app (M.complex n).as
  exact ⟨x, Category.id_comp _, fun i => ⟨_, rfl, fun _ => rfl⟩⟩

/-- Two morphisms that are the classes of maps of chains have as composite the class of the
composite of these maps. -/
theorem isClass_comp {φ : ShiftedHom (M.complex n) (N.complex n) s}
    {χ : ShiftedHom (N.complex n) (P.complex n) t} {f : M.Chain n →ₗ[ℚ] N.Chain n}
    {g : N.Chain n →ₗ[ℚ] P.Chain n} (hφ : IsClass φ f) (hχ : IsClass χ g) (h : t + s = r) :
    IsClass (φ.comp χ h) (g ∘ₗ f) := by
  subst h
  obtain ⟨x, rfl, hx⟩ := hφ
  obtain ⟨y, rfl, hy⟩ := hχ
  let C := (P.complex n).as
  let y' := ((Kw.termShift _ n _ s).mapHomologicalComplex (ComplexShape.up ℤ)).map y
  let z := (NatTrans.mapHomologicalComplex (Kw.termShiftAdd t s).hom (ComplexShape.up ℤ)).app C
  refine ⟨x ≫ y' ≫ z, ?_, fun i => ?_⟩
  · refine Eq.trans (congrArg (_ ≫ ·) ?_) ((Kw.ofComplex n ε).map_comp x (y' ≫ z)).symm
    refine Eq.trans (congrArg (_ ≫ ·) ?_) ((Kw.ofComplex n ε).map_comp y' z).symm
    rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
    rfl
  · obtain ⟨u, hu, hu'⟩ := hx i
    obtain ⟨v, hv, hv'⟩ := hy i
    obtain ⟨w, hw, hw'⟩ : ∃ w : Kw.shiftFactorization s (Kw.shiftFactorization t (C.X i).as) ⟶
        Kw.shiftFactorization (t + s) (C.X i).as, z.f i = (toHmfAll _ n _).map w ∧ ∀ m, w.1 m = m :=
      ⟨_, rfl, fun _ => rfl⟩
    exact ⟨u ≫ (Kw.factorizationShift _ n _ s).map v ≫ w,
      congrArg₂ (· ≫ ·) hu (congrArg₂ (· ≫ ·) (congrArg (Kw.termShift _ n _ s).map hv) hw),
      fun c => (hw' _).trans ((congrArg v.1 (hu' c)).trans (hv' _))⟩

end FurtherTheorems.TangleMovieMap
