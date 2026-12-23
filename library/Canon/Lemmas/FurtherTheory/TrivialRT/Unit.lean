import Canon.DefectTQFT.Bord.Category
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Coordinates of the unit of a defect theory

* `FurtherTheory.TrivialRT.coordinate_unit`: coordinates in which products of vectors go to products
  of numbers send the unit to one.
-/

open CategoryTheory MonoidalCategory DefectTQFT Functor.LaxMonoidal
open scoped TensorProduct

universe u v

noncomputable section

namespace FurtherTheory.TrivialRT

/-- Let the indices `C` give coordinates on the spaces of a defect theory.  An index of the empty
object for which the products of vectors go to products sends the unit to one. -/
theorem coordinate_unit {k : Type u} [Field k] {n : ℕ} {D : DefectTQFT.DefectData.{v} n}
    {Z : DefectObj D ⥤ ModuleCat.{u} k} [Z.Monoidal] {C : DefectObj D → Type*}
    (f : ∀ X, C X → Z.obj X →ₗ[k] k) {c : C (.empty D)} (hf : Function.Injective (f _ c))
    (h : ∀ (c' : C (DefectObj.tensor (.empty D) (.empty D))) y z,
      f _ c' ((μ Z (.empty D) (.empty D)).hom (y ⊗ₜ z)) = f _ c y * f _ c z) :
    f _ c ((ε Z).hom (1 : k)) = 1 := by
  let E := DefectObj.empty D
  let e : Z.obj E := (ε Z).hom (1 : k)
  have key : ∀ (A : DefectObj D) (g hg) (hN : E.complex = A.complex.map g) (w), A = E →
      ∃ c', f E c ((Z.map (DefectObj.renameHom g hg hN)).hom w) = f A c' w := by
    rintro _ g hg hN w rfl
    refine ⟨c, ?_⟩
    rw [DefectObj.renameHom_eq_id fun v hv => ?_, Z.map_id]
    · rfl
    · simp [E, DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.vertices,
        StratifiedComplex.mem_faces] at hv
  have hEE : E.tensor E = E := by
    have h : (E.tensor E).complex = E.complex :=
      (DefectObj.complex_empty_tensor E).trans (StratifiedComplex.map_empty _)
    generalize E.tensor E = A at h
    obtain ⟨K, hK⟩ := A
    obtain rfl : K = _ := h
    rfl
  have hmul : (Z.map (λ_ E).hom).hom ((μ Z E E).hom (e ⊗ₜ[k] e)) = e := by
    have h := congrArg (fun f => f.hom ((1 : k) ⊗ₜ[k] e)) (left_unitality Z E)
    exact h.symm.trans (one_smul k e)
  obtain ⟨c', h'⟩ := key (E.tensor E) _ _ _ ((μ Z E E).hom (e ⊗ₜ[k] e)) hEE
  have hsq : f E c e = f E c e * f E c e :=
    ((congrArg (f E c) hmul).symm.trans h').trans (h c' e e)
  have hne : f E c e ≠ 0 := fun h0 => by
    have he : e = 0 := hf (h0.trans (map_zero _).symm)
    have h1 : (Functor.OplaxMonoidal.η Z).hom e = (1 : k) :=
      congrArg (fun f => f.hom (1 : k)) (Functor.Monoidal.ε_η Z)
    rw [he, map_zero] at h1
    exact zero_ne_one h1
  exact (mul_right_cancel₀ hne ((one_mul _).trans hsq)).symm

end FurtherTheory.TrivialRT
