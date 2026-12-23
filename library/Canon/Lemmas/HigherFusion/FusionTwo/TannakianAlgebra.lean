/-
The regular algebra of a Tannakian category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.GroupTheoretical.CentralAlgebra
import Canon.Lemmas.TensorCat.GroupTheoretical.FunctionAlgebra
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The regular algebra of a Tannakian category

A Tannakian category is the representations of a finite group, so it has the algebra of
functions on that group: commutative, separable, with one point up to scalars, and with every
free module a sum of copies of it.

* `TensorCat.finrank_unit_hom_funRep`: the invariant functions on a group are the constants.
* `TensorCat.exists_regular_algebra`: the algebra in a Tannakian category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Obj

universe w v u

namespace TensorCat

open GroupTheoretical

/-- The invariant functions on a group are the constants. -/
theorem finrank_unit_hom_funRep (k : Type w) [Field k] (K : Type w) [Group K] [Finite K] :
    Module.finrank k (𝟙_ (FDRep k K) ⟶ funRep k K) = 1 := by
  let ev : (𝟙_ (FDRep k K) ⟶ funRep k K) →ₗ[k] k :=
    { toFun := fun f => (f.hom.hom.hom (1 : k) : K → k) 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine (LinearEquiv.finrank_eq (LinearEquiv.ofBijective ev ⟨?_, ?_⟩)).trans
      (Module.finrank_self k)
  · intro f f' h
    have hconst : ∀ (f : 𝟙_ (FDRep k K) ⟶ funRep k K) (g : K),
        (f.hom.hom.hom (1 : k) : K → k) g = ev f := fun f g => by
      have := congr($(f.comm g⁻¹).hom.hom (1 : k))
      have := congrFun this 1
      change (f.hom.hom.hom (1 : k) : K → k) 1 =
        (f.hom.hom.hom (1 : k) : K → k) ((g⁻¹)⁻¹ * 1) at this
      rw [inv_inv, _root_.mul_one] at this
      exact this.symm
    refine repHom_ext fun c => ?_
    have hc : c = c • (1 : k) := (mul_one c).symm
    rw [hc, map_smul, map_smul]
    exact congrArg (c • ·) (funext fun g => (hconst f g).trans (h.trans (hconst f' g).symm))
  · exact fun c => ⟨c • funOne k K, by
      change c * algebraMap k k 1 = c
      rw [map_one, _root_.mul_one]⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- A Tannakian category has a commutative separable algebra with one point up to scalars whose
free module on any object is a sum of copies of it. -/
theorem exists_regular_algebra (h : IsTannakian k C) :
    ∃ (A : C) (_ : MonObj A), IsCommMonObj A ∧ IsSeparableAlgebra A ∧
      Module.finrank k (𝟙_ C ⟶ A) = 1 ∧
      ∀ X : C, ∃ (n : ℕ) (p : Fin n → (X ⟶ A)) (q : Fin n → (𝟙_ C ⟶ X ⊗ A)),
        ∑ i, p i ≫ (λ_ A).inv ≫ q i ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
          (ρ_ X).inv ≫ X ◁ η[A] := by
  obtain ⟨K, _, _, e, hb, hl⟩ := h
  let _ : e.inverse.Braided := inverseBraided e
  have : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have : e.symm.functor.Additive := (inferInstance : e.inverse.Additive)
  have : e.functor.Additive := (inferInstance : e.symm.inverse.Additive)
  have : e.inverse.Linear k := inferInstance
  let A := funRep k K
  let G := e.inverse
  have : IsCommMonObj A := ⟨funRep_comm k K⟩
  refine ⟨G.obj A, Functor.monObjObj A, Functor.isCommMonObj_obj,
    isSeparableAlgebra_obj G A (exists_funRep_section k K), ?_, fun X => ?_⟩
  · refine Eq.trans ?_ (finrank_unit_hom_funRep k K)
    exact (LinearEquiv.finrank_eq
      ((LinearEquiv.ofBijective (G.mapLinearMap k)
          (Functor.FullyFaithful.ofFullyFaithful G).homEquiv.bijective).trans
        (Linear.homCongr k (Functor.Monoidal.εIso G).symm (Iso.refl (G.obj A))))).symm
  · obtain ⟨n, p, q, hpq⟩ := exists_funRep_decomposition k K (e.functor.obj X)
    have hG := sum_decomposition_obj G A p q hpq
    let u : X ≅ G.obj (e.functor.obj X) := e.unitIso.app X
    refine ⟨n, fun i => u.hom ≫ G.map (p i),
      fun i => (ε G ≫ G.map (q i) ≫ δ G (e.functor.obj X) A) ≫ u.inv ▷ G.obj A, ?_⟩
    have h' := congrArg (fun f => u.hom ≫ f ≫ u.inv ▷ G.obj A) hG
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc] at h'
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (h'.trans ?_)
    · simp only [comp_whiskerRight, Category.assoc]
      rw [whisker_exchange, associator_naturality_left_assoc]
    · rw [whisker_exchange, ← rightUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]

end TensorCat
