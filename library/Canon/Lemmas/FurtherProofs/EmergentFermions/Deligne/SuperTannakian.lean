/-
Symmetric fusion categories are categories of representations of finite supergroups.
-/
import Canon.Lemmas.CategoryTheory.FibreFunctor.Semisimple
import Canon.Lemmas.FurtherTheory.FusionTwo.TransparentTannakian
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.FibreRepresentation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.FusionFibre

/-!
# Deligne's theorem for symmetric fusion categories

Over an algebraically closed field of characteristic zero every symmetric fusion category is, as
a braided category, the category of representations of a finite group `G` with the exchange of
tensor factors signed by a central element of square one.

* `FurtherProofs.EmergentFermions.isSupergroupRep_of_symmetric`: the theorem.
-/

open CategoryTheory MonoidalCategory TensorCat Limits CategoryTheory.Semisimple
open CategoryTheory.FibreFunctor

universe v u

namespace FurtherProofs.EmergentFermions

section Untwist

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- In a category with a braided fibre functor, the braiding corrected by the signs of an
involution of the identity functor is the signed exchange of the factors of representations. -/
theorem exists_equivalence_signTwist (F : C ⥤ ModuleCat.{v} k) [F.Braided] [F.Additive]
    [F.Linear k] [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [∀ X, Module.Finite k (F.obj X)] [Module.Finite k (CoendCoalgebra F)] (θ : 𝟭 C ⟶ 𝟭 C)
    [NatTrans.IsMonoidal θ] (hθ : θ ≫ θ = 𝟙 (𝟭 C)) :
    ∃ (G : Type v) (_ : Group G) (_ : Finite G) (u : G) (hu : u ∈ Subgroup.center G),
      u ^ 2 = 1 ∧ ∃ (e : C ≌ FDRep k G) (_ : e.functor.Monoidal), e.functor.Linear k ∧
        ∀ X Y : C, Functor.LaxMonoidal.μ e.functor X Y ≫
            e.functor.map (signTwist k (θ.app X) (θ.app Y) ≫ (β_ X Y).hom) =
          FDRep.superBraiding u hu (e.functor.obj X) (e.functor.obj Y) ≫
            Functor.LaxMonoidal.μ e.functor Y X := by
  obtain ⟨G, _, _, u, hu, Φ, _, hu2, _, _, hΦ⟩ := exists_braided_equivalence F θ hθ
  refine ⟨G, inferInstance, inferInstance, u, hu, hu2, Φ.asEquivalence,
    inferInstanceAs Φ.Monoidal, inferInstanceAs (Φ.Linear k), fun X Y => ?_⟩
  have h1 : FDRep.superBraiding u hu (Φ.obj X) (Φ.obj Y) =
      signTwist k (FDRep.parity u hu (Φ.obj X)) (FDRep.parity u hu (Φ.obj Y)) ≫
        (β_ (Φ.obj X) (Φ.obj Y)).hom := (Linear.smul_comp _ _ _ _ _ _).symm
  have : Φ.Additive := Functor.additive_of_preserves_binary_products Φ
  change Functor.LaxMonoidal.μ Φ X Y ≫ Φ.map _ =
    FDRep.superBraiding u hu (Φ.obj X) (Φ.obj Y) ≫ Functor.LaxMonoidal.μ Φ Y X
  rw [Φ.map_comp, ← Category.assoc, μ_comp_map_signTwist, hΦ, hΦ, Category.assoc,
    Functor.LaxBraided.braided, h1, Category.assoc]

end Untwist

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [Category.{v} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsFusion k E]

/-- **Deligne's theorem for symmetric fusion categories.** -/
theorem isSupergroupRep_of_symmetric (hsym : ∀ X Y : E, Centralize X Y) :
    FurtherTheory.IsSupergroupRep k E := by
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := E)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsMultitensor.monoidalLinear (k := k) (C := E)
  let _ : RightRigidCategory E := (IsMultitensor.rigidCategory k E).toRightRigidCategory
  obtain ⟨V, _, θ, hV⟩ := exists_isSuperFibre k hsym
  have := hV.additive
  have := hV.linear
  have := hV.faithful
  have := hV.finite
  have := hV.isMonoidal
  have hθ : ∀ X, θ.app X ≫ θ.app X = 𝟙 X := fun X => congr($(hV.comp_self).app X)
  have hE := fun X : E => exists_bicone_simple k X
  have := preservesFiniteLimits_of_semisimple V hE
  have := preservesFiniteColimits_of_semisimple V hE
  have hfin : Module.Finite k (CoendCoalgebra V) := by
    have : Finite (TensorCat.SimpleClass E) := SimpleClass.finite_of_isFiniteAbelian k E
    let e := (Finite.equivFin (TensorCat.SimpleClass E)).symm
    refine finite_coendCoalgebra V (fun i => (e i).out) fun X => ?_
    obtain ⟨D⟩ := nonempty_decomposition_out k X
    refine ⟨D.n, fun j => e.symm (D.idx j), fun j => D.π j ≫ eqToHom (by simp),
      fun j => eqToHom (by simp) ≫ D.ι j, ?_⟩
    simpa using D.total
  let t : ∀ X Y : E, X ⊗ Y ≅ X ⊗ Y := fun X Y =>
    { hom := signTwist k (θ.app X) (θ.app Y)
      inv := signTwist k (θ.app X) (θ.app Y)
      hom_inv_id := signTwist_comp_self _ _ (hθ X) (hθ Y)
      inv_hom_id := signTwist_comp_self _ _ (hθ X) (hθ Y) }
  have h0 := hV.braided
  have h1 := hV.comp_self
  have h2 : ∀ X Y : E, signTwist k (θ.app X) (θ.app Y) ≫ (t X Y ≪≫ β_ X Y).hom = (β_ X Y).hom :=
    fun X Y => by
      rw [Iso.trans_hom, ← Category.assoc]
      exact (congrArg (· ≫ _) (t X Y).hom_inv_id).trans (Category.id_comp _)
  let b : BraidedCategory E := BraidedCategory.ofFaithful V (fun X Y => t X Y ≪≫ β_ X Y) h0
  obtain ⟨G, _, _, u, hu, hu2, e, _, he, h⟩ := @exists_equivalence_signTwist k _ _ _ E _ _ _ _ b _ V
    (@Functor.Braided.mk E _ _ b _ _ _ _ V _ h0) _ _ _ _ _ _ _ θ _ h1
  refine ⟨G, inferInstance, inferInstance, u, hu, hu2, e, inferInstance, he, fun X Y => ?_⟩
  rw [← h]
  exact congrArg (fun f => Functor.LaxMonoidal.μ e.functor X Y ≫ e.functor.map f) (h2 X Y).symm

end FurtherProofs.EmergentFermions
