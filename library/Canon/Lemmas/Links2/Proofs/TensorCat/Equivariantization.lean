/-
The equivariantization as a pseudofunctor.
-/
import Canon.Lemmas.TensorCat.Gauging.Correspondence.Equivariantization

/-!
# The equivariantization as a pseudofunctor

The pseudofunctor of the proofs is the official equivariantization: on objects it is `X^G` with the
braiding induced by the crossed braiding and with the representations `V ↦ V ⊗ 𝟙`, on 1-morphisms
the official functor of equivariantizations, which carries the vectors of the representations to
vectors, and on 2-morphisms the transformation with the same components.

## Main results

* `Published2.Links.Equivariantization.isEquivariantizationFunctor`
* `Published2.Links.Equivariantization.isEquivariantizationOf_obj`
* `Published2.Links.Equivariantization.functor_map`,
  `Published2.Links.Equivariantization.map_compIso`
* `Published2.Links.Equivariantization.eq_map₂_iff`
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal
open scoped CategoryTheory.Bicategory

universe w v u

namespace Published2.Links.Equivariantization

variable {k : Type w} [Field k] [CharZero k] {G : Type w} [Group G] [Finite G]

/-- **The equivariantization.**  The pseudofunctor of the proofs is the official
equivariantization. -/
theorem isEquivariantizationFunctor [IsAlgClosed k] :
    IsEquivariantizationFunctor (Gauging.equivariantization (k := k) (G := G) :
      BraidedGCrossedFusion.{w, w, v, u} k G ⥤ᵖ _) :=
  Gauging.isEquivariantizationFunctor_equivariantization

/-- **The objects.**  The braided fusion category that the proofs attach to `X` is officially the
equivariantization of `X`, by the identity functor. -/
theorem isEquivariantizationOf_obj (X : BraidedGCrossedFusion.{w, w, v, u} k G) :
    @BraidedFusionContainingRep.IsEquivariantizationOf _ _ _ _ (Gauging.Equivariantization.obj X) X
      (𝟭 (Equivariant X.crossed.action))
      (inferInstance : (𝟭 (Equivariant X.crossed.action)).Monoidal) := by
  refine ⟨IsTensorFunctor.id k (Equivariant X.crossed.action),
    inferInstanceAs (𝟭 (Equivariant X.crossed.action)).IsEquivalence, ?_,
    X.crossed.equivariantBraidedCategory,
    fun A B g W hW j => X.crossed.whiskerRight_comp_equivariantBraiding A B hW j,
    fun A B => (Category.id_comp _).trans (Category.comp_id _).symm⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := Gauging.Equivariantization.repFunctor_vec X
  exact ⟨fun V => Gauging.repVec X.carrier V, h₁, h₂, h₃, h₄.trans (Category.id_comp _).symm,
    fun V V' x x' => (h₅ V V' x x').trans
      (congrArg (fun t => _ ≫ _ ≫ t) (Category.id_comp _).symm)⟩

variable {X X' : BraidedGCrossedFusion.{w, w, v, u} k G}

/-- **The 1-morphisms.**  The functor that the proofs attach to `F` is the official functor of
equivariantizations. -/
theorem functor_map (F : X ⟶ X') :
    (Gauging.Equivariantization.map F).functor = BraidedGCrossed.Hom.equivariantFunctor F :=
  rfl

/-- **The representations.**  The isomorphism that the proofs choose between the two embeddings
of the representations carries each vector `x` of `V`, as a morphism `𝟙 ⟶ V ⊗ 𝟙`, to `x`. -/
theorem map_compIso (F : X ⟶ X') (V : Rep.FinDim k G) (x : V.obj.V) :
    (ε F.functor ≫ F.functor.map (Gauging.repVec X.carrier V x)) ≫
        ((Gauging.Equivariantization.map F).compIso.hom.app V).1 =
      Gauging.repVec X'.carrier V x :=
  haveI := F.isTensorFunctor.additive
  haveI := F.isTensorFunctor.linear
  (Gauging.Equivariantization.repFunctor_vec X).map_mapIso
    (Gauging.Equivariantization.repFunctor_vec X') F.η_γ V x

/-- **The 2-morphisms.**  The transformation that the proofs attach to `τ` is the only one with the
same components as `τ`. -/
theorem eq_map₂_iff {F F' : X ⟶ X'} (τ : F ⟶ F')
    (σ : Gauging.Equivariantization.map F ⟶ Gauging.Equivariantization.map F') :
    σ = Gauging.Equivariantization.map₂ τ ↔
      ∀ A : Equivariant X.crossed.action, (σ.app.app A).1 = τ.app.app A.obj := by
  refine ⟨fun h A => h ▸ rfl, fun h => BraidedFusionContainingRep.hom₂_ext
    (NatTrans.ext (funext fun A => Equivariant.hom_ext (h A)))⟩

end Published2.Links.Equivariantization
