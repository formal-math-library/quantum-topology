/-
Pseudofunctors along a local equivalence, on its values.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ReadingExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.Transformation

/-!
# Pseudofunctors on the values of a local equivalence

Let `H : B ⥤ᵖ M` be an equivalence on every category of 1-morphisms. Then every pseudofunctor `K` on
`B` comes from one on the full sub-bicategory of the values of `H`.

## Main definitions and results

* `FurtherProofs.EmergentFermions.ObjectFunctor.ofInduced`: pseudofunctors on a full
  sub-bicategory.
* `FurtherProofs.EmergentFermions.exists_localInverse`: the pseudofunctor on the values.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open InducedBicategory (mkHom mkHom₂ isoMk hom₂_ext)
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A pseudofunctor on the full sub-bicategory of given objects. -/
@[simps, reducible]
def ObjectFunctor.ofInduced {ι : Type u₃} {R : ι → M} (G : InducedBicategory M R ⥤ᵖ D) :
    ObjectFunctor R D where
  obj := G.obj
  map _ _ :=
    { obj := fun x => G.map (mkHom x)
      map := fun η => G.map₂ (mkHom₂ η)
      map_id := fun x => G.map₂_id (mkHom x)
      map_comp := fun η θ => G.map₂_comp (mkHom₂ η) (mkHom₂ θ) }
  mapId i := G.mapId i
  mapComp a b := G.mapComp (mkHom a) (mkHom b)
  mapComp_naturality_left η b := G.toOplax.mapComp_naturality_left (mkHom₂ η) (mkHom b)
  mapComp_naturality_right a _ _ η := G.toOplax.mapComp_naturality_right (mkHom a) (mkHom₂ η)
  mapComp_assoc a b c := G.toOplax.map₂_associator (mkHom a) (mkHom b) (mkHom c)
  mapComp_id_left a := (G.map₂_left_unitor (mkHom a)).symm
  mapComp_id_right a := (G.map₂_right_unitor (mkHom a)).symm

variable {B : Type u₃} [Bicategory.{w₃, v₃} B]

/-- A pseudofunctor to the full sub-bicategory of its values. -/
@[simps, reducible]
def toInduced (H : B ⥤ᵖ M) : B ⥤ᵖ InducedBicategory M H.obj where
  obj b := b
  map f := mkHom (H.map f)
  map₂ η := mkHom₂ (H.map₂ η)
  mapId b := isoMk (H.mapId b)
  mapComp f g := isoMk (H.mapComp f g)
  map₂_id f := hom₂_ext (H.map₂_id f)
  map₂_comp η θ := hom₂_ext (H.map₂_comp η θ)
  map₂_whisker_left f _ _ η := hom₂_ext (H.map₂_whisker_left f η)
  map₂_whisker_right η h := hom₂_ext (H.map₂_whisker_right η h)
  map₂_associator f g h := hom₂_ext (H.map₂_associator f g h)
  map₂_left_unitor f := hom₂_ext (H.map₂_left_unitor f)
  map₂_right_unitor f := hom₂_ext (H.map₂_right_unitor f)

/-- The values in the full sub-bicategory are those in the bicategory. -/
theorem toInduced_comp_forget (H : B ⥤ᵖ M) :
    (toInduced H).comp InducedBicategory.forget.toPseudofunctor = H :=
  Pseudofunctor.ext_of_heq rfl (fun _ => heq_of_eq (Iso.ext (Category.comp_id _)))
    fun _ _ => heq_of_eq (Iso.ext (Category.comp_id _))

variable (k : Type w) [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [LocallyLinear k M] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- **Pseudofunctors on the source of a local equivalence live on its values.** -/
theorem exists_localInverse (H : B ⥤ᵖ M) [∀ a b : B, (H.mapFunctor a b).IsEquivalence]
    (hH : H.LocallyLinear k) (K : B ⥤ᵖ D) (hK : K.LocallyLinear k) :
    ∃ O : ObjectFunctor H.obj D, (∀ i j, (O.map i j).Additive) ∧ (∀ i j, (O.map i j).Linear k) ∧
      ∃ τ : K ⟶ O.along, ∀ b, Bicategory.IsEquivalence (τ.app b) := by
  have hid (X : M) : Bicategory.IsEquivalence (𝟙 X) := ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  let E : Pseudofunctor.Ends H (InducedBicategory.forget (F := H.obj)).toPseudofunctor :=
    { obj := fun b => b
      app := fun b => 𝟙 (H.obj b)
      isEquivalence := fun b => hid _ }
  refine ⟨ObjectFunctor.ofInduced (E.lift.comp K), fun i j => ⟨fun {x y η θ} => ?_⟩,
    fun i j => ⟨fun {x y} η r => ?_⟩, ?_⟩
  · have h : E.lift.map₂ (mkHom₂ (η + θ)) = E.lift.map₂ (mkHom₂ η) + E.lift.map₂ (mkHom₂ θ) :=
      Pseudofunctor.OverCell.unique (E.isEquivalence i) (E.overCell_map₂ (mkHom₂ (η + θ)))
        ((legsComm_add k (E.overCell_map₂ (mkHom₂ η)) (E.overCell_map₂ (mkHom₂ θ))).of_eq rfl
          (hH.map₂_add _ _).symm) rfl
    exact (congrArg K.map₂ h).trans (hK.map₂_add _ _)
  · have h : E.lift.map₂ (mkHom₂ (r • η)) = r • E.lift.map₂ (mkHom₂ η) :=
      Pseudofunctor.OverCell.unique (E.isEquivalence i) (E.overCell_map₂ (mkHom₂ (r • η)))
        ((legsComm_smul k r (E.overCell_map₂ (mkHom₂ η))).of_eq rfl (hH.map₂_smul _ _).symm) rfl
    exact (congrArg K.map₂ h).trans (hK.map₂_smul _ _)
  · have h₁ : ∃ θ : H ⟶ ((toInduced H).comp E.lift).comp H,
        ∀ b, Bicategory.IsEquivalence (θ.app b) := by
      have h : ∃ θ : (toInduced H).comp InducedBicategory.forget.toPseudofunctor ⟶
          (toInduced H).comp (E.lift.comp H), ∀ b, Bicategory.IsEquivalence (θ.app b) :=
        ⟨Pseudofunctor.StrongTrans.preWhisker (toInduced H) E.trans, fun b => hid _⟩
      rwa [toInduced_comp_forget, ← Pseudofunctor.comp_assoc] at h
    have h₂ : ∃ θ : H ⟶ (Pseudofunctor.id B).comp H, ∀ b, Bicategory.IsEquivalence (θ.app b) := by
      rw [Pseudofunctor.id_comp]
      exact ⟨𝟙 H, fun b => hid _⟩
    obtain ⟨θ, hθ⟩ := h₁
    obtain ⟨ε, hε⟩ := h₂
    obtain ⟨η, -⟩ := exists_equivalenceBetweenEnds H ε hε θ hθ
    have h : ∃ τ : (Pseudofunctor.id B).comp K ⟶ ((toInduced H).comp E.lift).comp K,
        ∀ b, Bicategory.IsEquivalence (τ.app b) :=
      ⟨Pseudofunctor.StrongTrans.postWhisker η.hom K, fun b => ⟨K.map (η.inv.app b),
        ⟨(K.mapId _).symm ≪≫ K.map₂Iso (MonoidalBicategory.modIso η.unit b) ≪≫ K.mapComp _ _⟩,
        ⟨(K.mapComp _ _).symm ≪≫ K.map₂Iso (MonoidalBicategory.modIso η.counit b) ≪≫
          K.mapId _⟩⟩⟩
    rw [Pseudofunctor.id_comp, Pseudofunctor.comp_assoc] at h
    exact h

end FurtherProofs.EmergentFermions

end
