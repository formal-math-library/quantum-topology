/-
Projections of a sum of equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.PointedMonad
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.SumObject

/-!
# Projections of a sum of equivariant objects

The projections of a sum of equivariant objects have squares determined by the inclusions, and
respect the merging cells because their composites with the inclusions do.

* `HigherFusion.Reduction.MergeData.Equivariant.exists_sumProj`: the projections.
-/

universe w w' v u

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C}
  (η θ : StrongTrans F G) {a b c : B}

/-- The law at a composite and at its first factor gives the law at the second, whiskered. -/
theorem whiskerLeft_squareComm_of_comp {f : a ⟶ b} {g : b ⟶ c} {σa : η.app a ⟶ θ.app a}
    {σb : η.app b ⟶ θ.app b} {σc : η.app c ⟶ θ.app c}
    (hf : SquareComm (η.naturality f) (θ.naturality f) σa σb)
    (h : SquareComm (η.naturality (f ≫ g)) (θ.naturality (f ≫ g)) σa σc) :
    F.map f ◁ (F.map g ◁ σc ≫ (θ.naturality g).hom) =
      F.map f ◁ ((η.naturality g).hom ≫ σb ▷ G.map g) := by
  have hp : SquareComm (sqVPaste (η.naturality f) (η.naturality g))
      (sqVPaste (θ.naturality f) (θ.naturality g)) σa σc :=
    SquareComm.of_split_legs (r := (G.mapComp f g).hom) (G.mapComp f g).inv_hom_id
      (LegsComm.inv _ _ (η.legsComm_mapComp f g)) (LegsComm.inv _ _ (θ.legsComm_mapComp f g)) h
  unfold SquareComm at hf hp
  simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc] at hp
  rw [← cancel_mono ((α_ _ _ _).inv ≫ (θ.naturality f).hom ▷ G.map g ≫ (α_ _ _ _).hom)]
  calc _ = (α_ (F.map f) (F.map g) (η.app c)).inv ≫ ((F.map f ≫ F.map g) ◁ σc ≫
        (α_ _ _ _).hom ≫ F.map f ◁ (θ.naturality g).hom ≫ (α_ _ _ _).inv ≫
          (θ.naturality f).hom ▷ G.map g ≫ (α_ _ _ _).hom) := by bicategory
    _ = F.map f ◁ (η.naturality g).hom ⊗≫ ((η.naturality f).hom ≫ σa ▷ G.map f) ▷ G.map g ≫
          (α_ _ _ _).hom := by rw [hp]; bicategory
    _ = _ := by rw [← hf]; bicategory

end CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.MergeData.Equivariant

variable {k : Type w} [Field k] {M : Type u} [Bicategory.{w', v} M]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k M]
  {K : Type} [Mul K] {D : MergeData K M} [∀ g, (D.T g).IsLinear k]
  [∀ a b : M, HasFiniteBiproducts (a ⟶ b)] {n : ℕ} (c : Fin n → D.Equivariant) {X : M}
  (E : SumData (fun i ↦ (c i).obj) X)

include k in
/-- The squares of the projections. -/
theorem exists_sumProjPointed (i : Fin n) :
    ∃ τ : ∀ g, E.π i ≫ (c i).pt g ≅ sumPt c E g ≫ (D.T g).map (E.π i),
      Pointed.IsCompat (sumInclPointed (k := k) c E i ≫
          (⟨E.π i, τ⟩ : (⟨X, sumPt c E⟩ : Pointed D.T) ⟶ (c i).toPointed))
        (𝟙 (c i).toPointed) (E.unit i).hom := by
  let σ : ∀ (j : Fin n) g, E.ι j ≫ sumPt c E g ≅ (c j).pt g ≫ (D.T g).map (E.ι j) :=
    fun j g ↦ (sumInclPointed (k := k) c E j).sq g
  have hex : ∀ g, ∃ τ : E.π i ≫ (c i).pt g ≅ sumPt c E g ≫ (D.T g).map (E.π i),
      (E.unit i).hom ▷ (c i).pt g ≫ (Pointed.idSq (c i).toPointed g).hom =
        (α_ _ _ _).hom ≫ E.ι i ◁ τ.hom ≫ (α_ _ _ _).inv ≫
          (σ i g).hom ▷ (D.T g).map (E.π i) ≫ (α_ _ _ _).hom ≫
          (c i).pt g ◁ ((D.T g).mapComp (E.ι i) (E.π i)).inv ≫
            (c i).pt g ◁ (D.T g).map₂ (E.unit i).hom := fun g ↦ by
    let θ : E.ι i ≫ E.π i ≫ (c i).pt g ≅ E.ι i ≫ sumPt c E g ≫ (D.T g).map (E.π i) :=
      (α_ _ _ _).symm ≪≫ whiskerRightIso (E.unit i) _ ≪≫ Pointed.idSq (c i).toPointed g ≪≫
        whiskerLeftIso _ ((D.T g).map₂Iso (E.unit i)).symm ≪≫
        whiskerLeftIso _ ((D.T g).mapComp (E.ι i) (E.π i)) ≪≫ (α_ _ _ _).symm ≪≫
        (whiskerRightIso (σ i g) _).symm ≪≫ α_ _ _ _
    have hz : ∀ j, j ≠ i → IsZero (E.ι j ≫ E.π i ≫ (c i).pt g) ∧
        IsZero (E.ι j ≫ sumPt c E g ≫ (D.T g).map (E.π i)) := fun j hj ↦
      ⟨(isZero_comp_left k (E.orth hj) _).of_iso (α_ _ _ _).symm,
        (isZero_comp_right k _ ((isZero_map k (D.T g) (E.orth hj)).of_iso
          ((D.T g).mapComp _ _).symm)).of_iso
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (σ j g) _ ≪≫
            α_ _ _ _)⟩
    obtain ⟨τ, hτ⟩ := E.exists_iso_whiskerLeft_eq (k := k) fun j ↦
      if h : j = i then (by subst h; exact θ) else IsZero.iso (hz j h).1 (hz j h).2
    refine ⟨τ, ?_⟩
    have e := hτ i
    simp only [dif_pos] at e
    rw [e]
    simp [← Bicategory.whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]
  choose τ hτ using hex
  refine ⟨τ, fun g ↦ ?_⟩
  change (E.unit i).hom ▷ (c i).pt g ≫ (Pointed.idSq (c i).toPointed g).hom =
    (Pointed.compSq (sumInclPointed (k := k) c E i) (⟨E.π i, τ⟩ :
      (⟨X, sumPt c E⟩ : Pointed D.T) ⟶ (c i).toPointed) g).hom ≫ _
  rw [hτ g]
  simp [Pointed.compSq, sqVPaste, σ]
  rfl

include k in
/-- The projections of a sum are equivariant. -/
theorem exists_sumProj (i : Fin n) :
    ∃ τ : ∀ g, E.π i ≫ (c i).pt g ≅ sumPt c E g ≫ (D.T g).map (E.π i),
      Mem (sumObject (k := k) c E) (c i) ⟨E.π i, τ⟩ ∧
      Pointed.IsCompat (sumInclPointed (k := k) c E i ≫
          (⟨E.π i, τ⟩ : (⟨X, sumPt c E⟩ : Pointed D.T) ⟶ (c i).toPointed))
        (𝟙 (c i).toPointed) (E.unit i).hom := by
  obtain ⟨τ, hτ⟩ := exists_sumProjPointed (k := k) c E i
  let P : (sumObject (k := k) c E).toPointed ⟶ (c i).toPointed := ⟨E.π i, τ⟩
  refine ⟨τ, mem_iff.2 fun g h u p ↦ ?_, hτ⟩
  refine E.whiskerLeft_injective (k := k) fun j ↦ ?_
  refine Pseudofunctor.StrongTrans.whiskerLeft_squareComm_of_comp (D.prodTrans p)
    (Pointed.ptTrans D.T u) (mem_iff.1 (sumIncl (k := k) c E j).2 p) (g := P) ?_
  by_cases hj : j = i
  · subst hj
    exact mem_iff.1 (mem_of_iso (Pointed.isoMk (E.unit j) hτ) (mem_id (c j))) p
  · exact (isZero_comp_left k (E.orth hj) _).eq_of_src _ _

end HigherFusion.Reduction.MergeData.Equivariant
