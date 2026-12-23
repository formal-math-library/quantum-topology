/-
The bicategory structure of the sylleptic centre of a fusion 2-category.
-/
import Canon.HigherFusion.FusionTwo.SyllepticCentre
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SubcategorySemisimple
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.AdjointNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SumNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CentralSum

/-!
# 1-morphisms of the sylleptic centre

The 1-morphisms that are compatible with the trivialisations of two objects of the sylleptic centre
are closed under retracts, finite sums and adjoints. So the sylleptic centre of a fusion 2-category
has finite semisimple categories of 1-morphisms with adjoints.

## Main results

* `HigherFusion.CentreNondegenerate.isCompatible_of_retract`,
  `HigherFusion.CentreNondegenerate.isCompatible_of_sum`,
  `HigherFusion.CentreNondegenerate.isCompatible_of_adjunction`: the closure properties.
* `HigherFusion.CentreNondegenerate.isFiniteSemisimple_syllepticCentre`,
  `HigherFusion.CentreNondegenerate.hasAdjoints_syllepticCentre`: the categories of 1-morphisms.
-/

universe z w v u

open CategoryTheory CategoryTheory.Limits Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.CentreNondegenerate

open FurtherProofs.EmergentFermions (tensorHom₂_sum sum_whiskerRight)

variable {M : Type u} [Bicategory.{w, v} M]

section

variable {S : TensorAssociator M} {φ : S.tensor ⟶ S.tensor} {p p' : M × M}

/-- A trivialisation of a component, as a comparison with the identity transformation. -/
def toId (η : φ.app p ≅ 𝟙 _) : φ.app p ≅ (𝟙 S.tensor : S.tensor ⟶ S.tensor).app p :=
  η

/-- Trivialisations commute with the square of a transformation at a 1-morphism when they are the
components of a modification to the identity there. -/
theorem commutesWith_iff {η : φ.app p ≅ 𝟙 _} {η' : φ.app p' ≅ 𝟙 _} {q : p ⟶ p'} :
    CommutesWith φ η η' q ↔ S.tensor.map q ◁ (toId η').hom ≫
      ((𝟙 S.tensor : S.tensor ⟶ S.tensor).naturality q).hom =
        (φ.naturality q).hom ≫ (toId η).hom ▷ S.tensor.map q := by
  have h := (Iso.eq_comp_inv (λ_ (S.tensor.map q))
    (f := S.tensor.map q ◁ η'.hom ≫ (ρ_ (S.tensor.map q)).hom)
    (g := (φ.naturality q).hom ≫ η.hom ▷ S.tensor.map q))
  rw [Category.assoc, Category.assoc] at h
  exact h.symm.trans eq_comm

end

variable {MB : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors} {a b : SyllepticCentre Br}

/-- Retracts of compatible 1-morphisms are compatible. -/
theorem isCompatible_of_retract {f g : a.obj ⟶ b.obj} (r : Retract f g)
    (hg : SyllepticCentre.IsCompatible a b g) : SyllepticCentre.IsCompatible a b f := fun y =>
  commutesWith_iff.2 <| Pseudofunctor.StrongTrans.commutes_of_retract
    (r.map ((Bicategory.Prod.sectL M y).toPseudofunctor.mapFunctor a.obj b.obj))
    (commutesWith_iff.1 (hg y))

/-- The right adjoint of a compatible 1-morphism is compatible. -/
theorem isCompatible_of_adjunction {f : a.obj ⟶ b.obj} {g : b.obj ⟶ a.obj} (adj : f ⊣ g)
    (hf : SyllepticCentre.IsCompatible a b f) : SyllepticCentre.IsCompatible b a g := fun y =>
  commutesWith_iff.2 <| Pseudofunctor.StrongTrans.commutes_of_adjunction
    ((Bicategory.Prod.sectL M y).toPseudofunctor.mapAdjunction adj) (commutesWith_iff.1 (hf y))

/-- The left adjoint of a compatible 1-morphism is compatible. -/
theorem isCompatible_of_adjunction' {f : a.obj ⟶ b.obj} {g : b.obj ⟶ a.obj} (adj : f ⊣ g)
    (hg : SyllepticCentre.IsCompatible b a g) : SyllepticCentre.IsCompatible a b f := fun y =>
  commutesWith_iff.2 <| Pseudofunctor.StrongTrans.commutes_of_adjunction'
    ((Bicategory.Prod.sectL M y).toPseudofunctor.mapAdjunction adj) (commutesWith_iff.1 (hg y))

variable {k : Type z} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- Sums of compatible 1-morphisms are compatible. -/
theorem isCompatible_of_sum (hM : MB.IsLinear k) {J : Type*} (s : Finset J) {f : a.obj ⟶ b.obj}
    {g : J → (a.obj ⟶ b.obj)} (i : ∀ j, g j ⟶ f) (p : ∀ j, f ⟶ g j)
    (hs : ∑ j ∈ s, p j ≫ i j = 𝟙 f)
    (hg : ∀ j ∈ s, SyllepticCentre.IsCompatible a b (g j)) :
    SyllepticCentre.IsCompatible a b f := fun y => by
  have := hM.toLocallyLinear
  refine commutesWith_iff.2 <| Pseudofunctor.StrongTrans.commutes_of_sum
    (f := f ×ₘ 𝟙 y) (g := fun j => g j ×ₘ 𝟙 y) (s := s) (fun j => p j ×ₘ 𝟙 (𝟙 y))
    (fun j => i j ×ₘ 𝟙 (𝟙 y)) ?_ fun j hj => commutesWith_iff.1 (hg j hj y)
  rw [← sum_whiskerRight (k := k)]
  have e (j : J) : MB.tensor.map₂ ((p j ×ₘ 𝟙 (𝟙 y)) ≫ (i j ×ₘ 𝟙 (𝟙 y)) :
      (f ×ₘ 𝟙 y) ⟶ (f ×ₘ 𝟙 y)) = MB.tensorHom₂ (p j ≫ i j) (𝟙 (𝟙 y)) :=
    congrArg MB.tensor.map₂ (Prod.ext rfl (Category.comp_id (𝟙 (𝟙 y))))
  have h : ∑ j ∈ s, MB.tensor.map₂ ((p j ×ₘ 𝟙 (𝟙 y)) ≫ (i j ×ₘ 𝟙 (𝟙 y)) :
      (f ×ₘ 𝟙 y) ⟶ (f ×ₘ 𝟙 y)) = 𝟙 _ := by
    rw [Finset.sum_congr rfl fun j _ => e j, ← tensorHom₂_sum hM, hs]
    exact MB.tensor.map₂_id _
  rw [h, id_whiskerRight]

/-- Composition in the sylleptic centre is linear. -/
theorem locallyLinear_syllepticCentre [LocallyLinear k M] :
    LocallyLinear k (SyllepticCentre Br) where
  homFinite a b := ⟨fun f g =>
    have := (LocallyLinear.homFinite (k := k) a.obj b.obj).finiteDimensional_hom f.1 g.1
    FiniteDimensional.of_injective
      (⟨⟨fun η => η.hom, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (f ⟶ g) →ₗ[k] (f.1 ⟶ g.1))
      fun _ _ => ObjectProperty.hom_ext _⟩
  whiskerLeft_add f _ _ η θ :=
    ObjectProperty.hom_ext _ (LocallyLinear.whiskerLeft_add (k := k) f.1 η.hom θ.hom)
  whiskerLeft_smul f _ _ r η :=
    ObjectProperty.hom_ext _ (LocallyLinear.whiskerLeft_smul (k := k) f.1 r η.hom)
  add_whiskerRight η θ h :=
    ObjectProperty.hom_ext _ (LocallyLinear.add_whiskerRight (k := k) η.hom θ.hom h.1)
  smul_whiskerRight r η h :=
    ObjectProperty.hom_ext _ (LocallyLinear.smul_whiskerRight (k := k) r η.hom h.1)

/-- The categories of 1-morphisms of the sylleptic centre are finite semisimple. -/
theorem isFiniteSemisimple_syllepticCentre (hM : MB.IsLinear k)
    (hS : Linear.IsFiniteSemisimple k (a.obj ⟶ b.obj)) : Linear.IsFiniteSemisimple k (a ⟶ b) := by
  let V : (a ⟶ b) ⥤ (a.obj ⟶ b.obj) := (SyllepticCentre.IsCompatible a b).ι
  have : V.Full := inferInstanceAs (SyllepticCentre.IsCompatible a b).ι.Full
  have : V.Faithful := inferInstanceAs (SyllepticCentre.IsCompatible a b).ι.Faithful
  have : V.Additive := ⟨rfl⟩
  have : V.Linear k := ⟨fun _ _ => rfl⟩
  refine Reduction.isFiniteSemisimple_of_closed V
    (fun f g t => ⟨⟨g, isCompatible_of_retract t f.2⟩, ⟨Iso.refl _⟩⟩) (fun {n} f => ?_) hS
  have := hS.1
  let c := biproduct.bicone fun i => V.obj (f i)
  exact ⟨⟨c.pt, isCompatible_of_sum hM Finset.univ c.ι c.π biproduct.total fun j _ => (f j).2⟩, c,
    ⟨biproduct.isBilimit _⟩, ⟨Iso.refl _⟩⟩

omit [∀ a b : M, Preadditive (a ⟶ b)] in
/-- 1-morphisms of the sylleptic centre have adjoints if those below have. -/
theorem hasAdjoints_syllepticCentre (f : a ⟶ b) (hf : HasAdjoints f.1) : HasAdjoints f := by
  obtain ⟨⟨g, ⟨adj⟩⟩, ⟨g', ⟨adj'⟩⟩⟩ := hf
  exact ⟨⟨⟨g, isCompatible_of_adjunction adj f.2⟩, ⟨⟨ObjectProperty.homMk adj.unit,
      ObjectProperty.homMk adj.counit, ObjectProperty.hom_ext _ adj.left_triangle,
      ObjectProperty.hom_ext _ adj.right_triangle⟩⟩⟩,
    ⟨⟨g', isCompatible_of_adjunction' adj' f.2⟩, ⟨⟨ObjectProperty.homMk adj'.unit,
      ObjectProperty.homMk adj'.counit, ObjectProperty.hom_ext _ adj'.left_triangle,
      ObjectProperty.hom_ext _ adj'.right_triangle⟩⟩⟩⟩

end HigherFusion.CentreNondegenerate
