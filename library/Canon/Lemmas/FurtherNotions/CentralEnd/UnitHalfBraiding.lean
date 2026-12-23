import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.Supplements.FusionTwo.EndUnitBraided.Gray
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Monoidal

/-!
# The half-braiding of the unit of a linear Gray category

The endomorphisms of an object of a linear Gray category form a monoidal 2-category, in which the
unit passes every object through the two unitors.  Since associators and unitors are equalities of
objects, so is this half-braiding, with all its cells.

## Main results

* `FurtherNotions.CentralEnd.arr_unitBraid`: the unit passes an object by an equality.
* `FurtherNotions.CentralEnd.exists_unitMonoidality`: the monoidality cells are equalities.
-/

universe w u

open CategoryTheory Bicategory
open HigherFusion hiding idCell
open LinearTwoCat FurtherProofs.MultifusionClassification AdditionalLemmas.EndUnit
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherNotions.CentralEnd

section Bicategory

variable {B : Type*} [Bicategory B] {a b c a' b' c' : B} {f g h : a ⟶ b}

/-- An equality of objects is an identity. -/
theorem arr_eqToHom (h : a = b) : arr (eqToHom h) = idArr a := by
  subst h; rfl

/-- An equality is an identity. -/
theorem cell_eq_idCell {η : f ⟶ g} (h : ∃ e, η = eqToHom e) : cell η = idCell (arr f) := by
  obtain ⟨e, rfl⟩ := h
  exact cell_eqToHom e

/-- An equality before a 2-morphism changes nothing. -/
theorem cell_comp_of_left {η : f ⟶ g} (θ : g ⟶ h) (hη : ∃ e, η = eqToHom e) :
    cell (η ≫ θ) = cell θ := by
  obtain ⟨e, rfl⟩ := hη
  exact cell_eqToHom_comp e θ

/-- An equality after a 2-morphism changes nothing. -/
theorem cell_comp_of_right (η : f ⟶ g) {θ : g ⟶ h} (hθ : ∃ e, θ = eqToHom e) :
    cell (η ≫ θ) = cell η := by
  obtain ⟨e, rfl⟩ := hθ
  exact cell_comp_eqToHom η e

/-- 2-morphisms that agree up to equalities of their ends agree with their ends. -/
theorem cell_of_sameCell {f' g' : a ⟶ b} {η : f ⟶ g} {θ : f' ⟶ g'} (h : SameCell η θ) :
    cell η = cell θ := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp

/-- An invertible 2-morphism that is an equality. -/
theorem exists_eqToIso {i : f ≅ g} (h : ∃ e, i.hom = eqToHom e) : ∃ e, i = eqToIso e :=
  ⟨h.choose, Iso.ext h.choose_spec⟩

/-- The comparison of 1-morphisms that equalities mark is an equality. -/
theorem exists_of_isCanonical {mf : (equalityCompanionSystem B).Marked f}
    {mg : (equalityCompanionSystem B).Marked g} (hf : ∃ e, mf.iso.hom = eqToHom e)
    (hg : ∃ e, mg.iso.hom = eqToHom e) {η : f ⟶ g}
    (h : (equalityCompanionSystem B).IsCanonical η) : ∃ e, η = eqToHom e := by
  obtain ⟨e, h⟩ := h.out
  rw [← Iso.eq_comp_inv, Category.assoc] at h
  rw [h]
  exact exists_comp_eqToHom hf (exists_comp_eqToHom ⟨_, rfl⟩ (exists_inv_eqToHom hg))

variable [Strict B]

/-- Whiskering with an identity changes nothing. -/
theorem cell_whiskerRight_of_id (θ : f ⟶ g) {p : b ⟶ c} (hp : ∃ d, arr p = idArr d) :
    cell (θ ▷ p) = cell θ := by
  obtain ⟨d, hp⟩ := hp
  rw [cell_whiskerRight_eq, hp, rwhisker_id]

/-- Whiskering with an identity changes nothing. -/
theorem cell_whiskerLeft_of_id {p : c ⟶ a} (θ : f ⟶ g) (hp : ∃ d, arr p = idArr d) :
    cell (p ◁ θ) = cell θ := by
  obtain ⟨d, hp⟩ := hp
  rw [cell_whiskerLeft_eq, hp, lwhisker_id]

/-- A composite of identities is an identity. -/
theorem exists_arr_comp {p : a ⟶ b} {q : b ⟶ c} (hp : ∃ d, arr p = idArr d)
    (hq : ∃ d, arr q = idArr d) : ∃ d, arr (p ≫ q) = idArr d := by
  obtain ⟨d, hq⟩ := hq
  rw [arr_comp_eq, hq, hcomp_id]
  exact hp

/-- A pasting of two squares whose horizontal sides are identities. -/
theorem cell_pasteNat {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'}
    {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ w)
    (h₁ : ∃ d, arr x₁ = idArr d) (h₂ : ∃ d, arr x₂' = idArr d) :
    cell (pasteNat n₁ n₂).hom = vcomp (cell n₁.hom) (cell n₂.hom) := by
  rw [← cell_whiskerRight_of_id n₁.hom h₂, ← cell_whiskerLeft_of_id n₂.hom h₁]
  simp [pasteNat]

/-- A pasting with an equality on the left. -/
theorem cell_pasteNat_left {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'}
    {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} {n₁ : u ≫ x₁' ≅ x₁ ≫ v} (n₂ : v ≫ x₂' ≅ x₂ ≫ w)
    (h₁ : ∃ e, n₁.hom = eqToHom e) (hx : ∃ d, arr x₁ = idArr d) :
    cell (pasteNat n₁ n₂).hom = cell n₂.hom := by
  obtain ⟨e, h₁⟩ := h₁
  rw [← cell_whiskerLeft_of_id n₂.hom hx]
  simp [pasteNat, h₁]

/-- A pasting with an equality on the right. -/
theorem cell_pasteNat_right {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'}
    {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v) {n₂ : v ≫ x₂' ≅ x₂ ≫ w}
    (h₂ : ∃ e, n₂.hom = eqToHom e) (hx : ∃ d, arr x₂' = idArr d) :
    cell (pasteNat n₁ n₂).hom = cell n₁.hom := by
  obtain ⟨e, h₂⟩ := h₂
  rw [← cell_whiskerRight_of_id n₁.hom hx]
  simp [pasteNat, h₂]

/-- A pasting of equalities is an equality. -/
theorem exists_pasteNat {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'}
    {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} {n₁ : u ≫ x₁' ≅ x₁ ≫ v} {n₂ : v ≫ x₂' ≅ x₂ ≫ w}
    (h₁ : ∃ e, n₁.hom = eqToHom e) (h₂ : ∃ e, n₂.hom = eqToHom e) :
    ∃ e, (pasteNat n₁ n₂).hom = eqToHom e :=
  exists_comp_eqToHom (SameCell.associator_inv _ _ _) (exists_comp_eqToHom
    (exists_whiskerRight_eqToHom _ h₁) (exists_comp_eqToHom (SameCell.associator_hom _ _ _)
      (exists_comp_eqToHom (exists_whiskerLeft_eqToHom _ h₂) (SameCell.associator_inv _ _ _))))

end Bicategory

section Bicategory

variable {B : Type*} [Bicategory B] [Strict B] {a b c d p p₁ p₂ p₃ p₄ p₅ : B}

/-- A composite of 1-morphisms that equalities mark is marked by an equality. -/
theorem exists_iso_comp {f : a ⟶ b} {g : b ⟶ c} {mf : (equalityCompanionSystem B).Marked f}
    {mg : (equalityCompanionSystem B).Marked g} (hf : ∃ e, mf.iso.hom = eqToHom e)
    (hg : ∃ e, mg.iso.hom = eqToHom e) :
    ∃ e, ((equalityCompanionSystem B).markedComp f g).iso.hom = eqToHom e := by
  refine exists_comp_eqToHom (exists_whiskerRight_eqToHom g hf)
    (exists_comp_eqToHom (exists_whiskerLeft_eqToHom _ hg) ?_)
  obtain ⟨⟨rfl⟩, i⟩ := mf
  obtain ⟨⟨rfl⟩, j⟩ := mg
  exact ⟨Strict.id_comp (𝟙 a), congrArg Iso.hom (Strict.leftUnitor_eqToIso (𝟙 a))⟩

/-- The comparison of an inverse with an identity is an equality. -/
theorem exists_cancelIso {φ : (equalityCompanionSystem B).Tight a b}
    {ψ : (equalityCompanionSystem B).Tight b a}
    (h : (equalityCompanionSystem B).trans φ ψ = (equalityCompanionSystem B).refl a) :
    ∃ e, ((equalityCompanionSystem B).cancelIso h).hom = eqToHom e :=
  exists_of_isCanonical (exists_iso_comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
    (Companions.isCanonical_cancelIso h)

omit [Strict B] in
/-- The comparison of 1-morphisms that equalities mark is an equality. -/
theorem exists_comparison_inv {f g : a ⟶ b} {mf : (equalityCompanionSystem B).Marked f}
    {mg : (equalityCompanionSystem B).Marked g} (hf : ∃ e, mf.iso.hom = eqToHom e)
    (hg : ∃ e, mg.iso.hom = eqToHom e) (h : mf.tight = mg.tight) :
    ∃ e, ((equalityCompanionSystem B).comparison f g h).inv = eqToHom e :=
  exists_inv_eqToHom (exists_of_isCanonical hf hg (Companions.isCanonical_comparison _ f g h))

/-- The pasting of the monoidality cell of the unit is an equality when its parts are. -/
theorem exists_unitPaste {l₁ : b ⟶ c} {a₁ : b ⟶ p₁} {l : p₁ ⟶ c} {i : c ⟶ p₂} {r : p₂ ⟶ c}
    {a₂ : p₂ ⟶ p₃} {r₂ : p₃ ⟶ c} {i₂ : c ⟶ p₃} {i₁ : c ⟶ p₄} {r₁ : p₄ ⟶ c} {a₃ : p₄ ⟶ p₅}
    {l₂ : p₅ ⟶ c} {h₁ : b ⟶ p₄} {h₂ : p₅ ⟶ p₃}
    {eL : l₁ ≅ a₁ ≫ l} {eR : r ≅ a₂ ≫ r₂} {eM : r₁ ≅ a₃ ≫ l₂} {ε : i ≫ r ≅ 𝟙 c}
    {u₂ : 𝟙 p₃ ≅ r₂ ≫ i₂} {u₁ : 𝟙 c ≅ i₁ ≫ r₁} {s₁ : h₁ ≅ l₁ ≫ i₁} {s₂ : h₂ ≅ l₂ ≫ i₂}
    (hL : ∃ e, eL.hom = eqToHom e) (hR : ∃ e, eR.hom = eqToHom e) (hM : ∃ e, eM.hom = eqToHom e)
    (hε : ∃ e, ε.hom = eqToHom e) (hu₂ : ∃ e, u₂.hom = eqToHom e) (hu₁ : ∃ e, u₁.hom = eqToHom e)
    (hs₁ : ∃ e, s₁.hom = eqToHom e) (hs₂ : ∃ e, s₂.hom = eqToHom e) :
    ∃ e, (unitPaste eL eR eM ε u₂ u₁ s₁ s₂).hom = eqToHom e := by
  obtain ⟨eL', rfl⟩ := exists_eqToIso hL
  obtain ⟨eR', rfl⟩ := exists_eqToIso hR
  obtain ⟨eM', rfl⟩ := exists_eqToIso hM
  obtain ⟨ε', rfl⟩ := exists_eqToIso hε
  obtain ⟨u₂', rfl⟩ := exists_eqToIso hu₂
  obtain ⟨u₁', rfl⟩ := exists_eqToIso hu₁
  obtain ⟨s₁', rfl⟩ := exists_eqToIso hs₁
  obtain ⟨s₂', rfl⟩ := exists_eqToIso hs₂
  have e : a₁ ≫ (l ≫ i) ≫ a₂ = h₁ ≫ a₃ ≫ h₂ := calc
    a₁ ≫ (l ≫ i) ≫ a₂ = (a₁ ≫ l) ≫ i ≫ a₂ ≫ 𝟙 p₃ := by simp only [Strict.assoc, Strict.comp_id]
    _ = l₁ ≫ (i ≫ a₂ ≫ r₂) ≫ i₂ := by rw [← eL', u₂']; simp only [Strict.assoc]
    _ = l₁ ≫ (i₁ ≫ a₃ ≫ l₂) ≫ i₂ := by rw [← eR', ← eM', ε', u₁']
    _ = h₁ ≫ a₃ ≫ h₂ := by rw [s₁', s₂']; simp only [Strict.assoc]
  exact ⟨e, by simp [unitPaste, bicategoricalIsoComp, Strict.associator_eqToIso,
    Strict.rightUnitor_eqToIso]⟩

end Bicategory

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) (i : ι)

/-! ### The tensor product -/

/-- A tensor product of equalities is an equality. -/
theorem exists_tensor_eqToHom {a a' b b' : D.hom i i} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {η : f ⟶ f'}
    {θ : g ⟶ g'} (h : ∃ e, η = eqToHom e) (h' : ∃ e, θ = eqToHom e) :
    ∃ e, (D.monoidalBicategory i).tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ) = eqToHom e :=
  exists_map₂_eqToHom _ (exists_prod_eqToHom h h')

/-- The comparison of the tensor product at two composites is an interchange. -/
theorem cell_mapComp {a a' a'' b b' b'' : D.hom i i} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b'') : cell ((D.monoidalBicategory i).tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom =
      lwhisker (rightArr D b (arr f))
        (rwhisker (cross D (arr f') (arr g)) (leftArr D a'' (arr g'))) :=
  (cell_of_sameCell (D.sameCell_mapComp i (f ×ₘ g) (f' ×ₘ g'))).trans
    ((cell_whiskerLeft_eq _ _).trans (congrArg _ (cell_whiskerRight_eq _ _)))

/-- An interchange with an identity is an equality. -/
theorem exists_interchange_eqToHom {a a' b b' : D.hom i i} {f : a ⟶ a'} {g : b ⟶ b'}
    (h : arr f = idArr a ∨ arr g = idArr b) : ∃ e, (D.interchange f g).hom = eqToHom e := by
  rcases h with h | h
  · cases h
    exact ⟨_, D.interchange_id_left a g⟩
  · cases h
    exact ⟨_, D.interchange_id_right f b⟩

/-- The comparison of the tensor product at two composites is an equality when one of the inner
1-morphisms is an identity. -/
theorem exists_mapComp {a a' a'' b b' b'' : D.hom i i} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b'') (h : arr f' = idArr a' ∨ arr g = idArr b) :
    ∃ e, ((D.monoidalBicategory i).tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom = eqToHom e :=
  exists_eqToHom_of_sameCell (D.sameCell_mapComp i (f ×ₘ g) (f' ×ₘ g'))
    (exists_whiskerLeft_eqToHom _ (exists_whiskerRight_eqToHom _
      (exists_interchange_eqToHom D i h)))

/-- Tensoring with an object on the left preserves composites up to an equality. -/
theorem exists_leftComp (x : D.hom i i) {a b c : D.hom i i} (f : a ⟶ b) (g : b ⟶ c) : ∃ e,
    (leftComp (S := (D.monoidalBicategory i).toTensorAssociator) x f g).hom = eqToHom e :=
  exists_comp_eqToHom (exists_tensor_eqToHom D i
      (exists_inv_eqToHom (exists_unitors D i (𝟙 x)).1) ⟨rfl, rfl⟩)
    (exists_mapComp D i (𝟙 x) (𝟙 x) f g (Or.inl rfl))

/-- Tensoring with an object on the right preserves composites up to an equality. -/
theorem exists_rightComp {a b c : D.hom i i} (f : a ⟶ b) (g : b ⟶ c) (x : D.hom i i) : ∃ e,
    (rightComp (S := (D.monoidalBicategory i).toTensorAssociator) f g x).hom = eqToHom e :=
  exists_comp_eqToHom (exists_tensor_eqToHom D i ⟨rfl, rfl⟩
      (exists_inv_eqToHom (exists_unitors D i (𝟙 x)).2))
    (exists_mapComp D i f g (𝟙 x) (𝟙 x) (Or.inr rfl))

/-- Tensoring with an object on the left preserves identities up to an equality. -/
theorem exists_leftId (x a : D.hom i i) : ∃ e,
    ((tensorLeftBy (D.monoidalBicategory i).toTensorAssociator x).mapId a).hom = eqToHom e :=
  exists_comp_eqToHom (exists_tensor_eqToHom D i ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (D.exists_mapId_eq i (x, a))

/-- Tensoring with an object on the right preserves identities up to an equality. -/
theorem exists_rightId (a x : D.hom i i) : ∃ e,
    ((tensorRightBy (D.monoidalBicategory i).toTensorAssociator x).mapId a).hom = eqToHom e :=
  exists_comp_eqToHom (exists_tensor_eqToHom D i ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (D.exists_mapId_eq i (a, x))

/-- The tensor product of 1-morphisms that equalities mark is marked by an equality. -/
theorem exists_iso_tensor {a a' b b' : D.hom i i} {f : a ⟶ a'} {g : b ⟶ b'}
    {mf : (D.strictTensor i).companions.toCompanions.Marked f}
    {mg : (D.strictTensor i).companions.toCompanions.Marked g}
    (hf : ∃ e, mf.iso.hom = eqToHom e) (hg : ∃ e, mg.iso.hom = eqToHom e) :
    ∃ e, (TensorCompanions.markedTensor (D.strictTensor i).companions f g).iso.hom = eqToHom e := by
  refine exists_comp_eqToHom (exists_tensor_eqToHom D i hf hg) ?_
  obtain ⟨⟨rfl⟩, i'⟩ := mf
  obtain ⟨⟨rfl⟩, j⟩ := mg
  exact D.exists_mapId_eq i (a, b)

/-! ### The half-braiding of the unit -/

/-- A 1-morphism tensored with an object on the right. -/
theorem arr_tensorHom_id {a a' : D.hom i i} (f : a ⟶ a') (b : D.hom i i) :
    arr ((D.monoidalBicategory i).tensorHom f (𝟙 b)) = rightArr D b (arr f) := by
  refine (arr_comp_eq (((D.right b).map a a').obj f) (((D.left a').map b b).obj (𝟙 b))).trans ?_
  rw [(D.left a').map_id, arr_id, hcomp_id]
  rfl

/-- A 1-morphism tensored with an object on the left. -/
theorem arr_id_tensorHom (a : D.hom i i) {b b' : D.hom i i} (g : b ⟶ b') :
    arr ((D.monoidalBicategory i).tensorHom (𝟙 a) g) = leftArr D a (arr g) := by
  have h : ((D.right b).map a a).obj (𝟙 a) ≫ ((D.left a).map b b').obj g =
      ((D.left a).map b b').obj g := by rw [(D.right b).map_id, Strict.id_comp]
  exact congrArg arr h

/-- Associators are identities. -/
theorem exists_arr_assocApp (a b c : D.hom i i) :
    ∃ d, arr ((D.monoidalBicategory i).assocApp a b c) = idArr d :=
  ⟨_, arr_eqToHom (D.tensor_assoc a b c)⟩

/-- **The unit of a linear Gray category passes an object by an identity.** -/
theorem arr_unitBraid (x : D.hom i i) :
    arr ((unitBraid (D.monoidalBicategory i)).app x) = idArr x := by
  refine (arr_comp_eq ((D.monoidalBicategory i).tensorUnit.lApp x)
    ((D.monoidalBicategory i).tensorUnit.rInvApp x)).trans ?_
  have h₁ : arr ((D.monoidalBicategory i).tensorUnit.lApp x) = idArr x :=
    (arr_eqToHom (D.unit_tensor x)).trans (congrArg idArr (D.unit_tensor x))
  have h₂ : arr ((D.monoidalBicategory i).tensorUnit.rInvApp x) = idArr x :=
    arr_eqToHom (D.tensor_unit x).symm
  rw [h₁, h₂, hcomp_id]

/-- The naturality cells of the half-braiding of the unit are equalities. -/
theorem exists_unitBraid_naturality {x y : D.hom i i} (g : x ⟶ y) :
    ∃ e, ((unitBraid (D.monoidalBicategory i)).naturality g).hom = eqToHom e :=
  exists_pasteNat (exists_lNat D i g) (exists_equalityCell _ _ _)

/-- **The monoidality cells of the half-braiding of the unit are equalities.** -/
theorem exists_unitMonoidality (x y : D.hom i i) :
    ∃ e, (unitMonoidality (D.monoidalBicategory i) x y).hom = eqToHom e :=
  exists_unitPaste
    (exists_comparison_inv (exists_iso_comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
      (exists_iso_tensor D i ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (by rfl))
    (exists_comparison_inv (exists_iso_comp ⟨rfl, rfl⟩
      (exists_iso_tensor D i ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)) ⟨rfl, rfl⟩ (by rfl))
    (exists_comparison_inv (exists_iso_comp ⟨rfl, rfl⟩
      (exists_iso_tensor D i ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))
      (exists_iso_tensor D i ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (by rfl))
    (exists_cancelIso rfl)
    (exists_comp_eqToHom (exists_inv_eqToHom (exists_leftId D i _ _)) (exists_comp_eqToHom
      (exists_tensor_eqToHom D i ⟨rfl, rfl⟩ (exists_inv_eqToHom (exists_cancelIso rfl)))
      (exists_leftComp D i x _ _)))
    (exists_comp_eqToHom (exists_inv_eqToHom (exists_rightId D i _ _)) (exists_comp_eqToHom
      (exists_tensor_eqToHom D i (exists_inv_eqToHom (exists_cancelIso rfl)) ⟨rfl, rfl⟩)
      (exists_rightComp D i _ _ y)))
    (exists_rightComp D i _ _ _) (exists_leftComp D i _ _ _)

end FurtherNotions.CentralEnd
