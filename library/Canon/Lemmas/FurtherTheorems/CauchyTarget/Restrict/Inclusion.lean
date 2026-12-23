/-
Strict inclusions of bicategories, and the laws of monoidal structures along them.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Components

/-!
# Strict inclusions of bicategories

A strict inclusion `E` of a bicategory `N` in a bicategory `M` commutes with all pasting operations
and is injective on 2-morphisms.  So an equation between pasted 2-morphisms of `N` holds when it
holds in `M`.

Since the boundaries of the two sides need not be equal by definition, `E` is described by equations
between 2-morphisms with their boundaries.

## Main definitions

* `StrictInclusion N M`: a strict inclusion.
* `StrictInclusion.Tensors`, `StrictInclusion.Associators` and so on: the inclusion commutes with
  tensor products, with the components of associators and so on.

## Main results

* `StrictInclusion.isLawful_of_associators` and its analogues: the laws of the components.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory

/-- A strict inclusion of bicategories that is injective on 2-morphisms. -/
structure StrictInclusion (N : Type u₁) [Bicategory.{w₁, v₁} N] (M : Type u₂)
    [Bicategory.{w₂, v₂} M] where
  /-- The inclusion on objects. -/
  obj : N → M
  /-- The inclusion on 1-morphisms. -/
  hom {a b : N} : (a ⟶ b) → (obj a ⟶ obj b)
  /-- The inclusion on 2-morphisms. -/
  cell {a b : N} {f g : a ⟶ b} : (f ⟶ g) → (hom f ⟶ hom g)
  /-- The inclusion on invertible 2-morphisms. -/
  iso {a b : N} {f g : a ⟶ b} : (f ≅ g) → (hom f ≅ hom g)
  cell_injective {a b : N} {f g : a ⟶ b} : Function.Injective (cell (f := f) (g := g))
  rules :
    (∀ a : N, TotalHom.mk (hom (𝟙 a)) = .id (obj a)) ∧
    (∀ {a b c : N} (f : a ⟶ b) (g : b ⟶ c),
      TotalHom.mk (hom (f ≫ g)) = .comp ⟨hom f⟩ ⟨hom g⟩) ∧
    (∀ {a b : N} (f : a ⟶ b), TotalCell.mk (cell (𝟙 f)) = .id ⟨hom f⟩) ∧
    (∀ {a b : N} {f g : a ⟶ b} (e : f ≅ g),
      TotalCell.mk (cell e.hom) = (TotalIso.mk (iso e)).hom) ∧
    (∀ {a b : N} {f g : a ⟶ b} (e : f ≅ g),
      TotalCell.mk (cell e.inv) = (TotalIso.mk (iso e)).inv) ∧
    (∀ {a b : N} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h),
      TotalCell.mk (cell (η ≫ θ)) = .comp ⟨cell η⟩ ⟨cell θ⟩) ∧
    (∀ {a b c : N} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h),
      TotalCell.mk (cell (f ◁ η)) = .whiskerLeft ⟨hom f⟩ ⟨cell η⟩) ∧
    (∀ {a b c : N} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c),
      TotalCell.mk (cell (η ▷ h)) = .whiskerRight ⟨cell η⟩ ⟨hom h⟩) ∧
    (∀ {a b : N} (f : a ⟶ b), TotalIso.mk (iso (λ_ f)) = .leftUnitor ⟨hom f⟩) ∧
    (∀ {a b : N} (f : a ⟶ b), TotalIso.mk (iso (ρ_ f)) = .rightUnitor ⟨hom f⟩) ∧
    ∀ {a b c d : N} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
      TotalIso.mk (iso (α_ f g h)) = .associator ⟨hom f⟩ ⟨hom g⟩ ⟨hom h⟩

variable {N : Type u₁} [Bicategory.{w₁, v₁} N] {M : Type u₂} [Bicategory.{w₂, v₂} M]

variable (M) in
/-- The operations on invertible 2-morphisms, and the coherence isomorphisms, written out. -/
theorem pasting_rules :
    (∀ {a b : M} {f g h : a ⟶ b} (e : f ≅ g) (e' : g ≅ h), (e ≪≫ e').hom = e.hom ≫ e'.hom) ∧
    (∀ {a b : M} {f g h : a ⟶ b} (e : f ≅ g) (e' : g ≅ h), (e ≪≫ e').inv = e'.inv ≫ e.inv) ∧
    (∀ {a b : M} {f g : a ⟶ b} (e : f ≅ g), e.symm.hom = e.inv) ∧
    (∀ {a b : M} {f g : a ⟶ b} (e : f ≅ g), e.symm.inv = e.hom) ∧
    (∀ {a b : M} (f : a ⟶ b), (Iso.refl f).hom = 𝟙 f) ∧
    (∀ {a b : M} (f : a ⟶ b), (Iso.refl f).inv = 𝟙 f) ∧
    (∀ {a b c : M} (f : a ⟶ b) {g h : b ⟶ c} (e : g ≅ h), (whiskerLeftIso f e).hom = f ◁ e.hom) ∧
    (∀ {a b c : M} (f : a ⟶ b) {g h : b ⟶ c} (e : g ≅ h), (whiskerLeftIso f e).inv = f ◁ e.inv) ∧
    (∀ {a b c : M} {f g : a ⟶ b} (e : f ≅ g) (h : b ⟶ c), (whiskerRightIso e h).hom = e.hom ▷ h) ∧
    (∀ {a b c : M} {f g : a ⟶ b} (e : f ≅ g) (h : b ⟶ c), (whiskerRightIso e h).inv = e.inv ▷ h) ∧
    (∀ {a b : M} {f g h i : a ⟶ b} [BicategoricalCoherence g h] (η : f ⟶ g) (θ : h ⟶ i),
      η ⊗≫ θ = η ≫ (BicategoricalCoherence.iso : g ≅ h).hom ≫ θ) ∧
    (∀ {a b : M} {f g h i : a ⟶ b} [BicategoricalCoherence g h] (e : f ≅ g) (e' : h ≅ i),
      e ≪⊗≫ e' = e ≪≫ (BicategoricalCoherence.iso : g ≅ h) ≪≫ e') :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

variable (M) in
/-- The coherence isomorphisms, written out. -/
theorem coherence_rules :
    (∀ {a b : M} (f : a ⟶ b), (BicategoricalCoherence.refl f).iso = Iso.refl f) ∧
    (∀ {a b c : M} (f : a ⟶ b) (g h : b ⟶ c) [BicategoricalCoherence g h],
      (BicategoricalCoherence.whiskerLeft f g h).iso =
        whiskerLeftIso f (BicategoricalCoherence.iso : g ≅ h)) ∧
    (∀ {a b c : M} (f g : a ⟶ b) (h : b ⟶ c) [BicategoricalCoherence f g],
      (BicategoricalCoherence.whiskerRight f g h).iso =
        whiskerRightIso (BicategoricalCoherence.iso : f ≅ g) h) ∧
    (∀ {a b : M} (f : a ⟶ b) (g : b ⟶ b) [BicategoricalCoherence (𝟙 b) g],
      (BicategoricalCoherence.tensorRight f g).iso =
        (ρ_ f).symm ≪≫ whiskerLeftIso f (BicategoricalCoherence.iso : 𝟙 b ≅ g)) ∧
    (∀ {a b : M} (f : a ⟶ b) (g : b ⟶ b) [BicategoricalCoherence g (𝟙 b)],
      (BicategoricalCoherence.tensorRight' f g).iso =
        whiskerLeftIso f (BicategoricalCoherence.iso : g ≅ 𝟙 b) ≪≫ ρ_ f) ∧
    (∀ {a b : M} (f g : a ⟶ b) [BicategoricalCoherence f g],
      (BicategoricalCoherence.left f g).iso = λ_ f ≪≫ (BicategoricalCoherence.iso : f ≅ g)) ∧
    (∀ {a b : M} (f g : a ⟶ b) [BicategoricalCoherence f g],
      (BicategoricalCoherence.left' f g).iso =
        (BicategoricalCoherence.iso : f ≅ g) ≪≫ (λ_ g).symm) ∧
    (∀ {a b : M} (f g : a ⟶ b) [BicategoricalCoherence f g],
      (BicategoricalCoherence.right f g).iso = ρ_ f ≪≫ (BicategoricalCoherence.iso : f ≅ g)) ∧
    (∀ {a b : M} (f g : a ⟶ b) [BicategoricalCoherence f g],
      (BicategoricalCoherence.right' f g).iso =
        (BicategoricalCoherence.iso : f ≅ g) ≪≫ (ρ_ g).symm) ∧
    (∀ {a b c d : M} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : a ⟶ d)
      [BicategoricalCoherence (f ≫ g ≫ h) i],
      (BicategoricalCoherence.assoc f g h i).iso =
        α_ f g h ≪≫ (BicategoricalCoherence.iso : f ≫ g ≫ h ≅ i)) ∧
    ∀ {a b c d : M} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : a ⟶ d)
      [BicategoricalCoherence i (f ≫ g ≫ h)],
      (BicategoricalCoherence.assoc' f g h i).iso =
        (BicategoricalCoherence.iso : i ≅ f ≫ g ≫ h) ≪≫ (α_ f g h).symm :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

namespace StrictInclusion

variable (E : StrictInclusion N M)

/-- The inclusion commutes with two tensor products. -/
abbrev Tensors (T₀ : N × N ⥤ᵖ N) (T : M × M ⥤ᵖ M) : Prop :=
  (∀ a b : N, E.obj (T₀.obj (a, b)) = T.obj (E.obj a, E.obj b)) ∧
  (∀ {a a' b b' : N} (f : a ⟶ a') (g : b ⟶ b'),
    TotalHom.mk (E.hom (T₀.map (f ×ₘ g))) = .tensor T ⟨E.hom f⟩ ⟨E.hom g⟩) ∧
  (∀ {a a' b b' : N} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f') (θ : g ⟶ g'),
    TotalCell.mk (E.cell (tensorCell T₀ η θ)) = .tensor T ⟨E.cell η⟩ ⟨E.cell θ⟩) ∧
  (∀ a b : N, TotalIso.mk (E.iso (T₀.mapId (a, b))) = .tensorId T (E.obj a) (E.obj b)) ∧
  ∀ {a a' a'' b b' b'' : N} (f : a ⟶ a') (g : b ⟶ b') (f' : a' ⟶ a'') (g' : b' ⟶ b''),
    TotalIso.mk (E.iso (T₀.mapComp (f ×ₘ g) (f' ×ₘ g'))) =
      .tensorComp T ⟨E.hom f⟩ ⟨E.hom g⟩ ⟨E.hom f'⟩ ⟨E.hom g'⟩

/-- 2-morphisms are equal when their images with their boundaries are. -/
theorem eq_of_mk_eq {a b : N} {f g : a ⟶ b} {η θ : f ⟶ g}
    (h : TotalCell.mk (E.cell η) = .mk (E.cell θ)) : η = θ :=
  E.cell_injective (TotalCell.eq_of_mk_eq h)

variable {T₀ : N × N ⥤ᵖ N} {T : M × M ⥤ᵖ M}

/-- The inclusion commutes with the components of two associators. -/
abbrev Associators (d₀ : AssocData T₀) (d : AssocData T) : Prop :=
  (∀ A B C : N, TotalHom.mk (E.hom (d₀.app A B C)) = d.totalApp (E.obj A) (E.obj B) (E.obj C)) ∧
  (∀ A B C : N,
    TotalHom.mk (E.hom (d₀.invApp A B C)) = d.totalInvApp (E.obj A) (E.obj B) (E.obj C)) ∧
  (∀ {A B C A' B' C' : N} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
    TotalIso.mk (E.iso (d₀.nat f g h)) = d.totalNat ⟨E.hom f⟩ ⟨E.hom g⟩ ⟨E.hom h⟩) ∧
  (∀ {A B C A' B' C' : N} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
    TotalIso.mk (E.iso (d₀.invNat f g h)) = d.totalInvNat ⟨E.hom f⟩ ⟨E.hom g⟩ ⟨E.hom h⟩) ∧
  (∀ A B C : N, TotalIso.mk (E.iso (d₀.unit A B C)) = d.totalUnit (E.obj A) (E.obj B) (E.obj C)) ∧
  ∀ A B C : N, TotalIso.mk (E.iso (d₀.counit A B C)) = d.totalCounit (E.obj A) (E.obj B) (E.obj C)

/-- Components of two associators satisfy their laws when their images do. -/
theorem isLawful_of_associators (hT : E.Tensors T₀ T) {d₀ : AssocData T₀}
    {d : AssocData T} (hd : E.Associators d₀ d) (h : d.IsLawful) : d₀.IsLawful where
  cell η θ ι := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.cell (E.cell η) (E.cell θ) (E.cell ι))
  id A B C := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.id (E.obj A) (E.obj B) (E.obj C))
  comp f g l f' g' l' := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk
        (h.comp (E.hom f) (E.hom g) (E.hom l) (E.hom f') (E.hom g') (E.hom l'))
  inv_cell η θ ι := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.inv_cell (E.cell η) (E.cell θ) (E.cell ι))
  inv_id A B C := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.inv_id (E.obj A) (E.obj B) (E.obj C))
  inv_comp f g l f' g' l' := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk
        (h.inv_comp (E.hom f) (E.hom g) (E.hom l) (E.hom f') (E.hom g') (E.hom l'))
  unit_naturality f g l := E.eq_of_mk_eq <| by
    simpa only [pasteNat, idNat, pasting_rules, TotalCell.mk_rules, tensor_mk_rules, d.mk_rules,
      E.rules, hT, hd]
      using congrArg TotalCell.mk (h.unit_naturality (E.hom f) (E.hom g) (E.hom l))
  counit_naturality f g l := E.eq_of_mk_eq <| by
    simpa only [pasteNat, idNat, pasting_rules, TotalCell.mk_rules, tensor_mk_rules, d.mk_rules,
      E.rules, hT, hd]
      using congrArg TotalCell.mk (h.counit_naturality (E.hom f) (E.hom g) (E.hom l))
  left_triangle A B C := E.eq_of_mk_eq <| by
    simpa only [leftZigzag, pasting_rules, coherence_rules, TotalCell.mk_rules, tensor_mk_rules,
      d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.left_triangle (E.obj A) (E.obj B) (E.obj C))

/-- The inclusion commutes with the components of two left unitors. -/
abbrev LeftUnitors {I₀ : N} {I : M} (d₀ : LeftData T₀ I₀) (d : LeftData T I) : Prop :=
  E.obj I₀ = I ∧
  (∀ A : N, TotalHom.mk (E.hom (d₀.app A)) = d.totalApp (E.obj A)) ∧
  (∀ A : N, TotalHom.mk (E.hom (d₀.invApp A)) = d.totalInvApp (E.obj A)) ∧
  (∀ {A A' : N} (f : A ⟶ A'),
    TotalIso.mk (E.iso (d₀.nat f)) = d.totalNat ⟨E.hom f⟩) ∧
  (∀ {A A' : N} (f : A ⟶ A'),
    TotalIso.mk (E.iso (d₀.invNat f)) = d.totalInvNat ⟨E.hom f⟩) ∧
  (∀ A : N, TotalIso.mk (E.iso (d₀.unit A)) = d.totalUnit (E.obj A)) ∧
  ∀ A : N, TotalIso.mk (E.iso (d₀.counit A)) = d.totalCounit (E.obj A)

/-- Components of two left unitors satisfy their laws when their images do. -/
theorem isLawful_of_leftUnitors (hT : E.Tensors T₀ T) {I₀ : N} {I : M} {d₀ : LeftData T₀ I₀}
    {d : LeftData T I} (hd : E.LeftUnitors d₀ d) (h : d.IsLawful) : d₀.IsLawful where
  cell η := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.cell (E.cell η))
  id A := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.id (E.obj A))
  comp f f' := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.comp (E.hom f) (E.hom f'))
  inv_cell η := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.inv_cell (E.cell η))
  inv_id A := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.inv_id (E.obj A))
  inv_comp f f' := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.inv_comp (E.hom f) (E.hom f'))
  unit_naturality f := E.eq_of_mk_eq <| by
    simpa only [pasteNat, idNat, pasting_rules, TotalCell.mk_rules, tensor_mk_rules, d.mk_rules,
      E.rules, hT, hd]
      using congrArg TotalCell.mk (h.unit_naturality (E.hom f))
  counit_naturality f := E.eq_of_mk_eq <| by
    simpa only [pasteNat, idNat, pasting_rules, TotalCell.mk_rules, tensor_mk_rules, d.mk_rules,
      E.rules, hT, hd]
      using congrArg TotalCell.mk (h.counit_naturality (E.hom f))
  left_triangle A := E.eq_of_mk_eq <| by
    simpa only [leftZigzag, pasting_rules, coherence_rules, TotalCell.mk_rules, tensor_mk_rules,
      d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.left_triangle (E.obj A))

/-- The inclusion commutes with the components of two right unitors. -/
abbrev RightUnitors {I₀ : N} {I : M} (d₀ : RightData T₀ I₀) (d : RightData T I) : Prop :=
  E.obj I₀ = I ∧
  (∀ A : N, TotalHom.mk (E.hom (d₀.app A)) = d.totalApp (E.obj A)) ∧
  (∀ A : N, TotalHom.mk (E.hom (d₀.invApp A)) = d.totalInvApp (E.obj A)) ∧
  (∀ {A A' : N} (f : A ⟶ A'),
    TotalIso.mk (E.iso (d₀.nat f)) = d.totalNat ⟨E.hom f⟩) ∧
  (∀ {A A' : N} (f : A ⟶ A'),
    TotalIso.mk (E.iso (d₀.invNat f)) = d.totalInvNat ⟨E.hom f⟩) ∧
  (∀ A : N, TotalIso.mk (E.iso (d₀.unit A)) = d.totalUnit (E.obj A)) ∧
  ∀ A : N, TotalIso.mk (E.iso (d₀.counit A)) = d.totalCounit (E.obj A)

/-- Components of two right unitors satisfy their laws when their images do. -/
theorem isLawful_of_rightUnitors (hT : E.Tensors T₀ T) {I₀ : N} {I : M} {d₀ : RightData T₀ I₀}
    {d : RightData T I} (hd : E.RightUnitors d₀ d) (h : d.IsLawful) : d₀.IsLawful where
  cell η := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.cell (E.cell η))
  id A := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.id (E.obj A))
  comp f f' := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.comp (E.hom f) (E.hom f'))
  inv_cell η := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.inv_cell (E.cell η))
  inv_id A := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.inv_id (E.obj A))
  inv_comp f f' := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.inv_comp (E.hom f) (E.hom f'))
  unit_naturality f := E.eq_of_mk_eq <| by
    simpa only [pasteNat, idNat, pasting_rules, TotalCell.mk_rules, tensor_mk_rules, d.mk_rules,
      E.rules, hT, hd]
      using congrArg TotalCell.mk (h.unit_naturality (E.hom f))
  counit_naturality f := E.eq_of_mk_eq <| by
    simpa only [pasteNat, idNat, pasting_rules, TotalCell.mk_rules, tensor_mk_rules, d.mk_rules,
      E.rules, hT, hd]
      using congrArg TotalCell.mk (h.counit_naturality (E.hom f))
  left_triangle A := E.eq_of_mk_eq <| by
    simpa only [leftZigzag, pasting_rules, coherence_rules, TotalCell.mk_rules, tensor_mk_rules,
      d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.left_triangle (E.obj A))

/-- The inclusion commutes with the components of two braidings. -/
abbrev Braidings (d₀ : BraidData T₀) (d : BraidData T) : Prop :=
  (∀ A B : N, TotalHom.mk (E.hom (d₀.app A B)) = d.totalApp (E.obj A) (E.obj B)) ∧
  (∀ A B : N, TotalHom.mk (E.hom (d₀.invApp A B)) = d.totalInvApp (E.obj A) (E.obj B)) ∧
  (∀ {A B A' B' : N} (f : A ⟶ A') (g : B ⟶ B'),
    TotalIso.mk (E.iso (d₀.nat f g)) = d.totalNat ⟨E.hom f⟩ ⟨E.hom g⟩) ∧
  (∀ {A B A' B' : N} (f : A ⟶ A') (g : B ⟶ B'),
    TotalIso.mk (E.iso (d₀.invNat f g)) = d.totalInvNat ⟨E.hom f⟩ ⟨E.hom g⟩) ∧
  (∀ A B : N, TotalIso.mk (E.iso (d₀.unit A B)) = d.totalUnit (E.obj A) (E.obj B)) ∧
  ∀ A B : N, TotalIso.mk (E.iso (d₀.counit A B)) = d.totalCounit (E.obj A) (E.obj B)

/-- Components of two braidings satisfy their laws when their images do. -/
theorem isLawful_of_braidings (hT : E.Tensors T₀ T) {d₀ : BraidData T₀}
    {d : BraidData T} (hd : E.Braidings d₀ d) (h : d.IsLawful) : d₀.IsLawful where
  cell η θ := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.cell (E.cell η) (E.cell θ))
  id A B := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.id (E.obj A) (E.obj B))
  comp f g f' g' := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.comp (E.hom f) (E.hom g) (E.hom f') (E.hom g'))
  inv_cell η θ := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.inv_cell (E.cell η) (E.cell θ))
  inv_id A B := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.inv_id (E.obj A) (E.obj B))
  inv_comp f g f' g' := E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.inv_comp (E.hom f) (E.hom g) (E.hom f') (E.hom g'))
  unit_naturality f g := E.eq_of_mk_eq <| by
    simpa only [pasteNat, idNat, pasting_rules, TotalCell.mk_rules, tensor_mk_rules, d.mk_rules,
      E.rules, hT, hd]
      using congrArg TotalCell.mk (h.unit_naturality (E.hom f) (E.hom g))
  counit_naturality f g := E.eq_of_mk_eq <| by
    simpa only [pasteNat, idNat, pasting_rules, TotalCell.mk_rules, tensor_mk_rules, d.mk_rules,
      E.rules, hT, hd]
      using congrArg TotalCell.mk (h.counit_naturality (E.hom f) (E.hom g))
  left_triangle A B := E.eq_of_mk_eq <| by
    simpa only [leftZigzag, pasting_rules, coherence_rules, TotalCell.mk_rules, tensor_mk_rules,
      d.mk_rules, E.rules, hT, hd]
      using congrArg TotalCell.mk (h.left_triangle (E.obj A) (E.obj B))

end StrictInclusion

end CategoryTheory.Bicategory
