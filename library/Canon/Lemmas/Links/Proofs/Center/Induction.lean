import Canon.CategoryTheory.Monoidal.Center.InducedObject
import Canon.Lemmas.Center.InductionCount

/-!
# Induction to the Drinfeld centre

Let `X` be a finite split semisimple family of simple objects of a rigid linear monoidal category
`C`.  The object `CenterInduction.inductionCenter` is the sum of the objects `X' i ⊗ V ⊗ X i` with a
half-braiding.  We compare it with the objects induced from `V` in the sense of
`CategoryTheory.Center.IsInducedObject`, and its dual `CenterInduction.inductionPairing` with the
exact pairings of induced objects.

## Main results

* `Published.Links.CenterInduction.isInducedObject_inductionCenter`: the constructed object is
  induced from `V` through `CenterInduction.inductionCenterUnit`.
* `Published.Links.CenterInduction.isInducedObject_iff`: an object is induced from `V` exactly when
  it is isomorphic to the constructed one, by a unique isomorphism which respects the units.
* `Published.Links.CenterInduction.nonempty_exactPairing_iff`: the right duals of an object induced
  from `V` are the objects induced from a right dual of `V`.
* `Published.Links.CenterInduction.eq_inducedPairing_iff`: the pairing
  `CenterInduction.inductionPairing`, carried to any two induced objects, is the only exact pairing
  with the weighted evaluation.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Center CategoryTheory.Semisimple CenterInduction

universe v u w

noncomputable section

namespace Published.Links.CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two objects of the centre that are induced from the same object `V` are isomorphic by exactly
one isomorphism that carries one unit to the other. -/
theorem existsUnique_iso {V : C} {Y Y' : Center C} {i : V ⟶ Y.1} {i' : V ⟶ Y'.1}
    (h : IsInducedObject Y i) (h' : IsInducedObject Y' i') :
    ∃! e : Y ≅ Y', i ≫ e.hom.f = i' := by
  obtain ⟨f, hf⟩ := (h Y').2 i'
  obtain ⟨g, hg⟩ := (h' Y).2 i
  simp only at hf hg
  refine ⟨⟨f, g, (h Y).1 ?_, (h' Y').1 ?_⟩, hf, fun e he => Iso.ext ((h Y').1 (he.trans hf.symm))⟩
  · simp [reassoc_of% hf, hg]
  · simp [reassoc_of% hg, hf]

/-- An object isomorphic to an induced object is induced. -/
theorem isInducedObject_of_iso {V : C} {Y Y' : Center C} {i : V ⟶ Y.1} (h : IsInducedObject Y i)
    (e : Y ≅ Y') : IsInducedObject Y' (i ≫ e.hom.f) := by
  intro Z
  have he : Function.Bijective fun f : Y' ⟶ Z => e.hom ≫ f := e.homFromEquiv.symm.bijective
  have := (h Z).comp he
  convert this using 2 with f
  exact Category.assoc _ _ _

/-- An exact pairing is determined by its evaluation. -/
theorem exactPairing_ext {A B : C} {P Q : ExactPairing A B}
    (hε : P.evaluation' = Q.evaluation') : P = Q := by
  obtain ⟨η, ε, h₁, h₂⟩ := P
  obtain ⟨η', ε', h₁', h₂'⟩ := Q
  obtain rfl : ε = ε' := hε
  obtain rfl : η = η' := by
    have e₁ : η' ▷ A ⊗≫ A ◁ ε = (λ_ A).hom ≫ (ρ_ A).inv := by
      rw [← h₂']; monoidal
    have e₂ : B ◁ η ⊗≫ ε ▷ B = (ρ_ B).hom ≫ (λ_ B).inv := by
      rw [← h₁]; monoidal
    calc η = 𝟙 _ ⊗≫ η ⊗≫ (η' ▷ A ⊗≫ A ◁ ε) ▷ B ⊗≫ 𝟙 _ := by rw [e₁]; monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η ≫ η' ▷ (A ⊗ B)) ⊗≫ A ◁ ε ▷ B ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η' ▷ 𝟙_ C ≫ (A ⊗ B) ◁ η) ⊗≫ A ◁ ε ▷ B ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ η' ⊗≫ A ◁ (B ◁ η ⊗≫ ε ▷ B) ⊗≫ 𝟙 _ := by monoidal
      _ = η' := by rw [e₂]; monoidal
  rfl

/-- The evaluation of an exact pairing that is carried along two isomorphisms. -/
theorem tensorHom_exactPairingCongr {A A' B B' : C} [ExactPairing A B] (e : A ≅ A') (e' : B ≅ B') :
    (e'.hom ⊗ₘ e.hom) ≫ (exactPairingCongr e.symm e'.symm).evaluation' = ε_ A B := by
  change (e'.hom ⊗ₘ e.hom) ≫ B' ◁ e.inv ≫ e'.inv ▷ A ≫ ε_ A B = ε_ A B
  rw [tensorHom_def, Category.assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]

section Induction

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (V : C) [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X) [RigidCategory C]

/-- The object `CenterInduction.inductionCenter` of the Drinfeld centre is induced from `V` in the
sense of `CategoryTheory.Center.IsInducedObject`, through the morphism
`CenterInduction.inductionCenterUnit`, which is therefore the unit of the induction at `V`. -/
theorem isInducedObject_inductionCenter :
    IsInducedObject (inductionCenter X' V h : Center C) (inductionCenterUnit X' V h) :=
  fun Z => (inductionHomEquiv X' h Z).bijective

/-- **Induced objects.** An object `Y` of the Drinfeld centre is induced from `V` through `i`, in
the sense of `CategoryTheory.Center.IsInducedObject`, exactly when there is one and only one
isomorphism from `CenterInduction.inductionCenter` to `Y` that carries the unit
`CenterInduction.inductionCenterUnit` to `i`. -/
theorem isInducedObject_iff (Y : Center C) (i : V ⟶ Y.1) :
    IsInducedObject Y i ↔
      ∃! e : (inductionCenter X' V h : Center C) ≅ Y, inductionCenterUnit X' V h ≫ e.hom.f = i := by
  refine ⟨existsUnique_iso (isInducedObject_inductionCenter X' V h), ?_⟩
  rintro ⟨e, rfl, -⟩
  exact isInducedObject_of_iso (isInducedObject_inductionCenter X' V h) e

variable {V} {Y : Center C} {i : V ⟶ Y.1}

/-- The isomorphism from the object `CenterInduction.inductionCenter` to an object induced from `V`
that respects the units. -/
def comparison (hY : IsInducedObject Y i) : (inductionCenter X' V h : Center C) ≅ Y :=
  ((isInducedObject_iff X' V h Y i).1 hY).choose

/-- The comparison respects the units. -/
theorem inductionCenterUnit_comparison (hY : IsInducedObject Y i) :
    inductionCenterUnit X' V h ≫ (comparison X' h hY).hom.f = i :=
  ((isInducedObject_iff X' V h Y i).1 hY).choose_spec.1

/-- The comparison of `CenterInduction.inductionCenter` with itself is the identity. -/
theorem comparison_inductionCenter :
    comparison X' h (isInducedObject_inductionCenter X' V h) = Iso.refl _ :=
  ((isInducedObject_iff X' V h _ _).1 (isInducedObject_inductionCenter X' V h)).unique
    (inductionCenterUnit_comparison X' h (isInducedObject_inductionCenter X' V h))
    (Category.comp_id _)

/-- The comparison carries the inclusion of the summand `X' l ⊗ V ⊗ X l` to the morphism that
applies `i`, moves the induced object past `X l` by its half-braiding, and evaluates. -/
theorem inj_comparison (hY : IsInducedObject Y i) (l : ι) :
    inj X X' V l ≫ (comparison X' h hY).hom.f = adjComp Y.2 i (X l) (X' l) := by
  have hc : (comparison X' h hY).hom = inductionDesc X' h Y i :=
    (inductionHomEquiv X' h Y).injective
      ((inductionCenterUnit_comparison X' h hY).trans (inductionUnit_adjHom X' h Y.2 i).symm)
  rw [hc, inductionDesc_f, ← iota_family X' V h l, iota_adjHom]

end Induction

section Pairing

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C)
variable {V V' : C} [HasBiproduct (summand X X' V)] [HasBiproduct (summand X X' V')]

/-- Two morphisms out of the tensor product of two sums of the form `⨁ᵢ X' i ⊗ V ⊗ X i` are equal
if they agree on all pairs of summands. -/
theorem indObj_tensor_hom_ext {T : C} {f g : indObj X X' V' ⊗ indObj X X' V ⟶ T}
    (hfg : ∀ l m, (inj X X' V' l ⊗ₘ inj X X' V m) ≫ f = (inj X X' V' l ⊗ₘ inj X X' V m) ≫ g) :
    f = g := by
  refine map_indObj_hom_ext X' V (tensorLeft (indObj X X' V')) fun m => ?_
  refine map_indObj_hom_ext X' V' (tensorRight (summand X X' V m)) fun l => ?_
  have := hfg l m
  rw [tensorHom_def, Category.assoc, Category.assoc] at this
  exact this

variable [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)] [ExactPairing V V']

attribute [local instance] summandPairing

omit [MonoidalLinear k C] in
/-- A morphism `e : B' ⊗ B ⟶ 𝟙` restricts to the weighted evaluation of the two sums exactly when
it has the right values on the images of the summands. -/
theorem comp_eq_biprodEv_iff (c : ι → k) {B B' : C} (f : indObj X X' V ⟶ B)
    (f' : indObj X X' V' ⟶ B') (e : B' ⊗ B ⟶ 𝟙_ C) {b : ∀ l, X' l ⊗ V ⊗ X l ⟶ B}
    (hb : ∀ l, inj X X' V l ≫ f = b l) {b' : ∀ l, X' l ⊗ V' ⊗ X l ⟶ B'}
    (hb' : ∀ l, inj X X' V' l ≫ f' = b' l) :
    (f' ⊗ₘ f) ≫ e = biprodEv (summand X X' V) (summand X X' V') c ↔
      (∀ l, (b' l ⊗ₘ b l) ≫ e = c l • ε_ (X' l ⊗ V ⊗ X l) (X' l ⊗ V' ⊗ X l)) ∧
        ∀ l m, l ≠ m → (b' l ⊗ₘ b m) ≫ e = 0 := by
  have key : ∀ l m, (b' l ⊗ₘ b m) ≫ e = (inj X X' V' l ⊗ₘ inj X X' V m) ≫ (f' ⊗ₘ f) ≫ e :=
    fun l m => by rw [← hb, ← hb', tensorHom_comp_tensorHom_assoc]
  have h1 : ∀ l, (inj X X' V' l ⊗ₘ inj X X' V l) ≫ biprodEv (summand X X' V) (summand X X' V') c =
      c l • ε_ (X' l ⊗ V ⊗ X l) (X' l ⊗ V' ⊗ X l) := fun l => by
    simpa only [Category.id_comp, id_tensorHom_id] using
      ι_tensor_ι_biprodEv (summand X X' V) (summand X X' V') c l (𝟙 _) (𝟙 _)
  have h2 : ∀ l m, l ≠ m →
      (inj X X' V' l ⊗ₘ inj X X' V m) ≫ biprodEv (summand X X' V) (summand X X' V') c = 0 :=
    fun l m hlm => by
      simpa only [Category.id_comp] using
        ι_tensor_ι_biprodEv_ne (summand X X' V) (summand X X' V') c hlm (𝟙 _) (𝟙 _)
  constructor
  · intro he
    exact ⟨fun l => by rw [key, he, h1], fun l m hlm => by rw [key, he, h2 l m hlm]⟩
  · rintro ⟨he, he'⟩
    refine indObj_tensor_hom_ext X' fun l m => ?_
    rw [← key]
    by_cases hlm : l = m
    · subst hlm
      rw [he, h1]
    · rw [he' l m hlm, h2 l m hlm]

variable (h : IsSplitSemisimple k X) [RigidCategory C]
variable (dR : ι → k) (hR : ∀ l, rightTrace (X l) (X' l) (𝟙 _) = dR l • 𝟙 _)
  (hdR : ∀ l, dR l ≠ 0)
variable {Y Y' : Center C} {i : V ⟶ Y.1} {i' : V' ⟶ Y'.1}

/-- The exact pairing `CenterInduction.inductionPairing`, carried to an object `Y` induced from `V`
and an object `Y'` induced from a right dual `V'` of `V` by the isomorphisms that respect the
units. -/
@[instance_reducible]
def inducedPairing (hY : IsInducedObject Y i) (hY' : IsInducedObject Y' i') : ExactPairing Y Y' :=
  letI : ExactPairing (C := Center C) (inductionCenter X' V h) (inductionCenter X' V' h) :=
    inductionPairing X' V V' h dR hR hdR
  exactPairingCongr (comparison X' h hY).symm (comparison X' h hY').symm

/-- The evaluation of the carried pairing is the weighted evaluation of the sums. -/
theorem tensor_comparison_evaluation (hY : IsInducedObject Y i) (hY' : IsInducedObject Y' i') :
    ((comparison X' h hY').hom.f ⊗ₘ (comparison X' h hY).hom.f) ≫
        (inducedPairing X' h dR hR hdR hY hY').evaluation'.f =
      biprodEv (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹) :=
  congrArg Center.Hom.f (@tensorHom_exactPairingCongr (Center C) _ _ _ _ _ _
    (inductionPairing X' V V' h dR hR hdR) (comparison X' h hY) (comparison X' h hY'))

/-- For the constructed objects themselves the carried pairing is
`CenterInduction.inductionPairing`. -/
theorem inducedPairing_inductionCenter :
    inducedPairing X' h dR hR hdR (isInducedObject_inductionCenter X' V h)
      (isInducedObject_inductionCenter X' V' h) = inductionPairing X' V V' h dR hR hdR := by
  have e := tensor_comparison_evaluation X' h dR hR hdR (isInducedObject_inductionCenter X' V h)
    (isInducedObject_inductionCenter X' V' h)
  rw [comparison_inductionCenter, comparison_inductionCenter] at e
  have hid : ∀ {A B T : C} (f : A ⊗ B ⟶ T), f = (𝟙 A ⊗ₘ 𝟙 B) ≫ f := fun f => by
    rw [id_tensorHom_id, Category.id_comp]
  exact exactPairing_ext (Center.ext _ _ ((hid _).trans e))

/-- **The pairing of induced objects.** Let `Y` be induced from `V` and `Y'` from a right dual `V'`
of `V`, in the sense of `CategoryTheory.Center.IsInducedObject`.  An exact pairing of `Y` and `Y'`
in the Drinfeld centre is the pairing `CenterInduction.inductionPairing`, carried to `Y` and `Y'`,
exactly when its evaluation vanishes on the images of two summands `X' l ⊗ V' ⊗ X l` and
`X' m ⊗ V ⊗ X m` with `l ≠ m`, and for `l = m` is their evaluation divided by the right dimension of
`X l`. -/
theorem eq_inducedPairing_iff (hY : IsInducedObject Y i) (hY' : IsInducedObject Y' i')
    (P : ExactPairing Y Y') :
    P = inducedPairing X' h dR hR hdR hY hY' ↔
      (∀ l, (adjComp Y'.2 i' (X l) (X' l) ⊗ₘ adjComp Y.2 i (X l) (X' l)) ≫ P.evaluation'.f =
        (dR l)⁻¹ • ε_ (X' l ⊗ V ⊗ X l) (X' l ⊗ V' ⊗ X l)) ∧
      ∀ l m, l ≠ m →
        (adjComp Y'.2 i' (X l) (X' l) ⊗ₘ adjComp Y.2 i (X m) (X' m)) ≫ P.evaluation'.f = 0 := by
  have key : ∀ P : ExactPairing Y Y', _ := fun P =>
    comp_eq_biprodEv_iff X' (fun l => (dR l)⁻¹) (comparison X' h hY).hom.f
      (comparison X' h hY').hom.f P.evaluation'.f (inj_comparison X' h hY) (inj_comparison X' h hY')
  refine Iff.trans ⟨?_, fun hP => ?_⟩ (key P)
  · rintro rfl
    exact tensor_comparison_evaluation X' h dR hR hdR hY hY'
  · exact exactPairing_ext
      ((Iso.cancel_iso_hom_left (comparison X' h hY' ⊗ᵢ comparison X' h hY) _ _).1
        (Center.ext _ _ (hP.trans (tensor_comparison_evaluation X' h dR hR hdR hY hY').symm)))

include h hR hdR in
/-- **Right duals of induced objects.** Let `Y` be induced from `V`, in the sense of
`CategoryTheory.Center.IsInducedObject`, and let `V'` be a right dual of `V`.  The right duals of
`Y` in the Drinfeld centre are the objects induced from `V'`. -/
theorem nonempty_exactPairing_iff (hY : IsInducedObject Y i) (W : Center C) :
    Nonempty (ExactPairing Y W) ↔ ∃ j : V' ⟶ W.1, IsInducedObject W j := by
  constructor
  · rintro ⟨P⟩
    exact ⟨_, isInducedObject_of_iso (isInducedObject_inductionCenter X' V' h)
      (rightDualIso (inducedPairing X' h dR hR hdR hY (isInducedObject_inductionCenter X' V' h)) P)⟩
  · rintro ⟨j, hj⟩
    exact ⟨inducedPairing X' h dR hR hdR hY hj⟩

end Pairing

end Published.Links.CenterInduction
