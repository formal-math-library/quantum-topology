import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# The action of braids in a category of functors

In a category of functors with values in a braided monoidal category the tensor product is taken
pointwise, and so is the action of braids on the products of functors.

## Main results

* `Published3.EvaluateBraid.braidMor_app`: the component of the action of a braid on a product of
  functors is the action of this braid on the values of the functors.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory

namespace Published3.EvaluateBraid

variable {J : Type u₁} [Category.{v₁} J] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The value of a product of functors is the product of the values. -/
theorem chargeTensor_obj (j : J) : ∀ l : List (J ⥤ C),
    (Anyon.chargeTensor l).obj j = Anyon.chargeTensor (l.map fun F => F.obj j)
  | [] => rfl
  | F :: l => congrArg (F.obj j ⊗ ·) (chargeTensor_obj j l)

omit [Category.{v} C] [MonoidalCategory C] in
/-- Exchanging two functors exchanges their values. -/
theorem map_swapAt {D : Type*} (φ : D → C) : ∀ (i : ℕ) (l : List D),
    (Anyon.swapAt i l).map φ = Anyon.swapAt i (l.map φ)
  | 0, _ :: _ :: _ => rfl
  | 0, [] => rfl
  | 0, [_] => rfl
  | i + 1, a :: l => congrArg (φ a :: ·) (map_swapAt φ i l)
  | _ + 1, [] => rfl

/-- The exchange of two functors after an equality of the product of the others. -/
theorem crossFirst_eqToHom [BraidedCategory C] (a b : C) {T T' : C} (h : T = T') :
    (α_ a b T).inv ≫ (β_ a b).hom ▷ T ≫ (α_ b a T).hom =
      eqToHom (congrArg (fun S => a ⊗ b ⊗ S) h) ≫
        ((α_ a b T').inv ≫ (β_ a b).hom ▷ T' ≫ (α_ b a T').hom) ≫
          eqToHom (congrArg (fun S => b ⊗ a ⊗ S) h.symm) := by
  subst h
  simp

omit [MonoidalCategory C] in
/-- An equality of objects and its inverse cancel. -/
theorem id_eqToHom {X Y : C} (h : X = Y) : 𝟙 X = eqToHom h ≫ 𝟙 Y ≫ eqToHom h.symm := by
  subst h
  simp

/-- The components of the exchange of two functors are the exchanges of their values. -/
theorem app_crossAt [BraidedCategory C] (j : J) : ∀ (i : ℕ) (l : List (J ⥤ C)),
    (Anyon.crossAt i l).hom.app j =
      eqToHom (chargeTensor_obj j l) ≫ (Anyon.crossAt i (l.map fun F => F.obj j)).hom ≫
        eqToHom ((congrArg Anyon.chargeTensor (map_swapAt _ i l).symm).trans
          (chargeTensor_obj j _).symm)
  | 0, a :: b :: l => crossFirst_eqToHom (a.obj j) (b.obj j) (chargeTensor_obj j l)
  | 0, [] => id_eqToHom rfl
  | 0, [F] => id_eqToHom (chargeTensor_obj j [F])
  | i + 1, a :: l => by
    change a.obj j ◁ (Anyon.crossAt i l).hom.app j = _
    rw [app_crossAt j i l]
    simp only [MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom]
    rfl
  | _ + 1, [] => id_eqToHom rfl

/-- The values of a list of functors. -/
def values (j : J) {N : ℕ} (l : {l : List (J ⥤ C) // l.length = N}) :
    {l : List C // l.length = N} :=
  ⟨l.1.map fun F => F.obj j, by rw [List.length_map, l.2]⟩

/-- The component of an isomorphism of products of functors, as an isomorphism of the products of
their values. -/
def component (j : J) {l m : List (J ⥤ C)} (e : Anyon.chargeTensor l ≅ Anyon.chargeTensor m) :
    Anyon.chargeTensor (l.map fun F => F.obj j) ≅ Anyon.chargeTensor (m.map fun F => F.obj j) :=
  eqToIso (chargeTensor_obj j l).symm ≪≫ e.app j ≪≫ eqToIso (chargeTensor_obj j m)

theorem component_refl (j : J) (l : List (J ⥤ C)) :
    component j (Iso.refl (Anyon.chargeTensor l)) = Iso.refl _ := by
  ext
  simp [component]

theorem component_trans (j : J) {l m n : List (J ⥤ C)}
    (e : Anyon.chargeTensor l ≅ Anyon.chargeTensor m)
    (e' : Anyon.chargeTensor m ≅ Anyon.chargeTensor n) :
    component j (e ≪≫ e') = component j e ≪≫ component j e' := by
  ext
  simp [component]

theorem component_symm (j : J) {l m : List (J ⥤ C)}
    (e : Anyon.chargeTensor l ≅ Anyon.chargeTensor m) :
    component j e.symm = (component j e).symm := by
  ext
  simp [component]

/-- The component of the exchange of two functors is the exchange of their values. -/
theorem acts_component_σ [BraidedCategory C] (j : J) {N : ℕ} (i : Fin (N - 1))
    (l m : {l : List (J ⥤ C) // l.length = N}) (h : Anyon.swapAt i.val l.1 = m.1) :
    Anyon.Acts (Braid.BraidGroup.σ i) (values j l) (values j m)
      (component j (Anyon.crossAt i.val l.1 ≪≫ eqToIso (congrArg Anyon.chargeTensor h))).hom := by
  obtain ⟨m, hm⟩ := m
  change Anyon.swapAt i.val l.1 = m at h
  subst h
  have h1 := (Anyon.acts_σ i (values j l)).congr (m' := values j ⟨_, hm⟩) (map_swapAt _ _ _).symm
  refine (congrArg (Anyon.Acts _ _ _) ?_).mpr h1
  simp [component, app_crossAt, values]

/-- If a braid acts on a product of functors by an isomorphism, it acts on the product of their
values by its component. -/
theorem exists_acts_component [BraidedCategory C] (j : J) {N : ℕ} (g : Braid.BraidGroup N) :
    (∀ l : {l : List (J ⥤ C) // l.length = N}, ∃ (m : {l : List (J ⥤ C) // l.length = N})
      (e : Anyon.chargeTensor l.1 ≅ Anyon.chargeTensor m.1), Anyon.Acts g l m e.hom ∧
        Anyon.Acts g (values j l) (values j m) (component j e).hom) ∧
    ∀ l : {l : List (J ⥤ C) // l.length = N}, ∃ (m : {l : List (J ⥤ C) // l.length = N})
      (e : Anyon.chargeTensor l.1 ≅ Anyon.chargeTensor m.1), Anyon.Acts g⁻¹ l m e.hom ∧
        Anyon.Acts g⁻¹ (values j l) (values j m) (component j e).hom := by
  induction g using Braid.BraidGroup.induction_σ with
  | one =>
    constructor <;>
    · intro l
      refine ⟨l, Iso.refl _, by simpa using Anyon.Acts.one l, ?_⟩
      rw [component_refl]
      exact Anyon.Acts.one (values j l)
  | gen i =>
    refine ⟨fun l => ⟨⟨Anyon.swapAt i.val l.1, (Anyon.length_swapAt _ _).trans l.2⟩,
      Anyon.crossAt i.val l.1 ≪≫ eqToIso rfl, ?_, ?_⟩, fun l => ?_⟩
    · simpa using Anyon.acts_σ i l
    · exact acts_component_σ j i l _ rfl
    · have h := acts_component_σ j i
        ⟨Anyon.swapAt i.val l.1, (Anyon.length_swapAt _ _).trans l.2⟩ l (Anyon.swapAt_swapAt _ _)
      refine ⟨⟨Anyon.swapAt i.val l.1, (Anyon.length_swapAt _ _).trans l.2⟩,
        (Anyon.crossAt i.val (Anyon.swapAt i.val l.1) ≪≫
          eqToIso (congrArg Anyon.chargeTensor (Anyon.swapAt_swapAt i.val l.1))).symm, ?_, ?_⟩
      · exact Anyon.Acts.inv ((Anyon.acts_σ i
          ⟨Anyon.swapAt i.val l.1, (Anyon.length_swapAt _ _).trans l.2⟩).congr
            (Anyon.swapAt_swapAt i.val l.1))
      · rw [component_symm]
        exact h.inv
  | mul x y hx hy =>
    constructor
    · intro l
      obtain ⟨m, f, h₁, hf₁⟩ := hy.1 l
      obtain ⟨n, f', h₂, hf₂⟩ := hx.1 m
      refine ⟨n, f ≪≫ f', h₁.mul h₂, ?_⟩
      rw [component_trans]
      exact hf₁.mul hf₂
    · intro l
      obtain ⟨m, f, h₁, hf₁⟩ := hx.2 l
      obtain ⟨n, f', h₂, hf₂⟩ := hy.2 m
      rw [mul_inv_rev]
      refine ⟨n, f ≪≫ f', h₁.mul h₂, ?_⟩
      rw [component_trans]
      exact hf₁.mul hf₂
  | inv x hx => exact ⟨hx.2, by simpa using hx.1⟩

/-- The value of the product of a family of functors is the product of their values. -/
theorem chargeObj_obj (j : J) {N : ℕ} (F : Fin N → J ⥤ C) :
    (Anyon.chargeObj F).obj j = Anyon.chargeObj fun i => (F i).obj j :=
  (chargeTensor_obj j _).trans (congrArg Anyon.chargeTensor List.map_ofFn)

/-- The lists of an action may be replaced by equal lists. -/
theorem acts_eqToHom [BraidedCategory C] {N : ℕ} {g : Braid.BraidGroup N}
    {l l' m m' : {l : List C // l.length = N}} {f : Anyon.chargeTensor l.1 ⟶ Anyon.chargeTensor m.1}
    (h : Anyon.Acts g l m f) (hl : l.1 = l'.1) (hm : m.1 = m'.1) :
    Anyon.Acts g l' m' (eqToHom (congrArg Anyon.chargeTensor hl.symm) ≫ f ≫
      eqToHom (congrArg Anyon.chargeTensor hm)) := by
  obtain rfl := Subtype.ext hl
  obtain rfl := Subtype.ext hm
  simpa using h

omit [MonoidalCategory C] in
/-- Equalities of objects around a morphism cancel. -/
theorem eqToHom_cancel {X X' X'' Y Y' Y'' : C} (f : X ⟶ Y) (a : X = X'') (b : X'' = X')
    (b' : X' = X) (c : Y = Y') (c' : Y' = Y'') (d : Y'' = Y) :
    f = eqToHom a ≫ (eqToHom b ≫ (eqToHom b' ≫ f ≫ eqToHom c) ≫ eqToHom c') ≫ eqToHom d := by
  subst a b c c'
  simp

/-- The component of the action of a braid on a product of functors is the action of this braid on
the product of their values. -/
theorem braidMor_app [BraidedCategory C] (j : J) {N : ℕ} (g : Braid.BraidGroup N)
    (F F' : Fin N → J ⥤ C) (h : ∀ i, F' (Braid.BraidGroup.toPerm N g i) = F i) :
    (Anyon.braidMor g F F' h).app j = eqToHom (chargeObj_obj j F) ≫
      Anyon.braidMor g (fun i => (F i).obj j) (fun i => (F' i).obj j)
        (fun i => congrArg (fun G => G.obj j) (h i)) ≫ eqToHom (chargeObj_obj j F').symm := by
  obtain ⟨m, e, he, hc⟩ := (exists_acts_component j g).1 ⟨List.ofFn F, List.length_ofFn⟩
  have h1 := (he _ (𝟙 _)).symm.trans (Anyon.lineAction_mk g F F' h (𝟙 _))
  obtain rfl : m = ⟨List.ofFn F', List.length_ofFn⟩ := congrArg Sigma.fst h1
  have h2 : e.hom = Anyon.braidMor g F F' h := by simpa using Anyon.LineHom.hom_eq h1
  rw [← h2]
  obtain ⟨_, hp⟩ := (acts_eqToHom (l' := ⟨List.ofFn fun i => (F i).obj j, List.length_ofFn⟩)
    (m' := ⟨List.ofFn fun i => (F' i).obj j, List.length_ofFn⟩) hc List.map_ofFn
      List.map_ofFn).braidMor
  rw [hp]
  exact eqToHom_cancel (e.hom.app j) _ _ (chargeTensor_obj j _).symm (chargeTensor_obj j _) _ _

end Published3.EvaluateBraid
