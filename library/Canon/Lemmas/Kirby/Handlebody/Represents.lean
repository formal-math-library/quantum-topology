import Canon.Kirby.HandlebodyGenerators
import Canon.Lemmas.Kirby.Handlebody.HandleActions

/-!
# Tangles of composites of morphisms of handlebodies

A morphism of handlebodies is represented by a Kirby tangle commuting with the identity diagrams
when its tangle is the closed-off one. Representing tangles compose, stand side by side, and are
compared by their actions.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.HandlebodyCat

open KirbyTangleCat ActionAlgebra

attribute [local instance] strandPairing

/-- The ends of an object. -/
abbrev pairs (X : HandlebodyCat) : KirbyTangleCat := ⟨2 * X.genus⟩

/-- A tangle represents a morphism. -/
def Represents {X Y : HandlebodyCat} (f : X ⟶ Y) {A B : KirbyTangleCat} (T : A ⟶ B) : Prop :=
  ∃ (hA : pairs X = A) (hB : pairs Y = B),
    tangle f = idClass X.genus ≫ eqToHom hA ≫ T ≫ eqToHom hB.symm ∧
      idClass X.genus ≫ (eqToHom hA ≫ T ≫ eqToHom hB.symm) =
        (eqToHom hA ≫ T ≫ eqToHom hB.symm) ≫ idClass Y.genus

theorem represents_of_tangle {X Y : HandlebodyCat} (f : X ⟶ Y)
    {T : pairs X ⟶ pairs Y} (h : tangle f = T) : Represents f T := by
  subst h
  exact ⟨rfl, rfl, by simp [idClass_comp_tangle], by simp [idClass_comp_tangle, tangle_comp_idClass]⟩

theorem represents_id {X : HandlebodyCat} {A : KirbyTangleCat} (h : pairs X = A) :
    Represents (𝟙 X) (𝟙 A) := by
  subst h
  exact ⟨rfl, rfl, by simp [tangle_id], by simp⟩

theorem Represents.comp {X Y Z : HandlebodyCat} {f : X ⟶ Y} {g : Y ⟶ Z}
    {A B D : KirbyTangleCat} {T : A ⟶ B} {U : B ⟶ D} (hf : Represents f T)
    (hg : Represents g U) : Represents (f ≫ g) (T ≫ U) := by
  obtain ⟨hA, hB, e, c⟩ := hf
  obtain ⟨hB', hD, e', c'⟩ := hg
  subst hA hB hD
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e e' c c' ⊢
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [tangle_comp, e, e', Category.assoc, ← Category.assoc T, ← c, Category.assoc,
      ← Category.assoc (idClass X.genus) (idClass X.genus), idClass_comp_idClass]
  · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [← Category.assoc, c, Category.assoc, c', Category.assoc]

theorem Represents.tensor {X Y X' Y' : HandlebodyCat} {f : X ⟶ Y} {g : X' ⟶ Y'}
    {A B A' B' : KirbyTangleCat} {T : A ⟶ B} {U : A' ⟶ B'} (hf : Represents f T)
    (hg : Represents g U) : Represents (f ⊗ₘ g) (T ⊗ₘ U) := by
  obtain ⟨hA, hB, e, c⟩ := hf
  obtain ⟨hA', hB', e', c'⟩ := hg
  subst hA hB hA' hB'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e e' c c' ⊢
  refine ⟨tensorObj_pairs _ _, tensorObj_pairs _ _, ?_, ?_⟩
  · change pairsTensor (tangle f) (tangle g) = idClass (X.genus + X'.genus) ≫ pairsTensor T U
    rw [e, e', ← pairsTensor_idClass, pairsTensor_comp]
  · change idClass (X.genus + X'.genus) ≫ pairsTensor T U =
      pairsTensor T U ≫ idClass (Y.genus + Y'.genus)
    rw [← pairsTensor_idClass, ← pairsTensor_idClass, pairsTensor_comp, pairsTensor_comp, c, c']

theorem Represents.whiskerRight {X Y : HandlebodyCat} {f : X ⟶ Y}
    {A B : KirbyTangleCat} {T : A ⟶ B} (hf : Represents f T) {Z : HandlebodyCat}
    {D : KirbyTangleCat} (hD : pairs Z = D) : Represents (f ▷ Z) (T ▷ D) := by
  rw [← tensorHom_id, ← tensorHom_id]
  exact hf.tensor (represents_id hD)

theorem Represents.whiskerLeft {X Y : HandlebodyCat} {f : X ⟶ Y}
    {A B : KirbyTangleCat} {T : A ⟶ B} (hf : Represents f T) {Z : HandlebodyCat}
    {D : KirbyTangleCat} (hD : pairs Z = D) : Represents (Z ◁ f) (D ◁ T) := by
  rw [← id_tensorHom, ← id_tensorHom]
  exact (represents_id hD).tensor hf

theorem represents_eqToHom {X Y : HandlebodyCat} {A B : KirbyTangleCat} (hA : pairs X = A)
    (hB : pairs Y = B) (h : X = Y) (h' : A = B) : Represents (eqToHom h) (eqToHom h') := by
  subst h hA
  have e : B = pairs X := hB.symm
  subst e
  exact ⟨rfl, rfl, by simp [tangle_id], by simp⟩

theorem pairs_tensor {X Y : HandlebodyCat} {A B : KirbyTangleCat} (hA : pairs X = A)
    (hB : pairs Y = B) : pairs (X ⊗ Y) = A ⊗ B := by
  subst hA hB
  exact tensorObj_pairs _ _

theorem represents_associator {X Y Z : HandlebodyCat} {A B D : KirbyTangleCat} (hA : pairs X = A)
    (hB : pairs Y = B) (hD : pairs Z = D) :
    Represents (α_ X Y Z).hom (α_ A B D).hom ∧ Represents (α_ X Y Z).inv (α_ A B D).inv := by
  rw [HandlebodyCat.associator_eq, KirbyTangleCat.associator_eq]
  simp only [eqToIso.hom, eqToIso.inv]
  exact ⟨represents_eqToHom (pairs_tensor (pairs_tensor hA hB) hD)
      (pairs_tensor hA (pairs_tensor hB hD)) _ _,
    represents_eqToHom (pairs_tensor hA (pairs_tensor hB hD))
      (pairs_tensor (pairs_tensor hA hB) hD) _ _⟩

theorem represents_leftUnitor {X : HandlebodyCat} {A : KirbyTangleCat} (hA : pairs X = A) :
    Represents (λ_ X).hom (λ_ A).hom ∧ Represents (λ_ X).inv (λ_ A).inv := by
  rw [HandlebodyCat.leftUnitor_eq, KirbyTangleCat.leftUnitor_eq]
  simp only [eqToIso.hom, eqToIso.inv]
  exact ⟨represents_eqToHom (pairs_tensor rfl hA) hA _ _,
    represents_eqToHom hA (pairs_tensor rfl hA) _ _⟩

theorem represents_rightUnitor {X : HandlebodyCat} {A : KirbyTangleCat} (hA : pairs X = A) :
    Represents (ρ_ X).hom (ρ_ A).hom ∧ Represents (ρ_ X).inv (ρ_ A).inv := by
  rw [HandlebodyCat.rightUnitor_eq, KirbyTangleCat.rightUnitor_eq]
  simp only [eqToIso.hom, eqToIso.inv]
  exact ⟨represents_eqToHom (pairs_tensor hA rfl) hA _ _,
    represents_eqToHom hA (pairs_tensor hA rfl) _ _⟩

theorem represents_braiding {X Y : HandlebodyCat} {A B : KirbyTangleCat} (hA : pairs X = A)
    (hB : pairs Y = B) :
    Represents (β_ X Y).hom (β_ A B).hom ∧ Represents (β_ X Y).inv (β_ A B).inv := by
  subst hA hB
  exact ⟨⟨tensorObj_pairs _ _, tensorObj_pairs _ _, rfl,
      idClass_comp_braidClass X.genus Y.genus⟩,
    ⟨tensorObj_pairs _ _, tensorObj_pairs _ _, rfl,
      idClass_comp_braidClassInv X.genus Y.genus⟩⟩

theorem represents_tensorμ {X₁ X₂ Y₁ Y₂ : HandlebodyCat} {A₁ A₂ B₁ B₂ : KirbyTangleCat}
    (h₁ : pairs X₁ = A₁) (h₂ : pairs X₂ = A₂) (k₁ : pairs Y₁ = B₁) (k₂ : pairs Y₂ = B₂) :
    Represents (tensorμ X₁ X₂ Y₁ Y₂) (tensorμ A₁ A₂ B₁ B₂) := by
  unfold tensorμ
  exact (represents_associator h₁ h₂ (pairs_tensor k₁ k₂)).1.comp
    (((represents_associator h₂ k₁ k₂).2.whiskerLeft h₁).comp
      ((((represents_braiding h₂ k₁).1.whiskerRight k₂).whiskerLeft h₁).comp
        (((represents_associator k₁ h₂ k₂).1.whiskerLeft h₁).comp
          (represents_associator h₁ k₁ (pairs_tensor h₂ k₂)).2)))

theorem idClass_one : idClass 1 = proj := by
  have h : idClass 1 = homMk idDiagramOne :=
    eq_of_heq (id_zero_beside (homMk idDiagramOne))
  rw [h]
  simp only [proj, LoopTurn.bend, action, LoopTurn.act]
  simp only [KirbyTangleCat.associator_eq, KirbyTangleCat.rightUnitor_eq,
    KirbyTangleCat.leftUnitor_eq, eqToIso.hom, eqToIso.inv]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  rfl

theorem idClass_two : idClass 2 = (proj ⊗ₘ proj) := by
  rw [idClass_succ 1, idClass_one]

theorem idClass_three : idClass 3 = (proj ⊗ₘ (proj ⊗ₘ proj)) := by
  refine (pairsTensor_idClass 1 2).symm.trans ?_
  rw [idClass_one, idClass_two]
  simp only [pairsTensor]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]

/-- Morphisms to an object are equal when their tangles act alike on a test bundle. -/
theorem Represents.ext {X Y : HandlebodyCat} {f g : X ⟶ Y} {A B Z Z' : KirbyTangleCat}
    {T U : A ⟶ B} {e : B ⟶ B} {a : B ⊗ Z ⟶ Z'} (he : Detects e a)
    (hY : HEq e (idClass Y.genus)) (hf : Represents f T) (hg : Represents g U)
    (h : T ▷ Z ≫ a = U ▷ Z ≫ a) : f = g := by
  obtain ⟨hA, hB, ef, cf⟩ := hf
  obtain ⟨_, _, eg, cg⟩ := hg
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ef eg cf cg
  have k := he.comp_eq h
  rw [eq_of_heq hY] at k
  refine hom_ext ?_
  rw [← tangle_comp_idClass f, ← tangle_comp_idClass g, ef, eg, Category.assoc, Category.assoc, k]

theorem Represents.ext_one {X : HandlebodyCat} {f g : X ⟶ one} {A : KirbyTangleCat}
    {T U : A ⟶ pair} (hf : Represents f T) (hg : Represents g U)
    (h : T ▷ strand ≫ action strand = U ▷ strand ≫ action strand) : f = g :=
  Represents.ext detects_proj (heq_of_eq idClass_one.symm) hf hg h

theorem Represents.ext_two {X : HandlebodyCat} {f g : X ⟶ one ⊗ one} {A : KirbyTangleCat}
    {T U : A ⟶ pair ⊗ pair} (hf : Represents f T) (hg : Represents g U)
    (h : T ▷ (strand ⊗ strand) ≫ pairAct (action strand) (action strand) =
      U ▷ (strand ⊗ strand) ≫ pairAct (action strand) (action strand)) : f = g :=
  Represents.ext (detects_proj.tensor detects_proj) (heq_of_eq idClass_two.symm) hf hg h

theorem Represents.ext_three {X : HandlebodyCat} {f g : X ⟶ one ⊗ (one ⊗ one)}
    {A : KirbyTangleCat} {T U : A ⟶ pair ⊗ (pair ⊗ pair)} (hf : Represents f T)
    (hg : Represents g U)
    (h : T ▷ (strand ⊗ (strand ⊗ strand)) ≫
        pairAct (action strand) (pairAct (action strand) (action strand)) =
      U ▷ (strand ⊗ (strand ⊗ strand)) ≫
        pairAct (action strand) (pairAct (action strand) (action strand))) : f = g :=
  Represents.ext (detects_proj.tensor (detects_proj.tensor detects_proj))
    (heq_of_eq idClass_three.symm) hf hg h

/-- Morphisms with equal closed-off tangles are equal. -/
theorem Represents.eq_of_tangle {X Y : HandlebodyCat} {f g : X ⟶ Y} {A B : KirbyTangleCat}
    {T U : A ⟶ B} (hf : Represents f T) (hg : Represents g U) (h : T = U) : f = g := by
  obtain ⟨hA, hB, ef, -⟩ := hf
  obtain ⟨_, _, eg, -⟩ := hg
  subst h
  exact hom_ext (ef.trans eg.symm)

/-- Equal morphisms out of the unit have equal representing tangles. -/
theorem Represents.tangle_eq {Y : HandlebodyCat} {f g : 𝟙_ HandlebodyCat ⟶ Y}
    {B : KirbyTangleCat} {T U : 𝟙_ KirbyTangleCat ⟶ B} (hf : Represents f T)
    (hg : Represents g U) (h : f = g) : T = U := by
  obtain ⟨hA, hB, ef, -⟩ := hf
  obtain ⟨_, _, eg, -⟩ := hg
  subst h hB
  have k := ef.symm.trans eg
  simp only [eqToHom_refl, Category.comp_id] at k
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp] at k
  exact k

end Kirby.HandlebodyCat
