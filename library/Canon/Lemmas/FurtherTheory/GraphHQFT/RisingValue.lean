/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.OneStrand
import Canon.Lemmas.FurtherTheory.GraphHQFT.RisingPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.TurnedValue

/-!
# The value of a loop that runs up

* `FurtherTheory.GraphHQFT.graphValue_rising`: the value of a loop that runs up is the trace of the
  colour of its coupon, an endomorphism of the dual object.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (rowAppendIso)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

/-- A box on the only strand of a closed page has the trace of its morphism. -/
theorem leftTrace_box {ι : Type} {V : ι → C} {i : ι} {L₀ L₁ R : List (G × ι)}
    (p : rowObj S V L₀ ⟶ rowObj S V L₁) (h₀ : L₀ = [(1, i)]) (h₁ : L₁ = [(1, i)]) {Y : C}
    (u : Y ≅ (S.action.F 1).obj (V i)) (f : Y ⟶ Y)
    (hp : p = (rowStrand S h₀).hom ≫ u.inv ≫ f ≫ u.hom ≫ (rowStrand S h₁).inv)
    (h : L₀ ++ [] = R) (h' : L₁ ++ [] = R) :
    PivotalCategoryB.leftTrace (eqToHom (congrArg (rowObj S V) h.symm) ≫
      ((rowAppendIso S V L₀ []).hom ≫ (p ⊗ₘ 𝟙 _) ≫ (rowAppendIso S V L₁ []).inv) ≫ 𝟙 _ ≫
        eqToHom (congrArg (rowObj S V) h')) = PivotalCategoryB.leftTrace f := by
  subst hp h₀ h₁ h
  have key : ∀ {A B : C} (a : A ≅ B ⊗ 𝟙_ C) (b : B ≅ (S.action.F 1).obj (V i)),
      PivotalCategoryB.leftTrace (𝟙 A ≫ (a.hom ≫ ((b.hom ≫ u.inv ≫ f ≫ u.hom ≫ b.inv) ⊗ₘ
        𝟙 (𝟙_ C)) ≫ a.inv) ≫ 𝟙 A ≫ 𝟙 A) = PivotalCategoryB.leftTrace f := by
    intro A B a b
    let c := a ≪≫ ρ_ _ ≪≫ b ≪≫ u.symm
    refine Eq.trans (congrArg PivotalCategoryB.leftTrace (?_ : _ = c.hom ≫ f ≫ c.inv)) ?_
    · simp [c]
    · rw [PivotalCategoryB.leftTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact key (rowAppendIso S V [(1, i)] []) (rowStrand S rfl)

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A row of one strand whose element is neutral. -/
theorem rowIso_one {ι : Type} {V : ι → C} {Y : Fin 1 → C} {l : Fin 1 → G × ι}
    (f : ∀ i, Y i ≅ (S.action.F (l i).1).obj (V (l i).2)) {i : ι} (h : List.ofFn l = [(1, i)])
    {u : Y 0 ⟶ (S.action.F 1).obj (V i)} (hu : ∀ h', (f 0).hom ≫ eqToHom h' = u) :
    (rowIso S V rfl f).hom ≫ (rowStrand S h).hom = (ρ_ (Y 0)).hom ≫ u := by
  obtain ⟨a, rfl⟩ : ∃ a, l = fun _ => a := ⟨l 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain rfl : a = (1, i) := (List.cons.inj h).1
  obtain rfl := hu rfl
  change (((f 0).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ 𝟙 _) ≫ 𝟙 _ ≫ (ρ_ _).hom = (ρ_ (Y 0)).hom ≫ (f 0).hom ≫ 𝟙 _
  simp

variable {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G) {V : C}
  (hV : S.grading.component 1 V) (f : (Vᘁ : C) ⟶ (Vᘁ : C))

/-- The loop that runs up, with an arc of the colour `V` and a coupon of the colour `f`. -/
def risingColoured : ColouredXGraph S φ where
  toXGraph := risingGraph x
  colouring := constantColouring S (Γ := risingLoop) _ _ x _ φ (fun _ => V) (fun _ => hV) fun _ =>
    (ρ_ (Vᘁ : C)).hom ≫ f ≫ (ρ_ (Vᘁ : C)).inv

/-- **The value of a loop that runs up** is the trace of the colour of its coupon. -/
theorem graphValue_rising (U : Fin (risingPresentation x).components → C) (hS hU) :
    (risingPresentation x).graphValue (P := risingColoured φ hV f) (risingDrawing x φ) U hS hU =
      PivotalCategoryB.leftTrace f := by
  let D := risingDrawing x φ
  let u : (Vᘁ : C) ≅ (S.action.F 1).obj (Vᘁ : C) :=
    signedIso (S.action.F 1) (neutralIso S rfl V) (ε := false) (ε' := false) rfl
  let h₀ := labels_risingGraph x φ D.tracks D.turn (l := 0) false (risingC x)
  let h₁ := labels_risingGraph x φ D.tracks D.turn (l := 0) true (risingC x)
  have he : ∀ {p q : (risingGraph x).Point} (β : (risingGraph x).Detour p q),
      GGraph.elem φ β = 1 := fun β => elem_constantGraph (Γ := risingLoop) _ _ x _ φ β
  have hf : (D.baseIso (P := risingColoured φ hV f) U false (risingC x)).hom ≫
      (rowStrand S h₀).hom = (ρ_ (Vᘁ : C)).hom ≫ u.hom :=
    rowIso_one _ h₀ fun h' => signedIso_neutralIso (he _).symm V h'
  have ht : (D.baseIso (P := risingColoured φ hV f) U true (risingC x)).hom ≫
      (rowStrand S h₁).hom = (ρ_ (Vᘁ : C)).hom ≫ u.hom :=
    rowIso_one _ h₁ fun h' => signedIso_neutralIso (he _).symm V h'
  refine leftTrace_box (D.boxHom (P := risingColoured φ hV f) U (.inl (.inl (risingC x)))) h₀ h₁ u f
    ?_ D.row_eq D.wordRow_eq
  have key : ∀ {A R R' Y Z : C} (B : A ≅ R) (B' : A ≅ R') (r : R ≅ Z) (r' : R' ≅ Z) (a : A ≅ Y)
      (u : Y ≅ Z) (f : Y ⟶ Y), B.hom ≫ r.hom = a.hom ≫ u.hom → B'.hom ≫ r'.hom = a.hom ≫ u.hom →
        B.inv ≫ (a.hom ≫ f ≫ a.inv) ≫ B'.hom = r.hom ≫ u.inv ≫ f ≫ u.hom ≫ r'.inv := by
    intro A R R' Y Z B B' r r' a u f h h'
    rw [Iso.inv_comp_eq, ← Category.assoc B.hom, h, (Iso.eq_comp_inv r').2 h']
    simp
  exact key (A := (Vᘁ : C) ⊗ 𝟙_ C) (D.baseIso (P := risingColoured φ hV f) U false (risingC x))
    (D.baseIso (P := risingColoured φ hV f) U true (risingC x)) (rowStrand S h₀) (rowStrand S h₁)
    (ρ_ (Vᘁ : C)) u f hf ht

end FurtherTheory.GraphHQFT

end
