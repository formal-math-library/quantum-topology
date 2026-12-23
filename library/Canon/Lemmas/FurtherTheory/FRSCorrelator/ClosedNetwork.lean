/-
The value of a connected closed planar network.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Sliced
import Canon.Lemmas.RibbonDiagram.CubeClass
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn

/-!
# Connected closed networks

A closed planar network of a symmetric special Frobenius algebra is a word of units, counits,
products and coproducts.  If the network is connected, its value is the unit followed by the counit.

## Main results

* `FurtherTheory.FRSCorrelator.word_eval_of_count_two`: the value of a word.
* `FurtherTheory.FRSCorrelator.presentedVal_of_word`: the value of a drawing that reads as one.
* `FurtherTheory.FRSCorrelator.presentedVal_of_isPreconnected`: the value of a drawing.
* `FurtherTheory.FRSCorrelator.exists_isPresentedBy`: a drawing with a value has a diagram of it.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB
open DefectTQFT.FrobeniusNetwork

noncomputable section

namespace FurtherTheory.FRSCorrelator

/-- A piece keeps positive counts of the constant colourings. -/
theorem step_count_pos : ∀ {p q : ℕ} (s : Step p q) (f : Col p → ℕ) (b : Bool),
    0 < f (constCol b p) → 0 < s.count f (constCol b q)
  | _, _, .create _, _, _, h => h
  | _, _, .delete _, f, b, h => by
    show 0 < f (true, _) + f (false, _)
    cases b
    · exact Nat.add_pos_right _ h
    · exact Nat.add_pos_left h _
  | _, _, .split _, f, b, h => by simpa [constCol, Step.count] using h
  | _, _, .merge _, _, _, h => h
  | _, _, .cons s, f, b, h => step_count_pos s _ b h

/-- A word has colourings of both constant colours. -/
theorem word_count_pos : ∀ {n : ℕ} (w : Word n) (b : Bool), 0 < w.count (constCol b n)
  | _, .nil, _ => Nat.one_pos
  | _, .snoc w s, b => step_count_pos s _ b (word_count_pos w b)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- **The value of a connected closed network** of a special Frobenius algebra is the unit
followed by the counit. -/
theorem word_eval_of_count_two (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) (w : Word 0) (h : w.count () = 2) :
    w.eval A = η[A] ≫ ε[A] := by
  cases w with
  | nil => exact absurd h (by simp [Word.count])
  | snoc w s =>
    cases s
    have hsum : w.count (true, ()) + w.count (false, ()) = 2 := h
    have h1 : 0 < w.count (true, ()) := word_count_pos w true
    have h2 : 0 < w.count (false, ()) := word_count_pos w false
    rcases exists_growing A hμΔ w with ⟨w', hw', he, hc⟩ | h2'
    · rcases (w'.growing_cases A hw').2 with h0 | ⟨n, hn, hv⟩ | ⟨⟨b, u⟩, ht, -⟩
      · exact absurd h0 one_ne_zero
      · obtain rfl : n = 0 := by omega
        show w.eval A ≫ ε[A] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = _
        rw [← he, hv, eqToHom_refl, Category.comp_id]
        show (η[A] ≫ (ρ_ A).inv) ≫ ε[A] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = _
        rw [Category.assoc, ← rightUnitor_inv_naturality_assoc, unitors_equal, Iso.inv_hom_id,
          Category.comp_id]
      · exact absurd ⟨b, rfl⟩ ht
    · have := h2' (true, ())
      omega

/-- A connected set has two colourings. -/
theorem card_colourings_of_isPreconnected {α : Type*} [IsEmpty α] {T : Set (ℝ × ℝ)}
    (hT : _root_.IsPreconnected T) (hne : T.Nonempty) (e : α → ℝ × ℝ) (g : α → Bool) :
    Nat.card (colourings T e g) = 2 := by
  have hT' := isPreconnected_iff_preconnectedSpace.1 hT
  have : colourings T e g = {fun _ => true, fun _ => false} := by
    ext f
    constructor
    · rintro ⟨hf, -⟩
      obtain ⟨b, rfl⟩ := hf.exists_eq_const
      cases b
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨IsLocallyConstant.const _, fun i => isEmptyElim i⟩
      · exact ⟨IsLocallyConstant.const _, fun i => isEmptyElim i⟩
  rw [Nat.card_coe_set_eq, this]
  refine ncard_pair fun h => ?_
  obtain ⟨x, hx⟩ := hne
  exact absurd (congrFun h ⟨x, hx⟩) (by simp)

universe w

variable {k : Type w} [CommRing k] [RightRigidCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A}

/-- The value of a connected closed diagram that reads as a word with the counts of its trace. -/
theorem presentedVal_of_word (hθ : TensorCat.IsRibbon θ) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hD : ∃ w : Word (Boundary.empty : Boundary C).colWord.length,
      Reads (p := 0) A (planarValue hθ D Boundary.isCentred_empty Boundary.isCentred_empty)
        (w.eval A) ∧
      ∀ t, w.count t = Nat.card (colourings (planarTrace D)
        (edgePoints (Boundary.empty : Boundary C) true) (ofCol t)))
    (hc : _root_.IsPreconnected (planarTrace D)) (hne : (planarTrace D).Nonempty) {a : k}
    (ha : η[A] ≫ ε[A] = a • 𝟙 (𝟙_ C)) :
    D.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty = a • 𝟙 _ := by
  have h0 : (Boundary.empty : Boundary C).colWord.length = 0 := by simp
  obtain ⟨w, ⟨l, m, hv, hw, hp, hq, hf⟩, hcount⟩ := hD
  have hl : l = [] := by
    have := congrArg List.length hv
    rw [h0, List.length_map] at this
    exact List.length_eq_zero_iff.1 this.symm
  have hm : m = [] := by
    have := congrArg List.length hw
    rw [h0, List.length_map] at this
    exact List.length_eq_zero_iff.1 this.symm
  subst hl hm
  have : IsEmpty (Fin (Boundary.empty : Boundary C).colWord.length) := by
    rw [h0]
    exact Fin.isEmpty
  have hval : ∀ {n : ℕ} (hn : n = 0) (w : Word n), (∀ t, w.count t = 2) →
      w.eval A = a • eqToHom (congrArg (pow A) hn.symm) := fun hn w h => by
    subst hn
    exact (word_eval_of_count_two A hμΔ w (h ())).trans ha
  have hw2 := hval h0 w fun t => (hcount t).trans (card_colourings_of_isPreconnected hc hne _ _)
  have hf' : planarValue hθ D Boundary.isCentred_empty Boundary.isCentred_empty = a • 𝟙 _ := by
    rw [hf, hw2]
    simp only [Linear.smul_comp, Linear.comp_smul, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  have h := congrArg (fun f => (Boundary.empty : Boundary C).evalObjIso.hom ≫ f ≫
    (Boundary.empty : Boundary C).evalObjIso.inv) hf'
  simpa only [planarValue, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp] using h

/-- The value of a connected closed planar network. -/
theorem presentedVal_of_isPreconnected (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    {D : Diagram (Boundary.empty : Boundary C) Boundary.empty} (hD : IsPlanarNetwork A D)
    (hc : _root_.IsPreconnected (planarTrace D)) (hne : (planarTrace D).Nonempty) {a : k}
    (ha : η[A] ≫ ε[A] = a • 𝟙 (𝟙_ C)) :
    D.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty = a • 𝟙 _ :=
  presentedVal_of_word hθ hμΔ (exists_word A hθ hs
    (fun hD h1 hX hY hmono => exists_path_of_coupon hθ hD h1 hX hY hmono)
    (fun hD hX hY => exists_sliced hθ hD hX hY) hD Boundary.isCentred_empty
    Boundary.isCentred_empty (by simp)) hc hne ha

/-- A closed diagram is presented by an expression with the scalar of its value. -/
theorem exists_isPresentedBy (hθ : TensorCat.IsRibbon θ)
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {a : k}
    (h : Λ.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty = a • 𝟙 _) :
    ∃ G, Λ.IsPresentedBy G ∧ RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C) := by
  obtain ⟨G, E, hE, hdef⟩ := RibbonGraphB.Diagram.exists_isDeformableTo_drawn
    (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) Λ
  refine ⟨G, ⟨E, hE, hdef.symm⟩, ?_⟩
  have hv : (RibbonDiagramB.rowEval
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom ≫
        RibbonDiagramB.eval θ G ≫ (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).inv =
      a • 𝟙 _ := (RibbonDiagramB.hasValue_presentedVal hθ G E hE).symm.trans
    ((hdef.symm.presentedVal_eq hθ Boundary.isCentred_empty Boundary.isCentred_empty).trans h)
  have h' := congrArg (fun f => (RibbonDiagramB.rowEval
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).inv ≫ f ≫
        (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).hom) hv
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
    Linear.comp_smul, Linear.smul_comp, Category.id_comp] at h'
  exact h'

end FurtherTheory.FRSCorrelator

end
