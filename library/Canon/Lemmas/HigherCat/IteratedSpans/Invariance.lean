import Canon.Lemmas.HigherCat.IteratedSpans.Basic
import Canon.Lemmas.HigherCat.PiWeakEquivalence

/-!
# Diagrams equivalent to families of iterated spans

A diagram of Kan complexes with a natural weak equivalence to or from a family of grids of iterated
spans is one.

## Main definitions and results

* `HigherCat.shapeHom`: restriction of diagrams to smaller shapes.
* `HigherCat.isSpanFamily_iff`
* `HigherCat.isSpanDiagram_iff`
-/

open CategoryTheory Simplicial Opposite Limits CartesianMonoidalCategory

namespace HigherCat

variable {n m : ℕ} {k : Fin n → SimplexCategory}

/-- Naturally equivalent diagrams of Kan complexes are both families of grids of iterated spans, or
none of them is. -/
theorem isSpanFamily_iff {F G : (SpanShape m k)ᵒᵖ ⥤ SSet.{0}} (α : F ⟶ G)
    (hα : ∀ x, IsWeakEquivalence (α.app x)) (hF : ∀ x, SSet.KanComplex (F.obj x))
    (hG : ∀ x, SSet.KanComplex (G.obj x)) : IsSpanFamily F ↔ IsSpanFamily G := by
  have h₂ {x y : (SpanShape m k)ᵒᵖ} (f : x ⟶ y) :
      IsWeakEquivalence (F.map f) ↔ IsWeakEquivalence (G.map f) := by
    refine ⟨fun h => (hα x).of_comp_left ?_, fun h => (hα y).of_comp_right ?_⟩
    · exact α.naturality f ▸ h.comp (hα y)
    · exact α.naturality f ▸ (hα x).comp h
  have h₄ {x y z w : (SpanShape m k)ᵒᵖ} (a : x ⟶ y) (b : x ⟶ z) (c : y ⟶ w) (d : z ⟶ w) :
      IsHomotopyPullback (F.map a) (F.map b) (F.map c) (F.map d) ↔
        IsHomotopyPullback (G.map a) (G.map b) (G.map c) (G.map d) := by
    have w (H : (SpanShape m k)ᵒᵖ ⥤ SSet.{0}) : H.map a ≫ H.map c = H.map b ≫ H.map d := by
      rw [← H.map_comp, ← H.map_comp]
      exact congrArg H.map (Subsingleton.elim _ _)
    exact isHomotopyPullback_iff_of_isWeakEquivalence (hα x) (hα y) (hα z) (hα _)
      (α.naturality a) (α.naturality b) (α.naturality c) (α.naturality d) (w F) (w G)
  have hπ {ι : Type} [Finite ι] {x : (SpanShape m k)ᵒᵖ} {y : ι → (SpanShape m k)ᵒᵖ}
      (f : ∀ j, x ⟶ y j) : IsWeakEquivalence (Pi.lift fun j => F.map (f j)) ↔
        IsWeakEquivalence (Pi.lift fun j => G.map (f j)) := by
    have hp : IsWeakEquivalence (Limits.Pi.map fun j => α.app (y j)) :=
      isWeakEquivalence_pi_map fun j => hα (y j)
    have e : α.app x ≫ Pi.lift (fun j => G.map (f j)) =
        Pi.lift (fun j => F.map (f j)) ≫ Limits.Pi.map fun j => α.app (y j) :=
      Limits.Pi.hom_ext _ _ fun j => by simp
    refine ⟨fun h => (hα x).of_comp_left ?_, fun h => hp.of_comp_right ?_⟩
    · exact e ▸ h.comp hp
    · exact e ▸ (hα x).comp h
  exact ⟨fun h => ⟨hG, fun c _ _ _ _ => (h₄ _ _ _ _).1 (h.isHomotopyPullback c _ _ _ _),
      fun h' hi hj hl => (h₂ _).1 (h.isWeakEquivalence h' hi hj hl),
      fun x U hU => (hπ _).1 (h.isWeakEquivalence_lift x U hU)⟩,
    fun h => ⟨hF, fun c _ _ _ _ => (h₄ _ _ _ _).2 (h.isHomotopyPullback c _ _ _ _),
      fun h' hi hj hl => (h₂ _).2 (h.isWeakEquivalence h' hi hj hl),
      fun x U hU => (hπ _).2 (h.isWeakEquivalence_lift x U hU)⟩⟩

/-- The same for diagrams of families with contractible values at some objects. -/
theorem isSpanDiagram_iff {R : Type} [SmallCategory R] {S : Set R}
    {F G : (SpanShape m k)ᵒᵖ × R ⥤ SSet.{0}} (α : F ⟶ G) (hα : ∀ x, IsWeakEquivalence (α.app x))
    (hF : ∀ x, SSet.KanComplex (F.obj x)) (hG : ∀ x, SSet.KanComplex (G.obj x)) :
    IsSpanDiagram S m k F ↔ IsSpanDiagram S m k G := by
  refine and_congr (forall_congr' fun r => isSpanFamily_iff (Functor.whiskerLeft _ α)
    (fun _ => hα _) (fun _ => hF _) fun _ => hG _) (forall₃_congr fun r _ x => ?_)
  have e : α.app (x, r) ≫ toUnit _ = toUnit _ := toUnit_unique _ _
  exact ⟨fun h => (hα _).of_comp_left (e ▸ h), fun h => e ▸ (hα _).comp h⟩

/-- The maps from the values of diagrams at shapes to those at smaller ones. -/
def shapeHom {R : Type} [SmallCategory R] {P Q : Type} [Preorder P] [Preorder Q] {s t : P →o Q}
    (h : s ≤ t) :
    (Functor.whiskeringLeft _ _ SSet.{0}).obj (t.monotone.functor.op.prod (𝟭 R)) ⟶
      (Functor.whiskeringLeft _ _ SSet.{0}).obj (s.monotone.functor.op.prod (𝟭 R)) :=
  (Functor.whiskeringLeft _ _ _).map (NatTrans.prod
    (NatTrans.op { app x := homOfLE (h x), naturality _ _ _ := Subsingleton.elim _ _ }) (𝟙 _))

end HigherCat
