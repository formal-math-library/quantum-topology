import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.HigherCat.IteratedSpans.Basic
import Canon.Lemmas.HigherCat.PointOff
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Concatenation of grids of iterated spans

Two grids of iterated spans with a common face in one direction are composed to one grid: an
interval that contains the place of the common face has the homotopy pullback of the values at its
two parts, and any other interval has its value in one of the two grids.

## Main results

* `HigherCat.isSpanFamily_hoPullbackFunctor`
-/

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

variable {n m : ℕ} {k : Fin n → SimplexCategory} {i : Fin n} {a : ℕ}
  {φ₁ φ₂ φ₀ : (SpanShape m k)ᵒᵖ → Prop} {h₁ : ∀ ⦃x y⦄, (x ⟶ y) → φ₁ y → φ₁ x}
  {h₂ : ∀ ⦃x y⦄, (x ⟶ y) → φ₂ y → φ₂ x} {h₀ : ∀ ⦃x y⦄, (x ⟶ y) → φ₀ y → φ₀ x}
  {F₁ F₂ F₀ : (SpanShape m k)ᵒᵖ ⥤ SSet.{0}}

/-- **Concatenation of grids of iterated spans.** The grid `F₁` is used at the intervals that begin
at the latest at the place `a` of direction `i` and does not change after `a`, the grid `F₂` is used
at those that end at the earliest there and does not change before `a`, and `F₀` is used at those
that contain `a`.  The homotopy pullback of these is a grid of iterated spans, if the two maps to
`F₀` are weak equivalences at boxes with a single place in an earlier direction. -/
theorem isSpanFamily_hoPullbackFunctor (f : pointOff h₁ F₁ ⟶ pointOff h₀ F₀)
    (g : pointOff h₂ F₂ ⟶ pointOff h₀ F₀) (hF₁ : IsSpanFamily F₁) (hF₂ : IsSpanFamily F₂)
    (hF₀ : IsSpanFamily F₀) (hφ₁ : ∀ x : SpanShape m k, φ₁ (op x) ↔ ((x.box i).fst : ℕ) ≤ a)
    (hφ₂ : ∀ x : SpanShape m k, φ₂ (op x) ↔ a ≤ ((x.box i).snd : ℕ))
    (hφ₀ : ∀ x, φ₀ x ↔ φ₁ x ∧ φ₂ x)
    (c₁ : ∀ ⦃x y : SpanShape m k⦄ (h : y ≤ x), (∀ j ≠ i, y.box j = x.box j) →
      y.labels = x.labels → (y.box i).fst = (x.box i).fst → φ₂ (op y) →
      IsWeakEquivalence (F₁.map (homOfLE h).op))
    (c₂ : ∀ ⦃x y : SpanShape m k⦄ (h : y ≤ x), (∀ j ≠ i, y.box j = x.box j) →
      y.labels = x.labels → (y.box i).snd = (x.box i).snd → φ₁ (op y) →
      IsWeakEquivalence (F₂.map (homOfLE h).op))
    (c₀ : ∀ ⦃x y : SpanShape m k⦄ (h : y ≤ x), (∀ j ≠ i, y.box j = x.box j) →
      y.labels = x.labels → IsWeakEquivalence (F₀.map (homOfLE h).op))
    (hf : ∀ x : SpanShape m k, φ₀ (op x) → ∀ j < i, (x.box j).fst = (x.box j).snd →
      IsWeakEquivalence (f.app (op x)))
    (hg : ∀ x : SpanShape m k, φ₀ (op x) → ∀ j < i, (x.box j).fst = (x.box j).snd →
      IsWeakEquivalence (g.app (op x))) :
    IsSpanFamily (hoPullbackFunctor f g) := by
  have k₁ (x) := pointOff.kanComplex h₁ (j := x) fun _ => hF₁.kanComplex x
  have k₂ (x) := pointOff.kanComplex h₂ (j := x) fun _ => hF₂.kanComplex x
  have k₀ (x) := pointOff.kanComplex h₀ (j := x) fun _ => hF₀.kanComplex x
  refine ⟨fun x => kanComplex_hoPullback _ _, fun {j x y z w} c hy hz hwy hwz => ?_,
    fun {i' x y} h hi hj hl => ?_, fun x U hU => ?_⟩
  · -- the parts of a shape that is cut
    have key : (∀ j' ≠ i, y.box j' = x.box j' ∧ z.box j' = x.box j') ∧
        ((y.box i).fst = (x.box i).fst ∧ (z.box i).snd = (x.box i).snd ∧
          ((y.box i).snd : ℕ) = (w.box i).fst ∧ ((z.box i).fst : ℕ) = (w.box i).fst ∧
          ((w.box i).snd : ℕ) = (w.box i).fst) ∨
        y.box i = x.box i ∧ z.box i = x.box i ∧ w.box i = x.box i := by
      obtain rfl | hij := eq_or_ne i j
      · exact .inl ⟨fun j' h => ⟨(c.others j' h).1, (c.others j' h).2.1⟩, c.left_fst, c.right_snd,
          congrArg Fin.val c.left_snd, congrArg Fin.val (c.right_fst.trans c.place.symm),
          congrArg Fin.val c.place.symm⟩
      · exact .inr (c.others i hij)
    refine IsHomotopyPullback.hoPullback_map
      (pointOff.isHomotopyPullback _ (Subsingleton.elim _ _)
        (fun _ => hF₁.isHomotopyPullback c hy hz hwy hwz) fun hw => ?_)
      (pointOff.isHomotopyPullback _ (Subsingleton.elim _ _)
        (fun _ => hF₂.isHomotopyPullback c hy hz hwy hwz) fun hw => ?_)
      (pointOff.isHomotopyPullback _ (Subsingleton.elim _ _)
        (fun _ => hF₀.isHomotopyPullback c hy hz hwy hwz) fun hw => ?_)
      (f.naturality _).symm (f.naturality _).symm (f.naturality _).symm (f.naturality _).symm
      (g.naturality _).symm (g.naturality _).symm (g.naturality _).symm (g.naturality _).symm
    all_goals simp only [hφ₀, hφ₁, hφ₂] at hw c₁ c₂ ⊢
    all_goals obtain ⟨ho, e, e', e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ := key
    · exact .inl ⟨by omega, fun hx => ⟨e ▸ hx, c₁ hy (fun j hj => (ho j hj).1) c.labels.1 e
        (by omega)⟩⟩
    · exact .inl ⟨by rwa [e₂, ← e₃], fun hx => (hw (by rwa [e₃])).elim⟩
    · exact .inr ⟨by omega, fun hx => ⟨e' ▸ hx, c₂ hz (fun j hj => (ho j hj).2) c.labels.2.1 e'
        (by omega)⟩⟩
    · exact .inl ⟨by rwa [e₂, ← e₃], fun hx => (hw (by rwa [e₃])).elim⟩
    · obtain hw | hw := Classical.not_and_iff_not_or_not.1 hw
      · exact .inl ⟨by omega, fun hx => ⟨⟨e ▸ hx.1, by omega⟩,
          c₀ hy (fun j hj => (ho j hj).1) c.labels.1⟩⟩
      · exact .inr ⟨by omega, fun hx => ⟨⟨by omega, e' ▸ hx.2⟩,
          c₀ hz (fun j hj => (ho j hj).2) c.labels.2.1⟩⟩
    · exact .inl ⟨by rwa [e₂, ← e₃], fun hx => (hw (by rwa [e₃])).elim⟩
  · -- a box with a single place in direction `i'`
    have e₁ := hF₁.isWeakEquivalence h hi hj hl
    have e₂ := hF₂.isWeakEquivalence h hi hj hl
    have hlt (hne : y.box i ≠ x.box i) : i' < i := by
      refine (lt_trichotomy i i').resolve_left (fun h => hne (hj i h)) |>.resolve_left ?_
      rintro rfl
      refine hne (NonemptyInterval.ext (Prod.ext ?_ ?_))
      · exact le_antisymm ((y.box i).fst_le_snd.trans ((h.1 i).2.trans hi.ge)) (h.1 i).1
      · exact le_antisymm (h.1 i).2 (hi.ge.trans ((h.1 i).1.trans (y.box i).fst_le_snd))
    have hyf : ((x.box i).fst : ℕ) ≤ (y.box i).fst := (h.1 i).1
    have hys : ((y.box i).snd : ℕ) ≤ (x.box i).snd := (h.1 i).2
    have hyl : ((y.box i).fst : ℕ) ≤ (y.box i).snd := (y.box i).fst_le_snd
    by_cases hL : φ₁ (op x) → φ₁ (op y)
    · by_cases hR : φ₂ (op x) → φ₂ (op y)
      · exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
          (pointOff.isWeakEquivalence_map _ _ fun hx => ⟨hL hx, e₁⟩)
          (pointOff.isWeakEquivalence_map _ _ fun hx => ⟨hR hx, e₂⟩)
          (pointOff.isWeakEquivalence_map _ _ fun hx => ⟨(hφ₀ _).2 (((hφ₀ _).1 hx).imp hL hR),
            hF₀.isWeakEquivalence h hi hj hl⟩)
          (f.naturality _).symm (g.naturality _).symm
      · obtain ⟨hx, hy⟩ := Classical.not_imp.1 hR
        have hx' := (hφ₂ x).1 hx
        have hy' := mt (hφ₂ y).2 hy
        refine (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (f.app (op y))
          (IsWeakEquivalence.of_isTerminal (pointOff.isTerminal _ hy)
            (pointOff.isTerminal _ fun h => hy ((hφ₀ _).1 h).2) (g.app (op y)))).of_comp_right ?_
        exact (hoPullback.map_fst _ _ _ (f.naturality _).symm (g.naturality _).symm).symm ▸
          (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ (hg x ((hφ₀ _).2
            ⟨(hφ₁ x).2 (by omega), hx⟩) i' (hlt fun e => hy' (e ▸ hx')) hi)).comp
              (pointOff.isWeakEquivalence_map _ _ fun _ => ⟨(hφ₁ y).2 (by omega), e₁⟩)
    · obtain ⟨hx, hy⟩ := Classical.not_imp.1 hL
      have hx' := (hφ₁ x).1 hx
      have hy' := mt (hφ₁ y).2 hy
      refine (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence
        (IsWeakEquivalence.of_isTerminal (pointOff.isTerminal _ hy) (pointOff.isTerminal _ fun h =>
          hy ((hφ₀ _).1 h).1) (f.app (op y))) (g.app (op y))).of_comp_right ?_
      exact (hoPullback.map_snd _ _ _ (f.naturality _).symm (g.naturality _).symm).symm ▸
        (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence (hf x ((hφ₀ _).2
          ⟨hx, (hφ₂ x).2 (by omega)⟩) i' (hlt fun e => hy' (e ▸ hx')) hi) _).comp
            (pointOff.isWeakEquivalence_map _ _ fun _ => ⟨(hφ₂ y).2 (by omega), e₂⟩)
  · -- the labels
    have hL (j) (h : φ₁ (op x)) : φ₁ (op (x.part (U j))) := (hφ₁ _).2 ((hφ₁ x).1 h)
    have hR (j) (h : φ₂ (op x)) : φ₂ (op (x.part (U j))) := (hφ₂ _).2 ((hφ₂ x).1 h)
    exact isWeakEquivalence_pi_lift_hoPullback_map _ _ _ (fun _ => (f.naturality _).symm)
      (fun _ => (g.naturality _).symm)
      (pointOff.isWeakEquivalence_lift _ _ fun h =>
        ⟨fun j => hL j h, hF₁.isWeakEquivalence_lift x U hU⟩)
      (pointOff.isWeakEquivalence_lift _ _ fun h =>
        ⟨fun j => hR j h, hF₂.isWeakEquivalence_lift x U hU⟩)
      (pointOff.isWeakEquivalence_lift _ _ fun h =>
        ⟨fun j => (hφ₀ _).2 (((hφ₀ _).1 h).imp (hL j) (hR j)), hF₀.isWeakEquivalence_lift x U hU⟩)

end HigherCat
