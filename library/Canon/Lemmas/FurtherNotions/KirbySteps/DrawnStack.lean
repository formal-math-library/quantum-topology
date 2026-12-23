/-
Framed tangles drawn by undotted tangles, on top of each other and side by side.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.CupSlab
import Canon.Lemmas.FurtherNotions.KirbySteps.Stack
import Canon.Lemmas.StatementNotions.RelativeCobordism.Orientation

/-!
# Stacked framed tangles and undotted tangles

Framed tangles with the same places on a common line can be put on top of each other after some of
their components are reversed, and framed tangles of the same height can be put side by side.  The
results are drawn by the composite and by the juxtaposition of the undotted tangles.

## Main definitions

* `FurtherNotions.KirbySteps.uprights`: the framing of vertical lines over a set of places.

## Main results

* `FurtherNotions.KirbyHandles.Undotted.Draws.exists_comp`: framed tangles on top of each other.
* `FurtherNotions.KirbyHandles.Undotted.Draws.exists_tensor`: framed tangles side by side.
* `FurtherNotions.KirbyHandles.Undotted.exists_draws_lines`: vertical lines over given places.
* `FurtherNotions.KirbyHandles.Undotted.Draws.exists_between`: a framed tangle between vertical lines.
-/

open CategoryTheory MonoidalCategory Set
open TangleB (FT)

noncomputable section

namespace FurtherNotions

/-- The framed points of vertical lines of the height `h` over the places in `P`. -/
def KirbySteps.uprights (P : Set ℝ) (h : ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | q.1.1 ∈ P ∧ q.1.2.1 = 0 ∧ q.1.2.2 ∈ Icc 0 h ∧ q.2 = (0, -1, 0)}

namespace KirbyHandles.Undotted

open KirbySteps

variable {A B V A' B' : Undotted} {T : A ⟶ B} {T' : B ⟶ V} {a₀ c₀ a₁ c₁ : ℕ}
  {S₀ : FramedTangleB a₀ c₀} {S₁ : FramedTangleB a₁ c₁}

/-- What a composite draws is a composite. -/
theorem exists_of_drawsClass_comp {a b c : ℕ} {D : Kirby.KirbyDiagram a b}
    {E : Kirby.KirbyDiagram b c} {u w : FT} {F : u ⟶ w}
    (h : StatementNotions.DrawsClass (D.comp E) F) : ∃ (v : FT) (G : u ⟶ v) (H : v ⟶ w),
      StatementNotions.DrawsClass D G ∧ StatementNotions.DrawsClass E H := by
  cases h with
  | comp h h' => exact ⟨_, _, _, h, h'⟩

/-- The strands of a composite can be directed. -/
theorem exists_drawsClass_comp (T : A ⟶ B) (T' : B ⟶ V) : ∃ (u v w : FT) (F : u ⟶ v) (G : v ⟶ w),
    DrawsClass T F ∧ DrawsClass T' G := by
  obtain ⟨f, rfl⟩ := PROB.Presented.homMk_surjective T
  obtain ⟨g, rfl⟩ := PROB.Presented.homMk_surjective T'
  obtain ⟨v, w, F, h⟩ := StatementNotions.exists_drawsBetween (diagram (f.comp g))
  obtain ⟨u, G, H, h, h'⟩ := exists_of_drawsClass_comp h
  exact ⟨_, _, _, _, _, ⟨f, rfl, h⟩, ⟨g, rfl, h'⟩⟩

/-- The components of a framed tangle can be directed as in a class drawn by the same undotted
tangle. -/
theorem Draws.exists_isMember_reverse {v w : FT} {F : v ⟶ w} (h : Draws T S₀)
    (hF : DrawsClass T F) : ∃ s r, FT.IsMember F (S₀.reverse s r) := by
  obtain ⟨v', w', F', h', hS⟩ := h
  exact (h'.hasSameFraming hF).exists_isClassOf_reverse hS

/-- **Framed tangles on top of each other.**  Two framed tangles with the same places on their
common line can be stacked after some of their components are reversed. -/
theorem Draws.exists_comp (h₀ : Draws T S₀) (h₁ : Draws T' S₁) (hw : S₁.width = S₀.width)
    (hP : ∀ x, (x, 0, 0) ∈ S₁.carrier ↔ (x, 0, S₀.height) ∈ S₀.carrier)
    (hv₀ : S₀.toTangleB.HasVerticalEnds) (hb₀ : S₀.HasBlackboardEnds)
    (hv₁ : S₁.toTangleB.HasVerticalEnds) (hb₁ : S₁.HasBlackboardEnds) :
    ∃ (a c : ℕ) (S : FramedTangleB a c), Draws (T ≫ T') S ∧ S.width = S₀.width ∧
      S.height = S₁.height + S₀.height ∧ S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
      S.framing = S₀.framing ∪ (fun q => (q.1 + (0, 0, S₀.height), q.2)) '' S₁.framing := by
  obtain ⟨u, v, w, F, G, hF, hG⟩ := exists_drawsClass_comp T T'
  obtain ⟨s₀, r₀, h₀F⟩ := h₀.exists_isMember_reverse hF
  obtain ⟨s₁, r₁, h₁G⟩ := h₁.exists_isMember_reverse hG
  obtain ⟨m, n, U, hvU, hbU, hU⟩ := exists_isProduct_of_places
    (T₁ := S₁.reverse s₁ r₁) (T₂ := S₀.reverse s₀ r₀) hw (h₁G.1.1.trans h₀F.1.2.symm)
    (fun x => (Set.ext_iff.1 (S₁.toTangleB.carrier_reverse s₁ r₁) _).trans ((hP x).trans
      (Set.ext_iff.1 (S₀.toTangleB.carrier_reverse s₀ r₀) _).symm))
    (hv₁.reverse s₁ r₁) (hb₁.reverse s₁ r₁) (hv₀.reverse s₀ r₀) (hb₀.reverse s₀ r₀)
  refine ⟨m, n, U, (hF.draws h₀F).comp (hG.draws h₁G) hU, hU.1.2.1, hU.1.2.2.1, hvU, hbU, ?_⟩
  rw [hU.2, FramedTangleB.framing_reverse, FramedTangleB.framing_reverse]
  rfl

/-- **Framed tangles side by side.** -/
theorem Draws.exists_tensor {T' : A' ⟶ B'} (h₀ : Draws T S₀) (h₁ : Draws T' S₁)
    (hh : S₀.height = S₁.height) (hv₀ : S₀.toTangleB.HasVerticalEnds) (hb₀ : S₀.HasBlackboardEnds)
    (hv₁ : S₁.toTangleB.HasVerticalEnds) (hb₁ : S₁.HasBlackboardEnds) :
    ∃ (a c : ℕ) (S : FramedTangleB a c), Draws (T ⊗ₘ T') S ∧ S.width = S₀.width + S₁.width ∧
      S.height = S₀.height ∧ S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
      S.framing = S₀.framing ∪ (fun q => (q.1 + (S₀.width, 0, 0), q.2)) '' S₁.framing := by
  have h := FramedTangleB.isTensor_tensor S₀ S₁ hh
  exact ⟨_, _, _, h₀.tensor h₁ h, rfl, rfl, TangleB.tensor_hasVerticalEnds hh hv₀ hv₁,
    hasBlackboardEnds_tensor hh hb₀ hb₁, h.2⟩

/-- **Vertical lines over given places.** -/
theorem exists_draws_lines (A : Undotted) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {P : Finset ℝ}
    (hP : ∀ x ∈ P, 0 < x ∧ x < w) (hA : P.card = A.rank) :
    ∃ (a c : ℕ) (S : FramedTangleB a c), Draws (𝟙 A) S ∧ S.width = w ∧ S.height = h ∧
      S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧ S.framing = uprights P h := by
  obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := exists_lines hw hh
    (c := (P.sort (· ≤ ·)).map fun x => (x, true)) (List.pairwise_map.2 P.sortedLT_sort.pairwise)
    fun a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact hP x ((Finset.mem_sort _).1 hx)
  have e : bundle (((P.sort (· ≤ ·)).map fun x => (x, true)).map Prod.snd).length = A :=
    PROB.Presented.ext (by simpa using hA)
  refine ⟨_, _, S, e ▸ (DrawsClass.id _).draws h5, h1, h2, h3, h4, ?_⟩
  ext ⟨⟨x, y, z⟩, u⟩
  simp only [h6, lineFrames, uprights, mem_ofPred_eq, List.mem_map, Finset.mem_sort,
    Prod.mk.injEq, Finset.mem_coe]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, z, hz, ⟨rfl, rfl, rfl⟩, rfl⟩
    exact ⟨hx, rfl, hz, rfl⟩
  · rintro ⟨hx, rfl, hz, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, z, hz, ⟨rfl, rfl, rfl⟩, rfl⟩

/-- **A framed tangle between vertical lines.** -/
theorem Draws.exists_between (h₀ : Draws T S₀) (hv : S₀.toTangleB.HasVerticalEnds)
    (hb : S₀.HasBlackboardEnds) (A' B' : Undotted) {x₀ w : ℝ} {P P' : Finset ℝ} (hx₀ : 0 < x₀)
    (hw : x₀ + S₀.width < w) (hP : ∀ x ∈ P, 0 < x ∧ x < x₀)
    (hP' : ∀ x ∈ P', x₀ + S₀.width < x ∧ x < w) (hA : P.card = A'.rank) (hB : P'.card = B'.rank) :
    ∃ (a c : ℕ) (S : FramedTangleB a c), Draws (𝟙 A' ⊗ₘ (T ⊗ₘ 𝟙 B')) S ∧ S.width = w ∧
      S.height = S₀.height ∧ S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
      S.framing = uprights (P ∪ P') S₀.height ∪
        (fun q => (q.1 + (x₀, 0, 0), q.2)) '' S₀.framing := by
  have hinj : Function.Injective fun x : ℝ => x - (x₀ + S₀.width) := sub_left_injective
  obtain ⟨_, _, V, hV, rfl, hVh, hVv, hVb, hVf⟩ := exists_draws_lines A' hx₀ S₀.height_pos hP hA
  obtain ⟨_, _, V', hV', hVw', hVh', hVv', hVb', hVf'⟩ := exists_draws_lines B'
    (P := P'.image fun x => x - (V.width + S₀.width)) (sub_pos.2 hw) S₀.height_pos
    (fun x hx => by
      obtain ⟨x, h, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨sub_pos.2 (hP' x h).1, sub_lt_sub_right (hP' x h).2 _⟩)
    ((Finset.card_image_of_injective _ hinj).trans hB)
  obtain ⟨_, _, R, hR, hRw, hRh, hRv, hRb, hRf⟩ := h₀.exists_tensor hV' hVh'.symm hv hb hVv' hVb'
  obtain ⟨_, _, S, hS, hSw, hSh, hSv, hSb, hSf⟩ := hV.exists_tensor hR (hVh.trans hRh.symm) hVv hVb
    hRv hRb
  refine ⟨_, _, S, hS, ?_, hSh.trans hVh, hSv, hSb, ?_⟩
  · rw [hSw, hRw, hVw']
    ring
  have e : (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (V.width, 0, 0), q.2)) ''
      ((fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (S₀.width, 0, 0), q.2)) '' V'.framing) =
        uprights P' S₀.height := by
    have e (x : ℝ) : x - (V.width + S₀.width) + S₀.width + V.width = x := by ring
    rw [hVf', image_image]
    ext ⟨⟨x, y, z⟩, u⟩
    constructor
    · rintro ⟨⟨⟨x', y', z'⟩, u'⟩, ⟨h1, rfl, h3, rfl⟩, h⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
      simp only [Prod.mk_add_mk, add_zero, e, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨hx, rfl, h3, rfl⟩
    · rintro ⟨h1, rfl, h3, rfl⟩
      exact ⟨((x - (V.width + S₀.width), 0, z), (0, -1, 0)),
        ⟨Finset.mem_image_of_mem _ h1, rfl, h3, rfl⟩, by simp [e]⟩
  have e' : uprights (P ∪ P') S₀.height = uprights P S₀.height ∪ uprights P' S₀.height := by
    ext q
    simp only [uprights, mem_ofPred_eq, mem_union, or_and_right]
  rw [hSf, hRf, image_union, e, hVf, e', union_assoc, union_comm (uprights P' _)]

end KirbyHandles.Undotted

end FurtherNotions

end
