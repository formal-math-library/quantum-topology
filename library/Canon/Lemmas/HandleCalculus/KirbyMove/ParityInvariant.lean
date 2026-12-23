/-
An invariant of the moves of the Kirby calculus: the parity of the intersection form.
-/
import Canon.Lemmas.HandleCalculus.KirbyMove.DotInvariant

/-!
# The parity of the intersection form

A combination of framed circles that links every dotted circle evenly is a cycle modulo 2 of the
handlebody of a diagram, and the sum of its framings is its square modulo 2.

* `HandleCalculus.ParityInvariant.Even`: every such cycle has even square.
* `HandleCalculus.ParityInvariant.even_iff_of_moveEquivalent`: the moves keep this property.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace HandleCalculus.ParityInvariant

open KirbyDiagram DotInvariant

/-- A combination `y` of the framed circles links every dotted circle evenly. -/
def IsCycle (D : KirbyDiagram) (y : Fin D.numComponents → ZMod 2) : Prop :=
  (∀ d ∈ D.dotted, y d = 0) ∧ ∀ d ∈ D.dotted, ∑ k, y k * parity D k d = 0

/-- The square modulo 2 of a combination of framed circles. -/
def square (D : KirbyDiagram) (y : Fin D.numComponents → ZMod 2) : ZMod 2 :=
  ∑ k, y k * (D.link.framing k : ZMod 2)

/-- Every combination that links the dotted circles evenly has even square. -/
def Even (D : KirbyDiagram) : Prop := ∀ y, IsCycle D y → square D y = 0

/-- Transport along a matching of the components, by an involution `f` of the combinations. -/
theorem even_iff_of_combination {D D' : KirbyDiagram}
    (e : Fin D.numComponents ≃ Fin D'.numComponents)
    (f : (Fin D.numComponents → ZMod 2) → Fin D.numComponents → ZMod 2) (hf : ∀ y, f (f y) = y)
    (hc : ∀ y, IsCycle D' (y ∘ e.symm) ↔ IsCycle D (f y))
    (hs : ∀ y, IsCycle D (f y) → square D' (y ∘ e.symm) = square D (f y)) :
    Even D ↔ Even D' := by
  constructor
  · intro h y hy
    have hy' : IsCycle D (f (y ∘ e)) := (hc _).1 (by simpa [Function.comp_assoc] using hy)
    simpa [Function.comp_assoc] using (hs _ hy').trans (h _ hy')
  · intro h y hy
    have hy' : IsCycle D (f (f y)) := by rwa [hf]
    have h1 := hs _ hy'
    rw [hf, h _ ((hc _).2 hy')] at h1
    exact h1.symm

/-- The conditions on a combination, read through a matching of the components. -/
theorem isCycle_comp_iff {D D' : KirbyDiagram} (e : Fin D.numComponents ≃ Fin D'.numComponents)
    (hd : ∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted) (y : Fin D.numComponents → ZMod 2) :
    IsCycle D' (y ∘ e.symm) ↔
      (∀ d ∈ D.dotted, y d = 0) ∧ ∀ d ∈ D.dotted, ∑ k, y k * parity D' (e k) (e d) = 0 := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun d hd' => by simpa using h0 (e d) ((hd d).2 hd'), fun d hd' => ?_⟩
    have := h1 (e d) ((hd d).2 hd')
    rw [← e.sum_comp] at this
    simpa using this
  · rintro ⟨h0, h1⟩
    refine ⟨fun d hd' => ?_, fun d hd' => ?_⟩ <;> obtain ⟨d, rfl⟩ := e.surjective d
    · simpa using h0 d ((hd d).1 hd')
    · rw [← e.sum_comp]
      simpa using h1 d ((hd d).1 hd')

/-- The square, read through a matching of the components. -/
theorem square_comp {D D' : KirbyDiagram} (e : Fin D.numComponents ≃ Fin D'.numComponents)
    (y : Fin D.numComponents → ZMod 2) :
    square D' (y ∘ e.symm) = ∑ k, y k * (D'.link.framing (e k) : ZMod 2) := by
  rw [square, ← e.sum_comp]
  simp

/-- Isotopic diagrams share the property. -/
theorem even_iff_of_isIsotopic {D D' : KirbyDiagram} (h : D.IsIsotopic D') :
    Even D ↔ Even D' := by
  obtain ⟨e, ε, hi, hfr, hd⟩ := h
  have hp : ∀ k l, parity D' (e.symm k) (e.symm l) = parity D k l := fun k l => by
    rw [parity, ← hi.sphereLinkingNumber_eq, Knot.Link.sphereLinkingNumber_reorient,
      Knot.Link.sphereLinkingNumber_sublink]
    simp [parity, cast_sign]
  refine even_iff_of_combination e.symm id (fun _ => rfl) (fun y => ?_) fun y _ => ?_
  · rw [isCycle_comp_iff e.symm (fun k => by simp [hd])]
    simp [hp, IsCycle]
  · rw [square_comp]
    simp [square, hfr]

/-- Slides of framed circles keep the property. -/
theorem even_iff_of_isHandleSlideAt {D D' : KirbyDiagram}
    {e : Fin D.numComponents ≃ Fin D'.numComponents} {i j : Fin D.numComponents}
    (hd : ∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted) (hi : i ∉ D.dotted)
    (h : Kirby.IsHandleSlideAt e i j D.link D'.link) : Even D ↔ Even D' := by
  obtain ⟨hij, hkeep, ε, T, b, hfr, hbk, -, ⟨⟨hb, hbi, -, hb₁, hb₂⟩, -, hsub, h₁, h₂, -⟩, hc₁,
    hc₂, hfr'⟩ := h
  obtain ⟨s, t, hs, ht, hfi, hij', hik⟩ :=
    Kirby.exists_sign_slide e hij hkeep ε T hfr hbk hb hbi hb₁ hb₂ hsub h₁ h₂ hc₁ hc₂ hfr'
  classical
  let a : ZMod 2 := if j ∈ D.dotted then 0 else 1
  let f : (Fin D.numComponents → ZMod 2) → Fin D.numComponents → ZMod 2 :=
    fun y => Function.update y j (y j + a * y i)
  have hff : ∀ y, f (f y) = y := fun y => by
    funext k
    rcases eq_or_ne k j with rfl | hk
    · simp [f, Function.update_of_ne hij, add_assoc, CharTwo.add_self_eq_zero]
    · simp [f, hk]
  -- the row of `i` after the slide
  have hrow : ∀ d ∈ D.dotted, parity D' (e i) (e d) = parity D i d + a * parity D j d := by
    intro d hdd
    have hdi : d ≠ i := fun he => hi (he ▸ hdd)
    rcases eq_or_ne d j with rfl | hdj
    · simp [parity, a, hdd, hij', cast_unit hs, D.framing_dotted d hdd]
    · have e1 : parity D' (e i) (e d) = parity D i d + parity D j d := by
        simp [parity, hik d hdi hdj, cast_unit hs, cast_unit ht]
      by_cases hjd : j ∈ D.dotted
      · simpa [a, hjd, parity, D.sphereLinkingNumber_eq_zero_of_mem_dotted hjd hdd] using e1
      · simpa [a, hjd] using e1
  -- a sum against the new row is the sum of the changed combination
  have key : ∀ (g g' : Fin D.numComponents → ZMod 2), g' i = g i + a * g j →
      (∀ k, k ≠ i → g' k = g k) → ∀ y, ∑ k, y k * g' k = ∑ k, f y k * g k := by
    intro g g' hgi hg y
    have h1 : ∀ k, y k * g' k = y k * g k + if k = i then a * y i * g j else 0 := fun k => by
      rcases eq_or_ne k i with rfl | hk
      · rw [if_pos rfl, hgi, mul_add]
        ring
      · rw [if_neg hk, add_zero, hg k hk]
    have h2 : ∀ k, f y k * g k = y k * g k + if k = j then a * y i * g j else 0 := fun k => by
      rcases eq_or_ne k j with rfl | hk
      · simp [f, add_mul]
      · simp [f, hk]
    simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hdot : ∀ d ∈ D.dotted, ∀ y, f y d = y d := fun d hdd y => by
    rcases eq_or_ne d j with rfl | hdj
    · simp [f, a, hdd]
    · simp [f, hdj]
  have hsum : ∀ d ∈ D.dotted, ∀ y,
      ∑ k, y k * parity D' (e k) (e d) = ∑ k, f y k * parity D k d := fun d hdd =>
    key (parity D · d) (fun k => parity D' (e k) (e d)) (hrow d hdd) fun k hk =>
      parity_eq e (hkeep k hk).1 (hkeep d fun he => hi (he ▸ hdd)).1
  refine even_iff_of_combination e f hff (fun y => ?_) fun y _ => ?_
  · rw [isCycle_comp_iff e hd]
    exact and_congr (forall₂_congr fun d hdd => by rw [hdot d hdd])
      (forall₂_congr fun d hdd => by rw [hsum d hdd])
  · rw [square_comp, square]
    refine key (fun k => (D.link.framing k : ZMod 2)) (fun k => (D'.link.framing (e k) : ZMod 2))
      ?_ (fun k hk => by rw [(hkeep k hk).2]) y
    rw [hfi]
    by_cases hjd : j ∈ D.dotted
    · simp [a, hjd, D.framing_dotted j hjd, CharTwo.two_eq_zero]
    · simp [a, hjd, CharTwo.two_eq_zero]

/-- Slides of dotted circles keep the property. -/
theorem even_iff_of_isDottedSlideAt {D D' : KirbyDiagram}
    {e : Fin D.numComponents ≃ Fin D'.numComponents} {i j : Fin D.numComponents}
    (hd : ∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted) (h : D.IsDottedSlideAt D' e i j) :
    Even D ↔ Even D' := by
  obtain ⟨hij, hi, hj, hkeep, -⟩ := id h
  have hcol : ∀ y : Fin D.numComponents → ZMod 2, (∀ d ∈ D.dotted, y d = 0) → ∀ d ∈ D.dotted,
      ∑ k, y k * parity D' (e k) (e d) =
        ∑ k, y k * parity D k d + if d = i then ∑ k, y k * parity D k j else 0 := by
    intro y hy d hdd
    rcases eq_or_ne d i with rfl | hdi
    · rw [if_pos rfl, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ D.dotted
      · simp [hy k hk]
      · rw [parity_dottedSlide h hk, mul_add]
    · rw [if_neg hdi, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ D.dotted
      · simp [hy k hk]
      · rw [parity_eq e (hkeep k fun he => hk (he ▸ hi)).1 (hkeep d hdi).1]
  refine even_iff_of_combination e id (fun _ => rfl) (fun y => ?_) fun y hy => ?_
  · rw [isCycle_comp_iff e hd]
    simp only [id_eq]
    refine and_congr_right fun h0 => ⟨fun hs d hdd => ?_, fun hs d hdd => ?_⟩
    · have hj' : ∑ k, y k * parity D k j = 0 := by
        simpa [hcol y h0 j hj, Ne.symm hij] using hs j hj
      simpa [hcol y h0 d hdd, hj'] using hs d hdd
    · simp [hcol y h0 d hdd, hs d hdd, hs j hj]
  · rw [square_comp, square]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ D.dotted
    · simp [show y k = 0 from hy.1 k hk]
    · rw [(hkeep k fun he => hk (he ▸ hi)).2, id]

/-- Slides keep the property. -/
theorem even_iff_of_isSlide {D D' : KirbyDiagram} (h : D.IsSlide D') : Even D ↔ Even D' := by
  obtain ⟨e, i, j, hd, h⟩ := h
  have hd' : ∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted := fun k => by
    rw [hd, e.injective.mem_set_image]
  rcases h with ⟨hi, h⟩ | h
  · exact even_iff_of_isHandleSlideAt hd' hi h
  · exact even_iff_of_isDottedSlideAt hd' h

/-- A sum over the components of a larger diagram, split at the old ones. -/
theorem sum_eq_add_sum_range {m n : ℕ} {ι : Fin m ↪ Fin n} {s : Finset (Fin n)}
    (hι : range ι = (s : Set (Fin n))ᶜ) (g : Fin n → ZMod 2) :
    ∑ k, g k = ∑ k ∈ s, g k + ∑ l, g (ι l) := by
  rw [← Finset.sum_add_sum_compl s g, ← Finset.sum_map Finset.univ ι g]
  congr 2
  ext x
  simpa using (Set.ext_iff.1 hι x).symm

/-- Cancelling pairs keep the property. -/
theorem even_iff_of_isCancellingPair {D D' : KirbyDiagram} (h : D.IsCancellingPair D') :
    Even D ↔ Even D' := by
  obtain ⟨a, b, ι, hab, ha, hb, hι, hlink, hfr, hd, Δ, hΔ, hmiss, z, hz, s, hs, honly, htr⟩ := h
  classical
  obtain ⟨hsm, -, himm, hbd⟩ := hΔ
  have hιa : ∀ k, ι k ≠ a ∧ ι k ≠ b := fun k => by
    have : ι k ∈ ({a, b} : Set _)ᶜ := hι ▸ mem_range_self k
    exact ⟨fun he => this (Or.inl he), fun he => this (Or.inr he)⟩
  have hp : ∀ k l, parity D' (ι k) (ι l) = parity D k l := fun k l => by
    rw [parity, ← Knot.Link.sphereLinkingNumber_sublink, hlink, parity]
  have hpa : ∀ k, parity D' (ι k) a = 0 := fun k => by
    rw [parity, D'.link.toLink.sphereLinkingNumber_eq_zero_of_disc (ι k) a hsm hbd
      fun w hw ⟨t, ht⟩ => hmiss _ (hιa k).1 (hιa k).2 t ⟨w, hw, ht.symm⟩]
    simp
  have hba : parity D' b a = 1 := by
    rw [parity]
    exact cast_unit (DiscCrossing.sphereLinkingNumber_eq_one_or_neg_one D'.link.toLink hab.symm
      hsm himm hbd hz hs honly htr)
  have hsum : ∀ g : Fin D'.numComponents → ZMod 2, ∑ k, g k = g a + g b + ∑ l, g (ι l) :=
    fun g => by
      rw [sum_eq_add_sum_range (ι := ι) (s := {a, b}) (by simpa using hι), Finset.sum_pair hab]
  constructor
  · rintro hev y ⟨h0, h1⟩
    have hyb : y b = 0 := by
      simpa [hsum, h0 a ha, hba, hpa] using h1 a ha
    have hl : IsCycle D (y ∘ ι) := by
      refine ⟨fun d hdd => h0 _ ((hd d).2 hdd), fun d hdd => ?_⟩
      simpa [hsum, h0 a ha, hyb, hp] using h1 (ι d) ((hd d).2 hdd)
    have hsq := hev _ hl
    simpa [square, hsum, h0 a ha, hyb, hfr] using hsq
  · rintro hev y ⟨h0, h1⟩
    let y' : Fin D'.numComponents → ZMod 2 := Function.extend ι y 0
    have hy' : ∀ l, y' (ι l) = y l := fun l => ι.injective.extend_apply _ _ l
    have hy'a : y' a = 0 :=
      Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => (hιa l).1 hl
    have hy'b : y' b = 0 :=
      Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => (hιa l).2 hl
    have hl : IsCycle D' y' := by
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩ <;> by_cases hr : k ∈ range ι
      · obtain ⟨l, rfl⟩ := hr
        rw [hy']
        exact h0 l ((hd l).1 hk)
      · exact Function.extend_apply' _ _ _ hr
      · obtain ⟨l, rfl⟩ := hr
        simpa [hsum, hy'a, hy'b, hy', hp] using h1 l ((hd l).1 hk)
      · rw [hι, notMem_compl_iff] at hr
        rcases hr with rfl | rfl
        · simp [hsum, hy'a, hy'b, hpa]
        · exact absurd hk hb
    simpa [square, hsum, hy'a, hy'b, hy', hfr] using hev y' hl

/-- Unknot additions keep the property. -/
theorem even_iff_of_isUnknotAddition {D D' : KirbyDiagram} (h : D.IsUnknotAddition D') :
    Even D ↔ Even D' := by
  obtain ⟨a, ι, ha, hι, hlink, hfr, hd, hfa, Δ, hsm, -, -, hbd, hmiss⟩ := h
  classical
  have hιa : ∀ k, ι k ≠ a := fun k he => by
    have : ι k ∈ ({a} : Set _)ᶜ := hι ▸ mem_range_self k
    exact this he
  have hp : ∀ k l, parity D' (ι k) (ι l) = parity D k l := fun k l => by
    rw [parity, ← Knot.Link.sphereLinkingNumber_sublink, hlink, parity]
  have hpa : ∀ k, parity D' a (ι k) = 0 := fun k => by
    rw [parity, Knot.Link.sphereLinkingNumber_symm,
      D'.link.toLink.sphereLinkingNumber_eq_zero_of_disc (ι k) a hsm hbd
        fun w hw ⟨t, ht⟩ => hmiss _ (hιa k) t ⟨w, hw, ht.symm⟩]
    simp
  have hsum : ∀ g : Fin D'.numComponents → ZMod 2, ∑ k, g k = g a + ∑ l, g (ι l) := fun g => by
    rw [sum_eq_add_sum_range (ι := ι) (s := {a}) (by simpa using hι), Finset.sum_singleton]
  have hdot : ∀ d ∈ D'.dotted, ∃ l ∈ D.dotted, ι l = d := fun d hdd => by
    by_cases hr : d ∈ range ι
    · obtain ⟨l, rfl⟩ := hr
      exact ⟨l, (hd l).1 hdd, rfl⟩
    · rw [hι, notMem_compl_iff] at hr
      exact absurd hdd ((mem_singleton_iff.1 hr).symm ▸ ha)
  constructor
  · rintro hev y ⟨h0, h1⟩
    have hl : IsCycle D (y ∘ ι) := by
      refine ⟨fun d hdd => h0 _ ((hd d).2 hdd), fun d hdd => ?_⟩
      simpa [hsum, hpa, hp] using h1 (ι d) ((hd d).2 hdd)
    simpa [square, hsum, hfa, hfr] using hev _ hl
  · rintro hev y ⟨h0, h1⟩
    let y' : Fin D'.numComponents → ZMod 2 := Function.extend ι y 0
    have hy' : ∀ l, y' (ι l) = y l := fun l => ι.injective.extend_apply _ _ l
    have hy'a : y' a = 0 :=
      Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => hιa l hl
    have hl : IsCycle D' y' := by
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩ <;> obtain ⟨l, hl, rfl⟩ := hdot k hk
      · rw [hy']
        exact h0 l hl
      · simpa [hsum, hy'a, hy', hp] using h1 l hl
    simpa [square, hsum, hy'a, hy', hfr] using hev y' hl

/-- **The moves keep the parity of the intersection form.** -/
theorem even_iff_of_moveEquivalent {D D' : KirbyDiagram} (h : MoveEquivalent D D') :
    Even D ↔ Even D' := by
  induction h with
  | rel _ _ h =>
    rcases h with h | h | h | h
    exacts [even_iff_of_isIsotopic h, even_iff_of_isSlide h,
      even_iff_of_isCancellingPair h, even_iff_of_isUnknotAddition h]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end HandleCalculus.ParityInvariant
