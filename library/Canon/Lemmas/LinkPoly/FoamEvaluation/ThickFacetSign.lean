/-
The sign of a coloured gl(3) foam without its facets of thickness three.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BindingArcs
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleParity
import Canon.Lemmas.Perm.UncrossCycles

/-!
# The sign without the facets of thickness three

In a closed foam coloured by three pigments the facets of thickness three carry all of them.  What
is left without them is a foam of the kind used for the `sl(3)` link homology: along its singular
circles three facets meet, coloured by three different pigments if a facet of thickness two is
given the pigment that it lacks.

The exponent of the sign of the coloured foam is compared with the number of those singular circles
along which the three pigments follow each other in their cyclic order.  Up to half an Euler
characteristic that occurs on both sides, the difference is the Euler characteristic of the facets
of thickness three, and so it is independent of the colouring.

The positive circles of two pigments pass through bindings of both kinds, and two of them may pass
through one vertex.  Reconnected there they are the positive singular circles and the boundary
circles of the facets of thickness three.  That the number of reconnections is even is seen from
the heights of the regions between the facets.

* `GlFoam.Colouring.IsPositiveTriple`, `GlFoam.Colouring.positiveTripleCount`: the positive singular
  circles.
* `GlFoam.Colouring.fullPart`: the facets of thickness three.
* `GlFoam.Colouring.sum_positiveCircleCount_emod_two`: the comparison of the circles.
* `GlFoam.Colouring.sign_emod_two`: the comparison of the signs.
-/

namespace GlFoam

open Triangulation Foam

variable {α : Type} [DecidableEq α] {F : Foam α}

namespace Colouring

variable (c : Colouring 3 F)

/-- A thick facet carries the two or three pigments of the thin ones. -/
theorem card_pigments_thick {s : F.Side} (hs : IsThick F.vertex F.prev s) :
    (c.pigments s.1).card =
        (c.pigments (F.prev s).1).card + (c.pigments (F.prev (F.prev s)).1).card ∧
      0 < (c.pigments (F.prev s).1).card ∧ 0 < (c.pigments (F.prev (F.prev s)).1).card ∧
      (c.pigments s.1).card ≤ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pigments
    rw [c.2.1, c.2.1, c.2.1]
    exact F.flow s hs
  · unfold pigments
    rw [c.2.1]
    exact F.thickness_pos _
  · unfold pigments
    rw [c.2.1]
    exact F.thickness_pos _
  · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)

/-- Of two bindings that both lead away from a vertex, or both towards it, one has a thick facet of
thickness two and the other one of thickness three. -/
theorem card_pigments_eq_two_iff (hF : F.IsClosed) {s s' : F.Side}
    (hs : IsThick F.vertex F.prev s) (hs' : IsThick F.vertex F.prev s') (hne : s ≠ s') (b : Bool)
    (h : dartPoint F.vertex (s', b) = dartPoint F.vertex (s, b)) :
    (c.pigments s.1).card = 2 ↔ (c.pigments s'.1).card ≠ 2 := by
  have h1 := c.card_pigments_thick hs
  have h2 := c.card_pigments_thick hs'
  have key : ∀ {t t'}, F.facet t = F.facet t' → (c.pigments t).card = (c.pigments t').card :=
    fun h => congrArg (fun f => (c.1 f).card) h
  rcases facet_of_thick_of_eq hF hs hs' hne b h with (h | h) | h | h <;>
    have := key h <;> omega

/-- The thick side `s` lies on a positive circle of the pigments `a` and `a + 1`. -/
def IsCyclicSide (a : Fin 3) (s : F.Side) : Prop :=
  IsThick F.vertex F.prev s ∧ a ∈ c.pigments (F.prev (F.prev s)).1 ∧
    a + 1 ∈ c.pigments (F.prev s).1

variable {c} {a b : Fin 3} {s s' : F.Side}

/-- The sides of the positive circles. -/
theorem isCyclicSide_iff :
    c.IsCyclicSide a s ↔ c.IsCircleSide a (a + 1) s ∧ c.IsPositiveSide a (a + 1) s :=
  (c.isCircleSide_and_isPositiveSide a (a + 1) s).symm

namespace IsCyclicSide

/-- A side lies on one positive circle of this kind at most. -/
theorem unique (h : c.IsCyclicSide a s) (h' : c.IsCyclicSide b s) : a = b := by
  have hd : ∀ x, x ∈ c.pigments (F.prev s).1 → x ∉ c.pigments (F.prev (F.prev s)).1 :=
    fun x hx => Finset.disjoint_left.1 (c.disjoint_pigments_thin h.1) hx
  by_contra hab
  rcases (by omega : b = a + 1 ∨ b + 1 = a) with rfl | rfl
  · exact hd _ h.2.2 h'.2.1
  · exact hd _ h'.2.2 h.2.1

/-- The thick facet has thickness two when it lacks the third pigment. -/
theorem card_eq_two_iff (h : c.IsCyclicSide a s) :
    (c.pigments s.1).card = 2 ↔ a + 2 ∉ c.pigments s.1 := by
  have h0 : a ∈ c.pigments s.1 := (c.mem_pigments_thick h.1 _).2 (Or.inr h.2.1)
  have h1 : a + 1 ∈ c.pigments s.1 := (c.mem_pigments_thick h.1 _).2 (Or.inl h.2.2)
  have hu : (Finset.univ : Finset (Fin 3)) = {a, a + 1, a + 2} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    omega
  have h2 : ({a, a + 1} : Finset (Fin 3)).card = 2 := Finset.card_pair (by omega)
  constructor
  · intro hc h'
    have : c.pigments s.1 = Finset.univ := by
      rw [hu]
      refine Finset.Subset.antisymm (hu ▸ Finset.subset_univ _) ?_
      simp [Finset.insert_subset_iff, h0, h1, h']
    rw [this] at hc
    simp at hc
  · intro h'
    rw [← h2]
    congr 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hx => ?_, by rintro (rfl | rfl) <;> assumption⟩
    by_contra hn
    exact h' ((by omega : x = a + 2) ▸ hx)

end IsCyclicSide

/-- Every binding with a facet of thickness three lies on such a circle. -/
theorem exists_isCyclicSide (hs : IsThick F.vertex F.prev s) (h : (c.pigments s.1).card ≠ 2) :
    ∃ a, c.IsCyclicSide a s := by
  obtain ⟨h1, h2, h3, h4⟩ := c.card_pigments_thick hs
  have hall : ∀ x, x ∈ c.pigments (F.prev s).1 ∨ x ∈ c.pigments (F.prev (F.prev s)).1 := fun x => by
    rw [← c.mem_pigments_thick hs]
    have : c.pigments s.1 = Finset.univ :=
      (Finset.card_eq_iff_eq_univ _).1 ((by omega : _ = 3).trans (Fintype.card_fin 3).symm)
    rw [this]
    exact Finset.mem_univ _
  have hd : ∀ x, x ∈ c.pigments (F.prev s).1 → x ∉ c.pigments (F.prev (F.prev s)).1 :=
    fun x hx => Finset.disjoint_left.1 (c.disjoint_pigments_thin hs) hx
  by_contra hno
  simp only [IsCyclicSide, hs, true_and, not_exists, not_and] at hno
  have step : ∀ x, x ∈ c.pigments (F.prev (F.prev s)).1 →
      x + 1 ∈ c.pigments (F.prev (F.prev s)).1 := fun x hx => (hall _).resolve_left (hno x hx)
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h2
  obtain ⟨y, hy⟩ := Finset.card_pos.1 h3
  rcases (by omega : x = y ∨ x = y + 1 ∨ x = y + 1 + 1) with rfl | rfl | rfl
  · exact hd _ hx hy
  · exact hd _ hx (step _ hy)
  · exact hd _ hx (step _ (step _ hy))

namespace IsCyclicSide

/-- The thin facets at a side on two pigments carry one of them each. -/
theorem pigments_thin (h : c.IsCyclicSide a s) (hc : (c.pigments s.1).card = 2) :
    c.pigments (F.prev s).1 = {a + 1} ∧ c.pigments (F.prev (F.prev s)).1 = {a} := by
  obtain ⟨h1, h2, h3, -⟩ := c.card_pigments_thick h.1
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (by omega : (c.pigments (F.prev s).1).card = 1)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (by omega : (c.pigments (F.prev (F.prev s)).1).card = 1)
  have hx' := h.2.2
  have hy' := h.2.1
  rw [hx, Finset.mem_singleton] at hx'
  rw [hy, Finset.mem_singleton] at hy'
  exact ⟨by rw [hx, hx'], by rw [hy, hy']⟩

/-- If the thickness of the thick facet changes along a positive circle at a vertex, a further
positive circle passes through the vertex. -/
theorem exists_other (hF : F.IsClosed) (h : c.IsCyclicSide a s) (h' : c.IsCyclicSide a s')
    (he : head F.vertex s' = tail F.vertex s)
    (hc : ¬ ((c.pigments s'.1).card = 2 ↔ (c.pigments s.1).card = 2)) :
    ∃ r b, r ≠ s ∧ c.IsCyclicSide b r ∧ tail F.vertex r = tail F.vertex s := by
  have third : ∀ {r : F.Side}, c.IsCyclicSide a r → (c.pigments r.1).card ≠ 2 →
      ∃ q, q ≠ a + 2 ∧ c.IsCircleSide q (a + 2) r := by
    intro r hr hr2
    have h2 : a + 2 ∈ c.pigments r.1 := not_not.1 (mt hr.card_eq_two_iff.2 hr2)
    rcases (c.mem_pigments_thick hr.1 _).1 h2 with h2 | h2
    · exact ⟨a, by omega, hr.1, Or.inr ⟨h2, hr.2.1⟩⟩
    · exact ⟨a + 1, by omega, hr.1, Or.inl ⟨hr.2.2, h2⟩⟩
  have hlack : ∀ {r : F.Side} {q}, c.IsCyclicSide a r → (c.pigments r.1).card = 2 →
      ¬ c.IsCircleSide q (a + 2) r := fun hr hr2 hq =>
    hr.card_eq_two_iff.1 hr2 (c.pigments_of_circleSide hq).2.1
  by_cases hs : (c.pigments s.1).card = 2
  · have hs' : (c.pigments s'.1).card ≠ 2 := fun h => hc ⟨fun _ => hs, fun _ => h⟩
    obtain ⟨q, -, hq⟩ := third h' hs'
    obtain ⟨r, hr, hre⟩ := c.exists_circleSide_pred hF hq
    have hne : r ≠ s := fun e => hlack h hs (e ▸ hr)
    have hr2 := (c.card_pigments_eq_two_iff hF h.1 hr.1 hne.symm true
      (by simpa [dartPoint] using hre.trans he)).1 hs
    obtain ⟨b, hb⟩ := exists_isCyclicSide hr.1 hr2
    exact ⟨r, b, hne, hb, hre.trans he⟩
  · have hs' : (c.pigments s'.1).card = 2 := by
      by_contra hs'
      exact hc ⟨fun h => absurd h hs', fun h => absurd h hs⟩
    obtain ⟨q, -, hq⟩ := third h hs
    obtain ⟨r', hr', hre'⟩ := c.exists_circleSide_succ hF hq
    have hne : r' ≠ s' := fun e => hlack h' hs' (e ▸ hr')
    have hr2 := (c.card_pigments_eq_two_iff hF h'.1 hr'.1 hne.symm false
      (by simpa [dartPoint] using hre'.trans he.symm)).1 hs'
    obtain ⟨b, hb⟩ := exists_isCyclicSide hr'.1 hr2
    obtain ⟨r, hr, hre⟩ := c.exists_circleSide_pred hF (isCyclicSide_iff.1 hb).1
    have hb' : c.IsCyclicSide b r := isCyclicSide_iff.2 ⟨hr,
      ((c.circlesLocal hF b (b + 1)).positive r r' hr (isCyclicSide_iff.1 hb).1 hre.symm).2
        (isCyclicSide_iff.1 hb).2⟩
    refine ⟨r, b, ?_, hb', hre.trans hre'⟩
    rintro rfl
    obtain rfl := h.unique hb'
    exact hne ((c.circlesLocal hF a (a + 1)).head_inj _ _ (isCyclicSide_iff.1 hb).1
      (isCyclicSide_iff.1 h').1 (hre'.trans he.symm))

/-- A positive circle that stays on bindings of thickness two at a vertex does not meet there a
binding of thickness three that leads the same way. -/
theorem false_of_keep (hF : F.IsClosed) {r' : F.Side} (h : c.IsCyclicSide a s)
    (h' : c.IsCyclicSide a s') (k' : c.IsCyclicSide b r')
    (hs : (c.pigments s.1).card = 2) (hs' : (c.pigments s'.1).card = 2)
    (hr' : (c.pigments r'.1).card ≠ 2) (e₁ : head F.vertex s' = tail F.vertex s)
    (e₂ : head F.vertex r' = tail F.vertex s) : False := by
  have key : ∀ {t t'}, F.facet t = F.facet t' → c.pigments t = c.pigments t' :=
    fun h => congrArg c.1 h
  have cs' := c.card_pigments_thick h'.1
  have cr' := c.card_pigments_thick k'.1
  have hne : s' ≠ r' := fun h => hr' (h ▸ hs')
  obtain ⟨p1, p2⟩ := h.pigments_thin hs
  have hd := c.disjoint_pigments_thin k'.1
  have hs0 : a ∈ c.pigments s'.1 ∧ a + 1 ∈ c.pigments s'.1 :=
    ⟨(c.mem_pigments_thick h'.1 _).2 (Or.inr h'.2.1),
      (c.mem_pigments_thick h'.1 _).2 (Or.inl h'.2.2)⟩
  -- the two thin facets at `r'` have the pigments of `s'` and the third one
  have thin : (c.pigments (F.prev r').1 = c.pigments s'.1 ∨
      c.pigments (F.prev (F.prev r')).1 = c.pigments s'.1) := by
    rcases facet_of_thick_of_eq hF h'.1 k'.1 hne false
      (by simpa [dartPoint] using e₂.trans e₁.symm) with (h | h) | h | h
    · exact Or.inl (key h).symm
    · exact Or.inr (key h).symm
    · have := congrArg Finset.card (key h); omega
    · have := congrArg Finset.card (key h); omega
  have small : ∀ {t : Fin F.numTriangles}, c.pigments t = {a} ∨ c.pigments t = {a + 1} →
      ¬ Disjoint (c.pigments t) (c.pigments s'.1) ∧ c.pigments t ≠ c.pigments s'.1 := by
    rintro t (h | h) <;> refine ⟨?_, fun e => ?_⟩
    · rw [h, Finset.disjoint_singleton_left, not_not]; exact hs0.1
    · rw [← e, h] at hs'; simp at hs'
    · rw [h, Finset.disjoint_singleton_left, not_not]; exact hs0.2
    · rw [← e, h] at hs'; simp at hs'
  have none : ∀ t, (c.pigments t = c.pigments (F.prev r').1 ∨
      c.pigments t = c.pigments (F.prev (F.prev r')).1) →
      ¬ (c.pigments t = {a} ∨ c.pigments t = {a + 1}) := by
    intro t ht hta
    obtain ⟨h1, h2⟩ := small hta
    rcases thin with h3 | h3 <;> rcases ht with ht | ht
    · exact h2 (ht.trans h3)
    · rw [ht, ← h3] at h1; exact h1 hd.symm
    · rw [ht, ← h3] at h1; exact h1 hd
    · exact h2 (ht.trans h3)
  rcases facet_of_thick_of_ne hF h.1 k'.1 e₂ with h4 | (h4 | h4) | h4 | h4
  · exact hr' (by rw [key h4, hs])
  · exact none (F.prev s).1 (Or.inl (key h4).symm) (Or.inr p1)
  · exact none (F.prev (F.prev s)).1 (Or.inl (key h4).symm) (Or.inl p2)
  · exact none (F.prev s).1 (Or.inr (key h4).symm) (Or.inr p1)
  · exact none (F.prev (F.prev s)).1 (Or.inr (key h4).symm) (Or.inl p2)

/-- Where two positive circles pass through a vertex, both change their thickness. -/
theorem card_eq_two_iff_of_tail_eq (hF : F.IsClosed) {r r' : F.Side} (h : c.IsCyclicSide a s)
    (h' : c.IsCyclicSide a s') (k : c.IsCyclicSide b r) (k' : c.IsCyclicSide b r') (hne : s ≠ r)
    (e : tail F.vertex r = tail F.vertex s) (e₁ : head F.vertex s' = tail F.vertex s)
    (e₂ : head F.vertex r' = tail F.vertex s) :
    a ≠ b ∧ ((c.pigments r'.1).card = 2 ↔ (c.pigments s.1).card = 2) := by
  have hab : a ≠ b := by
    rintro rfl
    exact hne ((c.circlesLocal hF a (a + 1)).tail_inj _ _ (isCyclicSide_iff.1 h).1
      (isCyclicSide_iff.1 k).1 e.symm)
  have hne' : s' ≠ r' := fun e => hab (h'.unique (e ▸ k'))
  have h1 := c.card_pigments_eq_two_iff hF h.1 k.1 hne true (by simpa [dartPoint] using e)
  have h2 := c.card_pigments_eq_two_iff hF h'.1 k'.1 hne' false
    (by simpa [dartPoint] using e₂.trans e₁.symm)
  refine ⟨hab, ?_⟩
  by_contra hno
  by_cases hs : (c.pigments s.1).card = 2
  · exact h.false_of_keep hF h' k' hs (h2.2 fun hr => hno ⟨fun _ => hs, fun _ => hr⟩)
      (fun hr => hno ⟨fun _ => hs, fun _ => hr⟩) e₁ e₂
  · have hr : (c.pigments r.1).card = 2 := by
      by_contra hr
      exact hs (h1.2 hr)
    have hr' : (c.pigments r'.1).card = 2 := by
      by_contra hr'
      exact hno ⟨fun h => absurd h hr', fun h => absurd h hs⟩
    exact k.false_of_keep hF k' h' hr hr' (fun h => (h2.1 h) hr') (e₂.trans e.symm)
      (e₁.trans e.symm)

/-- Heights of all pigments together at two successive bindings of thickness two: they are the
same on one circle, and differ by one where two circles pass through the vertex. -/
theorem height_eq (hF : F.IsClosed) {η : Fin 3 → Fin F.numTriangles → ℤ}
    (hη : ∀ j, c.IsLowerHeight j (η j)) (h : c.IsCyclicSide a s) (h' : c.IsCyclicSide b s')
    (hs : (c.pigments s.1).card = 2) (hs' : (c.pigments s'.1).card = 2)
    (e : head F.vertex s' = tail F.vertex s) :
    (Odd (∑ j, η j s'.1) ↔ Odd (∑ j, η j s.1)) ↔ a = b := by
  obtain ⟨p1, p2⟩ := h.pigments_thin hs
  obtain ⟨q1, q2⟩ := h'.pigments_thin hs'
  have facet : ∀ {t t' : Fin F.numTriangles}, F.facet t = F.facet t' →
      ∑ j, η j t = ∑ j, η j t' := fun hf =>
    Finset.sum_congr rfl fun j _ => congrArg (Quot.lift (η j) fun _ _ h => (hη j).facet _ _ h) hf
  have next : ∀ {r : F.Side}, IsThick F.vertex F.prev r →
      ∑ j, η j (F.prev r).1 = ∑ j, η j r.1 :=
    fun hr => Finset.sum_congr rfl fun j _ => (hη j).next _ hr
  have last : ∀ {r : F.Side} {x : Fin 3}, IsThick F.vertex F.prev r →
      c.pigments (F.prev r).1 = {x} →
      ∑ j, η j (F.prev (F.prev r)).1 = ∑ j, η j r.1 + 1 := fun {r x} hr hx => by
    rw [Finset.sum_congr rfl fun j _ => (hη j).last r hr, Finset.sum_add_distrib, hx]
    simp
  have key : ∀ {t t'}, F.facet t = F.facet t' → c.pigments t = c.pigments t' :=
    fun h => congrArg c.1 h
  have l1 := last h.1 p1
  have l2 := last h'.1 q1
  have n1 := next h.1
  have n2 := next h'.1
  simp only [Int.odd_iff]
  rcases facet_of_thick_of_ne hF h.1 h'.1 e with h4 | (h4 | h4) | h4 | h4 <;>
    have h5 := facet h4 <;> have h6 := key h4
  · refine iff_of_true (by rw [h5]) ?_
    by_contra hab
    have h7 := h.card_eq_two_iff.1 hs
    rw [← h6, c.mem_pigments_thick h'.1, q1, q2, Finset.mem_singleton, Finset.mem_singleton] at h7
    omega
  · rw [p1, q1, Finset.singleton_inj] at h6
    exact iff_of_true (by omega) (by omega)
  · rw [p2, q1, Finset.singleton_inj] at h6
    exact iff_of_false (by omega) (by omega)
  · rw [p1, q2, Finset.singleton_inj] at h6
    exact iff_of_false (by omega) (by omega)
  · rw [p2, q2, Finset.singleton_inj] at h6
    exact iff_of_true (by omega) (by omega)

end IsCyclicSide

variable (c)

/-- The triangles of the facets of thickness three. -/
def fullPart : Finset (Fin F.numTriangles) :=
  Finset.univ.filter fun t => F.thickness (F.facet t) = 3

/-- The facets of thickness three end at the bindings with such a facet, so their Euler
characteristic has the parity of the number of circles formed by these. -/
theorem eulerChar_fullPart_emod_two (hF : F.IsClosed) :
    eulerChar F.vertex (fullPart (F := F)) % 2 =
      (Nat.card (Quot fun x y :
          {s : F.Side // IsThick F.vertex F.prev s ∧ (c.pigments s.1).card ≠ 2} =>
        ∃ v, v ∈ edge F.vertex x.1 ∧ v ∈ edge F.vertex y.1) : ℤ) % 2 := by
  have hmem : ∀ t, t ∈ fullPart (F := F) ↔ (c.pigments t).card = 3 := fun t => by
    unfold pigments
    rw [c.2.1]
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ t))
  have hind : ∀ t ∈ fullPart (F := F), c.indicator 0 t = 1 := fun t ht => by
    have : c.pigments t = Finset.univ :=
      (Finset.card_eq_iff_eq_univ _).1 (((hmem t).1 ht).trans (Fintype.card_fin 3).symm)
    simp [indicator, this]
  have hbd : ∀ s : F.Side, IsUnitCycle.IsPartBoundary F fullPart s ↔
      IsThick F.vertex F.prev s ∧ (c.pigments s.1).card ≠ 2 := by
    intro s
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (hmem _).1 h1
      refine ⟨?_, by omega⟩
      rcases hF.regular_or_binding s with h | h
      · obtain ⟨s', hne, -, -, hs⟩ := exists_opposite h
        have he : edge F.vertex s' = edge F.vertex s := mem_sidesAlong.1 (by rw [hs]; simp)
        refine absurd (h2 s' he ?_) hne
        rwa [hmem, c.pigments_eq_of_regular h he]
      · obtain ⟨d, ⟨hd, hde⟩, -⟩ := existsUnique_thick h
        have hm := mem_sidesAlong.2 hde.symm
        rw [(sidesAlong_of_binding hd.1).2.2.2] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        have := c.card_pigments_thick hd
        rcases hm with rfl | rfl | rfl
        · exact hd
        · omega
        · omega
    · rintro ⟨h1, h2⟩
      have h3 := c.card_pigments_thick h1
      refine ⟨(hmem _).2 (by omega), fun r he hr => ?_⟩
      have hm := mem_sidesAlong.2 he
      rw [(sidesAlong_of_binding h1.1).2.2.2] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [hmem] at hr
      rcases hm with rfl | rfl | rfl
      · rfl
      · omega
      · omega
  have inj : ∀ (b : Bool) (s s' : F.Side), IsUnitCycle.IsPartBoundary F fullPart s →
      IsUnitCycle.IsPartBoundary F fullPart s' →
      dartPoint F.vertex (s, b) = dartPoint F.vertex (s', b) → s = s' := by
    intro b s s' hs hs' e
    rw [hbd] at hs hs'
    by_contra hne
    exact hs.2 ((c.card_pigments_eq_two_iff hF hs.1 hs'.1 hne b e.symm).2 hs'.2)
  rw [IsUnitCycle.eulerChar_emod_two_part hF (c.isUnitCycle_indicator 0) fullPart
    (fun t ht => by rw [hind t ht]; exact one_ne_zero)
    (fun s s' hs hs' e => inj true s s' hs hs' ?_) fun s s' hs hs' e => inj false s s' hs hs' ?_]
  · exact congrArg (fun n : ℕ => (n : ℤ) % 2) (Nat.card_congr
      (Quot.congr (Equiv.subtypeEquivRight hbd) fun _ _ => Iff.rfl))
  · simpa [dirTail, hind _ hs.1, hind _ hs'.1, dartPoint] using e
  · simpa [dirHead, hind _ hs.1, hind _ hs'.1, dartPoint] using e

/-- The binding at the thick side `s` joins three facets of thicknesses one, one and two, and the
pigments of the first two and the missing pigment of the third follow each other cyclically. -/
def IsPositiveTriple (s : F.Side) : Prop :=
  (∃ a, c.IsCyclicSide a s) ∧ (c.pigments s.1).card = 2

/-- The number of circles formed by these bindings: the positive singular circles of the foam
without its facets of thickness three. -/
noncomputable def positiveTripleCount : ℕ :=
  Nat.card (Quot fun x y : {s : F.Side // c.IsPositiveTriple s} =>
    ∃ v, v ∈ edge F.vertex x.1 ∧ v ∈ edge F.vertex y.1)

/-- The positive circles of the three pairs of pigments in their cyclic order are, modulo two, as
many as the positive singular circles and the boundary circles of the facets of thickness three. -/
theorem sum_positiveCircleCount_emod_two (hF : F.IsClosed) {η : Fin 3 → Fin F.numTriangles → ℤ}
    (hη : ∀ j, c.IsLowerHeight j (η j)) :
    ((∑ a, c.positiveCircleCount a (a + 1) : ℕ) : ℤ) % 2 =
      (c.positiveTripleCount + eulerChar F.vertex (fullPart (F := F))) % 2 := by
  classical
  have L := fun a => c.circlesLocal hF a (a + 1)
  choose σ hσ using fun a => c.exists_circleSucc (c.IsPositiveSide a (a + 1)) (L a).tail_inj
    (L a).step (L a).positive
  let E := Σ a, {s // c.IsCircleSide a (a + 1) s ∧ c.IsPositiveSide a (a + 1) s}
  have cy : ∀ e : E, c.IsCyclicSide e.1 e.2.1 := fun e => isCyclicSide_iff.2 e.2.2
  have inj : ∀ e f : E, e.2.1 = f.2.1 → e = f := by
    rintro ⟨a, s, hs⟩ ⟨b, r, hr⟩ h
    obtain rfl : s = r := h
    obtain rfl : a = b := (isCyclicSide_iff.2 hs).unique (isCyclicSide_iff.2 hr)
    rfl
  let S : Equiv.Perm E := Equiv.Perm.sigmaCongrRight σ
  have hS : ∀ e : E, head F.vertex (S e).2.1 = tail F.vertex e.2.1 := fun e => hσ e.1 e.2
  let p : E → Prop := fun e => (c.pigments e.2.1.1).card = 2
  let μ : E → Bool := fun e => decide (Odd (∑ j, η j e.2.1.1))
  have kind : ∀ e f : E, e ≠ f → tail F.vertex e.2.1 = tail F.vertex f.2.1 → (p e ↔ ¬ p f) :=
    fun e f hne h => c.card_pigments_eq_two_iff hF (cy e).1 (cy f).1 (fun h => hne (inj _ _ h)) true
      (by simpa [dartPoint] using h.symm)
  have keep : ∀ e : E, (∀ f : E, tail F.vertex f.2.1 = tail F.vertex e.2.1 → f = e) →
      (p (S e) ↔ p e) ∧ (p e → μ (S e) = μ e) := by
    intro e he
    have hp : p (S e) ↔ p e := by
      by_contra hno
      obtain ⟨r, b, hne, hr, ht⟩ := (cy e).exists_other hF (cy (S e)) (hS e) hno
      exact hne (congrArg (fun f : E => f.2.1) (he ⟨b, r, isCyclicSide_iff.1 hr⟩ ht))
    exact ⟨hp, fun h => decide_eq_decide.2
      (((cy e).height_eq hF hη (cy (S e)) h (hp.2 h) (hS e)).2 rfl)⟩
  have change : ∀ e f : E, e ≠ f → tail F.vertex e.2.1 = tail F.vertex f.2.1 →
      (p (S f) ↔ p e) ∧ (p e → μ (S f) ≠ μ e) := by
    intro e f hne ht
    obtain ⟨hab, hp⟩ := (cy e).card_eq_two_iff_of_tail_eq hF (cy (S e)) (cy f) (cy (S f))
      (fun h => hne (inj _ _ h)) ht.symm (hS e) ((hS f).trans ht.symm)
    exact ⟨hp, fun h h' => hab (((cy e).height_eq hF hη (cy (S f)) h (hp.2 h)
      ((hS f).trans ht.symm)).1 (decide_eq_decide.1 h'))⟩
  obtain ⟨κ, β, hκ, hβ, hev⟩ := Equiv.Perm.exists_uncrossed (s := fun e : E => head F.vertex e.2.1)
    (t := fun e : E => tail F.vertex e.2.1) S hS p μ kind keep change
  have h1 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid S)) =
      ∑ a, c.positiveCircleCount a (a + 1) := by
    rw [Equiv.Perm.card_cycles_sigmaCongrRight]
    exact Finset.sum_congr rfl fun a _ =>
      (c.positiveCircleCount_eq_card_cycles (L a).head_inj (L a).tail_inj (σ a) (hσ a)).symm
  have kind' : ∀ e f : E, e ≠ f → head F.vertex e.2.1 = head F.vertex f.2.1 → (p e ↔ ¬ p f) :=
    fun e f hne h => c.card_pigments_eq_two_iff hF (cy e).1 (cy f).1 (fun h => hne (inj _ _ h))
      false (by simpa [dartPoint] using h.symm)
  -- the circles of either kind, as classes of sides with a common end
  have count : ∀ (q : E → Prop) (Q : F.Side → Prop) (κ : Equiv.Perm {e // q e}),
      (∀ e, head F.vertex (κ e).1.2.1 = tail F.vertex e.1.2.1) →
      (∀ e f, q e → q f → (p e ↔ p f)) → (∀ s, Q s ↔ ∃ e : E, q e ∧ e.2.1 = s) →
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid κ)) =
        Nat.card (Quot fun x y : {s // Q s} =>
          ∃ v, v ∈ edge F.vertex x.1 ∧ v ∈ edge F.vertex y.1) := by
    intro q Q κ hκ hq hQ
    rw [← card_quot_meet_eq_card_cycles (s := fun e : {e // q e} => head F.vertex e.1.2.1)
      (t := fun e : {e // q e} => tail F.vertex e.1.2.1) ?_ ?_ κ hκ
      (fun x y => ∃ v, v ∈ edge F.vertex x.1.2.1 ∧ v ∈ edge F.vertex y.1.2.1) ?_ ?_]
    · refine Nat.card_congr (Quot.congr (Equiv.ofBijective
        (fun e : {e // q e} => (⟨e.1.2.1, (hQ _).2 ⟨e.1, e.2, rfl⟩⟩ : {s // Q s})) ⟨?_, ?_⟩)
        fun _ _ => Iff.rfl)
      · exact fun e f h => Subtype.ext (inj _ _ (congrArg Subtype.val h))
      · rintro ⟨s, hs⟩
        obtain ⟨e, he, rfl⟩ := (hQ s).1 hs
        exact ⟨⟨e, he⟩, rfl⟩
    · intro e f h
      by_contra hne
      have := kind' e.1 f.1 (fun h => hne (Subtype.ext h)) h
      have := hq _ _ e.2 f.2
      tauto
    · intro e f h
      by_contra hne
      have := kind e.1 f.1 (fun h => hne (Subtype.ext h)) h
      have := hq _ _ e.2 f.2
      tauto
    · rintro x y ⟨v, hx, hy⟩
      exact ⟨v, (Sym2.mem_iff.1 hx).symm.imp Eq.symm Eq.symm,
        (Sym2.mem_iff.1 hy).symm.imp Eq.symm Eq.symm⟩
    · exact fun x => ⟨tail F.vertex x.1.2.1, Sym2.mem_mk_left _ _, hκ x ▸ Sym2.mem_mk_right _ _⟩
  have h2 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid κ)) = c.positiveTripleCount :=
    count p c.IsPositiveTriple κ hκ (fun _ _ h h' => iff_of_true h h') fun s =>
      ⟨fun ⟨⟨a, ha⟩, h⟩ => ⟨⟨a, s, isCyclicSide_iff.1 ha⟩, h, rfl⟩, fun ⟨e, he, h⟩ =>
        h ▸ ⟨⟨e.1, cy e⟩, he⟩⟩
  have h3 : (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid β)) : ℤ) % 2 =
      eulerChar F.vertex (fullPart (F := F)) % 2 := by
    rw [c.eulerChar_fullPart_emod_two hF]
    refine congrArg (fun n : ℕ => (n : ℤ) % 2) (count (fun e => ¬ p e) _ β hβ
      (fun _ _ h h' => iff_of_false h h') fun s => ⟨fun ⟨hs, h⟩ => ?_, fun ⟨e, he, h⟩ =>
        h ▸ ⟨(cy e).1, he⟩⟩)
    obtain ⟨a, ha⟩ := exists_isCyclicSide hs h
    exact ⟨⟨a, s, isCyclicSide_iff.1 ha⟩, h, rfl⟩
  rw [h1, h2] at hev
  obtain ⟨m, hm⟩ := hev
  omega

/-- **The sign without the facets of thickness three.**  For a coloured closed foam with heights,
the exponent of the sign is the sum, modulo two, of half the Euler characteristic of the bichrome
surface of the first and the last pigment, the number of positive singular circles, and the Euler
characteristic of the facets of thickness three, which does not depend on the colouring. -/
theorem sign_emod_two (hF : F.IsClosed) {η : Fin 3 → Fin F.numTriangles → ℤ}
    (hη : ∀ j, c.IsLowerHeight j (η j)) :
    c.sign % 2 = (eulerChar F.vertex (c.bichrome 0 2) / 2 + c.positiveTripleCount +
      eulerChar F.vertex (fullPart (F := F))) % 2 := by
  have h1 := c.sum_positiveCircleCount_emod_two hF hη
  have h2 := c.eulerChar_bichrome hF (c.circlesLocal hF 0 2)
  have h3 := c.circles_eq_cycles_emod_two hF (c.circlesLocal hF 0 2)
  obtain ⟨x, hx⟩ := c.even_eulerChar_monochrome hF 0
  obtain ⟨y, hy⟩ := c.even_eulerChar_monochrome hF 2
  have hp : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2) = {(0, 1), (0, 2), (1, 2)} := by
    decide
  unfold sign
  rw [hp]
  rw [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at h1
  rw [Fin.sum_univ_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl,
    show ((2 : Fin 3) : ℕ) = 2 from rfl]
  push_cast
  omega

end Colouring

end GlFoam
