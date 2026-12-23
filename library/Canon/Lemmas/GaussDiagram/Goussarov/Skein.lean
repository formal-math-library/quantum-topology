import Canon.Lemmas.GaussDiagram.Goussarov.Drawing
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Module.BigOperators

/-!
# The skein relation on drawings

Turning a leftward arrow of a drawing round, or making it a chord, gives again a drawing on the
same curve: these are the crossing change and the double point, and the values of an invariant on
the three drawings satisfy the Vassiliev skein relation.

## Main results

* `GaussWord.Drawing.exists_skein`: the skein relation at a leftward arrow.
-/

namespace GaussWord

open Knot

namespace Drawing

variable {d d' : Drawing} {f : Pt → Pt}

/-- The same curve with another word on the same names has the same lifts. -/
theorem IsLift.transfer (hc : d'.curve = d.curve) (hp : d'.pts = d.pts.map (Prod.map id f))
    (hn : ∀ x, (f x).name = x.name) {ov : ℕ → Bool} {K : LongKnot} (h : d.IsLift ov K) :
    d'.IsLift ov K := by
  refine ⟨fun t => hc ▸ h.1 t, ?_⟩
  rw [hp]
  simp only [List.mem_map]
  rintro _ ⟨p, hpm, rfl⟩ _ ⟨q, hqm, rfl⟩ hname hlt
  simp only [Prod.map, hn, id] at hname hlt ⊢
  exact h.2 p hpm q hqm hname hlt

/-- Agreement of the upper branches on the names of a drawing is enough for a lift. -/
theorem IsLift.congr {ov ov' : ℕ → Bool} {K : LongKnot} (h : d.IsLift ov K)
    (e : ∀ a ∈ names d.word, ov a = ov' a) : d.IsLift ov' K :=
  ⟨h.1, fun p hp q hq hn hlt => by
    rw [← e _ (name_mem_names (List.mem_map_of_mem hp))]
    exact h.2 p hp q hq hn hlt⟩

/-- The standard upper branch at a name, from the first point of the name in the word. -/
theorem stdOver_of_find {a : ℕ} {x : Pt} (h : d.word.find? (fun y => y.name = a) = some x) :
    d.stdOver a = !decide (x.kind = some true) := by
  simp [stdOver, h]

/-- The first point of a name, as a parameter. -/
theorem exists_first {a : ℕ} (ha : a ∈ names d.word) :
    ∃ p ∈ d.pts, ∃ q ∈ d.pts, p.2.name = a ∧ q.2.name = a ∧ p.1 < q.1 := by
  obtain ⟨x, hx, rfl⟩ := mem_names.1 ha
  obtain ⟨u, v, huv, -⟩ := d.isValid x hx
  rw [List.filter_map] at huv
  have hs : ((d.pts.filter ((fun y => decide (y.name = x.name)) ∘ Prod.snd)).map Prod.fst).Pairwise
      (· < ·) := d.sorted.sublist (List.filter_sublist.map _)
  obtain ⟨p, q, hpq⟩ := List.length_eq_two.1
    (by simpa using congrArg List.length huv :
      (d.pts.filter ((fun y => decide (y.name = x.name)) ∘ Prod.snd)).length = 2)
  rw [hpq] at hs
  have hm : ∀ z ∈ [p, q], z ∈ d.pts ∧ z.2.name = x.name := fun z hz => by
    rw [← hpq] at hz
    simpa using hz
  exact ⟨p, (hm p (by simp)).1, q, (hm q (by simp)).1, (hm p (by simp)).2,
    (hm q (by simp)).2, by simpa using hs⟩

/-- The data of a drawing, with a map applied to the points that keeps names and the sign of the
determinant at the first points. -/
def mapPts (d : Drawing) (f : Pt → Pt) (hn : ∀ x, (f x).name = x.name)
    (hv : IsValid (d.word.map f))
    (hs : ∀ p ∈ d.pts, ∀ q ∈ d.pts, p.2.name = q.2.name → p.1 < q.1 →
      firstSign (f p.2) = firstSign p.2) : Drawing where
  curve := d.curve
  pts := d.pts.map (Prod.map id f)
  contDiff := d.contDiff
  deriv_ne_zero := d.deriv_ne_zero
  eq_line := d.eq_line
  sorted := by simpa [Function.comp_def] using d.sorted
  isValid := by simpa [word, Function.comp_def] using hv
  meet s t hst := by
    rw [d.meet s t hst]
    simp only [List.mem_map]
    constructor
    · rintro ⟨p, hp, q, hq, rfl, rfl, h⟩
      exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl, rfl, by simp [hn, h]⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, e, e', h⟩
      exact ⟨p, hp, q, hq, e, e', by simpa [hn] using h⟩
  sign_det := by
    simp only [List.mem_map]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h hlt
    simp only [Prod.map, hn, id] at h hlt ⊢
    rw [hs p hp q hq h hlt]
    exact d.sign_det p hp q hq h hlt

/-- The word of a drawing with mapped points. -/
theorem word_mapPts (f : Pt → Pt) (hn hv hs) : (d.mapPts f hn hv hs).word = d.word.map f := by
  simp [word, mapPts, Function.comp_def]

variable {A : Type*} [AddCommGroup A]

/-- **The Vassiliev skein relation at a leftward arrow**: the crossing can be changed, and it can
be made a double point, and the value on the drawing is the value after the change plus the sign
times the value at the double point. -/
theorem exists_skein {v : LongKnot → A} (hv : ∀ K K' : LongKnot, K.Isotopic K' → v K = v K')
    (d : Drawing) {pre post : List Pt} {x : Pt} (e : d.word = pre ++ x :: post)
    (hk : x.kind = some true) (hn : x.name ∉ names pre) :
    ∃ d' d'' : Drawing, d'.word = flip x.name d.word ∧ d''.word = toChord x.name d.word ∧
      d.value v = d'.value v + (x.sign : ℤ) • d''.value v := by
  classical
  set a := x.name with ha
  have hfind : d.word.find? (fun y => y.name = a) = some x := e ▸ find?_name_of_split hn
  have hnm : a ∈ names d.word := name_mem_names (e ▸ by simp)
  have hfirst : ∀ p ∈ d.pts, ∀ q ∈ d.pts, p.2.name = q.2.name → p.1 < q.1 → p.2.name = a →
      p.2.kind = some true := by
    intro p hp q hq h hlt hpa
    have := stdOver_eq hp hq h hlt
    rw [hpa, stdOver_of_find hfind] at this
    simpa [hk] using this
  have hs : ∀ (f : ℕ → Pt → Pt), (f = flipPt ∨ f = chordPt) →
      ∀ p ∈ d.pts, ∀ q ∈ d.pts, p.2.name = q.2.name → p.1 < q.1 →
        firstSign (f a p.2) = firstSign p.2 := by
    intro f hf p hp q hq h hlt
    by_cases hpa : p.2.name = a
    · have := hfirst p hp q hq h hlt hpa
      rcases hf with rfl | rfl <;> simp [flipPt, chordPt, hpa, firstSign, this]
    · rcases hf with rfl | rfl <;> simp [flipPt, chordPt, hpa]
  let d' := d.mapPts (flipPt a) (flipPt_name a) (IsValid.flip d.isValid a) (hs _ (.inl rfl))
  let d'' := d.mapPts (chordPt a) (chordPt_name a) (IsValid.toChord d.isValid a) (hs _ (.inr rfl))
  have hw' : d'.word = flip a d.word := word_mapPts _ _ _ _
  have hw'' : d''.word = toChord a d.word := word_mapPts _ _ _ _
  refine ⟨d', d'', hw', hw'', ?_⟩
  -- the upper branches
  have find' : ∀ (f : Pt → Pt), (∀ y, (f y).name = y.name) → ∀ b,
      (d.word.map f).find? (fun y => y.name = b) =
        (d.word.find? fun y => y.name = b).map f := fun f hf b => by
    simp [List.find?_map, Function.comp, hf]
  have hne : ∀ (f : ℕ → Pt → Pt), (f = flipPt ∨ f = chordPt) → ∀ b, b ≠ a →
      (d.word.find? fun y => y.name = b).map (f a) = d.word.find? fun y => y.name = b := by
    intro f hf b hb
    cases hp : d.word.find? fun y => y.name = b with
    | none => rfl
    | some y =>
      have hy : y.name = b := by simpa using List.find?_some hp
      rcases hf with rfl | rfl <;> simp [flipPt, chordPt, hy, hb]
  have hstd' : ∀ b, d'.stdOver b = if b = a then true else d.stdOver b := by
    intro b
    rw [stdOver, hw', flip, find' _ (flipPt_name a)]
    by_cases hb : b = a
    · subst hb; simp [hfind, flipPt, ← ha, hk]
    · rw [hne flipPt (.inl rfl) b hb]; simp [hb, stdOver]
  have hstd'' : ∀ b, d''.stdOver b = if b = a then true else d.stdOver b := by
    intro b
    rw [stdOver, hw'', toChord, find' _ (chordPt_name a)]
    by_cases hb : b = a
    · subst hb; simp [hfind, chordPt, ← ha]
    · rw [hne chordPt (.inr rfl) b hb]; simp [hb, stdOver]
  have hac : a ∉ chd d.word := fun h => Finset.disjoint_left.1 d.isValid.disjoint_arr_chd
    (mem_arr.2 ⟨x, (by rw [e]; simp : x ∈ d.word), by simp [hk], rfl⟩) h
  have hchd' : chd d'.word = chd d.word := by rw [hw', chd_flip]
  have hchd'' : chd d''.word = insert a (chd d.word) := by rw [hw'', chd_toChord hnm]
  -- lifts
  choose L hL using d.exists_isLift
  let lo := fun J => L (resolveOver d J)
  let hi := fun J => L (Function.update (resolveOver d J) a true)
  have hlo : ∀ J ⊆ chd d.word, d.IsLift (resolveOver d J) (lo J) := fun J _ => hL _
  have hhi : ∀ J ⊆ chd d.word, d'.IsLift (resolveOver d' J) (hi J) := fun J hJ => by
    refine IsLift.transfer (d := d) (d' := d') rfl rfl (flipPt_name a) ((hL _).congr fun b _ => ?_)
    have haJ : a ∉ J := fun h => hac (hJ h)
    by_cases hb : b = a <;> simp [hb, resolveOver, hstd', haJ]
  have hD : d''.value v = (-(x.sign : ℤ) * chordSign d) •
      ∑ J ∈ (chd d.word).powerset, (-1 : ℤ) ^ J.card • (v (hi J) - v (lo J)) := by
    let L'' : Finset ℕ → LongKnot := fun J =>
      if a ∈ J then lo (J.erase a) else hi J
    rw [value_eq_of_isLift hv L'' (fun J hJ => ?_), hchd'', Finset.sum_powerset_insert hac,
      ← Finset.sum_add_distrib]
    · congr 1
      · rw [chordSign, hchd'', Finset.prod_insert hac, chordSign]
        congr 1
        · rw [hw'', toChord, find' _ (chordPt_name a), hfind]
          simp [chordPt, ← ha]
        · refine Finset.prod_congr rfl fun b hb => ?_
          rw [hw'', toChord, find' _ (chordPt_name a),
            hne chordPt (.inr rfl) b fun h => hac (h ▸ hb)]
      · refine Finset.sum_congr rfl fun J hJ => ?_
        have haJ : a ∉ J := fun h => hac (Finset.mem_powerset.1 hJ h)
        simp [L'', haJ, pow_succ, sub_eq_add_neg]
    · refine IsLift.transfer (d := d) (d' := d'') rfl rfl (chordPt_name a) ?_
      by_cases haJ : a ∈ J
      · simp only [L'', if_pos haJ]
        refine (hL _).congr fun b _ => ?_
        by_cases hb : b = a
        · subst hb
          have : d.stdOver a = false := by rw [stdOver_of_find hfind]; simp [hk]
          simp [haJ, resolveOver, hstd'', this]
        · simp [hb, resolveOver, hstd'', Finset.mem_erase]
      · simp only [L'', if_neg haJ]
        refine (hL _).congr fun b _ => ?_
        by_cases hb : b = a <;> simp [haJ, hb, resolveOver, hstd'']
  have hsign : chordSign d' = chordSign d := by
    rw [chordSign, chordSign, hchd']
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [hw', flip, find' _ (flipPt_name a), hne flipPt (.inl rfl) b fun h => hac (h ▸ hb)]
  rw [value_eq_of_isLift hv lo hlo, value_eq_of_isLift hv hi (fun J hJ => hhi J (hchd' ▸ hJ)),
    hsign, hchd', hD, smul_smul, ← mul_assoc, mul_neg, Int.units_coe_mul_self, neg_one_mul,
    neg_smul, ← sub_eq_add_neg, ← smul_sub, ← Finset.sum_sub_distrib]
  simp [smul_sub]

end Drawing

end GaussWord
