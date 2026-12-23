/-
The sphere around a point of a line.
-/
import Canon.Lemmas.DefectTQFT.Bord.Cofaces
import Canon.Lemmas.DefectTQFT.Bord.ModelFacets
import Canon.Lemmas.DefectTQFT.Bord.SphereCone
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres
import Canon.Lemmas.Supplements.RTDefect.Realisable

/-!
# The suspension of the circle of a line

Around a point of a line there is the suspension of the circle of its walls and regions.  The poles
`0` and `2` are the points at which the line crosses this sphere.

## Main results

* `FurtherTheory.RTDefect.label_pole`, `FurtherTheory.RTDefect.orient_pole`: labels and signs at a
  pole.
* `FurtherTheory.RTDefect.triangle_pole`: the triangles at a pole in their order.
* `FurtherTheory.RTDefect.isRealisable_suspendedCircle`: the suspension triangulates a smooth
  surface.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory.RTDefect

variable {L : Fin 4 → Type u} {n : ℕ} (wall : Fin n → L 2 × ℤˣ) (region : ℕ → L 3) (x : L 1)

/-- The suspension of the circle of a line. -/
abbrev suspendedCircle : StratifiedComplex L 1 :=
  joinSphere 1 ⟨1, x⟩ 1 (circleSphere wall region).reverse

/-- The labels of the suspension. -/
theorem label_suspendedCircle (u : Finset ℕ) :
    (suspendedCircle wall region x).label u =
      if u = ∅ ∨ ¬ evenPart u ⊂ ({0, 1} : Finset ℕ) then none
      else if oddPart u = ∅ then some ⟨1, x⟩ else circleLabel wall region (oddPart u) :=
  label_joinSphere_one (x := (⟨1, x⟩ : Σ i, L i)) _ _ u

/-- A pole and vertices of the circle. -/
theorem parts_pole (a : ℕ) (s : Finset ℕ) :
    evenPart (insert (2 * a) (s.image (2 * · + 1))) = {a} ∧
      oddPart (insert (2 * a) (s.image (2 * · + 1))) = s := by
  constructor
  · ext k
    simp only [mem_evenPart, mem_insert, mem_image, mem_singleton]
    exact ⟨fun h => h.elim (by omega) fun ⟨_, _, h⟩ => by omega, fun h => Or.inl (by omega)⟩
  · ext k
    simp only [mem_oddPart, mem_insert, mem_image]
    refine ⟨fun h => h.elim (by omega) fun ⟨b, hb, h⟩ => ?_, fun h => Or.inr ⟨k, h, rfl⟩⟩
    rwa [show k = b by omega]

/-- Vertices of the circle. -/
theorem parts_circle (s : Finset ℕ) :
    evenPart (s.image (2 * · + 1)) = ∅ ∧ oddPart (s.image (2 * · + 1)) = s := by
  constructor
  · ext k
    simp only [mem_evenPart, mem_image, notMem_empty, iff_false]
    rintro ⟨_, _, h⟩
    omega
  · ext k
    simp only [mem_oddPart, mem_image]
    refine ⟨fun ⟨b, hb, h⟩ => ?_, fun h => ⟨k, h, rfl⟩⟩
    rwa [show k = b by omega]

/-- The labels at a pole. -/
theorem label_pole {a : ℕ} (ha : a < 2) (s : Finset ℕ) :
    (suspendedCircle wall region x).label (insert (2 * a) (s.image (2 * · + 1))) =
      if s = ∅ then some ⟨1, x⟩ else circleLabel wall region s := by
  rw [label_suspendedCircle, (parts_pole a s).1, (parts_pole a s).2, if_neg]
  rintro (h | h)
  · exact insert_ne_empty _ _ h
  · exact h (by interval_cases a <;> decide)

/-- The labels on the circle. -/
theorem label_circle {s : Finset ℕ} (hs : s ≠ ∅) :
    (suspendedCircle wall region x).label (s.image (2 * · + 1)) = circleLabel wall region s := by
  rw [label_suspendedCircle, (parts_circle s).1, (parts_circle s).2, if_neg, if_neg hs]
  rintro (h | h)
  · exact hs (image_eq_empty.1 h)
  · exact h (by decide)

/-- The signs at a pole are those of the circle: the pole `2` is positive, the pole `0` negative. -/
theorem orient_pole {a : ℕ} (ha : a < 2) {s : Finset ℕ} (hs : s ≠ ∅)
    (h : (circleSphere wall region).IsTop s) :
    (suspendedCircle wall region x).orient (insert (2 * a) (s.image (2 * · + 1))) =
      (if a = 0 then -1 else 1) * (circleSphere wall region).orient s *
        shuffleSign (s.image (2 * · + 1)) {2 * a} := by
  have hs' : 2 * a ∉ s.image (2 * · + 1) := by
    simp only [mem_image, not_exists, not_and]
    omega
  obtain ⟨y, hy, hc⟩ := id h
  rw [orient_joinSphere ⟨y, (label_pole wall region x ha s).trans ((if_neg hs).trans hy), by
      rw [card_insert_of_notMem hs', card_image_of_injective _ fun _ _ h => by simpa using h]
      omega⟩, (parts_pole a s).1, (parts_pole a s).2, if_neg hs, orient_reverse h, neg_neg,
    image_singleton]
  congr 2
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · exact (by decide : (1 : ℤˣ) * (-1) ^ (range 2 \ {0}).sum id = if (0 : ℕ) = 0 then -1 else 1)
  · exact (by decide : (1 : ℤˣ) * (-1) ^ (range 2 \ {1}).sum id = if (1 : ℕ) = 0 then -1 else 1)

/-- The sign of a listing that begins with a pole. -/
theorem shuffleSign_listing {p u w : ℕ} (hu : p ≠ u) (hw : p ≠ w) (huw : u ≠ w) :
    shuffleSign {u, w} {p} * shuffleSign {p} {u} * shuffleSign {p, u} {w} =
      shuffleSign {u} {w} := by
  rw [shuffleSign_insert_left (by simpa using huw), shuffleSign_insert_left (by simpa using hu),
    shuffleSign_singleton_swap hu.symm, shuffleSign_singleton_swap hw.symm]
  generalize shuffleSign {p} {u} = a
  generalize shuffleSign {p} {w} = b
  generalize shuffleSign {u} {w} = c
  revert a b c
  decide

/-- The points of the walls on the circle. -/
theorem exists_of_circleLabel {s : Finset ℕ} {c : L 2}
    (h : circleLabel wall region s = some ⟨2, c⟩) :
    ∃ i : Fin n, s = {3 * (i : ℕ)} ∧ c = (wall i).1 := by
  simp only [circleLabel] at h
  split_ifs at h with h₁ h₂
  · exact absurd (congrArg (fun y : Σ i, L i => (y.1 : ℕ)) (Option.some.inj h)) (by norm_num)
  · obtain ⟨v, rfl⟩ := card_eq_one.1 h₂.1
    rw [sup_singleton, id, circleVertexLabel] at h
    split_ifs at h with h₃
    · refine ⟨⟨v / 3, h₃.1⟩, ?_, (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h)).2).symm⟩
      rw [show 3 * (v / 3) = v by omega]
    · exact absurd (congrArg (fun y : Σ i, L i => (y.1 : ℕ)) (Option.some.inj h)) (by norm_num)
  · exact absurd (congrArg (fun y : Σ i, L i => (y.1 : ℕ)) (Option.some.inj h)) (by norm_num)

/-- The edges at a pole. -/
theorem label_pole_vertex {a : ℕ} (ha : a < 2) {v : ℕ} (hv : v < circleSize n) :
    (suspendedCircle wall region x).label {2 * a, 2 * v + 1} =
      some (circleVertexLabel wall region v) := by
  have h := label_pole wall region x ha {v}
  rw [image_singleton, if_neg (singleton_ne_empty v), circleLabel_singleton wall region hv] at h
  exact h

/-- The neighbours of a pole are the vertices of the circle. -/
theorem exists_of_mem_faces_pole {a u : ℕ} (hne : u ≠ 2 * a)
    (h : {2 * a, u} ∈ (suspendedCircle wall region x).faces) :
    ∃ v < circleSize n, u = 2 * v + 1 := by
  rw [mem_faces, label_suspendedCircle] at h
  split_ifs at h with h₁ h₂
  · simp at h
  · rw [not_or, not_not] at h₁
    have h₃ := card_parts {2 * a, u}
    have h₄ := card_lt_card h₁.2
    rw [card_pair hne.symm, h₂, card_empty] at h₃
    rw [card_pair (by decide)] at h₄
    omega
  · obtain ⟨v, hv, hs⟩ := (isSome_circleLabel wall region _).1 h
    have hv' : 2 * v + 1 ∈ ({2 * a, u} : Finset ℕ) := by
      refine mem_oddPart.1 ?_
      rcases hs with hs | hs <;> rw [hs] <;> simp
    simp only [mem_insert, mem_singleton] at hv'
    exact ⟨v, hv, by omega⟩

/-- The triangles at a pole. -/
theorem triangle_pole {a : ℕ} (ha : a < 2) {v w : ℕ} (hv : v < circleSize n)
    (hw : w = (v + 1) % circleSize n) :
    {2 * a, 2 * v + 1, 2 * w + 1} ∈ (suspendedCircle wall region x).faces ∧
      (suspendedCircle wall region x).orient {2 * a, 2 * v + 1, 2 * w + 1} *
        shuffleSign {2 * a} {2 * v + 1} * shuffleSign {2 * a, 2 * v + 1} {2 * w + 1} =
          if a = 0 then -1 else 1 := by
  have hN := three_le_circleSize n
  have hvw : v ≠ w := by
    rcases lt_or_ge (v + 1) (circleSize n) with h | h
    · rw [Nat.mod_eq_of_lt h] at hw
      omega
    · rw [show v + 1 = circleSize n by omega, Nat.mod_self] at hw
      omega
  subst hw
  have hl := circleLabel_edge wall region hv
  have he : ({v, (v + 1) % circleSize n} : Finset ℕ) ≠ ∅ := insert_ne_empty _ _
  have hp := label_pole wall region x ha {v, (v + 1) % circleSize n}
  have ho := orient_pole wall region x ha he ⟨_, hl, by rw [card_pair hvw]; rfl⟩
  rw [image_insert, image_singleton] at hp ho
  rw [if_neg he, hl] at hp
  refine ⟨mem_faces.2 (by rw [hp]; rfl), ?_⟩
  have hs := shuffleSign_listing (p := 2 * a) (u := 2 * v + 1)
    (w := 2 * ((v + 1) % circleSize n) + 1) (by omega) (by omega) (by omega)
  have hvw' : (if v < (v + 1) % circleSize n then 1 else -1 : ℤˣ) *
      shuffleSign {2 * v + 1} {2 * ((v + 1) % circleSize n) + 1} = 1 := by
    rcases lt_or_gt_of_ne hvw with h | h
    · rw [if_pos h]
      simp [shuffleSign, filter_singleton, h.not_gt]
    · rw [if_neg h.not_gt]
      simp [shuffleSign, filter_singleton, h]
  rw [ho, orient_circleSphere_edge wall region hv]
  calc _ = (if a = 0 then -1 else 1) * ((if v < (v + 1) % circleSize n then 1 else -1 : ℤˣ) *
        (shuffleSign {2 * v + 1, 2 * ((v + 1) % circleSize n) + 1} {2 * a} *
          shuffleSign {2 * a} {2 * v + 1} *
            shuffleSign {2 * a, 2 * v + 1} {2 * ((v + 1) % circleSize n) + 1})) := by
        simp only [mul_assoc]
    _ = _ := by rw [hs, hvw', mul_one]

/-- The signs of the poles. -/
theorem orient_poleVertex {a : ℕ} (ha : a < 2) :
    (suspendedCircle wall region x).orient {2 * a} = if a = 0 then -1 else 1 := by
  have h := label_pole wall region x ha ∅
  have hp := parts_pole a ∅
  rw [image_empty, insert_empty_eq] at h hp
  rw [orient_joinSphere ⟨_, h, rfl⟩, hp.1, hp.2, if_pos rfl, image_empty, image_singleton]
  change 1 * (-1) ^ (range 2 \ {a}).sum id * 1 * shuffleSign ∅ {2 * a} = _
  interval_cases a <;> decide

/-- The labels of the circle and of its edges to the poles are the walls and regions of the line. -/
theorem exists_of_label {u : Finset ℕ} {y : Σ i, L i}
    (h : (suspendedCircle wall region x).label u = some y) :
    (u = {0} ∨ u = {2}) ∧ y = ⟨1, x⟩ ∨ (∃ i, y = ⟨2, (wall i).1⟩) ∨ ∃ j, y = ⟨3, region j⟩ := by
  rw [label_suspendedCircle] at h
  split_ifs at h with h₁ h₂
  · rw [not_or, not_not] at h₁
    refine Or.inl ⟨?_, (Option.some.inj h).symm⟩
    have h₃ := card_parts u
    have h₄ := card_lt_card h₁.2
    rw [h₂, card_empty] at h₃
    rw [card_pair (by decide)] at h₄
    have h₅ := card_pos.2 (nonempty_iff_ne_empty.2 h₁.1)
    obtain ⟨p, rfl⟩ := card_eq_one.1 (by omega : u.card = 1)
    obtain ⟨a, ha⟩ := card_eq_one.1 (by omega : (evenPart {p}).card = 1)
    have ha2 : a ∈ ({0, 1} : Finset ℕ) := h₁.2.1 (ha ▸ mem_singleton_self a)
    have ha' : 2 * a ∈ ({p} : Finset ℕ) := mem_evenPart.1 (ha ▸ mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at ha2 ha'
    simp only [singleton_inj]
    omega
  · simp only [circleLabel, circleVertexLabel] at h
    split_ifs at h with h₃ h₄ h₅ <;> obtain rfl := Option.some.inj h
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)

/-- The vertex of a wall on the circle. -/
theorem circleVertexLabel_wall (i : Fin n) :
    circleVertexLabel wall region (3 * i) = ⟨2, (wall i).1⟩ := by
  have hi : 3 * (i : ℕ) / 3 < n ∧ 3 * (i : ℕ) % 3 = 0 := by
    have := i.isLt
    omega
  rw [circleVertexLabel, dif_pos hi,
    show (⟨3 * (i : ℕ) / 3, hi.1⟩ : Fin n) = i from Fin.ext (Nat.mul_div_cancel_left _ three_pos)]

/-- A vertex of the circle between two walls. -/
theorem circleVertexLabel_region {v : ℕ} (hv : v % 3 ≠ 0) :
    circleVertexLabel wall region v = ⟨3, region (v / 3)⟩ :=
  dif_neg fun h => hv h.2

/-- The label of a vertex of the circle. -/
theorem label_vertex {v : ℕ} (hv : v < circleSize n) :
    (suspendedCircle wall region x).label {2 * v + 1} = some (circleVertexLabel wall region v) := by
  have h := label_circle wall region x (singleton_ne_empty v)
  rw [image_singleton, circleLabel_singleton wall region hv] at h
  exact h

/-- The suspension triangulates a smooth surface. -/
theorem isRealisable_suspendedCircle :
    Supplements.IsRealisable (suspendedCircle wall region x) := by
  have hN := three_le_circleSize n
  obtain ⟨m, hm⟩ : ∃ m, circleSize n = m + 1 := ⟨circleSize n - 1, by omega⟩
  refine Supplements.isRealisable_of_doubleCone (a := 2) (b := 0) (u := (2 * · + 1)) (m := m)
    (by omega) ?_ (fun i hi => ?_) fun s hs => ?_
  · exact List.nodup_cons.2 ⟨by simp, List.nodup_cons.2 ⟨by simp,
      List.nodup_range.map fun a b h => by simpa using h⟩⟩
  · have h {a : ℕ} (ha : a < 2) := triangle_pole wall region x ha (v := i) (by omega) rfl
    have hi' : i ≠ (i + 1) % (m + 1) := by
      rcases hi.lt_or_eq with hi | rfl
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_self]
        omega
    rw [hm] at h
    exact ⟨⟨by simp; omega, h one_lt_two⟩, ⟨by simp; omega, h two_pos⟩⟩
  · rw [mem_faces, label_suspendedCircle] at hs
    have h₁ : evenPart s ⊂ {0, 1} := by
      by_contra h
      simp [h] at hs
    obtain ⟨a, ha, hE⟩ : ∃ a < 2, evenPart s ⊆ {a} := by
      obtain ⟨a, ha, h⟩ := ssubset_iff_exists_subset_erase.1 h₁
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [⟨1, one_lt_two, h⟩, ⟨0, two_pos, h⟩]
    obtain ⟨v, hv, hO⟩ : ∃ v < circleSize n, oddPart s ⊆ {v, (v + 1) % circleSize n} := by
      split_ifs at hs with h₂ h₃
      · simp at hs
      · exact ⟨0, by omega, h₃ ▸ empty_subset _⟩
      · obtain ⟨v, hv, h | h⟩ := (isSome_circleLabel wall region _).1 hs
        exacts [⟨v, hv, by simp [h]⟩, ⟨v, hv, h.subset⟩]
    refine ⟨v, by omega, 2 * a, by simp; omega, (subset_of_parts hE hO).trans ?_⟩
    rw [hm, image_singleton, image_insert, image_singleton]
    rfl

end FurtherTheory.RTDefect

end
