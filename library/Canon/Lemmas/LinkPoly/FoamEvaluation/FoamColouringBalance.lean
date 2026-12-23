/-
Colourings of foams as pigments that balance at every interior edge.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeMove

/-!
# Colourings balance

At an interior edge count for a pigment the sides whose triangles carry it, with a sign for their
directions.  Along a regular edge the count vanishes when the two triangles agree, along a binding
when the thick side carries the pigment exactly as often as the two thin ones together.  So
colourings are the choices of as many pigments as the thickness for every triangle at which these
counts vanish.

* `GlFoam.pigmentBalance`: the count.
* `GlFoam.Colouring.pigmentBalance_eq_zero`: a colouring balances.
* `GlFoam.exists_colouring_of_balance`: pigments that balance are a colouring.
-/

namespace GlFoam

open Triangulation

variable {α : Type} [DecidableEq α] {N : ℕ}

/-- The sides along the edge of `s` on which the pigment `i` lies, each counted with `1` or `-1` as
it runs with `s` or against it. -/
def pigmentBalance {T : ℕ} (vertex : Fin T → Fin 3 → α) (π : Fin T → Finset (Fin N)) (i : Fin N)
    (s : Fin T × Fin 3) : ℤ :=
  ∑ x ∈ sidesAlong vertex s,
    if i ∈ π x.1 then (if tail vertex x = tail vertex s then 1 else -1) else 0

variable {F : Foam α}

/-- A side and one against it start at different points. -/
theorem Foam.head_ne_tail (F : Foam α) (s : Fin F.numTriangles × Fin 3) :
    head F.vertex s ≠ tail F.vertex s := fun e => by
  have := F.vertex_injective s.1 e
  omega

/-- At a binding the sum of any function of the sides, signed by their directions, is its value at
the thick side less those at the thin ones, up to the sign of the side taken. -/
theorem sum_signed_binding {d s : Fin F.numTriangles × Fin 3} (hd : IsThick F.vertex F.prev d)
    (hs : edge F.vertex d = edge F.vertex s) (f : Fin F.numTriangles × Fin 3 → ℤ) :
    ∑ x ∈ sidesAlong F.vertex s, (if tail F.vertex x = tail F.vertex s then f x else -f x) =
      (if tail F.vertex d = tail F.vertex s then 1 else -1) *
        (f d - f (F.prev d) - f (F.prev (F.prev d))) := by
  obtain ⟨h₁, h₂, h₃, hall⟩ := Foam.sidesAlong_of_binding hd.1
  have hse : sidesAlong F.vertex s = sidesAlong F.vertex d := by simp [sidesAlong, hs]
  rw [hse, hall, Finset.sum_insert (by simp [h₁.symm, h₂.symm]), Finset.sum_pair h₃.symm]
  have hend : ∀ x ∈ sidesAlong F.vertex d, tail F.vertex x ≠ tail F.vertex d →
      tail F.vertex x = head F.vertex d := fun x hx hne => by
    rcases Sym2.eq_iff.1 (Foam.mem_sidesAlong.1 hx) with h | h
    · exact absurd h.1 hne
    · exact h.1
  have hne := F.head_ne_tail d
  have e₁ := hend (F.prev d) (by rw [hall]; simp) hd.2.1
  have e₂ := hend (F.prev (F.prev d)) (by rw [hall]; simp) hd.2.2
  rw [e₁, e₂]
  rcases Sym2.eq_iff.1 hs with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · simp only [ht, hh, (F.head_ne_tail s), if_true, if_false]
    ring
  · simp only [ht, hh, (F.head_ne_tail s), if_true, if_false]
    ring

/-- A regular edge has the side and one against it. -/
theorem exists_opposite_of_regular {s : Fin F.numTriangles × Fin 3}
    (hs : IsRegular F.vertex s) :
    ∃ s', sidesAlong F.vertex s = {s, s'} ∧ s ≠ s' ∧ tail F.vertex s' = head F.vertex s := by
  obtain ⟨x, y, hxy, h⟩ := Finset.card_eq_two.1 hs
  have hm : s ∈ sidesAlong F.vertex s := Foam.mem_sidesAlong.2 rfl
  rw [h] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact ⟨y, h, hxy, F.regular_opposite s y hxy
      (Foam.mem_sidesAlong.1 (by rw [h]; simp)) hs⟩
  · exact ⟨x, by rw [h, Finset.pair_comm], hxy.symm, F.regular_opposite s x hxy.symm
      (Foam.mem_sidesAlong.1 (by rw [h]; simp)) hs⟩

/-- An interior edge is regular or a binding. -/
theorem regular_or_binding {s : Fin F.numTriangles × Fin 3} (hs : ¬ IsBoundary F.vertex s) :
    IsRegular F.vertex s ∨ IsBinding F.vertex s := by
  have h₁ := F.sides_le s
  have h₂ : 0 < (sidesAlong F.vertex s).card :=
    Finset.card_pos.2 ⟨s, Foam.mem_sidesAlong.2 rfl⟩
  unfold IsBoundary at hs
  unfold Triangulation.IsRegular IsBinding
  omega

/-- The balance as a signed sum of indicators. -/
theorem pigmentBalance_eq_sum {T : ℕ} (vertex : Fin T → Fin 3 → α) (π : Fin T → Finset (Fin N))
    (i : Fin N) (s : Fin T × Fin 3) :
    pigmentBalance vertex π i s = ∑ x ∈ sidesAlong vertex s,
      (if tail vertex x = tail vertex s then (if i ∈ π x.1 then 1 else 0 : ℤ)
        else -(if i ∈ π x.1 then 1 else 0)) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The pigments of a colouring balance at every interior edge. -/
theorem Colouring.pigmentBalance_eq_zero (c : Colouring N F) {s : Fin F.numTriangles × Fin 3}
    (hs : ¬ IsBoundary F.vertex s) (i : Fin N) : pigmentBalance F.vertex c.pigments i s = 0 := by
  rw [pigmentBalance_eq_sum]
  rcases regular_or_binding hs with hr | hb
  · obtain ⟨s', h, hne, ht⟩ := exists_opposite_of_regular hr
    have hfacet : c.pigments s'.1 = c.pigments s.1 := by
      refine congrArg c.1 (Quot.sound ⟨fun e => hne.symm (Foam.eq_of_edge_eq e ?_), s'.2, s.2,
        Foam.mem_sidesAlong.1 (by rw [h]; simp), ?_⟩)
      · exact Foam.mem_sidesAlong.1 (by rw [h]; simp)
      · unfold Triangulation.IsRegular at hr ⊢
        rwa [Foam.sidesAlong_congr (Foam.mem_sidesAlong.1 (by rw [h]; simp))]
    rw [h, Finset.sum_pair hne, if_pos rfl, if_neg (show tail F.vertex s' ≠ tail F.vertex s by rw [ht]; exact F.head_ne_tail s), hfacet]
    exact add_neg_cancel _
  · obtain ⟨d, ⟨hd, he⟩, -⟩ := Foam.existsUnique_thick hb
    rw [sum_signed_binding hd he fun x => if i ∈ c.pigments x.1 then 1 else 0]
    have hu : c.pigments (F.prev d).1 ∪ c.pigments (F.prev (F.prev d)).1 = c.pigments d.1 :=
      c.2.2 d hd
    have hdis : Disjoint (c.pigments (F.prev d).1) (c.pigments (F.prev (F.prev d)).1) := by
      rw [← Finset.card_union_eq_card_add_card, hu]
      show (c.1 _).card = (c.1 _).card + (c.1 _).card
      rw [c.2.1, c.2.1, c.2.1]
      exact F.flow d hd
    refine mul_eq_zero_of_right _ ?_
    rw [← hu]
    by_cases h₁ : i ∈ c.pigments (F.prev d).1
    · simp [h₁, Finset.disjoint_left.1 hdis h₁]
    · by_cases h₂ : i ∈ c.pigments (F.prev (F.prev d)).1 <;> simp [h₁, h₂]

/-- Pigments, as many as the thickness, that balance at every interior edge are those of a
colouring. -/
theorem exists_colouring_of_balance (π : Fin F.numTriangles → Finset (Fin N))
    (hcard : ∀ t, (π t).card = F.thickness (F.facet t))
    (hbal : ∀ s, ¬ IsBoundary F.vertex s → ∀ i, pigmentBalance F.vertex π i s = 0) :
    ∃ c : Colouring N F, c.pigments = π := by
  have hadj : ∀ t t', RegularAdj F.vertex t t' → π t = π t' := by
    rintro t t' ⟨hne, k, k', he, hr⟩
    obtain ⟨s', h, hs', ht⟩ := exists_opposite_of_regular hr
    have hm : (t', k') ∈ sidesAlong F.vertex (t, k) := Foam.mem_sidesAlong.2 he.symm
    rw [h] at hm
    obtain rfl : (t', k') = s' := by simpa [hne.symm] using hm
    ext i
    have := hbal (t, k) (by unfold IsBoundary; unfold Triangulation.IsRegular at hr; omega) i
    rw [pigmentBalance_eq_sum, h, Finset.sum_pair hs', if_pos rfl,
      if_neg (show tail F.vertex (t', k') ≠ tail F.vertex (t, k) by
        rw [ht]; exact F.head_ne_tail _)] at this
    by_cases h₁ : i ∈ π t <;> by_cases h₂ : i ∈ π t' <;> simp [h₁, h₂] at this ⊢
  refine ⟨⟨Quot.lift π hadj, fun f => Quot.inductionOn f hcard, fun d hd => ?_⟩, rfl⟩
  show π _ ∪ π _ = π _
  ext i
  have := hbal d (fun hb => by
    have h := hd.1
    unfold IsBoundary at hb
    unfold IsBinding at h
    omega) i
  rw [pigmentBalance_eq_sum, sum_signed_binding hd rfl fun x => if i ∈ π x.1 then 1 else 0] at this
  simp only [if_true, one_mul] at this
  by_cases h₁ : i ∈ π (F.prev d).1 <;> by_cases h₂ : i ∈ π (F.prev (F.prev d)).1 <;>
    by_cases h₃ : i ∈ π d.1 <;> simp [h₁, h₂, h₃] at this ⊢

end GlFoam
