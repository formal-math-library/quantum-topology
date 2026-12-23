/-
The colourings that foams induce on their bounding webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegree
import Canon.LinkPoly.MOYEvaluation

/-!
# Colourings of the bounding webs

The facets over the segments at a point of a bounding web meet at the upright edge over the point,
two of them as one facet and three of them along a binding.  So a colouring of a foam induces
colourings of its two webs.  The segments of a web that carry exactly one of two colours form
closed curves, of Euler characteristic zero.

* `GlFoam.FoamBetween.isColouring_topPigments`, `GlFoam.FoamBetween.isColouring_bottomPigments`:
  the induced colourings.
* `GlFoam.PlaneWeb.eulerOf_bichrome`: the curves of two colours.
-/

namespace GlFoam

open Triangulation

namespace PlaneWeb

variable {Γ : PlaneWeb} {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)}

/-- Pigments as many as the thicknesses, equal along the edges and shared out at the vertices,
form a colouring. -/
theorem isColouring_of_local (hcard : ∀ e, (γ e).card = Γ.thickness e)
    (h₂ : ∀ p, (Γ.segmentsThrough p).card = 2 →
      ∀ e ∈ Γ.segmentsThrough p, ∀ e' ∈ Γ.segmentsThrough p, γ e = γ e')
    (h₃ : ∀ p a b c, Γ.segmentsThrough p = {a, b, c} → a ≠ b → b ≠ c → a ≠ c →
      Γ.thickness a = Γ.thickness b + Γ.thickness c → γ a = γ b ∪ γ c) :
    Γ.IsColouring γ := by
  classical
  have split : ∀ p, (Γ.segmentsThrough p).card = 3 → ∃ a b c,
      Γ.segmentsThrough p = {a, b, c} ∧
      ((Γ.tail a = p ∧ Γ.head b = p ∧ Γ.head c = p) ∨
        (Γ.head a = p ∧ Γ.tail b = p ∧ Γ.tail c = p)) ∧
      γ a = γ b ∪ γ c ∧ Disjoint (γ b) (γ c) := by
    intro p hp
    obtain ⟨a, b, c, hA, hab, hbc, hac, hor, hth⟩ := exists_split hp
    have hu := h₃ p a b c hA hab hbc hac hth
    refine ⟨a, b, c, hA, hor, hu, Finset.card_union_eq_card_add_card.1 ?_⟩
    rw [← hu, hcard, hcard, hcard, hth]
  have disj : ∀ p e e', e ≠ e' → (Γ.head e = p ∧ Γ.head e' = p ∨ Γ.tail e = p ∧ Γ.tail e' = p) →
      Disjoint (γ e) (γ e') := by
    intro p e e' hne h
    have he : e ∈ Γ.segmentsThrough p := mem_segmentsThrough.2
      (h.elim (fun h => Or.inr h.1) fun h => Or.inl h.1)
    have he' : e' ∈ Γ.segmentsThrough p := mem_segmentsThrough.2
      (h.elim (fun h => Or.inr h.2) fun h => Or.inl h.2)
    have hp := Γ.tail_ne_head
    rcases card_segmentsThrough he with hc | hc
    · obtain ⟨x, hA, -, hor, -⟩ := exists_opposite he hc
      rw [hA] at he'
      simp only [Finset.mem_insert, Finset.mem_singleton] at he'
      obtain rfl : e' = x := he'.resolve_left (Ne.symm hne)
      exfalso
      have := hp e; have := hp e'
      rcases h with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;> rcases hor with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;> simp_all
    · obtain ⟨a, b, c, hA, hor, hu, hd⟩ := split p hc
      rw [hA] at he he'
      simp only [Finset.mem_insert, Finset.mem_singleton] at he he'
      have := hp a; have := hp b; have := hp c
      rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hne
          | exact hd
          | exact hd.symm
          | (exfalso; rcases h with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
              rcases hor with ⟨b₁, b₂, b₃⟩ | ⟨b₁, b₂, b₃⟩ <;> simp_all)
  refine ⟨hcard, fun e e' hne h => disj _ e e' hne (Or.inl ⟨h, rfl⟩),
    fun e e' hne h => disj _ e e' hne (Or.inr ⟨h, rfl⟩), fun p i => ?_⟩
  have hmem : ∀ e, (Γ.tail e = p ∨ Γ.head e = p) → e ∈ Γ.segmentsThrough p := fun e h =>
    mem_segmentsThrough.2 h
  by_cases hne : Γ.segmentsThrough p = ∅
  · constructor <;> rintro ⟨e, he, -⟩
    · exact absurd (hmem e (Or.inr he)) (by simp [hne])
    · exact absurd (hmem e (Or.inl he)) (by simp [hne])
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.2 hne
  rcases card_segmentsThrough he₀ with hc | hc
  · obtain ⟨x, hA, -, hor, -⟩ := exists_opposite he₀ hc
    have heq : γ e₀ = γ x := h₂ p hc _ he₀ _ (by simp [hA])
    have hall : ∀ e, (Γ.tail e = p ∨ Γ.head e = p) → γ e = γ e₀ := fun e h =>
      h₂ p hc _ (hmem e h) _ he₀
    constructor <;> rintro ⟨e, he, hi⟩
    · rw [hall e (Or.inr he)] at hi
      rcases hor with ⟨h₀, -⟩ | ⟨-, h₀⟩
      exacts [⟨e₀, h₀, hi⟩, ⟨x, h₀, heq ▸ hi⟩]
    · rw [hall e (Or.inl he)] at hi
      rcases hor with ⟨-, h₀⟩ | ⟨h₀, -⟩
      exacts [⟨x, h₀, heq ▸ hi⟩, ⟨e₀, h₀, hi⟩]
  · obtain ⟨a, b, c, hA, hor, hu, -⟩ := split p hc
    have := Γ.tail_ne_head a; have := Γ.tail_ne_head b; have := Γ.tail_ne_head c
    have hall : ∀ e, (Γ.tail e = p ∨ Γ.head e = p) → e = a ∨ e = b ∨ e = c := fun e h => by
      simpa [hA] using hmem e h
    have hi' : i ∈ γ a ↔ i ∈ γ b ∨ i ∈ γ c := by rw [hu]; exact Finset.mem_union
    constructor <;> rintro ⟨e, he, hi⟩
    · rcases hor with ⟨ha, hb, hc'⟩ | ⟨ha, hb, hc'⟩ <;>
        rcases hall e (Or.inr he) with rfl | rfl | rfl <;> first
          | exact ⟨a, ha, hi'.2 (Or.inl hi)⟩
          | exact ⟨a, ha, hi'.2 (Or.inr hi)⟩
          | (rcases hi'.1 hi with h | h
             exacts [⟨b, hb, h⟩, ⟨c, hc', h⟩])
          | simp_all
    · rcases hor with ⟨ha, hb, hc'⟩ | ⟨ha, hb, hc'⟩ <;>
        rcases hall e (Or.inl he) with rfl | rfl | rfl <;> first
          | exact ⟨a, ha, hi'.2 (Or.inl hi)⟩
          | exact ⟨a, ha, hi'.2 (Or.inr hi)⟩
          | (rcases hi'.1 hi with h | h
             exacts [⟨b, hb, h⟩, ⟨c, hc', h⟩])
          | simp_all

/-- A colouring gives two segments at a point the same pigments. -/
theorem IsColouring.eq_of_card_two (h : Γ.IsColouring γ) {p : ℝ × ℝ} {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) (hc : (Γ.segmentsThrough p).card = 2) :
    ∀ e' ∈ Γ.segmentsThrough p, γ e' = γ e := by
  obtain ⟨x, hA, -, hor, -⟩ := exists_opposite he hc
  have hall : ∀ y, (Γ.tail y = p ∨ Γ.head y = p) → y = e ∨ y = x := fun y hy => by
    simpa [hA] using mem_segmentsThrough.2 hy
  have hx : γ x = γ e := by
    ext i
    have := Γ.tail_ne_head e; have := Γ.tail_ne_head x
    rcases hor with ⟨he', hx'⟩ | ⟨he', hx'⟩
    · refine ⟨fun hi => ?_, fun hi => ?_⟩
      · obtain ⟨y, hy, hi'⟩ := (h.2.2.2 p i).1 ⟨x, hx', hi⟩
        rcases hall y (Or.inl hy) with rfl | rfl
        exacts [hi', by simp_all]
      · obtain ⟨y, hy, hi'⟩ := (h.2.2.2 p i).2 ⟨e, he', hi⟩
        rcases hall y (Or.inr hy) with rfl | rfl
        exacts [by simp_all, hi']
    · refine ⟨fun hi => ?_, fun hi => ?_⟩
      · obtain ⟨y, hy, hi'⟩ := (h.2.2.2 p i).2 ⟨x, hx', hi⟩
        rcases hall y (Or.inr hy) with rfl | rfl
        exacts [hi', by simp_all]
      · obtain ⟨y, hy, hi'⟩ := (h.2.2.2 p i).1 ⟨e, he', hi⟩
        rcases hall y (Or.inl hy) with rfl | rfl
        exacts [by simp_all, hi']
  intro e' he'
  rw [hA] at he'
  simp only [Finset.mem_insert, Finset.mem_singleton] at he'
  rcases he' with rfl | rfl
  exacts [rfl, hx]

/-- A colouring shares out the pigments of the thick segment at a vertex. -/
theorem IsColouring.mem_thick_iff (h : Γ.IsColouring γ) {p : ℝ × ℝ} {a b c : Fin Γ.numEdges}
    (hA : Γ.segmentsThrough p = {a, b, c}) (hbc : b ≠ c)
    (hor : (Γ.tail a = p ∧ Γ.head b = p ∧ Γ.head c = p) ∨
      (Γ.head a = p ∧ Γ.tail b = p ∧ Γ.tail c = p)) (i : Fin N) :
    (i ∈ γ a ↔ i ∈ γ b ∨ i ∈ γ c) ∧ ¬ (i ∈ γ b ∧ i ∈ γ c) := by
  have := Γ.tail_ne_head a; have := Γ.tail_ne_head b; have := Γ.tail_ne_head c
  have hall : ∀ y, (Γ.tail y = p ∨ Γ.head y = p) → y = a ∨ y = b ∨ y = c := fun y hy => by
    simpa [hA] using mem_segmentsThrough.2 hy
  rcases hor with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · refine ⟨⟨fun hi => ?_, fun hi => ?_⟩, fun hi =>
      Finset.disjoint_left.1 (h.2.1 b c hbc (hb.trans hc.symm)) hi.1 hi.2⟩
    · obtain ⟨y, hy, hi'⟩ := (h.2.2.2 p i).2 ⟨a, ha, hi⟩
      rcases hall y (Or.inr hy) with rfl | rfl | rfl
      exacts [by simp_all, Or.inl hi', Or.inr hi']
    · obtain ⟨y, hy, hi'⟩ := (h.2.2.2 p i).1
        (hi.elim (fun hi => ⟨b, hb, hi⟩) fun hi => ⟨c, hc, hi⟩)
      rcases hall y (Or.inl hy) with rfl | rfl | rfl
      exacts [hi', by simp_all, by simp_all]
  · refine ⟨⟨fun hi => ?_, fun hi => ?_⟩, fun hi =>
      Finset.disjoint_left.1 (h.2.2.1 b c hbc (hb.trans hc.symm)) hi.1 hi.2⟩
    · obtain ⟨y, hy, hi'⟩ := (h.2.2.2 p i).1 ⟨a, ha, hi⟩
      rcases hall y (Or.inl hy) with rfl | rfl | rfl
      exacts [by simp_all, Or.inl hi', Or.inr hi']
    · obtain ⟨y, hy, hi'⟩ := (h.2.2.2 p i).2
        (hi.elim (fun hi => ⟨b, hb, hi⟩) fun hi => ⟨c, hc, hi⟩)
      rcases hall y (Or.inr hy) with rfl | rfl | rfl
      exacts [hi', by simp_all, by simp_all]

open Classical in
/-- The segments with exactly one of two colours form closed curves. -/
theorem eulerOf_bichrome (h : Γ.IsColouring γ) (i j : Fin N) :
    Γ.eulerOf (Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e)) = 0 := by
  set S := Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e) with hS
  have h2 : ∀ p ∈ S.image Γ.tail ∪ S.image Γ.head,
      (S.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card = 2 := by
    intro p hp
    obtain ⟨e, he, hpe⟩ : ∃ e ∈ S, Γ.tail e = p ∨ Γ.head e = p := by
      simp only [Finset.mem_union, Finset.mem_image] at hp
      rcases hp with ⟨e, he, h'⟩ | ⟨e, he, h'⟩
      exacts [⟨e, he, Or.inl h'⟩, ⟨e, he, Or.inr h'⟩]
    have hm := mem_segmentsThrough.2 hpe
    have hset : (S.filter fun e => Γ.tail e = p ∨ Γ.head e = p) =
        (Γ.segmentsThrough p).filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e) := by
      ext x; simp [hS, segmentsThrough, and_comm]
    rw [hset]
    have he' : ¬ (i ∈ γ e ↔ j ∈ γ e) := (Finset.mem_filter.1 he).2
    rcases card_segmentsThrough hm with hc | hc
    · rw [Finset.filter_true_of_mem fun x hx => by rw [h.eq_of_card_two hm hc x hx]; exact he']
      exact hc
    · obtain ⟨a, b, c, hA, hab, hbc, hac, hor, -⟩ := exists_split hc
      obtain ⟨hi, hi'⟩ := h.mem_thick_iff hA hbc hor i
      obtain ⟨hj, hj'⟩ := h.mem_thick_iff hA hbc hor j
      rw [hA] at hm ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h' | h' <;> rw [h'] at he' <;> clear h' <;>
        by_cases i ∈ γ b <;> by_cases i ∈ γ c <;> by_cases j ∈ γ b <;> by_cases j ∈ γ c <;>
        simp_all [Finset.filter_insert, Finset.filter_singleton]
  have key : 2 * (S.image Γ.tail ∪ S.image Γ.head).card = 2 * S.card := by
    rw [mul_comm 2 S.card, mul_comm 2 (Finset.card _), ← smul_eq_mul, ← smul_eq_mul,
      ← Finset.sum_const, ← Finset.sum_congr rfl h2]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.card_filter, show (S.image Γ.tail ∪ S.image Γ.head).filter
      (fun p => Γ.tail e = p ∨ Γ.head e = p) = {Γ.tail e, Γ.head e} from ?_,
      Finset.card_pair (Γ.tail_ne_head e)]
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_image, eq_comm (a := x)]
    refine ⟨fun hx => hx.2, fun hx => ⟨?_, hx⟩⟩
    exact hx.imp (fun h' => ⟨e, he, h'⟩) fun h' => ⟨e, he, h'⟩
  unfold eulerOf
  omega

end PlaneWeb

/-- The pigments of a colouring over the segments of a collar form a colouring of the web. -/
theorem isColouring_of_collar {N : ℕ} {F : Foam ((ℝ × ℝ) × ℝ)} {Γ : PlaneWeb}
    (fan : Fin Γ.numEdges × Fin 4 → Fin F.numTriangles) (a b : Fin Γ.numEdges → ℝ × ℝ)
    (hab : ∀ e, (a e = Γ.tail e ∧ b e = Γ.head e) ∨ (a e = Γ.head e ∧ b e = Γ.tail e))
    {z z' : ℝ} (hz : z ≠ z')
    (hfan : ∀ e j, F.thickness (F.facet (fan (e, j))) = Γ.thickness e ∧
      ∃ r, ∀ k, F.vertex (fan (e, j)) (k + r) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (F.vertex t k).2 = z → t ∈ Set.range fan) (c : Colouring N F) :
    Γ.IsColouring fun e => c.pigments (fan (e, 0)) := by
  classical
  have hcard : ∀ e, (c.pigments (fan (e, 0))).card = Γ.thickness e := fun e =>
    (c.2.1 _).trans (hfan e 0).1
  have star : ∀ p, Nonempty (Γ.SegmentsAt p) →
      ∃ (side : Γ.SegmentsAt p → Fin F.numTriangles) (s : F.Side),
      Function.Injective side ∧
      (∀ x ∈ sidesAlong F.vertex s, ∃ e, x.1 = side e) ∧
      (∀ e, ∃ x ∈ sidesAlong F.vertex s, x.1 = side e) ∧
      ∀ e, F.facet (side e) = F.facet (fan (e.1, 0)) := by
    intro p ⟨e₁⟩
    obtain ⟨top, side, h⟩ :=
      exists_isCollarStar fan a b hab hz (fun e j => (hfan e j).2) hcover p
    have hz2 : (z + z') / 2 ≠ z := fun e => hz (by linarith)
    have htop : ∀ e, top e = fan (e.1, 0) := by
      intro e
      obtain ⟨r, hr⟩ := (hfan e.1 0).2
      have h0 := hr 0; have h1 := hr 1
      have e₀ : collarFan (a e.1) (b e.1) z z' 0 0 = (a e.1, z) := rfl
      have e₁' : collarFan (a e.1) (b e.1) z z' 0 1 = (b e.1, z) := rfl
      rw [e₀] at h0; rw [e₁'] at h1
      have hends : ∀ x, x = p ∨ x = Γ.farEnd e → (x, z) ∈ Set.range (F.vertex (fan (e.1, 0))) := by
        intro x hx
        have : x = a e.1 ∨ x = b e.1 := by
          unfold PlaneWeb.farEnd at hx
          rcases hab e.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;>
            rcases e.2 with he | he <;> split_ifs at hx <;> rcases hx with rfl | rfl <;> simp_all
        rcases this with rfl | rfl
        exacts [⟨_, h0⟩, ⟨_, h1⟩]
      have hv := hends p (Or.inl rfl)
      have hf := hends (Γ.farEnd e) (Or.inr rfl)
      obtain ⟨e', he' | he'⟩ := h.exhaust _ hv <;> rw [he'] at hf
      · rw [h.range_top] at hf
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, and_true,
          Γ.farEnd_ne e, false_or] at hf
        rcases hf with ⟨-, hf⟩ | hf
        · exact absurd hf.symm hz2
        · rw [he', Γ.farEnd_injective hf]
      · rw [h.range_side] at hf
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, and_true,
          Γ.farEnd_ne e, false_or] at hf
        rcases hf with ⟨-, hf⟩ | ⟨-, hf⟩
        · exact absurd hf.symm hz2
        · exact absurd hf hz
    have hfacet : ∀ e, F.facet (side e) = F.facet (fan (e.1, 0)) := by
      intro e
      rw [← htop]
      obtain ⟨k, hk⟩ := exists_side (vertex := F.vertex) (t := side e)
        (v := (p, z)) (w := (Γ.segmentMiddle e.1, (z + z') / 2))
        (by simp [h.range_side]) (by simp [h.range_side]) (h.mid_ne e).1.symm
      obtain ⟨k', hk'⟩ := exists_side (vertex := F.vertex) (t := top e)
        (v := (p, z)) (w := (Γ.segmentMiddle e.1, (z + z') / 2))
        (by simp [h.range_top]) (by simp [h.range_top]) (h.mid_ne e).1.symm
      have hne : side e ≠ top e := fun he => by
        have : (Γ.farEnd e, z) ∈ Set.range (F.vertex (side e)) := by
          rw [he, h.range_top]; simp
        rw [h.range_side] at this
        simp [Γ.farEnd_ne e, hz2.symm, hz] at this
      refine Quot.sound ⟨hne, k, k', hk.trans hk'.symm, ?_⟩
      rw [Triangulation.IsRegular, card_sidesAlong_eq F.vertex_injective hk,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_eq_two.2 ⟨side e, top e, hne, ?_⟩
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hm⟩
        obtain ⟨e', rfl | rfl⟩ := h.exhaust t hv
        · rw [h.range_top] at hm
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, (h.mid_ne e).1, false_or] at hm
          rcases hm with hm | hm
          · exact Or.inr (congrArg top (h.mid_injective hm).symm)
          · exact absurd (congrArg Prod.snd hm) hz2
        · rw [h.range_side] at hm
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, (h.mid_ne e).1, false_or] at hm
          rcases hm with hm | hm
          · exact Or.inl (congrArg side (h.mid_injective hm).symm)
          · exact absurd hm (h.mid_ne e).2
      · rintro (rfl | rfl)
        · simp [h.range_side]
        · simp [h.range_top]
    obtain ⟨h1, h2⟩ := (h.both_iff (side e₁)).2 ⟨e₁, rfl⟩
    obtain ⟨k, hk⟩ := exists_side h1 h2 h.tip_ne.1.symm
    refine ⟨side, (side e₁, k), h.side_injective, fun x hx => ?_, fun e => ?_, hfacet⟩
    · exact (h.both_iff _).1 (mem_range_of_edge ((Foam.mem_sidesAlong.1 hx).trans hk))
    · obtain ⟨h1, h2⟩ := (h.both_iff (side e)).2 ⟨e, rfl⟩
      obtain ⟨k', hk'⟩ := exists_side h1 h2 h.tip_ne.1.symm
      exact ⟨(side e, k'), Foam.mem_sidesAlong.2 (hk'.trans hk.symm), rfl⟩
  refine PlaneWeb.isColouring_of_local hcard (fun p hp e he e' he' => ?_)
    fun p x y w hA hxy hyw hxw hth => ?_
  · obtain ⟨side, s, hinj, hsub, hex, hf⟩ :=
      star p ⟨⟨e, PlaneWeb.mem_segmentsThrough.1 he⟩⟩
    rcases eq_or_ne e e' with rfl | hne
    · rfl
    obtain ⟨u, hu, hu'⟩ := hex ⟨e, PlaneWeb.mem_segmentsThrough.1 he⟩
    obtain ⟨u', hv, hv'⟩ := hex ⟨e', PlaneWeb.mem_segmentsThrough.1 he'⟩
    have hd : u.1 ≠ u'.1 := fun h => hne (congrArg Subtype.val (hinj
      (hu'.symm.trans (h.trans hv'))))
    refine congrArg c.1 ((hf ⟨e, PlaneWeb.mem_segmentsThrough.1 he⟩).symm.trans
      (Eq.trans ?_ (hf ⟨e', PlaneWeb.mem_segmentsThrough.1 he'⟩)))
    rw [← hu', ← hv']
    refine Quot.sound ⟨hd, u.2, u'.2, ((Foam.mem_sidesAlong.1 hu).trans
      (Foam.mem_sidesAlong.1 hv).symm), ?_⟩
    rw [Triangulation.IsRegular, Foam.sidesAlong_congr (Foam.mem_sidesAlong.1 hu)]
    refine le_antisymm ?_ ?_
    · rw [← hp]
      choose g hg using fun x : (sidesAlong F.vertex s) => hsub x.1 x.2
      rw [← Finset.card_attach]
      refine Finset.card_le_card_of_injOn (fun x => (g x).1) (fun x _ =>
        PlaneWeb.mem_segmentsThrough.2 (g x).2) fun x _ x' _ hxx => Subtype.ext ?_
      have : x.1.1 = x'.1.1 := by rw [hg x, hg x', Subtype.ext hxx]
      exact Foam.eq_of_edge_eq this ((Foam.mem_sidesAlong.1 x.2).trans
        (Foam.mem_sidesAlong.1 x'.2).symm)
    · exact Finset.one_lt_card.2 ⟨u, hu, u', hv, fun h => hd (congrArg Prod.fst h)⟩
  · obtain ⟨side, s, hinj, hsub, hex, hf⟩ :=
      star p ⟨⟨x, PlaneWeb.mem_segmentsThrough.1 (by simp [hA])⟩⟩
    have hmem : ∀ e ∈ ({x, y, w} : Finset (Fin Γ.numEdges)), ∃ u ∈ sidesAlong F.vertex s,
        F.facet u.1 = F.facet (fan (e, 0)) ∧
        ∀ e', u.1 = side e' → e'.1 = e := by
      intro e he
      rw [← hA] at he
      obtain ⟨u, hu, hu'⟩ := hex ⟨e, PlaneWeb.mem_segmentsThrough.1 he⟩
      exact ⟨u, hu, by rw [hu']; exact hf _,
        fun e' h => congrArg Subtype.val (hinj (h.symm.trans hu'))⟩
    obtain ⟨u₁, hu₁, f₁, g₁⟩ := hmem x (by simp)
    obtain ⟨u₂, hu₂, f₂, g₂⟩ := hmem y (by simp)
    obtain ⟨u₃, hu₃, f₃, g₃⟩ := hmem w (by simp)
    obtain ⟨e₁, he₁⟩ := hsub u₁ hu₁
    obtain ⟨e₂, he₂⟩ := hsub u₂ hu₂
    obtain ⟨e₃, he₃⟩ := hsub u₃ hu₃
    have d₁₂ : u₁ ≠ u₂ := fun h => hxy (by rw [← g₁ e₁ he₁, g₂ e₁ (h ▸ he₁)])
    have d₂₃ : u₂ ≠ u₃ := fun h => hyw (by rw [← g₂ e₂ he₂, g₃ e₂ (h ▸ he₂)])
    have d₁₃ : u₁ ≠ u₃ := fun h => hxw (by rw [← g₁ e₁ he₁, g₃ e₁ (h ▸ he₁)])
    have hbind : IsBinding F.vertex s := by
      refine le_antisymm (F.sides_le s) ?_
      have := Finset.card_le_card (Finset.insert_subset hu₁ (Finset.insert_subset hu₂
        (Finset.singleton_subset_iff.2 hu₃)))
      rwa [Finset.card_insert_of_notMem (by simp [d₁₂, d₁₃]), Finset.card_pair d₂₃] at this
    obtain ⟨t, ⟨ht, hte⟩, -⟩ := Foam.existsUnique_thick hbind
    obtain ⟨-, -, -, hall⟩ := Foam.sidesAlong_of_binding ht.1
    rw [Foam.sidesAlong_congr hte] at hall
    have hunion := c.2.2 t ht
    have hflow := F.flow t ht
    have hpig : ∀ u e, F.facet u = F.facet (fan (e, 0)) →
        c.1 (F.facet u) = c.pigments (fan (e, 0)) ∧
        F.thickness (F.facet u) = Γ.thickness e := fun u e h =>
      ⟨congrArg c.1 h, (congrArg F.thickness h).trans (hfan e 0).1⟩
    have := Γ.thickness_pos y
    have := Γ.thickness_pos w
    have := Γ.thickness_pos x
    rw [hall] at hu₁ hu₂ hu₃
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂ hu₃
    obtain ⟨p₁, q₁⟩ := hpig _ _ f₁
    obtain ⟨p₂, q₂⟩ := hpig _ _ f₂
    obtain ⟨p₃, q₃⟩ := hpig _ _ f₃
    change F.thickness (F.facet t.1) = F.thickness (F.facet (F.prev t).1) +
      F.thickness (F.facet (F.prev (F.prev t)).1) at hflow
    rcases hu₁ with rfl | rfl | rfl <;> rcases hu₂ with rfl | rfl | rfl <;>
      rcases hu₃ with rfl | rfl | rfl <;> first
        | exact absurd rfl d₁₂
        | exact absurd rfl d₂₃
        | exact absurd rfl d₁₃
        | (rw [q₁, q₂, q₃] at hflow
           omega)
        | (rw [← p₁, ← p₂, ← p₃, hunion])
        | (rw [← p₁, ← p₂, ← p₃, ← hunion, Finset.union_comm])

namespace FoamBetween

variable {Γ₀ Γ₁ : PlaneWeb} {N : ℕ}

/-- A colouring of a foam induces a colouring of its top web. -/
theorem isColouring_topPigments (F : FoamBetween Γ₀ Γ₁) (c : Colouring N F.toFoam) :
    Γ₁.IsColouring (F.topPigments c) := by
  obtain ⟨ε, hε, fan, hfan, hcover⟩ := F.upper_collar
  have := isColouring_of_collar fan Γ₁.tail Γ₁.head (fun _ => Or.inl ⟨rfl, rfl⟩)
    (z := 1) (z' := 1 - ε) ((sub_lt_self _ hε.1).ne') hfan hcover c
  convert this using 1
  funext e
  obtain ⟨-, r, hr⟩ := hfan e 0
  have e₀ := hr 0
  have e₁ := hr 1
  rw [zero_add] at e₀
  rw [add_comm] at e₁
  obtain ⟨e', he'⟩ := F.exists_topSide.choose_spec.2.1 (fan (e, 0), r)
    (congrArg Prod.snd e₀) (congrArg Prod.snd e₁)
  obtain rfl : e' = e := Γ₁.eq_of_ends (by
    have h₁ := (F.topSide_spec e').1
    have h₂ := (F.topSide_spec e').2.1
    rw [show F.topSide e' = (fan (e, 0), r) from he'.symm] at h₁ h₂
    have h₁' := congrArg Prod.fst (h₁.symm.trans e₀)
    have h₂' := congrArg Prod.fst (h₂.symm.trans e₁)
    change Γ₁.tail e' = Γ₁.tail e at h₁'
    change Γ₁.head e' = Γ₁.head e at h₂'
    rw [h₁', h₂'])
  exact congrArg c.pigments (congrArg Prod.fst he').symm

/-- A colouring of a foam induces a colouring of its bottom web. -/
theorem isColouring_bottomPigments (F : FoamBetween Γ₀ Γ₁) (c : Colouring N F.toFoam) :
    Γ₀.IsColouring (F.bottomPigments c) := by
  obtain ⟨ε, hε, fan, hfan, hcover⟩ := F.lower_collar
  have := isColouring_of_collar fan Γ₀.head Γ₀.tail (fun _ => Or.inr ⟨rfl, rfl⟩)
    (z := 0) (z' := ε) hε.1.ne hfan hcover c
  convert this using 1
  funext e
  obtain ⟨-, r, hr⟩ := hfan e 0
  have e₀ := hr 0
  have e₁ := hr 1
  rw [zero_add] at e₀
  rw [add_comm] at e₁
  obtain ⟨e', he'⟩ := (exists_bottomSide F).choose_spec.2.1 (fan (e, 0), r)
    (congrArg Prod.snd e₀) (congrArg Prod.snd e₁)
  obtain rfl : e' = e := Γ₀.eq_of_ends (by
    have h₁ := (F.bottomSide_spec e').1
    have h₂ := (F.bottomSide_spec e').2.1
    rw [show F.bottomSide e' = (fan (e, 0), r) from he'.symm] at h₁ h₂
    have h₁' := congrArg Prod.fst (h₁.symm.trans e₀)
    have h₂' := congrArg Prod.fst (h₂.symm.trans e₁)
    change Γ₀.head e' = Γ₀.head e at h₁'
    change Γ₀.tail e' = Γ₀.tail e at h₂'
    rw [h₁', h₂'])
  exact congrArg c.pigments (congrArg Prod.fst he').symm

/-- Fillable pigments form a colouring. -/
theorem IsFillable.isColouring {Γ : PlaneWeb} {γ : Fin Γ.numEdges → Finset (Fin N)}
    (h : IsFillable γ) : Γ.IsColouring γ := by
  obtain ⟨F, G, c, rfl⟩ := h
  exact F.isColouring_topPigments _

/-- A colouring of a web is fillable as soon as it is induced from below and from above. -/
theorem IsFillable.of_parts {Γ : PlaneWeb} (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) (x : Colouring N F.toFoam) (z : Colouring N G.toFoam)
    (h : F.topPigments x = G.bottomPigments z) : IsFillable (F.topPigments x) :=
  ⟨F, G, F.glueColouring G x z h,
    congrArg F.topPigments (restrict_glueColouring F G x z h).1⟩

/-- A colouring reached from a fillable one and leading to a fillable one is fillable. -/
theorem IsFillable.of_foams {Γ Γ' Γ'' : PlaneWeb} (W : FoamBetween Γ Γ')
    (W' : FoamBetween Γ' Γ'') (y : Colouring N W.toFoam) (y' : Colouring N W'.toFoam)
    (h : W.topPigments y = W'.bottomPigments y') (hb : IsFillable (W.bottomPigments y))
    (ht : IsFillable (W'.topPigments y')) : IsFillable (W.topPigments y) := by
  obtain ⟨F, G₀, c₀, e₀⟩ := hb
  obtain ⟨F₁, G, c₁, e₁⟩ := ht
  obtain ⟨-, hy⟩ := restrict_glueColouring F W (F.lowerColouring G₀ c₀) y e₀
  have e : W'.topPigments y' = G.bottomPigments (F₁.upperColouring G c₁) :=
    e₁.symm.trans (F₁.topPigments_lowerColouring G c₁)
  obtain ⟨hz, -⟩ := restrict_glueColouring W' G y' _ e
  have k := IsFillable.of_parts (F.stack W) (W'.stack G) (F.glueColouring W _ y e₀)
    (W'.glueColouring G y' _ e) (by rw [topPigments_stack, hy, bottomPigments_stack, hz, h])
  rwa [topPigments_stack, hy] at k

end FoamBetween

end GlFoam
