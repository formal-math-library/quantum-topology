/-
Starrings of numbered gluings of tetrahedra with marked edges.
-/
import Canon.Lemmas.FurtherTheory.MarkedGluing.Basic

/-!
# Starrings of gluings with marked edges

In a starring of a gluing each tetrahedron is left whole, or cut from the middle of an edge, or from
the centre of a triangle or of the tetrahedron itself.  All conditions can be decided, and the glued
spaces are homeomorphic with the marked edges corresponding.

## Main definitions

* `FurtherTheory.MarkedGluing.Starring`, `FurtherTheory.MarkedGluing.IsStarring`: starrings.

## Main results

* `FurtherTheory.MarkedGluing.IsStarring.exists_homeomorph`: a starring keeps the pair.
-/

noncomputable section

open Set

namespace FurtherTheory

namespace MarkedGluing

variable {n m : ℕ} (G : MarkedGluing n) (C : MarkedGluing m)

/-- The pieces of a starring: each has a tetrahedron of the coarse gluing, the corner of it that the
new vertex replaces, and the corners of it that its own corners are or replace.  The new vertex is
the barycentre of the corners in `star`. -/
structure Starring (n m : ℕ) where
  /-- The tetrahedron of a piece. -/
  base : Fin m → Fin n
  /-- The corner that the new vertex replaces. -/
  cut : Fin m → Fin 4
  /-- The corner that a corner of a piece is or replaces. -/
  label : Fin m → Fin 4 → Fin 4
  /-- The corners whose barycentre is the new vertex. -/
  star : Fin n → Fin 4 → Bool

/-- The gluing `C` is the starring `D` of `G`. -/
def IsStarring (D : Starring n m) : Prop :=
  (∀ t, ∃ i, D.star t i = true) ∧
  (∀ t i, D.star t i = true → ∃ k, D.base k = t ∧ D.cut k = i) ∧
  (∀ k k', D.base k = D.base k' → D.cut k = D.cut k' → k = k') ∧
  ∀ k, D.star (D.base k) (D.cut k) = true ∧
    (∀ c d, D.label k c = D.label k d → c = d) ∧
    (∀ c d, C.mark k c d = (G.mark (D.base k) (D.label k c) (D.label k d) &&
      decide ((D.label k c ≠ D.cut k ∧ D.label k d ≠ D.cut k) ∨
        ∀ e, D.star (D.base k) e = true → e = D.label k c ∨ e = D.label k d))) ∧
    ∀ c, if D.star (D.base k) (D.label k c) = true ∧ D.label k c ≠ D.cut k then
        D.base (C.next k c) = D.base k ∧ D.cut (C.next k c) = D.label k c ∧
          ∀ d, D.label (C.next k c) (C.perm k c d) =
            Equiv.swap (D.cut k) (D.label k c) (D.label k d)
      else
        D.base (C.next k c) = G.next (D.base k) (D.label k c) ∧
          (∀ d, D.label (C.next k c) (C.perm k c d) =
            G.perm (D.base k) (D.label k c) (D.label k d)) ∧
          ((D.cut (C.next k c) = G.perm (D.base k) (D.label k c) (D.cut k) ∧
              ∀ d, D.star (D.base (C.next k c)) (G.perm (D.base k) (D.label k c) d) =
                D.star (D.base k) d) ∨
            (D.label k c = D.cut k ∨ ∀ d, D.star (D.base k) d = true → d = D.cut k) ∧
              (D.cut (C.next k c) = G.perm (D.base k) (D.label k c) (D.label k c) ∨
                ∀ d, D.star (D.base (C.next k c)) d = true → d = D.cut (C.next k c)))

variable {G C}

/-! ### Spreading and gathering weights -/

/-- The weight at `i` is spread evenly over `S`, the others are kept. -/
private def spread (S : Finset (Fin 4)) (i : Fin 4) (z : Fin 4 → ℝ) (l : Fin 4) : ℝ :=
  (if l = i then 0 else z l) + if l ∈ S then z i / S.card else 0

/-- The weights that spread to `x`. -/
private def gather (S : Finset (Fin 4)) (i : Fin 4) (x : Fin 4 → ℝ) (l : Fin 4) : ℝ :=
  if l = i then S.card * x i else if l ∈ S then x l - x i else x l

section Spread

variable {S : Finset (Fin 4)} {i j : Fin 4} {x z z' : Fin 4 → ℝ}

private theorem card_ne_zero (hi : i ∈ S) : (S.card : ℝ) ≠ 0 := by
  exact_mod_cast (Finset.card_pos.2 ⟨i, hi⟩).ne'

private theorem sum_spread (hi : i ∈ S) (z : Fin 4 → ℝ) : ∑ l, spread S i z l = ∑ l, z l := by
  simp only [spread, Finset.sum_add_distrib]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ (card_ne_zero hi)]
  have : ∀ l, (if l = i then 0 else z l) = z l - if l = i then z i else 0 := fun l => by
    split_ifs with h
    · rw [h, sub_self]
    · rw [sub_zero]
  simp [this, Finset.sum_sub_distrib]

private theorem spread_gather (hi : i ∈ S) (x : Fin 4 → ℝ) : spread S i (gather S i x) = x := by
  funext l
  have h1 : gather S i x i / S.card = x i := by
    rw [gather, if_pos rfl, mul_div_cancel_left₀ _ (card_ne_zero hi)]
  rw [spread, h1, gather]
  split_ifs with h h' <;> simp_all

private theorem gather_spread (hi : i ∈ S) (z : Fin 4 → ℝ) : gather S i (spread S i z) = z := by
  have h1 : spread S i z i = z i / S.card := by simp [spread, hi]
  funext l
  rw [gather, h1, spread]
  split_ifs with h h'
  · rw [h, mul_div_cancel₀ _ (card_ne_zero hi)]
  · ring
  · ring

private theorem sum_gather (hi : i ∈ S) (x : Fin 4 → ℝ) : ∑ l, gather S i x l = ∑ l, x l := by
  rw [← sum_spread hi, spread_gather hi]

private theorem spread_eq_self (hz : z i = 0 ∨ ∀ l ∈ S, l = i) (hi : i ∈ S) : spread S i z = z := by
  rcases hz with hz | hS
  · funext l
    simp only [spread, hz, zero_div, ite_self, add_zero]
    split_ifs with h
    · rw [h, hz]
    · rfl
  · have : S = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi, hS⟩
    subst this
    funext l
    by_cases h : l = i <;> simp [spread, h]

private theorem spread_nonneg (hz : ∀ l, 0 ≤ z l) (l : Fin 4) : 0 ≤ spread S i z l := by
  unfold spread
  have := hz l
  have := div_nonneg (hz i) (Nat.cast_nonneg (α := ℝ) S.card)
  split_ifs <;> linarith

private theorem gather_nonneg (hx : ∀ l, 0 ≤ x l) (hi : ∀ l ∈ S, x i ≤ x l) (l : Fin 4) :
    0 ≤ gather S i x l := by
  unfold gather
  split_ifs with h h'
  · exact mul_nonneg (Nat.cast_nonneg _) (hx i)
  · exact sub_nonneg.2 (hi l h')
  · exact hx l

/-- Cutting from the other side of an inner face. -/
private theorem spread_swap (hi : i ∈ S) (hj : j ∈ S) (hij : j ≠ i) (hz : z j = 0)
    (h : ∀ l, z' (Equiv.swap i j l) = z l) : spread S i z = spread S j z' := by
  have h1 : z' j = z i := by simpa using h i
  have h2 : z' i = 0 := by simpa [hz] using h j
  funext l
  rcases eq_or_ne l i with rfl | hli
  · simp [spread, hi, h1, h2, hij.symm]
  rcases eq_or_ne l j with rfl | hlj
  · simp [spread, hj, h1, hz, hij]
  · have h3 : z' l = z l := by simpa [Equiv.swap_apply_of_ne_of_ne hli hlj] using h l
    simp [spread, hli, hlj, h1, h3]

/-- Weights seen from two sides of an inner face. -/
private theorem of_spread_eq (hi : i ∈ S) (hj : j ∈ S) (hij : j ≠ i) (hz : ∀ l, 0 ≤ z l)
    (hz' : ∀ l, 0 ≤ z' l) (h : spread S i z = spread S j z') :
    z j = 0 ∧ ∀ l, z' (Equiv.swap i j l) = z l := by
  obtain ⟨x, hx⟩ : ∃ x, x = spread S i z := ⟨_, rfl⟩
  have e1 : z = gather S i x := by rw [hx, gather_spread hi]
  have e2 : z' = gather S j x := by rw [hx, h, gather_spread hj]
  have a1 := hz j
  have a2 := hz' i
  rw [e1] at a1
  rw [e2] at a2
  simp only [gather, hij, hij.symm, hi, hj, if_true, if_false] at a1 a2
  have e3 : x i = x j := by linarith
  refine ⟨by simp [e1, gather, hij, hj, e3], fun l => ?_⟩
  rw [e1, e2]
  rcases eq_or_ne l i with rfl | hli
  · simp [gather, e3]
  rcases eq_or_ne l j with rfl | hlj
  · simp [gather, hij, hij.symm, hi, hj, e3]
  · simp [gather, Equiv.swap_apply_of_ne_of_ne hli hlj, hli, hlj, e3]

/-- Spreading on both sides of an outer face. -/
private theorem spread_outer {S' : Finset (Fin 4)} {i' a : Fin 4} {σ : Fin 4 → Fin 4}
    (hσ : Function.Injective σ) (hi : i ∈ S) (hi' : i' ∈ S') (hza : z a = 0)
    (hz : ∀ l, z' (σ l) = z l)
    (h : (i' = σ i ∧ ∀ d, σ d ∈ S' ↔ d ∈ S) ∨
      (a = i ∨ ∀ d ∈ S, d = i) ∧ (i' = σ a ∨ ∀ d ∈ S', d = i')) (l : Fin 4) :
    spread S' i' z' (σ l) = spread S i z l := by
  rcases h with ⟨rfl, hS⟩ | ⟨h1, h2⟩
  · have hc : S'.card = S.card := by
      rw [← Finset.card_image_of_injective S hσ]
      congr 1
      ext d
      obtain ⟨d, rfl⟩ := Finite.surjective_of_injective hσ d
      rw [hS, Finset.mem_image]
      exact ⟨fun h => ⟨d, h, rfl⟩, fun ⟨e, he, hed⟩ => hσ hed ▸ he⟩
    simp only [spread, hσ.eq_iff, hS, hz, hc]
  · rw [spread_eq_self (h1.imp_left fun h => h ▸ hza) hi,
      spread_eq_self (h2.imp_left fun h => h ▸ (hz a).trans hza) hi', hz]

private theorem spread_face {a : Fin 4} (hi : i ∈ S) (hza : z a = 0) (ha : a ∈ S → a = i) :
    spread S i z a = 0 := by
  by_cases h : a ∈ S
  · rw [spread_eq_self (Or.inl (ha h ▸ hza)) hi, hza]
  · simp [spread, h, hza]

private theorem gather_face {a : Fin 4} (hxa : x a = 0) (ha : a ∈ S → a = i) :
    gather S i x a = 0 := by
  unfold gather
  split_ifs with h h'
  · rw [← h, hxa, mul_zero]
  · exact absurd (ha h') h
  · exact hxa

end Spread
/-! ### Quotients of compact spaces -/

/-- A surjection from a compact space induces a homeomorphism of quotients, when glued points go to
glued points, and gluings and coincidences of images come from glued points. -/
private theorem exists_homeomorph_quot {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {r : X → X → Prop} {s : Y → Y → Prop} {f : X → Y}
    (hf : Continuous f) (hs : Function.Surjective f)
    (hr : ∀ p q, r p q → Quot.mk s (f p) = Quot.mk s (f q))
    (h1 : ∀ p q, f p = f q → Quot.mk r p = Quot.mk r q)
    (h2 : ∀ u v, s u v → ∃ p q, f p = u ∧ f q = v ∧ Quot.mk r p = Quot.mk r q) :
    ∃ φ : Quot r ≃ₜ Quot s, ∀ p, φ (Quot.mk r p) = Quot.mk s (f p) := by
  have hg : ∀ p, Quot.mk r (Function.surjInv hs (f p)) = Quot.mk r p := fun p =>
    h1 _ _ (Function.surjInv_eq hs _)
  have hq : Topology.IsQuotientMap f := hf.isClosedMap.isQuotientMap hf hs
  refine ⟨⟨⟨Quot.lift (fun p => Quot.mk s (f p)) hr,
    Quot.lift (fun u => Quot.mk r (Function.surjInv hs u)) fun u v h => ?_, ?_, ?_⟩, ?_, ?_⟩,
    fun p => rfl⟩
  · obtain ⟨p, q, rfl, rfl, e⟩ := h2 u v h
    rw [hg, hg, e]
  · rintro ⟨p⟩
    exact hg p
  · rintro ⟨u⟩
    exact congrArg (Quot.mk s) (Function.surjInv_eq hs u)
  · exact continuous_quot_lift _ (continuous_quot_mk.comp hf)
  · refine continuous_quot_lift _ (hq.continuous_iff.2 ?_)
    exact (continuous_quot_mk (r := r)).congr fun p => (hg p).symm

/-! ### The map of a starring -/

section Map

variable {D : Starring n m}

/-- The corners whose barycentre is the new vertex, as a set. -/
private def Starring.centre (D : Starring n m) (t : Fin n) : Finset (Fin 4) :=
  Finset.univ.filter fun i => D.star t i = true

private theorem Starring.mem_centre {t : Fin n} {i : Fin 4} :
    i ∈ D.centre t ↔ D.star t i = true := by simp [Starring.centre]

variable (h : IsStarring G C D)
include h

private theorem IsStarring.cut_mem (k : Fin m) : D.cut k ∈ D.centre (D.base k) :=
  Starring.mem_centre.2 (h.2.2.2 k).1

/-- The labels of a piece number its corners. -/
private def IsStarring.labelEquiv (k : Fin m) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (D.label k)
    (Finite.injective_iff_bijective.1 fun c d => (h.2.2.2 k).2.1 c d)

/-- The weights of a point of a piece, at the labels. -/
private def IsStarring.weight (p : Fin m × stdSimplex ℝ (Fin 4)) (l : Fin 4) : ℝ :=
  p.2.1 ((h.labelEquiv p.1).symm l)

private theorem IsStarring.weight_label (p : Fin m × stdSimplex ℝ (Fin 4)) (c : Fin 4) :
    h.weight p (D.label p.1 c) = p.2.1 c :=
  congrArg p.2.1 ((h.labelEquiv p.1).symm_apply_apply c)

/-- The map from the pieces to the tetrahedra. -/
private def IsStarring.toBase (p : Fin m × stdSimplex ℝ (Fin 4)) :
    Fin n × stdSimplex ℝ (Fin 4) :=
  (D.base p.1, ⟨spread (D.centre (D.base p.1)) (D.cut p.1) (h.weight p),
    spread_nonneg fun _ => p.2.2.1 _, by
      rw [sum_spread (h.cut_mem p.1)]
      exact ((h.labelEquiv p.1).symm.sum_comp p.2.1).trans p.2.2.2⟩)

private theorem IsStarring.continuous_toBase : Continuous h.toBase := by
  refine continuous_prod_of_discrete_left.2 fun k => ?_
  refine Continuous.prodMk (continuous_const (y := D.base k))
    (Continuous.subtype_mk (continuous_pi fun l => ?_) _)
  have hc : ∀ l, Continuous fun y : stdSimplex ℝ (Fin 4) => h.weight (k, y) l := fun l =>
    (continuous_apply ((h.labelEquiv k).symm l)).comp continuous_subtype_val
  dsimp only [spread]
  split_ifs <;> fun_prop

/-- A point comes from the piece whose cut corner has the smallest weight. -/
private theorem IsStarring.exists_toBase {t : Fin n} {i : Fin 4} (hi : i ∈ D.centre t)
    (x : stdSimplex ℝ (Fin 4)) (hx : ∀ j ∈ D.centre t, x.1 i ≤ x.1 j) :
    ∃ p, D.base p.1 = t ∧ D.cut p.1 = i ∧ h.toBase p = (t, x) ∧
      ∀ c, p.2.1 c = gather (D.centre t) i x.1 (D.label p.1 c) := by
  obtain ⟨k, rfl, rfl⟩ := h.2.1 t i (Starring.mem_centre.1 hi)
  let y : stdSimplex ℝ (Fin 4) :=
    ⟨fun c => gather (D.centre (D.base k)) (D.cut k) x.1 (D.label k c),
      fun c => gather_nonneg x.2.1 hx _,
      ((h.labelEquiv k).sum_comp _).trans ((sum_gather hi x.1).trans x.2.2)⟩
  refine ⟨(k, y), rfl, rfl, Prod.ext rfl (Subtype.ext ?_), fun c => rfl⟩
  have : h.weight (k, y) = gather (D.centre (D.base k)) (D.cut k) x.1 := funext fun l => by
    obtain ⟨c, rfl⟩ := (h.labelEquiv k).surjective l
    exact h.weight_label (k, y) c
  change spread _ _ (h.weight (k, y)) = x.1
  rw [this, spread_gather hi]

private theorem IsStarring.surjective_toBase : Function.Surjective h.toBase := fun ⟨t, x⟩ => by
  obtain ⟨i, hi⟩ := h.1 t
  obtain ⟨i, hi, hx⟩ := (D.centre t).exists_min_image x.1 ⟨i, Starring.mem_centre.2 hi⟩
  obtain ⟨p, -, -, hp, -⟩ := h.exists_toBase hi x hx
  exact ⟨p, hp⟩

/-- Pieces glued along outer faces. -/
private theorem IsStarring.toBase_outer (hG : G.IsPaired) {p q : Fin m × stdSimplex ℝ (Fin 4)}
    {c : Fin 4} (hc : p.2.1 c = 0) (hq : q.1 = C.next p.1 c)
    (hy : ∀ d, q.2.1 (C.perm p.1 c d) = p.2.1 d)
    (ho : ¬(D.star (D.base p.1) (D.label p.1 c) = true ∧ D.label p.1 c ≠ D.cut p.1)) :
    (h.toBase p).2.1 (D.label p.1 c) = 0 ∧
      (h.toBase q).1 = G.next (h.toBase p).1 (D.label p.1 c) ∧
      ∀ l, (h.toBase q).2.1 (G.perm (h.toBase p).1 (D.label p.1 c) l) = (h.toBase p).2.1 l := by
  obtain ⟨k, y⟩ := p
  obtain ⟨k', y'⟩ := q
  obtain rfl : k' = C.next k c := hq
  have h1 := (h.2.2.2 k).2.2.2 c
  rw [if_neg ho] at h1
  obtain ⟨h1, h2, h3⟩ := h1
  have hza : h.weight (k, y) (D.label k c) = 0 := (h.weight_label (k, y) c).trans hc
  refine ⟨spread_face (h.cut_mem k) hza fun ha => ?_, h1, fun l => ?_⟩
  · by_contra hne
    exact ho ⟨Starring.mem_centre.1 ha, hne⟩
  refine spread_outer (σ := G.perm (D.base k) (D.label k c))
    (Function.LeftInverse.injective (hG (D.base k) (D.label k c)).2) (h.cut_mem k)
    (h.cut_mem (C.next k c)) hza (fun l => ?_) ?_ l
  · obtain ⟨d, rfl⟩ := (h.labelEquiv k).surjective l
    exact ((congrArg (h.weight (C.next k c, y')) (h2 d)).symm.trans
      (h.weight_label (C.next k c, y') _)).trans ((hy d).trans (h.weight_label (k, y) d).symm)
  · simpa only [Starring.mem_centre, Bool.coe_iff_coe] using h3

private theorem IsStarring.mk_toBase_of_glue (hG : G.IsPaired)
    {p q : Fin m × stdSimplex ℝ (Fin 4)} (hpq : C.Glue p q) :
    Quot.mk G.Glue (h.toBase p) = Quot.mk G.Glue (h.toBase q) := by
  obtain ⟨k, y⟩ := p
  obtain ⟨k', y'⟩ := q
  obtain ⟨c, hc, hq, hy⟩ := hpq
  by_cases ho : D.star (D.base k) (D.label k c) = true ∧ D.label k c ≠ D.cut k
  · obtain rfl : k' = C.next k c := hq
    have h1 := (h.2.2.2 k).2.2.2 c
    rw [if_pos ho] at h1
    obtain ⟨h1, h2, h3⟩ := h1
    refine congrArg _ (Prod.ext h1.symm (Subtype.ext ?_))
    change spread (D.centre (D.base k)) (D.cut k) (h.weight (k, y)) =
      spread (D.centre (D.base (C.next k c))) (D.cut (C.next k c)) (h.weight (C.next k c, y'))
    rw [h1, h2]
    refine spread_swap (h.cut_mem k) (Starring.mem_centre.2 ho.1) ho.2
      ((h.weight_label (k, y) c).trans hc) fun l => ?_
    obtain ⟨d, rfl⟩ := (h.labelEquiv k).surjective l
    exact ((congrArg (h.weight (C.next k c, y')) (h3 d)).symm.trans
      (h.weight_label (C.next k c, y') _)).trans ((hy d).trans (h.weight_label (k, y) d).symm)
  · obtain ⟨h1, h2, h3⟩ := h.toBase_outer hG (p := (k, y)) hc hq hy ho
    exact Quot.sound ⟨_, h1, h2, h3⟩

private theorem IsStarring.mk_eq_of_toBase_eq {p q : Fin m × stdSimplex ℝ (Fin 4)}
    (hpq : h.toBase p = h.toBase q) : Quot.mk C.Glue p = Quot.mk C.Glue q := by
  obtain ⟨k, y⟩ := p
  obtain ⟨k', y'⟩ := q
  have hb : D.base k = D.base k' := congrArg Prod.fst hpq
  have hs : spread (D.centre (D.base k)) (D.cut k) (h.weight (k, y)) =
      spread (D.centre (D.base k')) (D.cut k') (h.weight (k', y')) :=
    congrArg (fun p => p.2.1) hpq
  have hi := h.cut_mem k
  have hj := h.cut_mem k'
  rw [← hb] at hs hj
  by_cases hc : D.cut k' = D.cut k
  · obtain rfl := h.2.2.1 k k' hb hc.symm
    have hw : h.weight (k, y) = h.weight (k, y') := by
      rw [← gather_spread hi (h.weight (k, y)), hs, gather_spread hi]
    obtain rfl : y = y' := Subtype.ext <| funext fun c => by
      rw [← h.weight_label (k, y) c, hw, h.weight_label (k, y') c]
    rfl
  · obtain ⟨h0, h1⟩ := of_spread_eq (z := h.weight (k, y)) (z' := h.weight (k', y')) hi hj hc
      (fun _ => y.2.1 _) (fun _ => y'.2.1 _) hs
    obtain ⟨c, hcl⟩ := (h.labelEquiv k).surjective (D.cut k')
    replace hcl : D.label k c = D.cut k' := hcl
    have h2 := (h.2.2.2 k).2.2.2 c
    rw [hcl, if_pos ⟨Starring.mem_centre.1 hj, hc⟩] at h2
    obtain ⟨h2, h3, h4⟩ := h2
    obtain rfl : C.next k c = k' := h.2.2.1 _ _ (h2.trans hb) h3
    refine Quot.sound ⟨c, ?_, rfl, fun d => ?_⟩
    · rw [← h.weight_label (k, y) c, hcl, h0]
    · rw [← h.weight_label (k, y) d, ← h1, ← h4 d]
      exact (h.weight_label (C.next k c, y') _).symm

private theorem IsStarring.exists_of_glue (hG : G.IsPaired) {u v : Fin n × stdSimplex ℝ (Fin 4)}
    (huv : G.Glue u v) :
    ∃ p q, h.toBase p = u ∧ h.toBase q = v ∧ Quot.mk C.Glue p = Quot.mk C.Glue q := by
  obtain ⟨t, x⟩ := u
  obtain ⟨t', x'⟩ := v
  obtain ⟨a, ha, ht, hx⟩ := huv
  obtain ⟨i, hi, hm, hai⟩ : ∃ i ∈ D.centre t, (∀ j ∈ D.centre t, x.1 i ≤ x.1 j) ∧
      (a ∈ D.centre t → a = i) := by
    by_cases h' : a ∈ D.centre t
    · exact ⟨a, h', fun j _ => (ha.le.trans (x.2.1 j)), fun _ => rfl⟩
    · obtain ⟨i, hi⟩ := h.1 t
      obtain ⟨i, hi, hm⟩ := (D.centre t).exists_min_image x.1 ⟨i, Starring.mem_centre.2 hi⟩
      exact ⟨i, hi, hm, fun h'' => absurd h'' h'⟩
  obtain ⟨⟨k, y⟩, rfl, rfl, hp, hy⟩ := h.exists_toBase hi x hm
  obtain ⟨c, rfl⟩ := (h.labelEquiv k).surjective a
  have hyc : y.1 c = 0 := (hy c).trans (gather_face ha hai)
  have ho : ¬(D.star (D.base k) (D.label k c) = true ∧ D.label k c ≠ D.cut k) := fun h' =>
    h'.2 (hai (Starring.mem_centre.2 h'.1))
  have hσ : Function.Injective (G.perm (D.base k) (D.label k c)) :=
    Function.LeftInverse.injective (hG (D.base k) (D.label k c)).2
  have hτ : Function.Injective (C.perm k c) := fun d e hde => by
    have h1 := (h.2.2.2 k).2.2.2 c
    rw [if_neg ho] at h1
    exact (h.labelEquiv k).injective
      (hσ ((h1.2.1 d).symm.trans ((congrArg _ hde).trans (h1.2.1 e))))
  let τ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hτ)
  let y' : stdSimplex ℝ (Fin 4) := ⟨fun d => y.1 (τ.symm d), fun d => y.2.1 _,
    (τ.symm.sum_comp y.1).trans y.2.2⟩
  have hy' : ∀ d, y'.1 (C.perm k c d) = y.1 d := fun d => congrArg y.1 (τ.symm_apply_apply d)
  obtain ⟨-, h2, h3⟩ := h.toBase_outer hG (p := (k, y)) (q := (C.next k c, y')) hyc rfl hy' ho
  refine ⟨(k, y), (C.next k c, y'), hp,
    Prod.ext (h2.trans ht.symm) (Subtype.ext <| funext fun l => ?_), Quot.sound ⟨c, hyc, rfl, hy'⟩⟩
  obtain ⟨l, rfl⟩ := Finite.surjective_of_injective hσ l
  exact (h3 l).trans ((congrFun (congrArg (fun p => p.2.1) hp) l).trans (hx l).symm)

end Map

/-- **Starrings keep the pair** of the glued space and the union of the marked edges. -/
theorem IsStarring.exists_homeomorph {D : Starring n m} (h : IsStarring G C D)
    (hG : G.IsPaired) : ∃ φ : C.Space ≃ₜ G.Space, φ '' C.markedSet = G.markedSet := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_quot (r := C.Glue) (s := G.Glue) h.continuous_toBase
    h.surjective_toBase (fun _ _ => h.mk_toBase_of_glue hG) (fun _ _ => h.mk_eq_of_toBase_eq)
    fun _ _ => h.exists_of_glue hG
  refine ⟨φ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨k, y, c, d, hm, hy, rfl⟩, rfl⟩
    rw [(h.2.2.2 k).2.2.1, Bool.and_eq_true, decide_eq_true_iff] at hm
    have hz : ∀ l, l ≠ D.label k c → l ≠ D.label k d → h.weight (k, y) l = 0 := fun l h1 h2 => by
      obtain ⟨e, rfl⟩ := (h.labelEquiv k).surjective l
      exact (h.weight_label (k, y) e).trans (hy e (fun h' => h1 (h' ▸ rfl)) fun h' => h2 (h' ▸ rfl))
    refine ⟨D.base k, (h.toBase (k, y)).2, D.label k c, D.label k d, hm.1, fun l h1 h2 => ?_,
      hφ (k, y)⟩
    change spread (D.centre (D.base k)) (D.cut k) (h.weight (k, y)) l = 0
    rcases hm.2 with ⟨hc, hd⟩ | hs
    · rw [spread_eq_self (Or.inl (hz _ hc.symm hd.symm)) (h.cut_mem k), hz l h1 h2]
    · refine spread_face (h.cut_mem k) (hz l h1 h2) fun hl => ?_
      exact ((hs l (Starring.mem_centre.1 hl)).elim h1 h2).elim
  · rintro _ ⟨t, x, a, b, hm, hx, rfl⟩
    obtain ⟨i, hi, hmin, hab, hxi⟩ : ∃ i ∈ D.centre t, (∀ j ∈ D.centre t, x.1 i ≤ x.1 j) ∧
        ((a ≠ i ∧ b ≠ i) ∨ ∀ e, D.star t e = true → e = a ∨ e = b) ∧
        ∀ l, l ≠ a → l ≠ b → gather (D.centre t) i x.1 l = 0 := by
      by_cases hs : ∀ e, D.star t e = true → e = a ∨ e = b
      · obtain ⟨i, hi⟩ := h.1 t
        obtain ⟨i, hi, hm⟩ := (D.centre t).exists_min_image x.1 ⟨i, Starring.mem_centre.2 hi⟩
        refine ⟨i, hi, hm, Or.inr hs, fun l h1 h2 => gather_face (hx l h1 h2) fun hl => ?_⟩
        exact ((hs l (Starring.mem_centre.1 hl)).elim h1 h2).elim
      · push Not at hs
        obtain ⟨e, he, hea, heb⟩ := hs
        have hxe := hx e hea heb
        refine ⟨e, Starring.mem_centre.2 he, fun j _ => hxe.le.trans (x.2.1 j),
          Or.inl ⟨hea.symm, heb.symm⟩, fun l h1 h2 => ?_⟩
        simp [gather, hxe, hx l h1 h2]
    obtain ⟨⟨k, y⟩, rfl, rfl, hp, hy⟩ := h.exists_toBase hi x hmin
    obtain ⟨c, rfl⟩ := (h.labelEquiv k).surjective a
    obtain ⟨d, rfl⟩ := (h.labelEquiv k).surjective b
    refine ⟨Quot.mk _ (k, y), ⟨k, y, c, d, ?_, fun e h1 h2 => ?_, rfl⟩, by rw [hφ, hp]⟩
    · rw [(h.2.2.2 k).2.2.1, Bool.and_eq_true, decide_eq_true_iff]
      exact ⟨hm, hab⟩
    · exact (hy e).trans (hxi _ (fun h' => h1 ((h.labelEquiv k).injective h'))
        fun h' => h2 ((h.labelEquiv k).injective h'))

end MarkedGluing

end FurtherTheory

end
