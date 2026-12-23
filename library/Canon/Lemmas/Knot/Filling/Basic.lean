/-
Fillings of polygonal links: branched sheets in the upper half space over the plane.
-/
import Canon.Lemmas.PLAlexander.Move
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Fillings of polygonal links

A point `(w, p)` of `ℂ × ℂ` is seen as the point of `ℝ³` over `w` at the height `re p`, with a
fourth coordinate `im p`.  A filling of a set of oriented segments is a compact surface in
`im p ≥ 0`, bounded by the segments, which is a branched sheet over the plane lying on the left
of each segment.  The part of a complex curve in the ball is of this kind.

* `Knot.Filling.SheetAt`, `Knot.Filling.BranchAt`, `Knot.Filling.GermAt`: the local models.
* `Knot.Filling.IsFilling`: fillings.
* `Knot.Filling.RightClear`: near a segment, the points of a filling on the right of it and
  behind lie below, those in front lie above.
* `Knot.Filling.IsFilling.subdivide`: segments may be subdivided.
-/

open Topology PolyLink Filter

noncomputable section

namespace Knot.Filling

/-- The projection to the horizontal plane. -/
def proj (X : R3) : ℂ := ⟨X 0, X 1⟩

/-- The boundary point over a point of `ℝ³`. -/
def lift (X : R3) : ℂ × ℂ := (proj X, (X 2 : ℂ))

/-- The point of `ℝ³` under a point of `ℂ × ℂ`. -/
def drop (x : ℂ × ℂ) : R3 := !₂[x.1.re, x.1.im, x.2.re]

@[simp] theorem drop_zero (x : ℂ × ℂ) : drop x 0 = x.1.re := by simp [drop]

@[simp] theorem drop_one (x : ℂ × ℂ) : drop x 1 = x.1.im := by simp [drop]

@[simp] theorem drop_two (x : ℂ × ℂ) : drop x 2 = x.2.re := by simp [drop]

@[simp] theorem drop_lift (X : R3) : drop (lift X) = X := ext3 (by simp [lift, proj])
  (by simp [lift, proj]) (by simp [lift])

@[simp] theorem lift_snd_im (X : R3) : (lift X).2.im = 0 := by simp [lift]

@[simp] theorem lift_snd_re (X : R3) : (lift X).2.re = X 2 := by simp [lift]

theorem lift_drop {x : ℂ × ℂ} (h : x.2.im = 0) : lift (drop x) = x := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [lift, proj, h]

theorem continuous_proj : Continuous proj := by
  have e : proj = fun X : R3 => Complex.equivRealProdCLM.symm (X 0, X 1) := by
    funext X
    apply Complex.ext <;> simp [proj]
  rw [e]
  fun_prop

theorem continuous_lift : Continuous lift := by
  unfold lift
  have := continuous_proj
  fun_prop

theorem continuous_drop : Continuous drop := by
  unfold drop
  fun_prop

/-- The closed half plane on the left of the projection of the segment from `A` to `B`. -/
def leftHalf (A B : R3) : Set ℂ := {w | 0 ≤ area2 A B (drop (w, 0))}

theorem area2_drop (A B : R3) (x : ℂ × ℂ) : area2 A B (drop x) = area2 A B (drop (x.1, 0)) := by
  simp [area2]

/-- How far a point lies in front of `P` in the horizontal direction from `A` to `B`. -/
def along (A B P X : R3) : ℝ := (B 0 - A 0) * (X 0 - P 0) + (B 1 - A 1) * (X 1 - P 1)

/-- Near `x` the set `S` is the graph of a continuous function on a part `H` of the plane. -/
def SheetAt (S : Set (ℂ × ℂ)) (x : ℂ × ℂ) (H : Set ℂ) : Prop :=
  ∃ σ : ℂ → ℂ, ∃ U ∈ 𝓝 x.1, ∃ N ∈ 𝓝 x.2, ContinuousOn σ (U ∩ H) ∧ σ x.1 = x.2 ∧
    ∀ w ∈ U, ∀ p ∈ N, ((w, p) ∈ S ↔ w ∈ H ∧ p = σ w)

/-- Near `x` the set `S` is a double sheet over small circles, and the difference of its two
points turns from the upper to the lower half plane through the left one. -/
def BranchAt (S : Set (ℂ × ℂ)) (x : ℂ × ℂ) : Prop :=
  ∃ N ∈ 𝓝 x, (∀ p, (x.1, p) ∈ S → (x.1, p) ∈ N → p = x.2) ∧
    ∀ ε > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) ε, ∃ (φ : ℝ) (P : ℝ → ℂ), Continuous P ∧
      (∀ θ, P (θ + 4 * Real.pi) = P θ) ∧
      (∀ θ, P θ ≠ P (θ + 2 * Real.pi) ∧ dist (P θ) x.2 < ε ∧
        ∀ p, ((x.1 + ρ * Complex.exp (θ * Complex.I), p) ∈ S ∧
            (x.1 + ρ * Complex.exp (θ * Complex.I), p) ∈ N) ↔
          p = P θ ∨ p = P (θ + 2 * Real.pi)) ∧
      (∀ θ ∈ Set.Icc φ (φ + 2 * Real.pi), (P θ - P (θ + 2 * Real.pi)).re ≤ 0) ∧
      (P φ - P (φ + 2 * Real.pi)).re = 0 ∧ 0 < (P φ - P (φ + 2 * Real.pi)).im

/-- The union of a set of segments. -/
def carrier (E : Set (R3 × R3)) : Set R3 := ⋃ e ∈ E, segment ℝ e.1 e.2

theorem mem_carrier {E : Set (R3 × R3)} {X : R3} :
    X ∈ carrier E ↔ ∃ e ∈ E, X ∈ segment ℝ e.1 e.2 := by simp [carrier]

theorem isCompact_carrier {E : Set (R3 × R3)} (hE : E.Finite) : IsCompact (carrier E) :=
  hE.isCompact_biUnion fun e _ => by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)

/-- The segments that end or begin at `v` rise. -/
def Rises (E : Set (R3 × R3)) (v : R3) : Prop :=
  ∀ e ∈ E, (e.1 = v ∨ e.2 = v) → e.1 2 < e.2 2

/-- Near the vertex `v` two points of `S` over one point of the plane lie on different sides of
the height of `v`, and this only happens at a vertex between rising segments. -/
def GermAt (S : Set (ℂ × ℂ)) (E : Set (R3 × R3)) (v : R3) : Prop :=
  ∃ N ∈ 𝓝 (lift v), ∀ w p p', (w, p) ∈ S → (w, p) ∈ N → (w, p') ∈ S → (w, p') ∈ N → p ≠ p' →
    (p.re - v 2) * (p'.re - v 2) < 0 ∧ Rises E v

/-- A compact surface in `im p ≥ 0` bounded by the segments of `E`, which is a branched sheet
over the plane, on the left of the segments. -/
structure IsFilling (E : Set (R3 × R3)) (S : Set (ℂ × ℂ)) : Prop where
  /-- There are finitely many segments. -/
  finite : E.Finite
  /-- The surface is compact. -/
  isCompact : IsCompact S
  /-- The surface lies in the upper half space. -/
  im_nonneg : ∀ x ∈ S, 0 ≤ x.2.im
  /-- The boundary is the union of the segments. -/
  boundary : {x ∈ S | x.2.im = 0} = lift '' carrier E
  /-- The inner points are sheet points or branch points. -/
  inner : ∀ x ∈ S, 0 < x.2.im → SheetAt S x Set.univ ∨ BranchAt S x
  /-- There are finitely many inner points that are not sheet points. -/
  finite_branch : {x ∈ S | 0 < x.2.im ∧ ¬SheetAt S x Set.univ}.Finite
  /-- Along the segments the surface is a sheet on the left. -/
  edge : ∀ e ∈ E, ∀ X ∈ openSegment ℝ e.1 e.2, SheetAt S (lift X) (leftHalf e.1 e.2)
  /-- The vertices. -/
  germ : ∀ e ∈ E, ∀ v, (v = e.1 ∨ v = e.2) → GermAt S E v

/-- Near `X` the points of `S` on the right of the segment from `A` to `B`, or behind and slightly
to the left, lie below `X`. -/
def LowAt (δ : ℝ) (S : Set (ℂ × ℂ)) (A B X : R3) : Prop :=
  ∀ᶠ x in 𝓝 (lift X), x ∈ S → area2 A B (drop x) < δ * max 0 (-along A B X (drop x)) →
    x.2.re < X 2

/-- Near `X` the points of `S` on the right of the segment from `A` to `B`, or in front and
slightly to the left, lie above `X`. -/
def HighAt (δ : ℝ) (S : Set (ℂ × ℂ)) (A B X : R3) : Prop :=
  ∀ᶠ x in 𝓝 (lift X), x ∈ S → area2 A B (drop x) < δ * max 0 (along A B X (drop x)) →
    X 2 < x.2.re

/-- The points of `S` near the segment from `A` to `B`, on the right or nearly so, are below
towards `A` and above towards `B`. -/
def RightClear (δ : ℝ) (S : Set (ℂ × ℂ)) (A B : R3) : Prop :=
  ∀ X ∈ segment ℝ A B, (X ≠ B → LowAt δ S A B X) ∧ (X ≠ A → HighAt δ S A B X)

/-- A point of a boundary segment belongs to the surface. -/
theorem IsFilling.lift_mem {E : Set (R3 × R3)} {S : Set (ℂ × ℂ)} (h : IsFilling E S) {X : R3}
    (hX : X ∈ carrier E) : lift X ∈ S :=
  (h.boundary.ge ⟨X, hX, rfl⟩).1

/-- A point of the surface with `im p = 0` lies over the segments. -/
theorem IsFilling.drop_mem {E : Set (R3 × R3)} {S : Set (ℂ × ℂ)} (h : IsFilling E S) {x : ℂ × ℂ}
    (hx : x ∈ S) (h0 : x.2.im = 0) : drop x ∈ carrier E := by
  obtain ⟨X, hX, rfl⟩ := h.boundary.le ⟨hx, h0⟩
  rwa [drop_lift]

/-- A sheet has one point over each point of the plane. -/
theorem SheetAt.exists_injective {S : Set (ℂ × ℂ)} {x : ℂ × ℂ} {H : Set ℂ} (h : SheetAt S x H) :
    ∃ N ∈ 𝓝 x, ∀ w p p', (w, p) ∈ S → (w, p) ∈ N → (w, p') ∈ S → (w, p') ∈ N → p = p' := by
  obtain ⟨σ, U, hU, N, hN, -, -, hS⟩ := h
  refine ⟨U ×ˢ N, prod_mem_nhds hU hN, fun w p p' hp hpN hp' hpN' => ?_⟩
  rw [((hS w hpN.1 p hpN.2).1 hp).2, ((hS w hpN'.1 p' hpN'.2).1 hp').2]

/-- The interior of a part of a segment lies in the interior of the segment. -/
theorem mem_openSegment_of_part {A B X : R3} {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) (hr : r ≤ 1)
    (hX : X ∈ openSegment ℝ (A + s • (B - A)) (A + r • (B - A))) : X ∈ openSegment ℝ A B := by
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_openSegment_iff.1 hX
  refine mem_openSegment_iff.2 ⟨s + t * (r - s), by nlinarith, ?_, by module⟩
  nlinarith [mul_lt_mul_of_pos_right ht1 (sub_pos.2 hsr)]

/-- **Subdivision.**  A filling of segments fills every subdivision of them. -/
theorem IsFilling.subdivide {E E' : Set (R3 × R3)} {S : Set (ℂ × ℂ)} (h : IsFilling E S)
    (hfin : E'.Finite) (hcar : carrier E' = carrier E)
    (hpart : ∀ e' ∈ E', ∃ e ∈ E, ∃ s r : ℝ, 0 ≤ s ∧ s < r ∧ r ≤ 1 ∧
      e'.1 = e.1 + s • (e.2 - e.1) ∧ e'.2 = e.1 + r • (e.2 - e.1)) :
    IsFilling E' S := by
  refine ⟨hfin, h.isCompact, h.im_nonneg, hcar ▸ h.boundary, h.inner, h.finite_branch,
    fun e' he' X hX => ?_, fun e' he' v hv => ?_⟩
  · obtain ⟨e, he, s, r, hs, hsr, hr, h1, h2⟩ := hpart e' he'
    rw [h1, h2] at hX
    have hH : leftHalf e'.1 e'.2 = leftHalf e.1 e.2 := by
      ext w
      have hd : 0 < r - s := sub_pos.2 hsr
      have e0 : area2 e'.1 e'.2 (drop (w, 0)) = (r - s) * area2 e.1 e.2 (drop (w, 0)) := by
        simp [h1, h2, area2]
        ring
      simp only [leftHalf, Set.mem_ofPred_eq, e0]
      constructor <;> intro h0 <;> nlinarith
    rw [hH]
    exact h.edge e he X (mem_openSegment_of_part hs hsr hr hX)
  by_cases hopen : ∃ e ∈ E, v ∈ openSegment ℝ e.1 e.2
  · obtain ⟨e, he, hve⟩ := hopen
    obtain ⟨N, hN, hinj⟩ := (h.edge e he v hve).exists_injective
    exact ⟨N, hN, fun w p p' hp hpN hp' hpN' hne => absurd (hinj w p p' hp hpN hp' hpN') hne⟩
  -- every segment with the end `v` is a part of an old one with the same end
  have hend : ∀ d ∈ E', (d.1 = v ∨ d.2 = v) → ∃ e ∈ E, (e.1 = v ∨ e.2 = v) ∧
      (e.1 2 < e.2 2 → d.1 2 < d.2 2) := fun d hd hdv => by
    obtain ⟨e, he, s, r, hs, hsr, hr, h1, h2⟩ := hpart d hd
    refine ⟨e, he, ?_, fun hlt => ?_⟩
    · rcases hdv with hd1 | hd2
      · rcases hs.eq_or_lt with rfl | hs0
        · exact Or.inl (by rw [← hd1, h1]; simp)
        · exact (hopen ⟨e, he, mem_openSegment_iff.2
            ⟨s, hs0, hsr.trans_le hr, hd1 ▸ h1⟩⟩).elim
      · rcases hr.eq_or_lt with rfl | hr1
        · exact Or.inr (by rw [← hd2, h2]; simp)
        · exact (hopen ⟨e, he, mem_openSegment_iff.2
            ⟨r, hs.trans_lt hsr, hr1, hd2 ▸ h2⟩⟩).elim
    · simp only [h1, h2, lineMap_apply']
      nlinarith
  obtain ⟨e, he, hev, -⟩ := hend e' he' (hv.imp Eq.symm Eq.symm)
  obtain ⟨N, hN, hgerm⟩ := h.germ e he v (hev.imp Eq.symm Eq.symm)
  refine ⟨N, hN, fun w p p' hp hpN hp' hpN' hne => ?_⟩
  obtain ⟨h1, h2⟩ := hgerm w p p' hp hpN hp' hpN' hne
  exact ⟨h1, fun d hd hdv => by
    obtain ⟨e₂, he₂, hev₂, himp⟩ := hend d hd hdv
    exact himp (h2 e₂ he₂ hev₂)⟩

/-- A part of a clear segment is clear. -/
theorem RightClear.part {δ : ℝ} {S : Set (ℂ × ℂ)} {A B : R3} (h : RightClear δ S A B) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) (hr : r ≤ 1) :
    RightClear δ S (A + s • (B - A)) (A + r • (B - A)) := by
  intro X hX
  have hd : 0 < r - s := sub_pos.2 hsr
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff.1 hX
  have hXmem : A + s • (B - A) + t • (A + r • (B - A) - (A + s • (B - A))) ∈ segment ℝ A B :=
    mem_segment_iff.2 ⟨s + t * (r - s), by nlinarith, by nlinarith, by module⟩
  set X := A + s • (B - A) + t • (A + r • (B - A) - (A + s • (B - A))) with hXdef
  have e1 : ∀ Y, area2 (A + s • (B - A)) (A + r • (B - A)) Y = (r - s) * area2 A B Y := fun Y => by
    simp [area2]; ring
  have e2 : ∀ Y, along (A + s • (B - A)) (A + r • (B - A)) X Y = (r - s) * along A B X Y :=
    fun Y => by simp [along]; ring
  have key : ∀ a b : ℝ, (r - s) * a < δ * max 0 ((r - s) * b) → a < δ * max 0 b := fun a b hab => by
    rw [← mul_zero (r - s), ← mul_max_of_nonneg _ _ hd.le] at hab
    exact (mul_lt_mul_iff_right₀ hd).1 (by linarith)
  constructor
  · intro hne
    have hXB : X ≠ B := fun hXB => hne <| by
      by_cases hAB : A = B
      · subst hAB
        simp [hXdef]
      · have e : (s + t * (r - s) - 1) • (B - A) = 0 := by
          have : X - B = (s + t * (r - s) - 1) • (B - A) := by rw [hXdef]; module
          rw [← this, hXB, sub_self]
        have h1 : s + t * (r - s) = 1 := by
          rcases smul_eq_zero.1 e with h1 | h1
          · linarith
          · exact absurd (sub_eq_zero.1 h1).symm hAB
        obtain rfl : r = 1 := by nlinarith
        rw [hXB]
        module
    filter_upwards [(h X hXmem).1 hXB] with x hx hxS hlt
    rw [e1, e2, ← mul_neg] at hlt
    exact hx hxS (key _ _ hlt)
  · intro hne
    have hXA : X ≠ A := fun hXA => hne <| by
      by_cases hAB : A = B
      · subst hAB
        simp [hXdef]
      · have e : (s + t * (r - s)) • (B - A) = 0 := by
          have : X - A = (s + t * (r - s)) • (B - A) := by rw [hXdef]; module
          rw [← this, hXA, sub_self]
        have h1 : s + t * (r - s) = 0 := by
          rcases smul_eq_zero.1 e with h1 | h1
          · exact h1
          · exact absurd (sub_eq_zero.1 h1).symm hAB
        obtain rfl : s = 0 := by nlinarith
        rw [hXA]
        module
    filter_upwards [(h X hXmem).2 hXA] with x hx hxS hlt
    rw [e1, e2] at hlt
    exact hx hxS (key _ _ hlt)

end Knot.Filling
