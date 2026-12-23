/-
The ends of positive arcs over a bounding web, read off the coloured web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleLevels
import Canon.Lemmas.LinkPoly.FoamEvaluation.LadderOrientation
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamColouring

/-!
# Crossings of positive arcs with a plane

At a vertex of a coloured bounding web where a segment with both of two pigments parts into one
with either, a slab foam has an upright binding, and the sense in which the three segments are met
in the plane says whether it is positive.  Positive arcs go up through the vertices where segments
split and down through those where they merge.

* `GlFoam.PlaneWeb.upCrossings`, `GlFoam.PlaneWeb.downCrossings`: these vertices.
* `GlFoam.SlabFoam.endsAt_startsAt_top`,
  `GlFoam.SlabFoam.startsAt_endsAt_bottom`: the ends of the arcs.
-/

namespace GlFoam

open Triangulation

namespace PlaneWeb

variable (Γ : PlaneWeb) {N : ℕ}

/-- The points at which a segment `x` arrives and two leave, with the pigments `i` and `j`, that
are met counterclockwise in this order if `h` is true and clockwise otherwise; `a` and `b` say
which end of a segment is the first. -/
def crossings (a b : Fin Γ.numEdges → ℝ × ℝ) (h : Bool) (γ : Fin Γ.numEdges → Finset (Fin N))
    (i j : Fin N) : Set (ℝ × ℝ) :=
  {p | ∃ x y w, b x = p ∧ a y = p ∧ a w = p ∧ i ∈ γ y ∧ j ∈ γ w ∧
    if h then TurnsLeft (a x - p) (b y - p) (b w - p) else TurnsLeft (a x - p) (b w - p) (b y - p)}

/-- The vertices through which positive arcs of `i` and `j` go up: splits. -/
def upCrossings (γ : Fin Γ.numEdges → Finset (Fin N)) (i j : Fin N) : Set (ℝ × ℝ) :=
  Γ.crossings Γ.tail Γ.head false γ i j

/-- The vertices through which positive arcs of `i` and `j` go down: merges. -/
def downCrossings (γ : Fin Γ.numEdges → Finset (Fin N)) (i j : Fin N) : Set (ℝ × ℝ) :=
  Γ.crossings Γ.head Γ.tail true γ i j

end PlaneWeb

/-- A vector met twice is not part of an order. -/
theorem not_turnsLeft_self (u v : ℝ × ℝ) : ¬ TurnsLeft u v v :=
  fun h => h.not_swap h

/-- In a collar the sides along the upright edge over a point are one for each segment there. -/
theorem exists_upright_sides {F : Foam ((ℝ × ℝ) × ℝ)} {Γ : PlaneWeb}
    {a b : Fin Γ.numEdges → ℝ × ℝ}
    (hab : ∀ e, (a e = Γ.tail e ∧ b e = Γ.head e) ∨ (a e = Γ.head e ∧ b e = Γ.tail e)) {z z' : ℝ}
    (hz : z ≠ z') (fan : Fin Γ.numEdges × Fin 4 → Fin F.numTriangles)
    (r : Fin Γ.numEdges → Fin 4 → Fin 3)
    (hr : ∀ e j k, F.vertex (fan (e, j)) (k + r e j) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (F.vertex t k).2 = z → t ∈ Set.range fan) (p : ℝ × ℝ) :
    ∃ σ : Γ.SegmentsAt p → F.Side,
      Function.Injective σ ∧
      (∀ s, edge F.vertex s = s((p, z), (p, z')) → ∃ e, s = σ e) ∧
      ∀ e, edge F.vertex (σ e) = s((p, z), (p, z')) ∧
        F.facet (σ e).1 = F.facet (fan (e.1, 0)) ∧
        F.vertex (σ e).1 ((σ e).2 + 2) = (Γ.segmentMiddle e.1, (z + z') / 2) ∧
        (b e.1 = p → tail F.vertex (σ e) = (p, z)) ∧
        (a e.1 = p → tail F.vertex (σ e) = (p, z')) := by
  classical
  have hne : ∀ e, a e ≠ b e := fun e => by
    rcases hab e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    exacts [Γ.tail_ne_head e, (Γ.tail_ne_head e).symm]
  have hmid : ∀ e, (1 / 2 : ℝ) • (a e + b e) = Γ.segmentMiddle e := fun e => by
    rcases hab e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂, PlaneWeb.segmentMiddle]
    rw [add_comm]
  have hab' : ∀ e, s(a e, b e) = s(Γ.tail e, Γ.head e) := fun e => by
    rcases hab e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    exact Sym2.eq_swap
  have hat : ∀ e : Γ.SegmentsAt p, a e.1 = p ∨ b e.1 = p := fun e => by
    rcases hab e.1 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;>
      [exact e.2; exact e.2.symm]
  let σ : Γ.SegmentsAt p → F.Side := fun e =>
    if a e.1 = p then (fan (e.1, 3), r e.1 3) else (fan (e.1, 1), r e.1 1)
  have hσ₃ : ∀ e : Γ.SegmentsAt p, a e.1 = p → σ e = (fan (e.1, 3), r e.1 3) :=
    fun e he => if_pos he
  have hσ₁ : ∀ e : Γ.SegmentsAt p, b e.1 = p → σ e = (fan (e.1, 1), r e.1 1) :=
    fun e he => if_neg fun h => hne e.1 (h.trans he.symm)
  have h0 : ∀ e j, F.vertex (fan (e, j)) (r e j) = collarFan (a e) (b e) z z' j 0 := fun e j => by
    simpa using hr e j 0
  have h1 : ∀ e j, F.vertex (fan (e, j)) (r e j + 1) = collarFan (a e) (b e) z z' j 1 :=
    fun e j => by rw [add_comm]; exact hr e j 1
  have h2 : ∀ e j, F.vertex (fan (e, j)) (r e j + 2) = collarFan (a e) (b e) z z' j 2 :=
    fun e j => by rw [add_comm]; exact hr e j 2
  have hedge : ∀ e : Γ.SegmentsAt p, edge F.vertex (σ e) = s((p, z), (p, z')) := fun e => by
    rcases hat e with he | he
    · rw [hσ₃ e he, edge, tail, head, h0, h1]
      simp [collarFan, he, Sym2.eq_swap]
    · rw [hσ₁ e he, edge, tail, head, h0, h1]
      simp [collarFan, he]
  have hapex : ∀ e : Γ.SegmentsAt p,
      F.vertex (σ e).1 ((σ e).2 + 2) = (Γ.segmentMiddle e.1, (z + z') / 2) := fun e => by
    rcases hat e with he | he
    · rw [hσ₃ e he, h2, ← hmid]; rfl
    · rw [hσ₁ e he, h2, ← hmid]; rfl
  refine ⟨σ, fun e e' he => Subtype.ext (Γ.segmentMiddle_injective ?_),
    fun s hs => ?_, fun e => ⟨hedge e, ?_, hapex e, fun he => ?_, fun he => ?_⟩⟩
  · have := (hapex e).symm.trans ((congrArg (fun s => F.vertex s.1 (s.2 + 2)) he).trans (hapex e'))
    exact congrArg Prod.fst this
  · obtain ⟨t, k⟩ := s
    obtain ⟨l, hl⟩ : ∃ l, (F.vertex t l).2 = z := by
      rcases Sym2.eq_iff.1 hs with ⟨e, -⟩ | ⟨-, e⟩
      exacts [⟨_, congrArg Prod.snd e⟩, ⟨_, congrArg Prod.snd e⟩]
    obtain ⟨⟨e, j⟩, rfl⟩ := hcover t l hl
    obtain ⟨m, rfl⟩ : ∃ m, k = m + r e j := ⟨k - r e j, by omega⟩
    have hm : (z + z') / 2 ≠ z := fun h => hz (by linarith)
    have hm' : (z + z') / 2 ≠ z' := fun h => hz (by linarith)
    have hs' : s(collarFan (a e) (b e) z z' j m, collarFan (a e) (b e) z z' j (m + 1)) =
        s((p, z), (p, z')) := by
      rw [← hr, ← hr, ← hs, edge, tail, head, add_right_comm]
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    all_goals simp [collarFan, hz, hz.symm, hm, hm'] at hs'
    · have hp : Γ.tail e = p ∨ Γ.head e = p := by
        rcases hab e with ⟨-, hb⟩ | ⟨-, hb⟩ <;> rw [hb] at hs'
        exacts [Or.inr hs', Or.inl hs']
      exact ⟨⟨e, hp⟩, by rw [hσ₁ ⟨e, hp⟩ hs', zero_add]⟩
    · have hp : Γ.tail e = p ∨ Γ.head e = p := by
        rcases hab e with ⟨hb, -⟩ | ⟨hb, -⟩ <;> rw [hb] at hs'
        exacts [Or.inl hs', Or.inr hs']
      exact ⟨⟨e, hp⟩, by rw [hσ₃ ⟨e, hp⟩ hs', zero_add]⟩
  · rcases hat e with he | he
    · rw [hσ₃ e he]
      exact facet_collar_side hab' hz fan r hr hcover e.1 _ 3 (Or.inr ⟨rfl, rfl⟩)
    · rw [hσ₁ e he]
      exact facet_collar_side hab' hz fan r hr hcover e.1 _ 1 (Or.inl ⟨rfl, rfl⟩)
  · rw [hσ₁ e he, tail, h0]; exact Prod.ext he rfl
  · rw [hσ₃ e he, tail, h0]; exact Prod.ext he rfl

namespace SlabFoam

variable {Γ₀ Γ₁ : PlaneWeb} {N : ℕ} (W : SlabFoam Γ₀ Γ₁) (c : Colouring N W.toFoam)
  {i j : Fin N}

/-- An upright edge in a plane with one side for each segment at its point, each read from `a` to
`b`, carries a positive side with its tail at the height `z₁` exactly over a crossing. -/
theorem exists_positiveSide_upright_iff {Γ : PlaneWeb} {p : ℝ × ℝ} {a b : Fin Γ.numEdges → ℝ × ℝ}
    (hab : ∀ e, (a e = Γ.tail e ∧ b e = Γ.head e) ∨ (a e = Γ.head e ∧ b e = Γ.tail e))
    {z₁ z₂ zm : ℝ} (hz : z₁ ≠ z₂) (hplane : (z₁ = 0 ∨ z₁ = 1) ∨ (z₂ = 0 ∨ z₂ = 1))
    {E : Sym2 ((ℝ × ℝ) × ℝ)} (hE : s((p, z₁), (p, z₂)) = E)
    {σ : Γ.SegmentsAt p → W.toFoam.Side} (hσ : Function.Injective σ)
    (hall : ∀ s, edge W.vertex s = E → ∃ e, s = σ e)
    (hedge : ∀ e, edge W.vertex (σ e) = E)
    (hapex : ∀ e, W.vertex (σ e).1 ((σ e).2 + 2) = (Γ.segmentMiddle e.1, zm))
    (hσb : ∀ e, b e.1 = p → tail W.vertex (σ e) = (p, z₁))
    (hσa : ∀ e, a e.1 = p → tail W.vertex (σ e) = (p, z₂))
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hpig : ∀ e, c.pigments (σ e).1 = γ e.1)
    {h₀ : Bool} (hh₀ : h₀ = if z₂ < z₁ then false else true) :
    (∃ x : c.PositiveSides i j, tail W.vertex x.1 = (p, z₁) ∧ edge W.vertex x.1 = E) ↔
      p ∈ Γ.crossings a b h₀ γ i j := by
  subst hh₀
  have hne : ∀ e, a e ≠ b e := fun e => by
    rcases hab e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    exacts [Γ.tail_ne_head e, (Γ.tail_ne_head e).symm]
  have hat : ∀ e : Γ.SegmentsAt p, a e.1 = p ∨ b e.1 = p := fun e => by
    rcases hab e.1 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> [exact e.2; exact e.2.symm]
  have hmem : ∀ e : W.toFoam.Side, edge W.vertex e = E →
      ∃ v ∈ edge W.vertex e, v.2 = 0 ∨ v.2 = 1 := fun e he => by
    rcases hplane with hp | hp
    · exact ⟨(p, z₁), by rw [he, ← hE]; exact Sym2.mem_mk_left _ _, hp⟩
    · exact ⟨(p, z₂), by rw [he, ← hE]; exact Sym2.mem_mk_right _ _, hp⟩
  -- the right hand at the thick side over `x`, read in the plane
  have order : ∀ x y w : Γ.SegmentsAt p, b x.1 = p → a y.1 = p → a w.1 = p →
      RightHandOrder (tail W.vertex (σ x) - head W.vertex (σ x))
        (W.vertex (σ x).1 ((σ x).2 + 2) - head W.vertex (σ x))
        (W.vertex (σ y).1 ((σ y).2 + 2) - head W.vertex (σ x))
        (W.vertex (σ w).1 ((σ w).2 + 2) - head W.vertex (σ x)) →
      if z₂ < z₁ then TurnsLeft (a x.1 - p) (b y.1 - p) (b w.1 - p)
        else TurnsLeft (a x.1 - p) (b w.1 - p) (b y.1 - p) := by
    intro x y w hx hy hw ho
    have hh : head W.vertex (σ x) = (p, z₂) := by
      rcases Sym2.eq_iff.1 ((hedge x).trans hE.symm) with ⟨-, h₂⟩ | ⟨h₁, -⟩
      · exact h₂
      · exact absurd (congrArg Prod.snd ((hσb x hx).symm.trans h₁)) hz
    have hm : ∀ e : Fin Γ.numEdges, Γ.segmentMiddle e = (1 / 2 : ℝ) • (a e + b e) := fun e => by
      rcases hab e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂, PlaneWeb.segmentMiddle]
      rw [add_comm]
    rw [hσb x hx, hh, hapex, hapex, hapex] at ho
    simp only [Prod.mk_sub_mk, sub_self] at ho
    rw [Prod.zero_eq_mk, rightHandOrder_upright (sub_ne_zero.2 hz)] at ho
    have hv : ∀ (e : Fin Γ.numEdges) (q : ℝ × ℝ),
        (b e = p ∧ a e = q) ∨ (a e = p ∧ b e = q) →
        Γ.segmentMiddle e - p = (1 / 2 : ℝ) • (q - p) := by
      rintro e q (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> rw [hm, h₁, h₂] <;> module
    rw [hv x.1 _ (Or.inl ⟨hx, rfl⟩), hv y.1 _ (Or.inr ⟨hy, rfl⟩),
      hv w.1 _ (Or.inr ⟨hw, rfl⟩)] at ho
    simpa only [turnsLeft_smul (by norm_num : (0 : ℝ) < 1 / 2), sub_pos] using ho
  constructor
  · rintro ⟨⟨s, hs, hpos⟩, ht, he⟩
    have e₁ := Foam.edge_prev hs.1.1
    have e₂ := (Foam.edge_prev (Foam.isBinding_prev hs.1.1)).trans e₁
    obtain ⟨x, rfl⟩ := hall s he
    obtain ⟨y, hy⟩ := hall _ (e₁.trans he)
    obtain ⟨w, hw⟩ := hall _ (e₂.trans he)
    have hx : b x.1 = p := (hat x).resolve_left fun hx =>
      hz (congrArg Prod.snd (ht.symm.trans (hσa x hx)))
    obtain ⟨-, hy', hw'⟩ := hs.1
    rw [hy, hσb x hx] at hy'
    rw [hw, hσb x hx] at hw'
    have hya : a y.1 = p := (hat y).resolve_right fun h' => hy' (hσb y h')
    have hwa : a w.1 = p := (hat w).resolve_right fun h' => hw' (hσb w h')
    have ho := W.rightHand _ hs.1 (hmem _ he)
    rw [hw, hy] at ho
    have ho' := order x y w hx hya hwa ho
    unfold Colouring.IsPositiveSide at hpos
    rw [hw, hy, hpig, hpig] at hpos
    refine ⟨x.1, w.1, y.1, hx, hwa, hya, hpos.2, hpos.1, ?_⟩
    by_cases hlt : z₂ < z₁ <;> simpa [hlt] using ho'
  · rintro ⟨x₀, y₀, w₀, hx, hy, hw, hi, hj, hturn⟩
    have mem : ∀ e, (a e = p ∨ b e = p) → Γ.tail e = p ∨ Γ.head e = p := fun e he => by
      rcases hab e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at he <;> [exact he; exact he.symm]
    let x : Γ.SegmentsAt p := ⟨x₀, mem _ (Or.inr hx)⟩
    let y : Γ.SegmentsAt p := ⟨y₀, mem _ (Or.inl hy)⟩
    let w : Γ.SegmentsAt p := ⟨w₀, mem _ (Or.inl hw)⟩
    have hxy : σ x ≠ σ y := hσ.ne fun e => hne x₀
      ((congrArg a (congrArg Subtype.val e)).trans (hy.trans hx.symm))
    have hxw : σ x ≠ σ w := hσ.ne fun e => hne x₀
      ((congrArg a (congrArg Subtype.val e)).trans (hw.trans hx.symm))
    have hyw : σ y ≠ σ w := hσ.ne fun e => by
      obtain rfl : y₀ = w₀ := congrArg Subtype.val e
      split_ifs at hturn <;> exact not_turnsLeft_self _ _ hturn
    have hset : sidesAlong W.vertex (σ x) = {σ x, σ y, σ w} := by
      refine (Finset.eq_of_subset_of_card_le (fun s hs => ?_) ?_).symm
      · refine Foam.mem_sidesAlong.2 ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> exact (hedge _).trans (hedge x).symm
      · rw [Finset.card_eq_three.2 ⟨_, _, _, hxy, hxw, hyw, rfl⟩]
        exact W.sides_le _
    have hb : IsBinding W.vertex (σ x) := by
      rw [IsBinding, hset, Finset.card_eq_three.2 ⟨_, _, _, hxy, hxw, hyw, rfl⟩]
    obtain ⟨s, ⟨hs, hse⟩, -⟩ := Foam.existsUnique_thick hb
    have hall' : ∀ {t}, edge W.vertex t = edge W.vertex (σ x) →
        t = σ x ∨ t = σ y ∨ t = σ w := fun {t} ht => by
      simpa [hset] using (Foam.mem_sidesAlong.2 ht : t ∈ sidesAlong W.vertex (σ x))
    obtain ⟨n₁, n₂, n₃, -⟩ := Foam.sidesAlong_of_binding hs.1
    have e₁ := (Foam.edge_prev hs.1).trans hse
    have e₂ := (Foam.edge_prev (Foam.isBinding_prev hs.1)).trans e₁
    obtain rfl : s = σ x := by
      by_contra hsx
      have hta : tail W.vertex s = (p, z₂) := by
        rcases (hall' hse).resolve_left hsx with h' | h' <;> rw [h']
        exacts [hσa y hy, hσa w hw]
      have only : ∀ {t}, edge W.vertex t = edge W.vertex (σ x) →
          tail W.vertex t ≠ tail W.vertex s → t = σ x := fun {t} ht hne' => by
        rcases hall' ht with h' | h' | h' <;> rw [h'] at hne' ⊢
        exacts [absurd ((hσa y hy).trans hta.symm) hne', absurd ((hσa w hw).trans hta.symm) hne']
      exact n₃ ((only e₂ hs.2.2).trans (only e₁ hs.2.1).symm)
    have hord : (W.prev (σ x) = σ y ∧ W.prev (W.prev (σ x)) = σ w) ∨
        (W.prev (σ x) = σ w ∧ W.prev (W.prev (σ x)) = σ y) := by
      have k₁ := (hall' e₁).resolve_left n₁
      have k₂ := (hall' e₂).resolve_left n₂
      rcases k₁ with k₁ | k₁ <;> rcases k₂ with k₂ | k₂
      exacts [absurd (k₂.trans k₁.symm) n₃, Or.inl ⟨k₁, k₂⟩, Or.inr ⟨k₁, k₂⟩,
        absurd (k₂.trans k₁.symm) n₃]
    have ho := W.rightHand (σ x) hs (hmem _ (hedge x))
    refine ⟨⟨σ x, ⟨hs, ?_⟩, ?_⟩, hσb x hx, hedge x⟩
    · rcases hord with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₂, h₁, hpig, hpig]
      exacts [Or.inl ⟨hi, hj⟩, Or.inr ⟨hj, hi⟩]
    · unfold Colouring.IsPositiveSide
      rcases hord with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₂, h₁] at ho ⊢ <;> rw [hpig, hpig]
      · have ho' := order x y w hx hy hw ho
        refine absurd hturn ?_
        by_cases hlt : z₂ < z₁ <;> simp only [hlt, if_true, if_false, Bool.false_eq_true]
          at ho' ⊢ <;> exact ho'.not_swap
      · exact ⟨hj, hi⟩

/-- Over a bounding web the positive arcs with their tails there run through the crossings with
one sense of turning, those with their heads there through the crossings with the other. -/
theorem endsAt_startsAt_collar {Γ : PlaneWeb} {a b : Fin Γ.numEdges → ℝ × ℝ}
    (hab : ∀ e, (a e = Γ.tail e ∧ b e = Γ.head e) ∨ (a e = Γ.head e ∧ b e = Γ.tail e)) {z z' : ℝ}
    (hz : z ≠ z') (hplane : z = 0 ∨ z = 1)
    (fan : Fin Γ.numEdges × Fin 4 → Fin W.numTriangles)
    (hfan : ∀ e j, ∃ r, ∀ k, W.vertex (fan (e, j)) (k + r) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (W.vertex t k).2 = z → t ∈ Set.range fan)
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : ∀ e, c.pigments (fan (e, 0)) = γ e) {h' h'' : Bool}
    (hh' : h' = if z' < z then false else true) (hh'' : h'' = if z < z' then false else true) :
    c.endsAt i j z = Γ.crossings a b h' γ i j ∧
      c.startsAt i j z = Γ.crossings b a h'' γ i j := by
  choose r hr using hfan
  have one : ∀ p, ∀ s, IsBinding W.vertex s → (p, z) ∈ edge W.vertex s →
      edge W.vertex s = s((p, z), (p, z')) := fun p s hs hp => by
    obtain ⟨top, side, hstar⟩ :=
      exists_isCollarStar fan a b hab hz (fun e j => ⟨r e j, hr e j⟩) hcover p
    obtain ⟨w, hw⟩ := hp
    rw [hw, hstar.eq_tip_of_binding W.vertex_injective
      (fun e e' h => Γ.farEnd_injective (congrArg Prod.fst h))
      (fun e e' h => hz (by have := congrArg Prod.snd h; simp only at this; linarith)) hs hw]
  refine ⟨Set.ext fun p => ?_, Set.ext fun p => ?_⟩ <;>
    obtain ⟨σ, hσ, hall, hσe⟩ := exists_upright_sides hab hz fan r hr hcover p
  · rw [← W.exists_positiveSide_upright_iff c hab hz (Or.inl hplane) rfl hσ hall
      (fun e => (hσe e).1) (fun e => (hσe e).2.2.1) (fun e => (hσe e).2.2.2.1)
      (fun e => (hσe e).2.2.2.2) (fun e => (congrArg c.1 (hσe e).2.1).trans (hγ e.1)) hh']
    exact ⟨fun ⟨x, hx⟩ => ⟨x, hx, one p _ x.2.1.1.1 (hx ▸ Sym2.mem_mk_left _ _)⟩,
      fun ⟨x, hx, _⟩ => ⟨x, hx⟩⟩
  · rw [← W.exists_positiveSide_upright_iff c (fun e => (hab e).symm.imp And.symm And.symm)
      hz.symm (Or.inr hplane) Sym2.eq_swap hσ hall (fun e => (hσe e).1) (fun e => (hσe e).2.2.1)
      (fun e => (hσe e).2.2.2.2) (fun e => (hσe e).2.2.2.1)
      (fun e => (congrArg c.1 (hσe e).2.1).trans (hγ e.1)) hh'']
    refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, hx, he⟩ => ?_⟩
    · have he := one p _ x.2.1.1.1 (hx ▸ Sym2.mem_mk_right _ _)
      refine ⟨x, ?_, he⟩
      rcases Sym2.eq_iff.1 he with ⟨-, h₂⟩ | ⟨h₁, -⟩
      · exact absurd (congrArg Prod.snd (hx.symm.trans h₂)) hz
      · exact h₁
    · rcases Sym2.eq_iff.1 he with ⟨h₁, -⟩ | ⟨-, h₂⟩
      · exact absurd (congrArg Prod.snd (hx.symm.trans h₁)) hz.symm
      · exact ⟨x, h₂⟩

/-- Over the top web the positive arcs go up at the splits and down at the merges. -/
theorem endsAt_startsAt_top :
    c.endsAt i j 1 = Γ₁.upCrossings (W.topPigments c) i j ∧
      c.startsAt i j 1 = Γ₁.downCrossings (W.topPigments c) i j := by
  obtain ⟨ε, hε, fan, hfan, hcover⟩ := W.upper_collar
  refine W.endsAt_startsAt_collar c (z := 1) (z' := 1 - ε) (fun _ => Or.inl ⟨rfl, rfl⟩)
    (by linarith [hε.1]) (Or.inr rfl) fan (fun e j => (hfan e j).2) hcover (fun e => ?_)
    (by rw [if_pos (by linarith [hε.1])]) (by rw [if_neg (by linarith [hε.1])])
  obtain ⟨-, r, hr⟩ := hfan e 0
  have e₀ := hr 0
  have e₁ := hr 1
  rw [zero_add] at e₀
  rw [add_comm] at e₁
  obtain ⟨e', he'⟩ := W.exists_topSide.choose_spec.2.1 (fan (e, 0), r)
    (congrArg Prod.snd e₀) (congrArg Prod.snd e₁)
  obtain rfl : e' = e := Γ₁.eq_of_ends (by
    have h₁ := (W.topSide_spec e').1
    have h₂ := (W.topSide_spec e').2.1
    rw [show W.topSide e' = (fan (e, 0), r) from he'.symm] at h₁ h₂
    have h₁' := congrArg Prod.fst (h₁.symm.trans e₀)
    have h₂' := congrArg Prod.fst (h₂.symm.trans e₁)
    change Γ₁.tail e' = Γ₁.tail e at h₁'
    change Γ₁.head e' = Γ₁.head e at h₂'
    rw [h₁', h₂'])
  exact congrArg c.pigments (congrArg Prod.fst he')

/-- Over the bottom web the positive arcs go up at the splits and down at the merges. -/
theorem startsAt_endsAt_bottom :
    c.startsAt i j 0 = Γ₀.upCrossings (W.bottomPigments c) i j ∧
      c.endsAt i j 0 = Γ₀.downCrossings (W.bottomPigments c) i j := by
  obtain ⟨ε, hε, fan, hfan, hcover⟩ := W.lower_collar
  refine (W.endsAt_startsAt_collar c (z := 0) (z' := ε) (fun _ => Or.inr ⟨rfl, rfl⟩)
    (by linarith [hε.1]) (Or.inl rfl) fan (fun e j => (hfan e j).2) hcover (fun e => ?_)
    (by rw [if_neg (by linarith [hε.1])]) (by rw [if_pos (by linarith [hε.1])])).symm
  obtain ⟨-, r, hr⟩ := hfan e 0
  have e₀ := hr 0
  have e₁ := hr 1
  rw [zero_add] at e₀
  rw [add_comm] at e₁
  obtain ⟨e', he'⟩ := (exists_bottomSide W).choose_spec.2.1 (fan (e, 0), r)
    (congrArg Prod.snd e₀) (congrArg Prod.snd e₁)
  obtain rfl : e' = e := Γ₀.eq_of_ends (by
    have h₁ := (W.bottomSide_spec e').1
    have h₂ := (W.bottomSide_spec e').2.1
    rw [show W.bottomSide e' = (fan (e, 0), r) from he'.symm] at h₁ h₂
    have h₁' := congrArg Prod.fst (h₁.symm.trans e₀)
    have h₂' := congrArg Prod.fst (h₂.symm.trans e₁)
    change Γ₀.head e' = Γ₀.head e at h₁'
    change Γ₀.tail e' = Γ₀.tail e at h₂'
    rw [h₁', h₂'])
  exact congrArg c.pigments (congrArg Prod.fst he')

end SlabFoam

end GlFoam
