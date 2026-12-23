/-
The links in the middle plane of a cycle step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepStars
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepIndex

/-!
# Links in the middle plane of a cycle step

At a point of the middle plane the walls over and under the segments there and, at a corner, two
triangles of the membrane make up the star.  A frame turns it into the chart of the point.  The
orders at the membrane may be read at any points on the frame's side of its sides.

* `GlFoam.wall_triangles`: the triangles of the walls on one side at a point of the middle plane.
* `GlFoam.middle_link`: the two laws at such a point.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}

/-- The fan of a rectangle read from its other level. -/
theorem collarFan_reverse (a b : ℝ × ℝ) (z z' : ℝ) (j : Fin 4) :
    collarFan a b z z' (j + 2) = collarFan b a z' z j := by
  unfold collarFan
  rw [add_comm b a, add_comm z' z]
  match j with
  | 0 | 1 | 2 | 3 => rfl

/-- The middle of a segment at a point, from its far end. -/
theorem PlaneWeb.segmentMiddle_eq (Δ : PlaneWeb) {p : ℝ × ℝ} (e : Δ.SegmentsAt p) :
    Δ.segmentMiddle e.1 = (1 / 2 : ℝ) • (p + Δ.farEnd e) := by
  have := Δ.segmentMiddle_sub e
  rw [sub_eq_iff_eq_add] at this
  rw [this]
  module

/-- The triangles of the walls on one side of the middle plane at a point `p` of it: for every
segment at `p` one at the segment and one at the tip, and no others. -/
theorem wall_triangles (Δ : PlaneWeb) {T : ℕ}
    (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ) (fan : Fin Δ.numEdges × Fin 4 → Fin T)
    (a b : Fin Δ.numEdges → ℝ × ℝ)
    (hab : ∀ e, (a e = Δ.tail e ∧ b e = Δ.head e) ∨ (a e = Δ.head e ∧ b e = Δ.tail e))
    {z' : ℝ} (hz' : (1 / 2 : ℝ) ≠ z')
    (hfan : ∀ e j, Set.range (vertex (fan (e, j))) =
      Set.range (collarFan (a e) (b e) (1 / 2) z' j)) (p : ℝ × ℝ) :
    ∃ tri : Δ.SegmentsAt p → Bool → Fin T,
      (∀ e s, Set.range (vertex (tri e s)) =
        {(p, 1 / 2), ((1 / 2 : ℝ) • (p + Δ.farEnd e), (1 / 2 + z') / 2),
          if s then (Δ.farEnd e, 1 / 2) else (p, z')}) ∧
      ∀ e₀ j, (p, (1 / 2 : ℝ)) ∈ Set.range (vertex (fan (e₀, j))) →
        ∃ e s, fan (e₀, j) = tri e s := by
  classical
  let sub : Fin (Δ.numEdges * 4) → Fin 3 → (ℝ × ℝ) × ℝ := fun u =>
    collarFan (a (finProdFinEquiv.symm u).1) (b (finProdFinEquiv.symm u).1) (1 / 2) z'
      (finProdFinEquiv.symm u).2
  obtain ⟨top, side, hstar⟩ := exists_isCollarStar (vertex := sub) finProdFinEquiv a b hab hz'
    (fun e j => ⟨0, fun k => by rw [add_zero]; simp only [sub, Equiv.symm_apply_apply]⟩)
    (fun t k _ => ⟨finProdFinEquiv.symm t, Equiv.apply_symm_apply _ t⟩) p
  have hsub : ∀ u, Set.range (vertex (fan (finProdFinEquiv.symm u))) =
      Set.range (sub u) := fun u => hfan _ _
  have htop : ∀ (e : Δ.SegmentsAt p) (s : Bool),
      Set.range (sub (if s then top e else side e)) =
        {(p, 1 / 2), ((1 / 2 : ℝ) • (p + Δ.farEnd e), (1 / 2 + z') / 2),
          if s then (Δ.farEnd e, 1 / 2) else (p, z')} := by
    intro e s
    cases s
    · simp only [Bool.false_eq_true, if_false, hstar.range_side, Δ.segmentMiddle_eq]
    · simp only [if_true, hstar.range_top, Δ.segmentMiddle_eq]
  refine ⟨fun e s => fan (finProdFinEquiv.symm (if s then top e else side e)),
    fun e s => (hsub _).trans (htop e s), fun e₀ j hv => ?_⟩
  have hu : Set.range (vertex (fan (e₀, j))) =
      Set.range (sub (finProdFinEquiv (e₀, j))) := by
    rw [← hsub, Equiv.symm_apply_apply]
  rw [hu] at hv
  obtain ⟨e, he | he⟩ := hstar.exhaust _ hv
  · exact ⟨e, true, by simp [← he]⟩
  · exact ⟨e, false, by simp [← he]⟩

/-- The right-hand order about an upward direction of three counterclockwise vectors. -/
theorem rightHandOrder_up {a b c : ℝ × ℝ} (h : TurnsLeft a b c) {d : ℝ} (hd : 0 < d) (z : ℝ) :
    RightHandOrder ((0, 0), d) ((1 / 2 : ℝ) • a, z) ((1 / 2 : ℝ) • b, z) ((1 / 2 : ℝ) • c, z) := by
  have key : ∀ x y : ℝ × ℝ, det3 ((0, 0), d) ((1 / 2 : ℝ) • x, z) ((1 / 2 : ℝ) • y, z) =
      d / 4 * det2 x y := fun x y => by simp [det3, det2]; ring
  simp only [RightHandOrder, key, mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < d / 4)]
  exact h

/-- The right-hand order about a downward direction of three clockwise vectors. -/
theorem rightHandOrder_down {a b c : ℝ × ℝ} (h : TurnsLeft a b c) {d : ℝ} (hd : d < 0) (z : ℝ) :
    RightHandOrder ((0, 0), d) ((1 / 2 : ℝ) • c, z) ((1 / 2 : ℝ) • b, z) ((1 / 2 : ℝ) • a, z) := by
  have key : ∀ x y : ℝ × ℝ, det3 ((0, 0), d) ((1 / 2 : ℝ) • x, z) ((1 / 2 : ℝ) • y, z) =
      -d / 4 * det2 y x := fun x y => by simp [det3, det2]; ring
  simp only [RightHandOrder, key, mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < -d / 4)]
  unfold TurnsLeft at h
  tauto

/-- The walls and the membrane about a segment with the membrane to its left. -/
theorem rightHandOrder_left {a c : ℝ × ℝ} (h : 0 < det2 a c) (w : ℝ) :
    RightHandOrder (a, 0) ((1 / 2 : ℝ) • a, -(1 / 4)) (c, w) ((1 / 2 : ℝ) • a, 1 / 4) := by
  refine Or.inl ⟨?_, ?_⟩ <;> simp [det3, det2] at h ⊢ <;> linarith

/-- The walls and the membrane about a segment with the membrane to its right. -/
theorem rightHandOrder_right {a c : ℝ × ℝ} (h : det2 a c < 0) (w : ℝ) :
    RightHandOrder (a, 0) ((1 / 2 : ℝ) • a, -(1 / 4)) ((1 / 2 : ℝ) • a, 1 / 4) (c, w) := by
  refine Or.inr (Or.inl ⟨?_, ?_⟩) <;> simp [det3, det2] at h ⊢ <;> linarith

/-- The place of a point of the chart. -/
noncomputable def middlePlace (C p : ℝ × ℝ) (q : Fin 3 → ℝ × ℝ) :
    GluedPoint (Fin 3) ⊕ Unit → (ℝ × ℝ) × ℝ
  | .inl (.inl s) => (p, if s then 1 else 0)
  | .inl (.inr (.inl i)) => (q i, 1 / 2)
  | .inl (.inr (.inr x)) => ((1 / 2 : ℝ) • (p + q x.2), if x.1 then 3 / 4 else 1 / 4)
  | .inr _ => (C, 1 / 2)

/-- The places of the points that are there differ, and none is the point itself. -/
theorem middlePlace_injOn (h : IsFlowStep Γ Γ' m P C) {A : Fin n → ℝ × ℝ} {p : ℝ × ℝ}
    {q : Fin 3 → ℝ × ℝ} {b : Bool} (hF : IsMiddleFrame Γ Γ' P A p q b) :
    (∀ n n', (middleShape Γ Γ' p q b).HasPoint n → (middleShape Γ Γ' p q b).HasPoint n' →
      middlePlace C p q n = middlePlace C p q n' → n = n') ∧
    ∀ n, (middleShape Γ Γ' p q b).HasPoint n → middlePlace C p q n ≠ (p, 1 / 2) := by
  set S := middleShape Γ Γ' p q b with hS
  have hlow : ∀ i, S.lower i = true ↔ Γ.Joins p (q i) := fun i => (middleShape_wall p q b i).1
  have hupp : ∀ i, S.upper i = true ↔ Γ'.Joins p (q i) := fun i => (middleShape_wall p q b i).2
  have hmem : S.membrane = b := rfl
  have hpres : ∀ {i}, S.HasPoint (.inl (.inr (.inl i))) → q i ≠ p := fun {i} hi =>
    hi.elim (fun hh => ((hlow i).1 hh).ne) fun hh => ((hupp i).1 hh).ne
  have hpresWall : ∀ {s i}, S.wall s i = true → q i ≠ p := fun {s i} hi => by
    cases s
    · exact ((hlow i).1 hi).ne
    · exact ((hupp i).1 hi).ne
  -- the places differ
  have hcentre : ∀ i, S.HasPoint (.inl (.inr (.inl i))) → C ≠ q i := by
    intro i hi e
    rcases hi.elim (fun hh => Or.inl ((hlow i).1 hh)) (fun hh => Or.inr ((hupp i).1 hh)) with
      ⟨⟨x, hx⟩, hr⟩ | ⟨⟨x, hx⟩, hr⟩
    · rw [← hr] at e
      unfold PlaneWeb.farEnd at e
      split_ifs at e
      exacts [(h.centre_ne_end (Sum.inl x)).2 e, (h.centre_ne_end (Sum.inl x)).1 e]
    · rw [← hr] at e
      unfold PlaneWeb.farEnd at e
      split_ifs at e
      exacts [(h.centre_ne_end (Sum.inr x)).2 e, (h.centre_ne_end (Sum.inr x)).1 e]
  have hmemcorner : S.membrane = true → ∃ j, P j = p := fun hm => by
    obtain ⟨k, hk⟩ := hF.membrane (hmem ▸ hm) 0 (by decide)
    exact (Sym2.eq_iff.1 hk).elim (fun e => ⟨k, e.1⟩) fun e => ⟨k + 1, e.2⟩
  have hmid : ∀ {i i'}, q i ≠ p →
      (1 / 2 : ℝ) • (p + q i) = (1 / 2 : ℝ) • (p + q i') → i = i' := by
    intro i i' hi he
    have := add_left_cancel (smul_right_injective (ℝ × ℝ) (by norm_num : (1 / 2 : ℝ) ≠ 0) he)
    exact hF.injective i i' hi this
  have hplace : ∀ n n', S.HasPoint n → S.HasPoint n' →
      middlePlace C p q n = middlePlace C p q n' → n = n' := by
    rintro ((s | i | ⟨s, i⟩) | u) ((s' | i' | ⟨s', i'⟩) | u') hn hn' he <;>
      simp only [middlePlace, Prod.mk.injEq] at he
    · cases s <;> cases s' <;> simp at he <;> rfl
    · cases s <;> simp at he
    · cases s <;> cases s' <;> simp at he <;> norm_num at he
    · cases s <;> simp at he
    · cases s' <;> simp at he
    · rw [hF.injective i i' (hpres hn) he.1]
    · cases s' <;> simp at he
      norm_num at he
    · exact absurd he.1.symm (hcentre i hn)
    · cases s <;> cases s' <;> simp at he
      norm_num at he
    · cases s <;> simp at he
      norm_num at he
    · obtain rfl : s = s' := by cases s <;> cases s' <;> simp at he ⊢ <;> norm_num at he
      obtain rfl : i = i' := hmid (hpresWall hn) he.1
      rfl
    · cases s <;> simp at he
      norm_num at he
    · cases s' <;> simp at he
    · exact absurd he.1 (hcentre i' hn')
    · cases s' <;> simp at he
      norm_num at he
    · rfl
  have hne : ∀ n, S.HasPoint n → middlePlace C p q n ≠ (p, 1 / 2) := by
    rintro ((s | i | ⟨s, i⟩) | u) hn he <;> simp only [middlePlace, Prod.mk.injEq] at he
    · cases s <;> simp at he
    · exact hpres hn he.1
    · cases s <;> simp at he
      norm_num at he
    · obtain ⟨j, hj⟩ := hmemcorner hn
      exact h.centre_ne_corner j (he.1.trans hj.symm)
  exact ⟨hplace, hne⟩

/-- Two arcs with the same two points are one. -/
theorem MiddleShape.pointOf_pair {a b : (Fin 3 × Bool × Bool) ⊕ Bool}
    (h1 : ∃ d, MiddleShape.pointOf (a, true) = MiddleShape.pointOf (b, d))
    (h2 : ∃ d, MiddleShape.pointOf (a, false) = MiddleShape.pointOf (b, d)) : a = b := by
  obtain ⟨d1, h1⟩ := h1
  obtain ⟨d2, h2⟩ := h2
  rcases a with ⟨i, s, t⟩ | c <;> rcases b with ⟨i', s', t'⟩ | c' <;>
    cases d1 <;> cases d2 <;>
    (try cases t) <;> (try cases t') <;> (try cases c) <;> (try cases c') <;>
    simp_all [MiddleShape.pointOf]

/-- The star of a point of the middle plane is the one of its chart; the arcs of the membrane are
the triangles on the sides of the cycle there. -/
theorem exists_middleChart (h : IsFlowStep Γ Γ' m P C) {A : Fin n → ℝ × ℝ} {p : ℝ × ℝ}
    {q : Fin 3 → ℝ × ℝ} {b : Bool} (hF : IsMiddleFrame Γ Γ' P A p q b) :
    ∃ tri, ((middleShape Γ Γ' p q b).chart hF.valid).IsChartAt (polygonVertex Γ Γ' P C) (p, 1 / 2)
      (fun n => middlePlace C p q n.1) tri ∧
      ∀ a c, a.1 = .inr c → ∃ k, s(P k, P (k + 1)) = s(p, q (if c then 1 else 0)) ∧
        tri a = polygonMembrane Γ Γ' k := by
  classical
  set S := middleShape Γ Γ' p q b with hS
  have hlow : ∀ i, S.lower i = true ↔ Γ.Joins p (q i) := fun i => (middleShape_wall p q b i).1
  have hupp : ∀ i, S.upper i = true ↔ Γ'.Joins p (q i) := fun i => (middleShape_wall p q b i).2
  obtain ⟨-, -, hsurj, -⟩ := S.chart_laws hF.valid
  obtain ⟨hplace, hne⟩ := middlePlace_injOn h hF
  -- every arc has its triangle
  obtain ⟨lo, hlo, hlo'⟩ := wall_triangles Γ (polygonVertex Γ Γ' P C)
    (fun x => polygonLower Γ Γ' n (x.1, x.2 + 2)) Γ.tail Γ.head
    (fun _ => Or.inl ⟨rfl, rfl⟩) (z' := 0) (by norm_num)
    (fun e j => by rw [polygonVertex_lower, collarFan_reverse]) p
  obtain ⟨up, hup, hup'⟩ := wall_triangles Γ' (polygonVertex Γ Γ' P C)
    (fun x => polygonUpper Γ Γ' n (x.1, x.2 + 2)) Γ'.head Γ'.tail
    (fun _ => Or.inr ⟨rfl, rfl⟩) (z' := 1) (by norm_num)
    (fun e j => by rw [polygonVertex_upper, collarFan_reverse]) p
  have hpoly : ∀ k i, s(P k, P (k + 1)) = s(p, q i) →
      Set.range (polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' k)) =
        {(p, 1 / 2), (C, 1 / 2), (q i, 1 / 2)} := by
    intro k i hk
    rw [polygonVertex_membrane]
    rcases Sym2.eq_iff.1 hk with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> ext x <;> simp <;> tauto
  let NS : ((Fin 3 × Bool × Bool) ⊕ Bool) → Set ((ℝ × ℝ) × ℝ) := fun a =>
    {(p, 1 / 2), middlePlace C p q (MiddleShape.pointOf (a, true)),
      middlePlace C p q (MiddleShape.pointOf (a, false))}
  have z4 : ((1 / 2 : ℝ) + 0) / 2 = 1 / 4 ∧ ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 := by norm_num
  -- the triangle of an arc
  let Good : ((Fin 3 × Bool × Bool) ⊕ Bool) → Fin (polygonSize Γ Γ' n) → Prop := fun a t =>
    match a with
    | .inl (i, false, s) => ∃ e, Γ.farEnd e = q i ∧ t = lo e s
    | .inl (i, true, s) => ∃ e, Γ'.farEnd e = q i ∧ t = up e s
    | .inr c => ∃ k, s(P k, P (k + 1)) = s(p, q (if c then 1 else 0)) ∧
        t = polygonMembrane Γ Γ' k
  have hGood : ∀ a t, Good a t → Set.range (polygonVertex Γ Γ' P C t) = NS a := by
    rintro (⟨i, _ | _, t⟩ | c) u hu
    · obtain ⟨e, he, rfl⟩ := hu
      refine (hlo e t).trans ?_
      cases t <;> simp only [NS, middlePlace, MiddleShape.pointOf, he, z4.1, if_true,
        Bool.false_eq_true, if_false]
    · obtain ⟨e, he, rfl⟩ := hu
      refine (hup e t).trans ?_
      cases t <;> simp only [NS, middlePlace, MiddleShape.pointOf, he, z4.2, if_true,
        Bool.false_eq_true, if_false]
    · obtain ⟨k, hk, rfl⟩ := hu
      exact hpoly k _ hk
  have hexists : ∀ a, S.HasArc a → ∃ t, Good a t := by
    rintro (⟨i, _ | _, t⟩ | c) ha
    · obtain ⟨e, he⟩ := (hlow i).1 ha
      exact ⟨_, e, he, rfl⟩
    · obtain ⟨e, he⟩ := (hupp i).1 ha
      exact ⟨_, e, he, rfl⟩
    · obtain ⟨k, hk⟩ := hF.membrane ha (if c then 1 else 0) (by cases c <;> decide)
      exact ⟨_, k, hk, rfl⟩
  have hunique : ∀ a t t', Good a t → Good a t' → t = t' := by
    rintro (⟨i, _ | _, t⟩ | c) u u' ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    · rw [Γ.farEnd_injective (he.trans he'.symm)]
    · rw [Γ'.farEnd_injective (he.trans he'.symm)]
    · rw [h.side_inj (he.trans he'.symm)]
  choose tri htri using fun a : {a // S.HasArc a} => hexists a.1 a.2
  have hexhaust : ∀ t, ((p, 1 / 2) : (ℝ × ℝ) × ℝ) ∈ Set.range (polygonVertex Γ Γ' P C t) →
      ∃ a, S.HasArc a ∧ Good a t := by
    intro t ht
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e₀, j⟩, rfl⟩ | ⟨⟨e₀, j⟩, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨e, s, he⟩ := hlo' e₀ (j - 2) (by simpa using ht)
      obtain ⟨i, hi⟩ := hF.lower_cover e
      simp only [sub_add_cancel] at he
      exact ⟨.inl (i, false, s), (hlow i).2 ⟨e, hi.symm⟩, e, hi.symm, he⟩
    · obtain ⟨e, s, he⟩ := hup' e₀ (j - 2) (by simpa using ht)
      obtain ⟨i, hi⟩ := hF.upper_cover e
      simp only [sub_add_cancel] at he
      exact ⟨.inl (i, true, s), (hupp i).2 ⟨e, hi.symm⟩, e, hi.symm, he⟩
    · have hk : P j = p ∨ P (j + 1) = p := by
        obtain ⟨k, hk⟩ := ht
        rw [polygonVertex_membrane] at hk
        fin_cases k
        · exact Or.inl (congrArg Prod.fst hk)
        · exact Or.inr (congrArg Prod.fst hk)
        · exfalso
          obtain ⟨x, hx⟩ : ∃ x, unionTail Γ Γ' x = p ∨ unionHead Γ Γ' x = p := by
            obtain ⟨i, hi | hi⟩ := hF.valid.2.1
            · obtain ⟨⟨x, hx⟩, -⟩ := (hlow i).1 hi
              exact ⟨Sum.inl x, hx⟩
            · obtain ⟨⟨x, hx⟩, -⟩ := (hupp i).1 hi
              exact ⟨Sum.inr x, hx⟩
          have e' : C = p := congrArg Prod.fst hk
          rcases hx with hx | hx
          exacts [(h.centre_ne_end x).1 (e'.trans hx.symm),
            (h.centre_ne_end x).2 (e'.trans hx.symm)]
      obtain ⟨hm, i, hi2, hi⟩ := hF.corner j hk
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [⟨.inr false, hm, j, hi, rfl⟩, ⟨.inr true, hm, j, hi, rfl⟩]
  have hchart : (S.chart hF.valid).IsChartAt (polygonVertex Γ Γ' P C) (p, 1 / 2)
      (fun n => middlePlace C p q n.1) tri := by
    refine ⟨hsurj, fun n n' e => Subtype.ext (hplace _ _ n.2 n'.2 e), fun n => hne _ n.2, ?_,
      fun a => hGood _ _ (htri a), fun t ht => ?_⟩
    · rintro ⟨a, ha⟩ ⟨c, hc⟩ e
      have hr : NS a = NS c := by
        rw [← hGood _ _ (htri ⟨a, ha⟩), ← hGood _ _ (htri ⟨c, hc⟩), e]
      have hp : ∀ (x : _) (d : Bool), S.HasArc x → S.HasPoint (MiddleShape.pointOf (x, d)) :=
        fun x d hx => (S.pointOf_turnOf hF.valid (x, d) hx).1
      have key : ∀ d, ∃ d', MiddleShape.pointOf (a, d) = MiddleShape.pointOf (c, d') := by
        intro d
        have hm : middlePlace C p q (MiddleShape.pointOf (a, d)) ∈ NS c := by
          rw [← hr]; cases d <;> simp [NS]
        rcases hm with hm | hm | hm
        · exact absurd hm (hne _ (hp a d ha))
        · exact ⟨true, hplace _ _ (hp a d ha) (hp c true hc) hm⟩
        · exact ⟨false, hplace _ _ (hp a d ha) (hp c false hc) hm⟩
      exact Subtype.ext (MiddleShape.pointOf_pair (key true) (key false))
    · obtain ⟨a, ha, he⟩ := hexhaust t ht
      exact ⟨⟨a, ha⟩, hunique _ _ _ (htri ⟨a, ha⟩) he⟩
  refine ⟨tri, hchart, ?_⟩
  rintro ⟨a, ha⟩ c rfl
  exact htri ⟨.inr c, ha⟩

/-- The point at which the order at an arc end is read: given points for the membrane, the other
end for a wall. -/
noncomputable def middleApex (C p : ℝ × ℝ) (q : Fin 3 → ℝ × ℝ) (U : Bool → (ℝ × ℝ) × ℝ)
    (y : ((Fin 3 × Bool × Bool) ⊕ Bool) × Bool) : (ℝ × ℝ) × ℝ :=
  Sum.elim (fun _ => middlePlace C p q (MiddleShape.pointOf (y.1, !y.2))) U y.1

/-- Where three arc ends of the chart meet they follow each other by the right-hand rule. -/
theorem middle_order {A : Fin n → ℝ × ℝ} {p : ℝ × ℝ} {q : Fin 3 → ℝ × ℝ} {b : Bool}
    (hF : IsMiddleFrame Γ Γ' P A p q b) {U : Bool → ℝ × ℝ} (za : ℝ)
    (hU : b = true → 0 < det2 (q 0 - p) (U false - p) ∧ det2 (q 1 - p) (U true - p) < 0)
    (y : ((Fin 3 × Bool × Bool) ⊕ Bool) × Bool)
    (h3 : (middleShape Γ Γ' p q b).ThreeAt (MiddleShape.pointOf y) = true) :
    RightHandOrder
      (middlePlace C p q (MiddleShape.pointOf y) - (p, 1 / 2))
      (middleApex C p q (fun c => (U c, za)) y - (p, 1 / 2))
      (middleApex C p q (fun c => (U c, za)) ((middleShape Γ Γ' p q b).turnOf y) - (p, 1 / 2))
      (middleApex C p q (fun c => (U c, za))
        ((middleShape Γ Γ' p q b).turnOf ((middleShape Γ Γ' p q b).turnOf y)) - (p, 1 / 2)) := by
  have hlow : ∀ i, (middleShape Γ Γ' p q b).lower i = true ↔ Γ.Joins p (q i) :=
    fun i => (middleShape_wall p q b i).1
  have hupp : ∀ i, (middleShape Γ Γ' p q b).upper i = true ↔ Γ'.Joins p (q i) :=
    fun i => (middleShape_wall p q b i).2
  have hmem : (middleShape Γ Γ' p q b).membrane = b := rfl
  generalize middleShape Γ Γ' p q b = S at *
  have hmid : ∀ r : ℝ × ℝ, (1 / 2 : ℝ) • (p + r) - p = (1 / 2 : ℝ) • (r - p) := fun r => by module
  have h00 : p - p = ((0, 0) : ℝ × ℝ) := sub_self p
  have z1 : ((0 : ℝ) - 1 / 2) < 0 ∧ (0 : ℝ) < 1 - 1 / 2 := by norm_num
  have z2 : (1 / 4 : ℝ) - 1 / 2 = -(1 / 4) ∧ (3 / 4 : ℝ) - 1 / 2 = 1 / 4 ∧
      (1 / 2 : ℝ) - 1 / 2 = 0 := by norm_num
  rcases y with ⟨⟨i, s, t⟩ | c, d⟩ <;> cases d
  · cases t
    · -- about an upright edge
      simp only [MiddleShape.pointOf, MiddleShape.ThreeAt, decide_eq_true_eq] at h3
      have hall : (∀ i, Γ.Joins p (q i)) ∨ ∀ i, Γ'.Joins p (q i) := by
        cases s
        · exact Or.inl fun i => (hlow i).1 (h3 i)
        · exact Or.inr fun i => (hupp i).1 (h3 i)
      have hL := hF.turnsLeft hall
      simp only [MiddleShape.turnOf, h3, if_true, MiddleShape.pointOf, Bool.not_false,
        middlePlace, middleApex, Sum.elim_inl,
        Prod.mk_sub_mk, hmid, h00]
      cases s
      · simp only [Bool.false_eq_true, if_false, z2.1]
        fin_cases i
        · exact (rightHandOrder_down hL z1.1 _).rotate.rotate
        · exact (rightHandOrder_down hL z1.1 _).rotate
        · exact rightHandOrder_down hL z1.1 _
      · simp only [if_true, z2.2.1]
        fin_cases i
        · exact rightHandOrder_up hL z1.2 _
        · exact (rightHandOrder_up hL z1.2 _).rotate
        · exact (rightHandOrder_up hL z1.2 _).rotate.rotate
    · -- about a segment, from a wall
      simp only [MiddleShape.pointOf, MiddleShape.ThreeAt, Bool.and_eq_true,
        decide_eq_true_eq] at h3
      obtain ⟨⟨⟨hm, hi2⟩, hil⟩, hiu⟩ := h3
      obtain ⟨hl, hr⟩ := hU (hmem ▸ hm)
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals
        cases s <;>
          simp only [MiddleShape.pointOf, MiddleShape.turnOf, middlePlace, middleApex,
            Sum.elim_inl, Sum.elim_inr, hm, hil, hiu,
            Bool.not_false, if_true, and_self, and_true, zero_ne_one, one_ne_zero,
            if_false, Bool.false_eq_true, Prod.mk_sub_mk, hmid, z2.1, z2.2.1, z2.2.2]
      · exact rightHandOrder_left hl _
      · exact (rightHandOrder_left hl _).rotate.rotate
      · exact rightHandOrder_right hr _
      · exact (rightHandOrder_right hr _).rotate
  · simp [MiddleShape.pointOf, MiddleShape.ThreeAt] at h3
  · -- about a segment, from the membrane
    cases c <;>
      simp only [MiddleShape.pointOf, MiddleShape.ThreeAt, Bool.false_eq_true, if_false, if_true,
        Bool.and_eq_true, decide_eq_true_eq] at h3 <;>
      obtain ⟨⟨⟨hm, -⟩, hil⟩, hiu⟩ := h3 <;>
      obtain ⟨hl, hr⟩ := hU (hmem ▸ hm) <;>
      simp only [MiddleShape.pointOf, MiddleShape.turnOf, middlePlace, middleApex,
            Sum.elim_inl, Sum.elim_inr, hm, hil, hiu,
        Bool.not_false, if_true, and_self, and_true, zero_ne_one, one_ne_zero,
        if_false, Bool.false_eq_true, Prod.mk_sub_mk, hmid, z2.1, z2.2.1, z2.2.2]
    · exact (rightHandOrder_left hl _).rotate
    · exact (rightHandOrder_right hr _).rotate.rotate
  · simp [MiddleShape.pointOf, MiddleShape.ThreeAt] at h3

/-- A point of the middle plane has the link of an interior point, with compatible cyclic orders,
when they are those of the right-hand rule for points on the frame's side of the membrane. -/
theorem middle_link (h : IsFlowStep Γ Γ' m P C)
    {apex : Fin (polygonSize Γ Γ' n) × Fin 3 → (ℝ × ℝ) × ℝ}
    {next : Fin (polygonSize Γ Γ' n) × Fin 3 → Fin (polygonSize Γ Γ' n) × Fin 3}
    (hR : IsOrdered (polygonVertex Γ Γ' P C) apex next) {A : Fin n → ℝ × ℝ} {za : ℝ}
    (hwall : ∀ s, (∀ k, s.1 ≠ polygonMembrane Γ Γ' k) →
      apex s = polygonVertex Γ Γ' P C s.1 (s.2 + 2))
    (hrim : ∀ k, apex (polygonMembrane Γ Γ' k, 0) = (A k, za))
    {p : ℝ × ℝ} {q : Fin 3 → ℝ × ℝ} {b : Bool} (hF : IsMiddleFrame Γ Γ' P A p q b) :
    IsInteriorLink (linkGraph (polygonVertex Γ Γ' P C) (p, 1 / 2)) ∧
      IsCompatibleAt (polygonVertex Γ Γ' P C) next (p, 1 / 2) := by
  classical
  obtain ⟨hint, hsound, -, hcount⟩ := (middleShape Γ Γ' p q b).chart_laws hF.valid
  obtain ⟨tri, hchart, hmemb⟩ := exists_middleChart h hF
  obtain ⟨kOf, hkOf⟩ : ∃ kOf : Bool → Fin n, b = true →
      ∀ c, s(P (kOf c), P (kOf c + 1)) = s(p, q (if c then 1 else 0)) := by
    by_cases hb : b = true
    · choose kOf hkOf using fun c : Bool =>
        hF.membrane hb (if c then 1 else 0) (by cases c <;> decide)
      exact ⟨kOf, fun _ => hkOf⟩
    · exact ⟨fun _ => 0, fun e => absurd e hb⟩
  refine ⟨hchart.isInteriorLink hR.vertex_injective hint,
    hchart.isCompatibleAt_of_apex hR hsound hcount
      (fun x => middleApex C p q (fun c => (A (kOf c), za)) (x.1.1, x.2))
      (fun x s hx hs he hv => ?_) fun x hx => middle_order hF za
        (fun hb => ⟨(hF.across hb _).1 (hkOf hb false), (hF.across hb _).2 (hkOf hb true)⟩)
        (x.1.1, x.2) (MiddleShape.threeAt_of_card _ hF.valid x hx)⟩
  obtain ⟨⟨a | c, ha⟩, d⟩ := x
  · refine (hwall s fun k hk => ?_).trans hv
    have hm := (hchart.mem_range (⟨.inl a, ha⟩, true)).2
    rw [← hs, hk, polygonVertex_membrane] at hm
    obtain ⟨j, hj⟩ := hm
    have hz := congrArg Prod.snd hj
    obtain ⟨i, _ | _, t⟩ := a <;> fin_cases j <;>
      simp [MiddleShape.chart, MiddleShape.pointOf, middlePlace] at hz <;> norm_num at hz
  · obtain ⟨k, hk, htri⟩ := hmemb ⟨.inr c, ha⟩ c rfl
    obtain rfl : k = kOf c := h.side_inj (hk.trans (hkOf ha c).symm)
    have h3 := MiddleShape.threeAt_of_card _ hF.valid _ hx
    cases d
    · obtain ⟨t, i⟩ := s
      obtain rfl : t = polygonMembrane Γ Γ' (kOf c) := hs.trans htri
      obtain rfl : i = 0 := by
        refine side_unique hR.vertex_injective (t := polygonMembrane Γ Γ' (kOf c)) ?_
        rw [he]
        have := congrArg (Sym2.map fun r : ℝ × ℝ => (r, (1 / 2 : ℝ))) hk
        simpa [edge, tail, head, polygonVertex_membrane, MiddleShape.chart, MiddleShape.pointOf,
          middlePlace] using this.symm
      exact hrim _
    · simp [MiddleShape.pointOf, MiddleShape.ThreeAt] at h3

end GlFoam
