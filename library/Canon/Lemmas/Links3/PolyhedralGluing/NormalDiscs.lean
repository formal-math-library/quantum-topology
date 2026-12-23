import Canon.Lemmas.Links3.PolyhedralGluing.CornerArc
import Canon.Published3.PolyhedralGluing.NormalSurface

/-!
# The discs of a normal surface

* `Published3.PolyhedralGluing.iterate_step_normalSurface`: the boundary curves of the discs of a
  normal surface have three or four arcs.
-/

namespace Published3.PolyhedralGluing

open CombinatorialMap NormalSurfaces

section Step

variable {D : Type*} [Finite D] {G : PolyhedralGluing D} (A : G.DiscSystem)

/-- The next crossing on the boundary curve of a disc: along the arc and over to the other face. -/
def DiscSystem.step (p : Crossing A.count) : Crossing A.count :=
  (A.arc p).reverse G.flip A.count_flip

variable {A}

/-- A crossing seen twice from the other face. -/
theorem DiscSystem.reverse_reverse (p : Crossing A.count) :
    (p.reverse G.flip A.count_flip).reverse G.flip A.count_flip = p := by
  have h1 := A.count_flip p.1
  have h2 := p.2.2
  refine Crossing.ext_val (G.flip_flip p.1) ?_
  change A.count (G.flip p.1) - (A.count p.1 - (p.2.1 + 1) + 1) = p.2.1
  omega

/-- The way back along a boundary curve. -/
theorem DiscSystem.step_reverse_step (p : Crossing A.count) :
    A.step ((A.step p).reverse G.flip A.count_flip) = p.reverse G.flip A.count_flip := by
  rw [step, step, reverse_reverse, A.arc_arc]

/-- The way back along several arcs of a boundary curve. -/
theorem DiscSystem.iterate_step_reverse (k : ℕ) (p : Crossing A.count) :
    A.step^[k] ((A.step^[k] p).reverse G.flip A.count_flip) = p.reverse G.flip A.count_flip := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', step_reverse_step, ih]

/-- Different crossings have different next ones. -/
theorem DiscSystem.step_injective : Function.Injective A.step := fun p q h => by
  have h1 := A.step_reverse_step p
  rw [h, step_reverse_step] at h1
  rw [← reverse_reverse p, ← h1, reverse_reverse]

variable {w : D → ℕ} (hflip : ∀ d, G.sideCount w (G.flip d) = G.sideCount w d)
  {p : Crossing (G.sideCount w)}

/-- The next crossing after one near the start of a side. -/
theorem reverse_cornerArc_of_lt (h : p.2.1 < w p.1) :
    ((G.cornerArc w p).reverse G.flip hflip).1 = G.flip (G.next.symm p.1) ∧
      ((G.cornerArc w p).reverse G.flip hflip).2.1 = p.2.1 := by
  obtain ⟨h1, h2⟩ := G.cornerArc_of_lt h
  refine ⟨congrArg G.flip h1, ?_⟩
  change G.sideCount w (G.cornerArc w p).1 - ((G.cornerArc w p).2.1 + 1) = _
  rw [h2, h1, sideCount, Equiv.apply_symm_apply]
  omega

/-- The next crossing after one near the end of a side. -/
theorem reverse_cornerArc_of_le (h : w p.1 ≤ p.2.1) {j : ℕ}
    (hj : j + w p.1 = w (G.next (G.next p.1)) + p.2.1) :
    ((G.cornerArc w p).reverse G.flip hflip).1 = G.flip (G.next p.1) ∧
      ((G.cornerArc w p).reverse G.flip hflip).2.1 = j := by
  obtain ⟨h1, h2⟩ := G.cornerArc_of_le h
  have h3 : p.2.1 < w p.1 + w (G.next p.1) := p.2.2
  refine ⟨congrArg G.flip h1, ?_⟩
  change G.sideCount w (G.cornerArc w p).1 - ((G.cornerArc w p).2.1 + 1) = _
  rw [h2, h1, sideCount]
  omega

end Step

/-- The type of the squares with arcs at the start of a dart in the face on its left. -/
def squareType (d : (⊤ : SimpleGraph (Fin 4)).Dart) : Fin 7 :=
  if tetrahedron.face d ∈ discSide 4 ↔ d.fst ∈ discSide 4 then 4 else
    if tetrahedron.face d ∈ discSide 5 ↔ d.fst ∈ discSide 5 then 5 else 6

/-- The types of the squares with arcs at the start of a dart. -/
theorem eq_squareType_iff : ∀ d (k : Fin 7), 4 ≤ k.val ∧
    (tetrahedron.face d ∈ discSide k ↔ d.fst ∈ discSide k) ↔ k = squareType d := by
  decide +kernel

variable {n : ℕ} {T : PartialGluing n} {hT : IsOrientedGluing T} {x : Fin n × Fin 7 → ℕ}
  {hx : SatisfiesMatching T x} {t : Fin n} {d : (⊤ : SimpleGraph (Fin 4)).Dart} {i : ℕ}

/-- The number of arcs at the start of a side, in triangles and in squares. -/
theorem cornerNumber_eq (t : Fin n) (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    cornerNumber x (t, d) = x (t, d.fst.castLE (by norm_num)) + x (t, squareType d) := by
  rw [cornerNumber, arcsAt, Finset.filter_congr fun k _ => eq_squareType_iff d k,
    Finset.filter_eq' Finset.univ, if_pos (Finset.mem_univ _), Finset.sum_singleton]

/-- The crossing `p` is the crossing `i` of the side `d` in the tetrahedron `t`. -/
def IsAt (p : Crossing (normalSurface hT hx).count) (t : Fin n) (d : (⊤ : SimpleGraph (Fin 4)).Dart)
    (i : ℕ) : Prop :=
  p.1 = (t, d) ∧ p.2.1 = i

variable {p : Crossing (normalSurface hT hx).count}

theorem IsAt.eq {q : Crossing (normalSurface hT hx).count} (hp : IsAt p t d i) (hq : IsAt q t d i) :
    p = q :=
  Crossing.ext_val (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm)

theorem IsAt.step_of_lt (h : IsAt p t d i) (hi : i < cornerNumber x (t, d)) :
    IsAt ((normalSurface hT hx).step p) t (tetrahedron.rot d) i := by
  obtain ⟨⟨t', d'⟩, i'⟩ := p
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  obtain ⟨h2, h3⟩ := reverse_cornerArc_of_lt (G := ofTriangulation hT)
    (sideCount_cornerNumber_flip hT) (p := ⟨(t', d'), i'⟩) hi
  exact ⟨h2.trans (Prod.ext rfl ((by decide +kernel : ∀ d,
    tetrahedron.flip (tetrahedron.dual.rot.symm d) = tetrahedron.rot d) d')), h3⟩

theorem IsAt.step_of_le (h : IsAt p t d i) {j : ℕ} (hi : cornerNumber x (t, d) ≤ i)
    (hj : j + cornerNumber x (t, d) =
      cornerNumber x (t, tetrahedron.dual.rot (tetrahedron.dual.rot d)) + i) :
    IsAt ((normalSurface hT hx).step p) t (tetrahedron.flip (tetrahedron.dual.rot d)) j := by
  obtain ⟨⟨t', d'⟩, i'⟩ := p
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  exact reverse_cornerArc_of_le (G := ofTriangulation hT)
    (sideCount_cornerNumber_flip hT) (p := ⟨(t', d'), i'⟩) hi hj

/-- The boundary curve of a triangle. -/
theorem IsAt.iterate_triangle (h : IsAt p t d i) (hi : i < x (t, d.fst.castLE (by norm_num))) :
    (normalSurface hT hx).step^[3] p = p := by
  have hd : ∀ d, (tetrahedron.rot d).fst = d.fst ∧
    tetrahedron.rot (tetrahedron.rot (tetrahedron.rot d)) = d := by decide +kernel
  have hW (e : (⊤ : SimpleGraph (Fin 4)).Dart) (he : e.fst = d.fst) :
      i < cornerNumber x (t, e) := by
    rw [cornerNumber_eq, he]
    omega
  have h1 := h.step_of_lt (hW d rfl)
  have h2 := h1.step_of_lt (hW _ (hd d).1)
  have h3 := h2.step_of_lt (hW _ ((hd _).1.trans (hd d).1))
  rw [(hd d).2] at h3
  exact h3.eq h

/-- The boundary curve of a square, when there are no squares of other types. -/
theorem IsAt.iterate_square (h : IsAt p t d i) (hi : x (t, d.fst.castLE (by norm_num)) ≤ i)
    (hi' : i < cornerNumber x (t, d))
    (h0 : ∀ e, squareType e ≠ squareType d → x (t, squareType e) = 0) :
    (normalSurface hT hx).step^[4] p = p := by
  have hd : ∀ d, let d₁ := tetrahedron.rot d
      let d₂ := tetrahedron.flip (tetrahedron.dual.rot d₁)
      let d₃ := tetrahedron.rot d₂
      (d₁.fst = d.fst ∧ squareType d₁ ≠ squareType d) ∧
      ((tetrahedron.dual.rot (tetrahedron.dual.rot d₁)).fst = d₂.fst ∧
        squareType (tetrahedron.dual.rot (tetrahedron.dual.rot d₁)) ≠ squareType d) ∧
      squareType d₂ = squareType d ∧ (d₃.fst = d₂.fst ∧ squareType d₃ ≠ squareType d) ∧
      ((tetrahedron.dual.rot (tetrahedron.dual.rot d₃)).fst = d.fst ∧
        squareType (tetrahedron.dual.rot (tetrahedron.dual.rot d₃)) ≠ squareType d) ∧
      tetrahedron.flip (tetrahedron.dual.rot d₃) = d := by decide +kernel
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c, ⟨e1, e2⟩, ⟨f1, f2⟩, g⟩ := hd d
  have hw (e c : (⊤ : SimpleGraph (Fin 4)).Dart) (h1 : e.fst = c.fst)
      (h2 : squareType e ≠ squareType d) :
      cornerNumber x (t, e) = x (t, c.fst.castLE (by norm_num)) := by
    rw [cornerNumber_eq, h0 e h2, add_zero, h1]
  have w1 := hw _ _ a1 a2
  have w2 := hw _ _ b1 b2
  have w3 := hw _ _ e1 e2
  have w4 := hw _ _ f1 f2
  have w5 := cornerNumber_eq (x := x) t
    (tetrahedron.flip (tetrahedron.dual.rot (tetrahedron.rot d)))
  rw [c] at w5
  have h1 := h.step_of_lt hi'
  rw [cornerNumber_eq] at hi'
  have h2 := h1.step_of_le (w1.trans_le hi) (by rw [w1, w2]; exact Nat.sub_add_cancel (by omega))
  have h3 := h2.step_of_lt (by rw [w5]; omega)
  have h4 := h3.step_of_le (j := i) (by rw [w3]; omega) (by rw [w3, w4]; omega)
  rw [g] at h4
  exact h4.eq h

/-- If squares of at most one type occur in each tetrahedron, the discs of a normal surface are
**triangles and squares**: their boundary curves close after three or four arcs. -/
theorem iterate_step_normalSurface (h : HasOneSquareType x)
    (p : Crossing (normalSurface hT hx).count) :
    (normalSurface hT hx).step^[3] p = p ∨ (normalSurface hT hx).step^[4] p = p := by
  obtain ⟨⟨t, d⟩, i⟩ := p
  have hp : IsAt (hT := hT) (hx := hx) ⟨(t, d), i⟩ t d i.1 := ⟨rfl, rfl⟩
  have hi : i.1 < cornerNumber x (t, d) + cornerNumber x (t, tetrahedron.dual.rot d) := i.2
  have hd : ∀ d, (tetrahedron.dual.rot d).fst = d.snd ∧
      squareType d ≠ squareType (tetrahedron.dual.rot d) ∧
      squareType (tetrahedron.flip (tetrahedron.dual.rot d)) = squareType (tetrahedron.dual.rot d) ∧
      (tetrahedron.flip (tetrahedron.dual.rot d)).fst =
        (tetrahedron.dual.rot (tetrahedron.dual.rot d)).fst ∧
      squareType (tetrahedron.dual.rot (tetrahedron.dual.rot d)) ≠
        squareType (tetrahedron.dual.rot d) := by decide +kernel
  obtain ⟨a1, a2, a3, a4, a5⟩ := hd d
  have hone (e e' : (⊤ : SimpleGraph (Fin 4)).Dart) (he : x (t, squareType e) ≠ 0)
      (hne : squareType e' ≠ squareType e) : x (t, squareType e') = 0 := by
    by_contra h0
    exact hne (h t _ _ ((eq_squareType_iff e' _).2 rfl).1 ((eq_squareType_iff e _).2 rfl).1 h0 he)
  rw [cornerNumber_eq, cornerNumber_eq, a1] at hi
  obtain h1 | h1 := lt_or_ge i.1 (x (t, d.fst.castLE (by norm_num)))
  · exact .inl (hp.iterate_triangle h1)
  obtain h2 | h2 := lt_or_ge i.1 (cornerNumber x (t, d))
  · refine .inr (hp.iterate_square h1 h2 fun e => hone d e ?_)
    rw [cornerNumber_eq] at h2
    omega
  obtain h3 | h3 := lt_or_ge i.1
    (cornerNumber x (t, d) + x (t, squareType (tetrahedron.dual.rot d)))
  · have h4 (e : (⊤ : SimpleGraph (Fin 4)).Dart) := hone (tetrahedron.dual.rot d) e (by omega)
    have w1 := cornerNumber_eq (x := x) t (tetrahedron.dual.rot (tetrahedron.dual.rot d))
    have w2 := cornerNumber_eq (x := x) t (tetrahedron.flip (tetrahedron.dual.rot d))
    rw [h4 _ a5, add_zero] at w1
    rw [a3, a4] at w2
    have h5 := hp.step_of_le h2 (by rw [w1]; exact Nat.sub_add_cancel (by omega))
    have h6 := h5.iterate_square (by rw [a4]; omega) (by rw [w2]; omega) (by rwa [a3])
    exact .inr (DiscSystem.step_injective h6)
  · let q : Crossing (normalSurface hT hx).count :=
      Crossing.reverse (ofTriangulation hT).flip (normalSurface hT hx).count_flip ⟨(t, d), i⟩
    have hq : IsAt q t (tetrahedron.flip d)
      (cornerNumber x (t, d) + cornerNumber x (t, tetrahedron.dual.rot d) - (i.1 + 1)) := ⟨rfl, rfl⟩
    have h4 := hq.iterate_triangle (by
      change _ < x (t, d.snd.castLE (by norm_num))
      rw [cornerNumber_eq, cornerNumber_eq, a1]
      rw [cornerNumber_eq] at h3
      omega)
    have h5 := DiscSystem.iterate_step_reverse 3 q
    rw [h4, DiscSystem.reverse_reverse] at h5
    exact .inl h5

end Published3.PolyhedralGluing
