/-
Coloured resolutions given by the pigments at the joints of the segments.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.CornerColours

/-!
# Pigments at the joints

In a coloured resolution of an uncoloured diagram one pigment comes to each point where a segment
ends and the next one starts, and it goes on there.  At a smoothed crossing the pigments keep their
side, and at a thick edge two different ones come in and leave, in either order.  Conversely such
pigments are those of exactly one coloured resolution.

* `FoamCat.FitsJoints`: pigments at the joints that fit a resolution.
* `FoamCat.pieceJoints`, `FoamCat.jointPigments`: the joints whose pigments a piece of the diagram
  has, and these pigments.
* `FoamCat.FitsJoints.exists_coloured`: **they are those of a coloured resolution.**
* `FoamCat.exists_jointPigments`: every coloured resolution has such pigments.
* `FoamCat.jointPigments_eq_iff`: the pigments at the joints are known from the pieces.
* `FoamCat.fitsJoints`: the pigments at the joints of a coloured resolution fit.
-/

open GlFoam GlFoam.DrawnDiagram FloerLinks.Sweep FurtherProofs.LasagnaBraid

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D : DrawnDiagram} {r : D.State} {v : ℝ × ℝ → Fin N}

/-- The pigments `v` at the joints of the segments fit the resolution `r`: they go along the
segments that are in no crossing, different ones come to a thick edge, and at each crossing they
keep their side or, at a thick edge, their strand. -/
structure FitsJoints (r : D.State) (v : ℝ × ℝ → Fin N) : Prop where
  /-- They go along plain segments. -/
  plain : ∀ e, D.IsPlain e → v (D.head e) = v (D.tail e)
  /-- Different ones come to a thick edge. -/
  ne : ∀ c, (r c : ℕ) = 1 → v (D.node c 0) ≠ v (D.node c 1)
  /-- They keep their side at a crossing, or their strand at a thick edge. -/
  cross : ∀ c, v (D.node c 2) = v (D.node c 1) ∧ v (D.node c 3) = v (D.node c 0) ∨
    (r c : ℕ) = 1 ∧ v (D.node c 2) = v (D.node c 0) ∧ v (D.node c 3) = v (D.node c 1)

open Classical in
/-- The joints whose pigments a piece of a resolution has. -/
def pieceJoints (r : D.State) : D.Piece → Finset (ℝ × ℝ) :=
  Sum.elim (fun e => if D.IsPlain e then {D.tail e} else ∅) fun x =>
    let a := D.node x.1
    (if (r x.1 : ℕ) = 0 then ![{a 0}, {a 1}, {a 0}, {a 1}, ∅, ∅, {a 2}, {a 3}]
      else ![{a 0}, {a 1}, {a 0, a 1}, ∅, {a 1}, {a 2}, {a 2}, {a 3}]) x.2

/-- The pigments on the pieces of a resolution with the pigments `v` at the joints. -/
def jointPigments (r : D.State) (v : ℝ × ℝ → Fin N) (p : D.Piece) : Finset (Fin N) :=
  (pieceJoints r p).image v

/-- On the pieces where a strand comes to a crossing and leaves it. -/
theorem jointPigments_ends (r : D.State) (v : ℝ × ℝ → Fin N) (c : Fin D.numCrossings × Bool) :
    jointPigments r v (D.entryPiece c) = {v (D.tail (D.strand c))} ∧
      jointPigments r v (D.exitPiece c) = {v (D.head (D.strand c))} := by
  obtain ⟨c, b⟩ := c
  unfold jointPigments pieceJoints
  cases b <;> simp only [entryPiece, exitPiece, Sum.elim_inr] <;> split_ifs <;> exact ⟨rfl, rfl⟩

open Classical in
/-- **Pigments that fit are those of a coloured resolution.** -/
theorem FitsJoints.exists_coloured (hD : D.IsUncoloured) (h : FitsJoints r v) :
    ∃ x : Coloured N D, x.1 = r ∧ pigments x = jointPigments r v := by
  have hr : ∀ c, (r c : ℕ) ≠ 0 → (r c : ℕ) = 1 := fun c hc => by
    have := FloerLinks.Sweep.choice_le_one hD r c
    omega
  suffices hκ : D.IsPieceColouring (D.pieceThickness r) (jointPigments r v) by
    obtain ⟨γ, hγ⟩ := exists_pigments_eq hκ
    exact ⟨⟨r, γ⟩, rfl, hγ⟩
  refine ⟨?_, fun p i => ?_⟩
  · rintro (e | ⟨c, k⟩)
    · by_cases he : D.IsPlain e <;>
        simp [jointPigments, pieceJoints, DrawnDiagram.pieceThickness, he, hD e]
    · by_cases hc : (r c : ℕ) = 0
      · rw [pieceThickness_smooth hD hc]
        simp only [jointPigments, pieceJoints, Sum.elim_inr, if_pos hc]
        fin_cases k <;> simp
      · rw [pieceThickness_crossing hD (hr c hc)]
        simp only [jointPigments, pieceJoints, Sum.elim_inr, if_neg hc]
        fin_cases k <;> simp [Finset.card_pair (h.ne c (hr c hc))]
  · -- each pigment flows through the crossings as it does at their ends
    obtain ⟨u, hu⟩ : ∃ u : Fin N → ℤ, ∀ a, (if i = a then 1 else 0) = u a := ⟨_, fun _ => rfl⟩
    set δ : ℝ × ℝ → ℤ := fun q => if q = p then 1 else 0
    set κ : D.Piece → ℤ := fun x => if i ∈ jointPigments r v x then 1 else 0 with hκ
    have hc : ∀ c : Fin D.numCrossings, ∑ k : Fin 8, κ (.inr (c, k)) *
          (δ (D.pieceHead (.inr (c, k))) - δ (D.pieceTail (.inr (c, k)))) =
        (u (v (D.node c 2)) * δ (D.node c 2) - u (v (D.node c 0)) * δ (D.node c 0)) +
          (u (v (D.node c 3)) * δ (D.node c 3) - u (v (D.node c 1)) * δ (D.node c 1)) := by
      intro c
      rw [Fin.sum_univ_eight]
      by_cases hc : (r c : ℕ) = 0
      · have hv : ∀ k, κ (.inr (c, k)) = ![u (v (D.node c 0)), u (v (D.node c 1)),
            u (v (D.node c 0)), u (v (D.node c 1)), 0, 0, u (v (D.node c 2)),
            u (v (D.node c 3))] k := fun k => by
          simp only [hκ, jointPigments, pieceJoints, Sum.elim_inr, if_pos hc]
          fin_cases k <;> simp [hu]
        obtain ⟨e₁, e₂⟩ | ⟨e, -⟩ := h.cross c
        · simp only [hv, DrawnDiagram.pieceHead, DrawnDiagram.pieceTail, ladderSource, ladderTarget,
            Matrix.cons_val, Sum.elim_inr, e₁, e₂]
          ring
        · omega
      · have hv : ∀ k, κ (.inr (c, k)) = ![u (v (D.node c 0)), u (v (D.node c 1)),
            u (v (D.node c 0)) + u (v (D.node c 1)), 0, u (v (D.node c 1)), u (v (D.node c 2)),
            u (v (D.node c 2)), u (v (D.node c 3))] k := fun k => by
          simp only [hκ, jointPigments, pieceJoints, Sum.elim_inr, if_neg hc]
          fin_cases k <;> simp [hu]
          have := h.ne c (hr c hc)
          rw [← hu, ← hu]
          split_ifs <;> simp_all
        have key : u (v (D.node c 2)) + u (v (D.node c 3)) =
            u (v (D.node c 0)) + u (v (D.node c 1)) := by
          obtain ⟨e₁, e₂⟩ | ⟨-, e₁, e₂⟩ := h.cross c
          · rw [e₁, e₂, add_comm]
          · rw [e₁, e₂]
        simp only [hv, DrawnDiagram.pieceHead, DrawnDiagram.pieceTail, ladderSource, ladderTarget,
          Matrix.cons_val, Sum.elim_inr]
        linear_combination (-δ (D.node c 7)) * key
    have hsplit : ∀ F : Fin D.numEdges → ℤ, ∑ e, F e = (∑ e, if D.IsPlain e then F e else 0) +
        ∑ c, (F (D.leftStrand c) + F (D.rightStrand c)) := by
      intro F
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ D.IsPlain F, Finset.sum_filter,
        Finset.sum_add_distrib, show ∑ c, F (D.leftStrand c) + ∑ c, F (D.rightStrand c) =
          ∑ x, F (Sum.elim D.leftStrand D.rightStrand x) by simp [Fintype.sum_sum_type]]
      congr 1
      refine (Finset.sum_bij (fun x _ => Sum.elim D.leftStrand D.rightStrand x) ?_ ?_ ?_ ?_).symm
      · intro x _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.isPlain_iff]
        exact fun h => h x rfl
      · exact fun x _ y _ h => D.strands_injective h
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.isPlain_iff, not_forall,
          not_not] at he
        obtain ⟨x, hx⟩ := he
        exact ⟨x, Finset.mem_univ _, hx⟩
      · exact fun _ _ => rfl
    have hnext : ∑ e, u (v (D.head e)) * δ (D.head e) = ∑ e, u (v (D.tail e)) * δ (D.tail e) := by
      rw [← Equiv.sum_comp D.succEdge fun e => u (v (D.tail e)) * δ (D.tail e)]
      simp only [D.tail_succEdge]
    calc ∑ x, κ x * (δ (D.pieceHead x) - δ (D.pieceTail x))
        = ∑ e, (u (v (D.head e)) * δ (D.head e) - u (v (D.tail e)) * δ (D.tail e)) := by
          rw [hsplit, Fintype.sum_sum_type, Fintype.sum_prod_type]
          congr 1
          · refine Finset.sum_congr rfl fun e _ => ?_
            by_cases he : D.IsPlain e
            · have : κ (.inl e) = u (v (D.tail e)) := by
                simp only [hκ, jointPigments, pieceJoints, Sum.elim_inl, if_pos he,
                  Finset.image_singleton, Finset.mem_singleton, hu]
              rw [this, if_pos he, h.plain e he]
              exact mul_sub _ _ _
            · simp [hκ, jointPigments, pieceJoints, he]
          · exact Finset.sum_congr rfl fun c _ => hc c
      _ = 0 := by rw [Finset.sum_sub_distrib, hnext, sub_self]

open Classical in
/-- **Every coloured resolution has such pigments.** -/
theorem exists_jointPigments (hN : 0 < N) (hD : D.IsUncoloured) (x : Coloured N D) :
    ∃ v, FitsJoints x.1 v ∧ pigments x = jointPigments x.1 v := by
  have hx := isPieceColouring_pigments x
  have hg := D.isThinning_pieceThickness x.1
  -- each segment starts in one pigment and ends in one
  have ends : ∀ e, ∃ a b : Fin N, (D.IsPlain e → b = a ∧ pigments x (.inl e) = {a}) ∧
      (∀ c, D.strand c = e →
        pigments x (D.entryPiece c) = {a} ∧ pigments x (D.exitPiece c) = {b}) ∧
      (∃ p, D.pieceTail p = D.tail e ∧ pigments x p = {a}) ∧
      ∃ p, D.pieceHead p = D.head e ∧ pigments x p = {b} := fun e => by
    by_cases he : D.IsPlain e
    · have hp : D.pieceThickness x.1 (.inl e) = 1 := by
        simp [DrawnDiagram.pieceThickness, he, hD e]
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((hx.card (.inl e)).trans hp)
      exact ⟨a, a, fun _ => ⟨rfl, ha⟩, fun c hc => absurd (hc ▸ he) (D.not_isPlain_strand c),
        ⟨_, rfl, ha⟩, ⟨_, rfl, ha⟩⟩
    · obtain ⟨c, rfl⟩ := D.not_isPlain_iff.1 he
      obtain ⟨⟨a, ha⟩, b, hb⟩ := exists_pigment_ends hD x c.1 c.2
      refine ⟨a, b, fun h => absurd h he, fun c' hc => ?_, ⟨_, (entryPiece_ends c).1, ha⟩,
        ⟨_, (entryPiece_ends c).2, hb⟩⟩
      obtain rfl := D.strand_injective hc
      exact ⟨ha, hb⟩
  choose s t plain strand start stop using ends
  have there : ∀ {p a}, pigments x p = {a} → D.pieceThickness x.1 p ≠ 0 := fun {p a} h h0 => by
    rw [hx.eq_empty h0] at h
    exact Finset.singleton_ne_empty _ h.symm
  -- and the next one starts in the same
  have next : ∀ e, s (D.succEdge e) = t e := fun e => by
    obtain ⟨p, hp, hp'⟩ := stop e
    obtain ⟨q, hq, hq'⟩ := start (D.succEdge e)
    exact (Finset.singleton_injective (hp'.symm.trans ((hx.eq_of_meet hg (there hp') (there hq') hp
      (hq.trans (D.tail_succEdge e))).trans hq'))).symm
  obtain ⟨v, hs⟩ : ∃ v : ℝ × ℝ → Fin N, ∀ e, v (D.tail e) = s e :=
    ⟨Function.extend D.tail s fun _ => ⟨0, hN⟩, D.tail_injective.extend_apply _ _⟩
  have ht : ∀ e, v (D.head e) = t e := fun e => by rw [← D.tail_succEdge, hs, next]
  have entry : ∀ c, pigments x (D.entryPiece c) = {v (D.tail (D.strand c))} := fun c =>
    (strand _ c rfl).1.trans (by rw [hs])
  have exit : ∀ c, pigments x (D.exitPiece c) = {v (D.head (D.strand c))} := fun c =>
    (strand _ c rfl).2.trans (by rw [ht])
  have fits : FitsJoints x.1 v := by
    refine ⟨fun e he => by rw [hs, ht, (plain e he).1], fun c hc h => ?_, fun c => ?_⟩
    · have := (ends_of_thick hD x c true hc).2.1
      rw [entry, entry, Finset.disjoint_singleton] at this
      exact this h
    have key : ∀ b b', pigments x (D.entryPiece (c, b)) = pigments x (D.exitPiece (c, b')) →
        v (D.head (D.strand (c, b'))) = v (D.tail (D.strand (c, b))) := fun b b' h =>
      Finset.singleton_injective ((exit _).symm.trans (h.symm.trans (entry _)))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (FloerLinks.Sweep.choice_le_one hD x.1 c)
      with hc | hc
    · exact .inl ⟨key _ _ (ends_of_smooth hD x c false hc), key _ _ (ends_of_smooth hD x c true hc)⟩
    · obtain ⟨h₁, h₀⟩ | ⟨h₁, h₀⟩ := pigments_union hD x c
      · exact .inl ⟨key false true h₁, key true false h₀⟩
      · exact .inr ⟨hc, key true true h₀, key false false h₁⟩
  obtain ⟨y, hy, hp⟩ := fits.exists_coloured hD
  refine ⟨v, fits, ?_⟩
  rw [← hp]
  funext p
  obtain e | ⟨c, k⟩ := p
  · by_cases he : D.IsPlain e
    · rw [(plain e he).2, hp, jointPigments, pieceJoints, Sum.elim_inl, if_pos he,
        Finset.image_singleton, hs]
    · have h0 : ∀ r : D.State, D.pieceThickness r (.inl e) = 0 := fun r => by
        simp [DrawnDiagram.pieceThickness, he]
      rw [hx.eq_empty (h0 _), (isPieceColouring_pigments y).eq_empty (h0 _)]
  · refine pigments_eq_of_ends hD hy.symm c (fun b => ?_) k
    rw [entry, exit, hp, (jointPigments_ends _ v _).1, (jointPigments_ends _ v _).2]
    exact ⟨rfl, rfl⟩

/-- The nodes at the ends of a crossing are joints. -/
theorem node_joint {P : ℝ × ℝ → Prop} (h : ∀ e, P (D.tail e) ∧ P (D.head e))
    (c : Fin D.numCrossings) {k : Fin 8} (hk : k < 4) : P (D.node c k) :=
  match k, hk with
  | 0, _ => (h (D.leftStrand c)).1
  | 1, _ => (h (D.rightStrand c)).1
  | 2, _ => (h (D.leftStrand c)).2
  | 3, _ => (h (D.rightStrand c)).2

/-- Pigments are known at all joints from those on the pieces. -/
theorem eq_of_jointPigments {r' : D.State} {w : ℝ × ℝ → Fin N}
    (h : jointPigments r v = jointPigments r' w) (e : Fin D.numEdges) :
    v (D.tail e) = w (D.tail e) ∧ v (D.head e) = w (D.head e) := by
  suffices key : ∀ e, v (D.tail e) = w (D.tail e) by
    exact ⟨key e, by rw [← D.tail_succEdge, key]⟩
  intro e
  by_cases he : D.IsPlain e
  · have := congrFun h (.inl e)
    simpa [jointPigments, pieceJoints, he] using this
  · obtain ⟨c, rfl⟩ := D.not_isPlain_iff.1 he
    have := congrFun h (D.entryPiece c)
    rw [(jointPigments_ends _ _ _).1, (jointPigments_ends _ _ _).1] at this
    exact Finset.singleton_injective this

/-- The joints of a piece are ends of segments. -/
theorem of_mem_pieceJoints {P : ℝ × ℝ → Prop} (h : ∀ e, P (D.tail e)) {p : D.Piece} {q : ℝ × ℝ}
    (hq : q ∈ pieceJoints r p) : P q := by
  have ends : ∀ e, P (D.tail e) ∧ P (D.head e) := fun e => ⟨h e, D.tail_succEdge e ▸ h _⟩
  obtain e | ⟨c, k⟩ := p
  · simp only [pieceJoints, Sum.elim_inl] at hq
    split_ifs at hq
    · rw [Finset.mem_singleton.1 hq]
      exact h e
    · exact absurd hq (Finset.notMem_empty _)
  · have n := fun k hk => node_joint ends c (k := k) hk
    have n0 := n 0 (by decide)
    have n1 := n 1 (by decide)
    have n2 := n 2 (by decide)
    have n3 := n 3 (by decide)
    simp only [pieceJoints, Sum.elim_inr] at hq
    split_ifs at hq <;> fin_cases k <;> simp at hq <;> grind

/-- **Pigments on the pieces are those at the joints.** -/
theorem jointPigments_eq_iff {w : ℝ × ℝ → Fin N} :
    jointPigments r v = jointPigments r w ↔ ∀ e, v (D.tail e) = w (D.tail e) :=
  ⟨fun h e => (eq_of_jointPigments h e).1, fun h => funext fun _ =>
    Finset.image_congr fun _ hq => of_mem_pieceJoints (P := fun p => v p = w p) h hq⟩

/-- **The pigments at the joints of a coloured resolution fit.** -/
theorem fitsJoints (hD : D.IsUncoloured) {x : Coloured N D}
    (h : pigments x = jointPigments x.1 v) : FitsJoints x.1 v := by
  obtain ⟨w, hw, e⟩ := exists_jointPigments (Fin.pos (v 0)) hD x
  have key := eq_of_jointPigments (h.symm.trans e)
  have nodes := fun c k hk => node_joint (P := fun p => v p = w p) key c (k := k) hk
  refine ⟨fun e he => ?_, fun c hc => ?_, fun c => ?_⟩
  · rw [(key e).1, (key e).2, hw.plain e he]
  · rw [nodes c 0 (by decide), nodes c 1 (by decide)]
    exact hw.ne c hc
  · rw [nodes c 0 (by decide), nodes c 1 (by decide), nodes c 2 (by decide), nodes c 3 (by decide)]
    exact hw.cross c

end FoamCat

end
