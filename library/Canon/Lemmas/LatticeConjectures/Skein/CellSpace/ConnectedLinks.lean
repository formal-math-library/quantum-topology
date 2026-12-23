import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.CentreLink

/-!
# The vertices of a cellulation have connected links

The flags at one leg of a vertex lie round the edge, so the changes of two-cell and three-cell
join them, and a passage from a leg to another leg is a change of the edge. Three legs, each
with a passage to another one, are joined.

## Main results

* `LatticeConjectures.PlaquetteCurves.hasConnectedLinks`: passages give connected links.
* `LatticeConjectures.PlaquetteCurves.mid_ne_zero_of_hasPassage`: then every edge is on a two-cell.
-/

namespace LatticeConjectures.PlaquetteCurves

open CombinatorialMapB Function SimplexGluing

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- A leg with a passage has a point on the middle of its edge. -/
theorem mid_ne_zero_of_hasPassage (h : ∀ d, L.HasPassage d) :
    ∀ e, ∃ top, L.mid e top ≠ 0 := by
  intro e
  obtain ⟨d, rfl⟩ := Γ.edge_surjective e
  obtain ⟨⟨d, c, t, i⟩, -, hc, rfl, -⟩ := h d
  obtain rfl : c = false := hc
  exact ⟨t, (Nat.zero_lt_of_lt i.isLt).ne'⟩

/-- The changes of the three-cell and of the two-cell join the flags at one leg. -/
theorem changeSetoid_of_dart_eq (f g : L.Flag) (h : f.1.1.1 = g.1.1.1) :
    changeSetoid L.change {2, 3} f g := by
  obtain ⟨⟨⟨d, c, t, i⟩, hc⟩, s⟩ := f
  obtain ⟨⟨⟨d', c', t', i'⟩, hc'⟩, s'⟩ := g
  obtain rfl : c = false := hc
  obtain rfl : c' = false := hc'
  obtain rfl : d = d' := h
  let mk : L.Flag → Quotient (changeSetoid L.change {2, 3}) := Quotient.mk _
  let flag : ∀ t (i : Fin (L.mid (Γ.edge d) t)), L.Flag := fun t i =>
    (⟨⟨d, false, t, i⟩, rfl⟩, true)
  have hside : ∀ t i s, mk (⟨⟨d, false, t, i⟩, rfl⟩, s) = mk (flag t i) := by
    intro t i s
    cases s
    · exact Quotient.sound (changeSetoid_change L.change (S := {2, 3}) (i := 3) (by simp) _)
    · rfl
  have hstep : ∀ t i, mk (L.change 2 (flag t i)) = mk (flag t i) := fun t i =>
    (Quotient.sound (changeSetoid_change L.change (S := {2, 3}) (i := 2) (by simp) _)).symm
  have hrow : ∀ t (i : Fin (L.mid (Γ.edge d) t)) (h0 : 0 < L.mid (Γ.edge d) t),
      mk (flag t i) = mk (flag t ⟨0, h0⟩) := by
    rintro t ⟨n, hn⟩ h0
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih (by omega), ← hside t ⟨n + 1, hn⟩ false, ← hstep t ⟨n, by omega⟩]
      refine congrArg mk ?_
      rw [show L.change 2 = L.otherCell from rfl]
      simp only [flag, otherCell]
      rw [dif_pos hn]
  have hsheet : ∀ t (i : Fin (L.mid (Γ.edge d) t)) (j : Fin (L.mid (Γ.edge d) (!t))),
      mk (flag t i) = mk (flag (!t) j) := by
    intro t i j
    have hi : 0 < L.mid (Γ.edge d) t := Nat.zero_lt_of_lt i.isLt
    have hj : 0 < L.mid (Γ.edge d) (!t) := Nat.zero_lt_of_lt j.isLt
    have hl : L.mid (Γ.edge d) t - 1 < L.mid (Γ.edge d) t := Nat.sub_lt hi Nat.one_pos
    rw [hrow t i hi, ← hrow t ⟨_, hl⟩ hi, hrow (!t) j hj,
      ← hrow (!t) ⟨_, Nat.sub_lt hj Nat.one_pos⟩ hj, ← hstep t ⟨_, hl⟩]
    refine congrArg mk ?_
    rw [show L.change 2 = L.otherCell from rfl]
    simp only [flag, otherCell]
    rw [dif_neg (by omega), dif_pos hj]
  refine Quotient.exact (s := changeSetoid L.change {2, 3}) ?_
  change mk (⟨⟨d, false, t, i⟩, rfl⟩, s) = mk (⟨⟨d, false, t', i'⟩, rfl⟩, s')
  rw [hside t i s, hside t' i' s']
  rcases Bool.eq_or_eq_not t' t with rfl | rfl
  · rw [hrow t' i (Nat.zero_lt_of_lt i.isLt), hrow t' i' (Nat.zero_lt_of_lt i.isLt)]
  · exact hsheet t i i'

/-- A passage is a change of the edge. -/
theorem otherEdge_dart_ne {d : D} (h : L.HasPassage d) :
    ∃ f : L.Flag, f.1.1.1 = d ∧ (L.otherEdge f).1.1.1 ≠ d ∧
      Γ.vert (L.otherEdge f).1.1.1 = Γ.vert d := by
  obtain ⟨x, n, hx, hd, hk, hend, hne⟩ := h
  have hk' : ∀ j, j < n → (L.next^[j + 1] x).2.1 = true := fun j hj => by
    rw [iterate_succ_apply', PlaquetteCurves.next, joinPoint_side]
    exact hk j hj
  have hend' : (L.next^[n + 1] x).2.1 = false := by
    rw [iterate_succ_apply', PlaquetteCurves.next, joinPoint_side]
    exact hend
  refine ⟨(⟨x, hx⟩, true), hd, ?_, ?_⟩
  · rw [L.otherEdge_eq (⟨x, hx⟩, true) hk' hend']
    exact hne
  · rw [L.otherEdge_eq (⟨x, hx⟩, true) hk' hend', ← hd]
    change Γ.vert (L.chord (L.next^[n] x)).1 = _
    rw [L.chord_vert]
    suffices ∀ j, j ≤ n → Γ.vert (L.next^[j] x).1 = Γ.vert x.1 from this n le_rfl
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      rw [← ih (by omega), ← L.chord_vert (L.next^[j] x), iterate_succ_apply']
      have hc := hk j (by omega)
      revert hc
      unfold PlaquetteCurves.next
      generalize L.chord _ = y
      intro hc
      obtain ⟨d', c, t, i⟩ := y
      obtain rfl : c = true := hc
      rfl

/-- The flags at every vertex of a cellulation are joined. -/
theorem hasConnectedLinks (h : ∀ d, L.HasPassage d) : L.HasConnectedLinks := by
  have hmid := L.mid_ne_zero_of_hasPassage h
  have hmono : ∀ f g : L.Flag, f.1.1.1 = g.1.1.1 →
      changeSetoid L.change {i | i ≠ 0} f g := fun f g hfg =>
    changeSetoid_mono L.change (by rintro i (rfl | rfl) <;> decide)
      (L.changeSetoid_of_dart_eq f g hfg)
  let R : D → D → Prop := fun a b =>
    ∀ f g : L.Flag, f.1.1.1 = a → g.1.1.1 = b → changeSetoid L.change {i | i ≠ 0} f g
  have hflag : ∀ d, ∃ f : L.Flag, f.1.1.1 = d := fun d => by
    obtain ⟨t, ht⟩ := hmid (Γ.edge d)
    exact ⟨(⟨⟨d, false, t, ⟨0, Nat.pos_of_ne_zero ht⟩⟩, rfl⟩, true), rfl⟩
  have symm : ∀ a b, R a b → R b a := fun a b hab f g hf hg =>
    (changeSetoid L.change _).symm' (hab g f hg hf)
  have trans : ∀ a b c, R a b → R b c → R a c := fun a b c hab hbc f g hf hg => by
    obtain ⟨m, hm⟩ := hflag b
    exact (changeSetoid L.change _).trans' (hab f m hf hm) (hbc m g hm hg)
  have refl : ∀ a, R a a := fun a f g hf hg => hmono f g (hf.trans hg.symm)
  have step : ∀ d, R d (Γ.rot d) ∨ R d (Γ.rot (Γ.rot d)) := by
    intro d
    obtain ⟨m, hm, hne, hv⟩ := L.otherEdge_dart_ne (h d)
    have hR : R d (L.otherEdge m).1.1.1 := fun f g hf hg =>
      (changeSetoid L.change _).trans' (hmono f m (hf.trans hm.symm))
        ((changeSetoid L.change _).trans'
          (changeSetoid_change L.change (S := {i | i ≠ 0}) (show (1 : Fin 4) ≠ 0 by decide) m)
          (hmono _ g hg.symm))
    rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hv with e | e | e
    · exact absurd e hne
    · exact Or.inl (e ▸ hR)
    · exact Or.inr (e ▸ hR)
  intro f g hfg
  have h3 := L.trivalent.rot_rot_rot f.1.1.1
  have h0 := step f.1.1.1
  have h1 := step (Γ.rot f.1.1.1)
  have h2 := step (Γ.rot (Γ.rot f.1.1.1))
  rw [h3] at h1 h2
  rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hfg.symm with e | e | e
  · exact refl _ f g rfl e
  · refine (?_ : R f.1.1.1 (Γ.rot f.1.1.1)) f g rfl e
    rcases h0 with h0 | h0
    · exact h0
    rcases h1 with h1 | h1
    · exact trans _ _ _ h0 (symm _ _ h1)
    · exact symm _ _ h1
  · refine (?_ : R f.1.1.1 (Γ.rot (Γ.rot f.1.1.1))) f g rfl e
    rcases h0 with h0 | h0
    · rcases h2 with h2 | h2
      · exact symm _ _ h2
      · exact trans _ _ _ h0 (symm _ _ h2)
    · exact h0

end LatticeConjectures.PlaquetteCurves
