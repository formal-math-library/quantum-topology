/-
The pieces of the surface cut along a path round a solid torus.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.EdgeChains
import Canon.Lemmas.FurtherNotions.BoundaryStrings.PathPiece
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.PieceGenus

/-!
# The pieces of the cut surface beside an essential path

If a closed path just above the surface is not null-homologous, then the same piece of the surface
cut along all curves lies on both its sides: otherwise the boundary of this piece would express the
path by two-cells. So the path does not separate the surface cut along the two-cells.

## Main results

* `FurtherTheorems.WalkerWang.card_pieces_eq`
-/

open CombinatorialMapB Function LatticeConjectures LatticeConjectures.PlaquetteCurves
  FurtherNotions.BoundaryStrings FurtherNotions.WalkerWang

namespace FurtherTheorems.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P Q : Type*} {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {ι : P → Q}
  {f : ∀ d c top, Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
    Fin (Γ.sidePoints K.mid K.corner d c top)}

/-- If every further point of `K` has one piece on both sides, then `K` has no more pieces than
`L`. -/
theorem card_pieces_le_of_subsystem (h : IsSubsystem ι L K f)
    (hx : ∀ x, (∀ y, mapPoint f y ≠ x) →
      Quot.mk K.AreAdjacent (gapBefore K x) = Quot.mk _ (gapAfter K x)) :
    Nat.card (Quot K.AreAdjacent) ≤ Nat.card (Quot L.AreAdjacent) := by
  let piece := Quot.mk K.AreAdjacent
  let φ : L.Gap → Quot K.AreAdjacent := fun g =>
    piece ⟨g.1, g.2.1, g.2.2.1, Fin.cases 0 (fun j => (f _ _ _ j).succ) g.2.2.2⟩
  have key : ∀ d c t (k : Fin (Γ.sidePoints K.mid K.corner d c t + 1))
      (i : Fin (Γ.sidePoints L.mid L.corner d c t + 1)),
      (∀ j, (f d c t j).castSucc < k ↔ j.castSucc < i) → piece ⟨d, c, t, k⟩ = φ ⟨d, c, t, i⟩ := by
    intro d c t k
    induction k using Fin.induction with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by
        induction i using Fin.cases with
        | zero => rfl
        | succ j => exact absurd ((hi j).2 (Fin.castSucc_lt_succ)) (Fin.not_lt_zero _)
      rfl
    | succ k ih =>
      intro i hi
      by_cases hk : ∃ j, f d c t j = k
      · obtain ⟨j, rfl⟩ := hk
        obtain rfl : i = j.succ := by
          have h₁ := (hi j).1 Fin.castSucc_lt_succ
          refine le_antisymm (not_lt.1 fun h₂ => ?_) (Fin.castSucc_lt_iff_succ_le.1 h₁)
          have h₃ : (j : ℕ) + 1 < i := h₂
          have h₄ := (hi ⟨j + 1, by omega⟩).2 h₃
          have h₅ : f d c t j < f d c t ⟨j + 1, by omega⟩ :=
            (f d c t).strictMono (Nat.lt_succ_self (j : ℕ))
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h₄ h₅
          omega
        rfl
      · refine Eq.trans ?_ (ih i fun j => ?_)
        · refine (hx ⟨d, c, t, k⟩ ?_).symm
          rintro ⟨d', c', t', j⟩ hy
          obtain rfl : d' = d := congrArg (fun x => x.1) hy
          obtain rfl : c' = c := congrArg (fun x => x.2.1) hy
          obtain rfl : t' = t := congrArg (fun x => x.2.2.1) hy
          exact hk ⟨j, by simpa [mapPoint] using hy⟩
        · rw [← hi j]
          have : (f d c t j : ℕ) ≠ k := fun e => hk ⟨j, Fin.ext e⟩
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          omega
  have hbefore : ∀ y, φ (gapBefore L y) = piece (gapBefore K (mapPoint f y)) := fun y =>
    (key _ _ _ _ _ fun j => by
      simp [mapPoint]).symm
  have hlast : ∀ d c t, φ ⟨d, c, t, Fin.last _⟩ = piece ⟨d, c, t, Fin.last _⟩ := fun d c t =>
    (key _ _ _ _ _ fun j => iff_of_true (Fin.castSucc_lt_last _) (Fin.castSucc_lt_last _)).symm
  have hafter : ∀ y, φ (gapAfter L y) = piece (gapAfter K (mapPoint f y)) := fun y => rfl
  have hjoin : ∀ b, piece b = piece (K.joinGap b) := fun b => Quot.sound (Or.inl rfl)
  refine Nat.card_le_card_of_surjective (Quot.lift φ ?_) fun q => ?_
  · rintro a b (rfl | ⟨d, t, rfl, rfl⟩ | ⟨d, t, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · rcases eq_gapBefore_or_last L a with ⟨x, rfl⟩ | ha
      · rw [hbefore, hjoin, joinGap_gapBefore, joinGap_gapBefore, ← h.2.1]
        change (piece (if x.2.1 then _ else _)) = _
        cases x.2.1
        · exact (hafter _).symm
        · exact (hbefore _).symm
      · obtain ⟨d, s, t, i⟩ := a
        dsimp only at ha
        rw [ha, hlast, hjoin]
        cases s
        · rw [joinGap_mid_last, joinGap_mid_last]
          rfl
        · exact (hlast d true (!t)).symm
    · rw [hlast]
      exact Quot.sound (Or.inr (Or.inl ⟨d, t, rfl, rfl⟩))
    · rw [hlast]
      exact Quot.sound (Or.inr (Or.inr (Or.inl ⟨d, t, rfl, rfl⟩)))
    · change φ (gapAfter L x) = φ (gapBefore L (L.chord x))
      rw [hbefore, h.1]
      exact Quot.sound (Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl⟩)))
  · obtain ⟨b, rfl⟩ := Quot.exists_rep q
    rcases eq_gapBefore_or_last K b with ⟨x, rfl⟩ | hb
    · obtain ⟨i, hi⟩ := exists_isGapAt f x
      exact ⟨Quot.mk _ ⟨_, _, _, i⟩, (key _ _ _ _ _ fun j => by
        rw [← hi j]; exact Fin.castSucc_lt_castSucc_iff).symm⟩
    · rw [hb]
      exact ⟨Quot.mk _ ⟨_, _, _, Fin.last _⟩, hlast _ _ _⟩

open Classical in
/-- If the chain of a further curve is no combination of those of the two-cells, then the same piece
lies on both sides of each further point. -/
theorem piece_eq_of_forall_ne {K : PlaquetteCurves Γ (Option P)} [Fintype P]
    {f : ∀ d c top, Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
      Fin (Γ.sidePoints K.mid K.corner d c top)} (h : IsSubsystem some L K f)
    (hn : ∀ n : P → ℤ, edgeChain (K.loop none) ≠ ∑ p, n p • edgeChain (L.loop p))
    {x : Γ.SidePoint K.mid K.corner} (hx : ∀ y, mapPoint f y ≠ x) :
    Quot.mk K.AreAdjacent (gapBefore K x) = Quot.mk _ (gapAfter K x) := by
  by_contra hne
  let s := pieceJump K fun q => if q = Quot.mk _ (gapAfter K x) then (1 : ℤ) else 0
  have hs : curveWeight K.chord joinPoint K.start (s ∘ K.start) = s :=
    K.isCurveFamily.curveWeight_comp_start ⟨pieceJump_chord _, pieceJump_joinPoint _⟩
  have hsx : s x = 1 ∨ s x = -1 := by
    simp only [s, pieceJump, AddMonoidHom.mk'_apply, sheetJump, if_neg hne]
    split_ifs <;> simp
  have hloop : ∀ p y, y ∈ K.loop (some p) → ∃ z, mapPoint f z = y := fun p y hy => by
    rw [loop_subsystem h.1 h.2.1 h.2.2] at hy
    obtain ⟨z, -, hz⟩ := List.mem_map.1 hy
    exact ⟨z, hz⟩
  have hnone : s (K.start none) = 1 ∨ s (K.start none) = -1 := by
    obtain ⟨_ | p, hp⟩ := K.isCurveFamily.exists_entersAt x
    · rw [← hs] at hsx
      rcases hp with hp | hp
      · rwa [K.isCurveFamily.curveWeight_of_entersAt _ hp] at hsx
      · rw [K.isCurveFamily.curveWeight_of_leavesAt _ hp] at hsx
        exact hsx.symm.imp (fun h => neg_injective h) neg_eq_iff_eq_neg.1
    · simp only [K.entersAt_iff_mem_loop] at hp
      rcases hp with hp | hp
      · obtain ⟨z, hz⟩ := hloop p _ hp
        exact absurd hz (hx z)
      · obtain ⟨z, hz⟩ := hloop p _ hp
        exact absurd (by rw [h.1, hz, K.chord_chord]) (hx (L.chord z))
  have hzero := ((exists_pieceJump_eq_iff K (s := s) (pieceJump_chord _) (pieceJump_joinPoint _)).1
    ⟨_, rfl⟩).1
  refine hn (fun p => -s (K.start none) * s (K.start (some p))) (funext fun d => ?_)
  have h₁ := hzero d
  rw [← hs, sum_curveWeight, Fintype.sum_option] at h₁
  simp only [comp_apply, edgeChain_subsystem h] at h₁
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rcases hnone with hnone | hnone <;> rw [hnone] at h₁ ⊢ <;> linarith

/-- **A closed path that is not null-homologous does not separate the boundary.** The surface cut
along the curves of the two-cells and along the path has as many pieces as without the path. -/
theorem card_pieces_eq [DecidableEq V] [Fintype P] {X : Type*} [TopologicalSpace X]
    {S : LatticeIn L X} {K : PlaquetteCurves Γ (Option P)} {C : SurfacePath S K some none}
    (hcard : Nat.card V + Nat.card P + 1 = Nat.card E + Nat.card (Quot L.AreAdjacent))
    (hC : C.stop = C.start)
    (hn : ∀ n : P → ℤ, edgeChain (C.start :: C.inner) ≠ ∑ p, n p • edgeChain (L.loop p)) :
    Nat.card (Quot K.AreAdjacent) = Nat.card (Quot L.AreAdjacent) := by
  obtain ⟨f, hf, -⟩ := C.isAbove
  refine le_antisymm (card_pieces_le_of_subsystem hf fun x hx =>
    piece_eq_of_forall_ne hf (C.loop_none hC ▸ hn) hx) ?_
  have : Finite V := Finite.of_surjective Γ.vert Γ.vert_surjective
  have : Fintype E := by
    classical
    exact Fintype.ofSurjective Γ.edge Γ.edge_surjective
  have := Fintype.ofFinite (Quot K.AreAdjacent)
  have h₁ := card_add_sum_pieceGenus K
  rw [Finite.card_option] at h₁
  omega

end FurtherTheorems.WalkerWang
