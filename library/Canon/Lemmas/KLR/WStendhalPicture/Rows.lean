import Canon.Lemmas.KLR.StendhalPicture.Realise
import Canon.Lemmas.KLR.WStendhalPicture.Basic

/-!
# The rows of a drawn `w`-Stendhal diagram

Strands at pairwise different horizontal positions stand in a row. When two neighbouring strands
change places and all the others keep their order, the new row arises from the old one by drawing
the crossing of the two strands, and every crossing arises in this way.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open StendhalPicture (Pairing)
open WStendhalDiagram (Piece)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The neighbouring strands `s` and `t` change places on the way from the positions `x` to the
positions `x'`, and the other strands keep their order. -/
structure Adjacent {S : Type*} (s t : S) (x x' : S → ℝ) : Prop where
  /-- The strand `s` is on the left of `t` at first. -/
  lt : x s < x t
  /-- The strand `t` is on the left of `s` in the end. -/
  lt' : x' t < x' s
  /-- The other strands keep their order. -/
  lt_iff_of_ne : ∀ u v, s(u, v) ≠ s(s, t) → (x u < x v ↔ x' u < x' v)
  /-- No strand stands between them. -/
  lt_iff_lt : ∀ u, u ≠ s → u ≠ t → (x u < x s ↔ x u < x t)

namespace Adjacent

variable {S S' : Type*} {s t : S} {x x' y y' : S → ℝ}

theorem ne (h : Adjacent s t x x') : s ≠ t := fun e => h.lt.ne (by rw [e])

theorem comp (e : S' ≃ S) (h : Adjacent s t x x') :
    Adjacent (e.symm s) (e.symm t) (x ∘ e) (x' ∘ e) where
  lt := by simpa using h.lt
  lt' := by simpa using h.lt'
  lt_iff_of_ne u v huv := h.lt_iff_of_ne _ _ fun h' => huv <| by
    simpa using congrArg (Sym2.map e.symm) h'
  lt_iff_lt u hs ht := by
    have := h.lt_iff_lt (e u) (fun h => hs (by simp [← h])) fun h => ht (by simp [← h])
    simpa using this

theorem congr (h : Adjacent s t x x') (hx : ∀ u v, x u < x v ↔ y u < y v)
    (hx' : ∀ u v, x' u < x' v ↔ y' u < y' v) : Adjacent s t y y' where
  lt := (hx _ _).1 h.lt
  lt' := (hx' _ _).1 h.lt'
  lt_iff_of_ne u v huv := by rw [← hx, ← hx', h.lt_iff_of_ne u v huv]
  lt_iff_lt u hs ht := by rw [← hx, ← hx, h.lt_iff_lt u hs ht]

/-- The order of the strands after they have changed places is determined by the one before. -/
theorem lt_iff_lt' (h : Adjacent s t x x') (h' : Adjacent s t y y')
    (hxy : ∀ u v, x u < x v ↔ y u < y v) (u v : S) : x' u < x' v ↔ y' u < y' v := by
  by_cases e : s(u, v) = s(s, t)
  · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact iff_of_false h.lt'.not_gt h'.lt'.not_gt
    · exact iff_of_true h.lt' h'.lt'
  · rw [← h.lt_iff_of_ne u v e, ← h'.lt_iff_of_ne u v e, hxy]

end Adjacent

/-- Two partners are neighbours that change places. -/
theorem StendhalPicture.Pairing.adjacent {s t : Strand l ν} {x x' : Strand l ν → ℝ}
    (h : Pairing (Equiv.swap s t) x x') (hst : x s < x t) : Adjacent s t x x' := by
  have hne : t ≠ s := fun e => hst.ne' (by rw [e])
  refine ⟨hst, ?_, fun u v huv => ?_, fun u hus hut => ?_⟩
  · have := h.lt_iff_of_eq s (by rwa [Equiv.swap_apply_left])
    rw [Equiv.swap_apply_left] at this
    exact this.1 hst
  · rcases eq_or_ne v u with rfl | hvu
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    refine h.lt_iff_of_ne u v fun e => huv ?_
    rcases eq_or_ne u s with rfl | hus
    · rw [e, Equiv.swap_apply_left]
    rcases eq_or_ne u t with rfl | hut
    · rw [e, Equiv.swap_apply_right, Sym2.eq_swap]
    · exact absurd (e.trans (Equiv.swap_apply_of_ne_of_ne hus hut)) hvu
  · have := h.lt_iff_lt s u hus (by rwa [Equiv.swap_apply_left])
    rw [Equiv.swap_apply_left] at this
    rw [← not_iff_not, not_lt, not_lt, (h.injective.ne hus.symm).le_iff_lt,
      (h.injective.ne hut.symm).le_iff_lt, this]

/-- An event is a dot or a crossing of two neighbouring strands. -/
theorem StrandRow.Draws.adjacent {i : Seq ν} {r r' : StrandRow l ν} {e : Sym2 (Strand l ν)}
    {p : StendhalDiagram.Piece lam ν} (h : StrandRow.Draws i r e p r') :
    (r' = r ∧ ∃ a, e = s(Sum.inr a, Sum.inr a)) ∨
      ∃ s t, e = s(s, t) ∧ Adjacent s t r.pos r'.pos := by
  have key {s t : Strand l ν} (he : e = s(s, t)) (hst : s ≠ t) :
      ∃ s t, e = s(s, t) ∧ Adjacent s t r.pos r'.pos := by
    have hp := h.pairing
    rw [he, StrandRow.swapOf_mk] at hp
    rcases (r.pos_injective.ne hst).lt_or_gt with hlt | hlt
    · exact ⟨s, t, he, hp.adjacent hlt⟩
    · rw [Equiv.swap_comm] at hp
      exact ⟨t, s, he.trans Sym2.eq_swap, hp.adjacent hlt⟩
  cases h with
  | dot _ j => exact Or.inl ⟨rfl, _, rfl⟩
  | cross _ j hn =>
    exact Or.inr (key rfl fun e => by simp [lo, hi, Fin.ext_iff] at e)
  | left _ _ m ho h => exact Or.inr (key rfl Sum.inl_ne_inr)
  | right _ _ m ho h => exact Or.inr (key rfl Sum.inl_ne_inr)

namespace WStrandRow

/-- The strands at the horizontal positions `x` stand in the row `r`. -/
structure Fits (r : WStrandRow l ν) (x : Strand l ν → ℝ) : Prop where
  /-- The strands stand in the row, when the red ones are numbered by their places. -/
  strandRow : r.toStrandRow.Fits fun s => x (Sum.map r.red id s)
  /-- The red strands are listed from the left. -/
  strictMono : StrictMono fun m => x (Sum.inl (r.red m))

variable {r r' : WStrandRow l ν} {x x' : Strand l ν → ℝ}

/-- The order of the positions determines the row. -/
theorem Fits.congr (h : r.Fits x) (hx : ∀ s t, x s < x t ↔ x' s < x' t) : r.Fits x' :=
  ⟨h.strandRow.congr fun _ _ => hx _ _, fun _ _ hm => (hx _ _).1 (h.strictMono hm)⟩

/-- The order of the red strands is determined by their positions. -/
theorem red_eq {σ σ' : Equiv.Perm (Fin l)} (h : StrictMono fun m => x (Sum.inl (σ m)))
    (h' : StrictMono fun m => x (Sum.inl (σ' m))) : σ = σ' := by
  have e := Tuple.unique_monotone (f := fun m => x (Sum.inl m)) h.monotone h'.monotone
  have hi : Function.Injective fun m => x (Sum.inl m) := fun a b hab => by
    have := h.injective (a₁ := σ.symm a) (a₂ := σ.symm b) (by simpa using hab)
    simpa using this
  exact Equiv.ext fun j => hi (congrFun e j)

/-- The positions determine the row. -/
theorem Fits.eq (h : r.Fits x) (h' : r'.Fits x) : r = r' := by
  obtain ⟨r, σ⟩ := r
  obtain ⟨r', σ'⟩ := r'
  obtain rfl : σ = σ' := red_eq h.strictMono h'.strictMono
  rw [show r = r' from h.strandRow.eq h'.strandRow]

/-- Strands at different positions stand in the row of these positions. -/
theorem fits_ofPositions (hx : Function.Injective x) : (ofPositions x).Fits x := by
  refine ⟨StrandRow.fits_sort (hx.comp ?_) rfl fun _ => rfl, ?_⟩
  · exact Function.Injective.sumMap (Equiv.injective _) Function.injective_id
  · exact (Tuple.monotone_sort fun m => x (Sum.inl m)).strictMono_of_injective
      (hx.comp (Sum.inl_injective.comp (Equiv.injective _)))

/-- The other name of a strand, when the red ones are numbered by their places. -/
theorem map_map_symm (σ : Equiv.Perm (Fin l)) (s : Strand l ν) :
    Sum.map σ id (Sum.map σ.symm id s) = s := by
  rcases s with m | a <;> simp

/-- Two families of positions with the same row are in the same order. -/
theorem Fits.lt_iff_lt (h : r.Fits x) (h' : r.Fits x') (hx : Function.Injective x)
    (hx' : Function.Injective x') (s t : Strand l ν) : x s < x t ↔ x' s < x' t := by
  have hi : Function.Injective (Sum.map r.red id : Strand l ν → Strand l ν) :=
    Function.Injective.sumMap (Equiv.injective _) Function.injective_id
  have := h.strandRow.lt_iff_lt h'.strandRow (hx.comp hi) (hx'.comp hi)
    (fun _ _ hm => h.strictMono hm) (fun _ _ hm => h'.strictMono hm) (Sum.map r.red.symm id s)
    (Sum.map r.red.symm id t)
  rwa [map_map_symm, map_map_symm] at this

variable (r)

/-- The standard horizontal positions of the strands in the row `r`. -/
noncomputable def pos (s : Strand l ν) : ℝ := r.toStrandRow.pos (Sum.map r.red.symm id s)

theorem pos_map (s : Strand l ν) : r.pos (Sum.map r.red id s) = r.toStrandRow.pos s :=
  congrArg r.toStrandRow.pos (by rcases s with m | a <;> simp)

theorem pos_injective : Function.Injective r.pos :=
  r.toStrandRow.pos_injective.comp
    (Function.Injective.sumMap (Equiv.injective _) Function.injective_id)

theorem fits_pos : r.Fits r.pos := by
  refine ⟨by simpa only [pos_map] using r.toStrandRow.fits_pos, fun m m' h => ?_⟩
  have := (r.toStrandRow.pos_red_lt_red m m').2 h
  rwa [← pos_map, ← pos_map] at this

/-- Two neighbouring red strands that cross change places. -/
theorem adjacent_redCross (r : StrandRow l ν) (σ : Equiv.Perm (Fin l)) (m : Fin (l - 1))
    (h : r.kappa (lo m) = r.kappa (hi m)) :
    Adjacent (Sum.inl (σ (lo m)) : Strand l ν) (Sum.inl (σ (hi m))) (pos ⟨r, σ⟩)
      (pos ⟨r, (Equiv.swap (lo m) (hi m)).trans σ⟩) := by
  have hk (k : Fin l) : r.kappa (Equiv.swap (lo m) (hi m) k) = r.kappa k := by
    rcases eq_or_ne k (lo m) with rfl | h1
    · rw [Equiv.swap_apply_left, h]
    rcases eq_or_ne k (hi m) with rfl | h2
    · rw [Equiv.swap_apply_right, h]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have e1 (k : Fin l) : pos ⟨r, σ⟩ (Sum.inl k) = r.pos (Sum.inl (σ.symm k)) := rfl
  have e2 (k : Fin l) : pos ⟨r, (Equiv.swap (lo m) (hi m)).trans σ⟩ (Sum.inl k) =
    r.pos (Sum.inl (Equiv.swap (lo m) (hi m) (σ.symm k))) := rfl
  have e3 (σ : Equiv.Perm (Fin l)) (a) : pos ⟨r, σ⟩ (Sum.inr a) = r.pos (Sum.inr a) := rfl
  refine ⟨?_, ?_, fun u v huv => ?_, fun u hu hu' => ?_⟩
  · rw [e1, e1, StrandRow.pos_red_lt_red, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Nat.lt_succ_self _
  · rw [e2, e2, StrandRow.pos_red_lt_red, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact Nat.lt_succ_self _
  · rcases u with k | a <;> rcases v with k' | b
    · rw [e1, e1, e2, e2, StrandRow.pos_red_lt_red, StrandRow.pos_red_lt_red, Fin.lt_def,
        Fin.lt_def, StrandRow.val_swap, StrandRow.val_swap]
      have h1 : ¬ ((σ.symm k : ℕ) = m ∧ (σ.symm k' : ℕ) = m + 1) := fun h => huv (by
        rw [← Fin.ext (a := σ.symm k) (b := lo m) h.1, ← Fin.ext (a := σ.symm k') (b := hi m) h.2]
        simp)
      have h2 : ¬ ((σ.symm k' : ℕ) = m ∧ (σ.symm k : ℕ) = m + 1) := fun h => huv (by
        rw [← Fin.ext (a := σ.symm k') (b := lo m) h.1, ← Fin.ext (a := σ.symm k) (b := hi m) h.2]
        simp [Sym2.eq_swap])
      split_ifs <;> omega
    · rw [e1, e2, e3, e3, StrandRow.pos_red_lt_black, StrandRow.pos_red_lt_black, hk]
    · rw [e1, e2, e3, e3, StrandRow.pos_black_lt_red, StrandRow.pos_black_lt_red, hk]
    · rw [e3, e3, e3, e3]
  · rcases u with k | a
    · rw [e1, e1, e1, StrandRow.pos_red_lt_red, StrandRow.pos_red_lt_red, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
      have h1 : σ.symm k ≠ lo m := fun e => hu (by rw [← e, Equiv.apply_symm_apply])
      have h2 : (σ.symm k : ℕ) ≠ m := fun e => h1 (Fin.ext e)
      show (σ.symm k : ℕ) < m ↔ (σ.symm k : ℕ) < m + 1
      omega
    · rw [e1, e1, e3, StrandRow.pos_black_lt_red, StrandRow.pos_black_lt_red,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, h]

variable {r} {i : Seq ν} {e : Sym2 (Strand l ν)} {p : Piece lam ν}

/-- An event is a dot or a crossing of two neighbouring strands. -/
theorem Draws.adjacent (h : Draws i r e p r') : (r' = r ∧ ∃ a, e = s(Sum.inr a, Sum.inr a)) ∨
    ∃ s t, e = s(s, t) ∧ Adjacent s t r.pos r'.pos := by
  cases h with
  | inl σ h =>
    rcases h.adjacent with ⟨rfl, a, rfl⟩ | ⟨s, t, rfl, ha⟩
    · exact Or.inl ⟨rfl, a, rfl⟩
    · exact Or.inr ⟨Sum.map σ id s, Sum.map σ id t, rfl,
        ha.comp (Equiv.sumCongr σ (Equiv.refl _)).symm⟩
  | redCross r σ m h => exact Or.inr ⟨_, _, rfl, adjacent_redCross r σ m h⟩

/-- **A crossing is drawn as a piece.** When two neighbouring strands change places and the other
strands keep their order, their crossing leads from the old row to the new one. -/
theorem Fits.exists_draws (h : r.Fits x) (h' : r'.Fits x') (hx : Function.Injective x)
    {s t : Strand l ν} (ha : Adjacent s t x x') (i : Seq ν) :
    ∃ p : Piece lam ν, Draws i r s(s, t) p r' := by
  obtain ⟨r, σ⟩ := r
  by_cases hred : ∃ m m', s = Sum.inl m ∧ t = Sum.inl m'
  · obtain ⟨m, m', rfl, rfl⟩ := hred
    have hlt : σ.symm m < σ.symm m' := by
      have := h.strictMono.lt_iff_lt (a := σ.symm m) (b := σ.symm m')
      simpa using this.1 (by simpa using ha.lt)
    -- no red strand stands between them
    have hm : (σ.symm m' : ℕ) = σ.symm m + 1 := by
      refine le_antisymm ?_ hlt
      by_contra! h1
      have h2 := (σ.symm m').isLt
      have h3 : x (Sum.inl m) < x (Sum.inl (σ ⟨σ.symm m + 1, by omega⟩)) := by
        have := h.strictMono (a := σ.symm m) (b := ⟨σ.symm m + 1, by omega⟩) (Nat.lt_succ_self _)
        simpa using this
      have h4 : x (Sum.inl (σ ⟨σ.symm m + 1, by omega⟩)) < x (Sum.inl m') := by
        have := h.strictMono (a := ⟨σ.symm m + 1, by omega⟩) (b := σ.symm m') h1
        simpa using this
      exact lt_asymm h3 ((ha.lt_iff_lt _ (fun e => h3.ne' (by rw [e])) fun e =>
        h4.ne (by rw [e])).2 h4)
    obtain ⟨j, hlo, hhi⟩ : ∃ j : Fin (l - 1), lo j = σ.symm m ∧ hi j = σ.symm m' := by
      have h2 := (σ.symm m').isLt
      exact ⟨⟨σ.symm m, by omega⟩, Fin.ext rfl, Fin.ext hm.symm⟩
    have hlo' : σ (lo j) = m := by rw [hlo, Equiv.apply_symm_apply]
    have hhi' : σ (hi j) = m' := by rw [hhi, Equiv.apply_symm_apply]
    -- no black strand stands between them
    have hk : r.kappa (lo j) = r.kappa (hi j) := by
      refine le_antisymm (r.kappa.monotone (Nat.le_succ _)) (not_lt.1 fun hlt => ?_)
      have h2 := (r.kappa (hi j)).is_le
      have h3 : (r.kappa (lo j) : ℕ) < r.kappa (hi j) := hlt
      have h4 := (h.strandRow.lt_kappa_iff (hi j) ⟨r.kappa (lo j), by omega⟩).1 h3
      have h5 := (h.strandRow.lt_kappa_iff (lo j) ⟨r.kappa (lo j), by omega⟩).2
        (by
          have := (ha.lt_iff_lt (Sum.inr (r.order ⟨r.kappa (lo j), by omega⟩)) (by simp)
            (by simp)).2 (by rw [← hhi']; exact h4)
          rw [← hlo'] at this
          exact this)
      exact lt_irrefl _ h5
    have hd := Draws.redCross (lam := lam) (i := i) r σ j hk
    have ha' := adjacent_redCross r σ j hk
    rw [hlo', hhi'] at hd ha'
    have hr := h'.eq ((fits_pos _).congr (ha'.lt_iff_lt' ha (Fits.lt_iff_lt (fits_pos _) h
      (pos_injective _) hx)))
    exact ⟨_, hr ▸ hd⟩
  · obtain ⟨r', σ'⟩ := r'
    obtain rfl : σ = σ' := by
      refine red_eq (x := x') (fun m m' hm => (ha.lt_iff_of_ne _ _ fun e => hred ?_).1
        (h.strictMono hm)) h'.strictMono
      rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      exacts [⟨_, _, e1.symm, e2.symm⟩, ⟨_, _, e2.symm, e1.symm⟩]
    have ha' := ha.comp (Equiv.sumCongr σ (Equiv.refl _))
    have hred' (m m' : Fin l) : s((Equiv.sumCongr σ (Equiv.refl _)).symm s,
        (Equiv.sumCongr σ (Equiv.refl _)).symm t) ≠
          (s(Sum.inl m, Sum.inl m') : Sym2 (Strand l ν)) := fun e => hred <| by
      rcases s with k | a <;> rcases t with k' | b
      · exact ⟨_, _, rfl, rfl⟩
      all_goals simp at e
    obtain ⟨p, hp⟩ := h.strandRow.exists_draws (lam := lam) h'.strandRow (hx.comp
      (Function.Injective.sumMap (Equiv.injective _) Function.injective_id)) hred'
      ha'.lt_iff_of_ne ha'.lt ha'.lt' ha'.lt_iff_lt i
    have := Draws.inl σ hp
    rw [Sym2.map_mk] at this
    rw [← Equiv.apply_symm_apply (Equiv.sumCongr σ (Equiv.refl _)) s,
      ← Equiv.apply_symm_apply (Equiv.sumCongr σ (Equiv.refl _)) t]
    exact ⟨_, this⟩

end WStrandRow

end KLR
