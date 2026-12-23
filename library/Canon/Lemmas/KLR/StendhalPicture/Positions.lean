import Canon.Lemmas.KLR.StendhalPicture.Bend
import Canon.Lemmas.KLR.StendhalPicture.Rows

/-!
# Standard positions of the strands in a row

The strands of a row are put at standard horizontal positions. A crossing that leads from one row to
another then makes the two strands partners that change places.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open StendhalDiagram (Piece Neighbours)
open StendhalPicture (Pairing)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StrandRow

variable (r : StrandRow l ν)

/-- The standard horizontal positions of the strands in the row `r`. -/
noncomputable def pos : Strand l ν → ℝ :=
  Sum.elim (fun m => 2 * (r.kappa m : ℕ) + (m : ℕ) / (l + 1)) fun a => 2 * (r.order.symm a : ℕ) + 1

theorem frac_nonneg (m : Fin l) : (0 : ℝ) ≤ (m : ℕ) / (l + 1) := by positivity

theorem frac_lt (m : Fin l) : ((m : ℕ) : ℝ) / (l + 1) < 1 := by
  rw [div_lt_one (by positivity)]
  exact_mod_cast m.isLt.trans (Nat.lt_succ_self l)

theorem pos_black_lt_black (a b : Fin (Multiset.card ν)) :
    r.pos (Sum.inr a) < r.pos (Sum.inr b) ↔ (r.order.symm a : ℕ) < r.order.symm b := by
  show (2 * ((r.order.symm a : ℕ) : ℝ) + 1 < 2 * ((r.order.symm b : ℕ) : ℝ) + 1) ↔ _
  rw [← Nat.cast_lt (α := ℝ)]
  constructor <;> intro h <;> linarith

theorem pos_black_lt_red (a : Fin (Multiset.card ν)) (m : Fin l) :
    r.pos (Sum.inr a) < r.pos (Sum.inl m) ↔ (r.order.symm a : ℕ) < r.kappa m := by
  show (2 * ((r.order.symm a : ℕ) : ℝ) + 1 < 2 * ((r.kappa m : ℕ) : ℝ) + (m : ℕ) / (l + 1)) ↔ _
  have h0 := frac_nonneg m
  have h1 := frac_lt m
  constructor
  · intro h
    have h2 : ((r.order.symm a : ℕ) : ℝ) < (r.kappa m : ℕ) := by linarith
    exact_mod_cast h2
  · intro h
    have h2 : ((r.order.symm a : ℕ) : ℝ) + 1 ≤ (r.kappa m : ℕ) := by exact_mod_cast h
    linarith

theorem pos_red_lt_black (m : Fin l) (a : Fin (Multiset.card ν)) :
    r.pos (Sum.inl m) < r.pos (Sum.inr a) ↔ (r.kappa m : ℕ) ≤ r.order.symm a := by
  show (2 * ((r.kappa m : ℕ) : ℝ) + (m : ℕ) / (l + 1) < 2 * ((r.order.symm a : ℕ) : ℝ) + 1) ↔ _
  have h0 := frac_nonneg m
  have h1 := frac_lt m
  constructor
  · intro h
    by_contra! h2
    have h3 : ((r.order.symm a : ℕ) : ℝ) + 1 ≤ (r.kappa m : ℕ) := by exact_mod_cast h2
    linarith
  · intro h
    have h2 : ((r.kappa m : ℕ) : ℝ) ≤ (r.order.symm a : ℕ) := by exact_mod_cast h
    linarith

theorem pos_red_lt_red (m m' : Fin l) :
    r.pos (Sum.inl m) < r.pos (Sum.inl m') ↔ m < m' := by
  have key : ∀ {m m' : Fin l}, m < m' → r.pos (Sum.inl m) < r.pos (Sum.inl m') := fun {m m'} h => by
    show 2 * ((r.kappa m : ℕ) : ℝ) + (m : ℕ) / (l + 1) <
      2 * ((r.kappa m' : ℕ) : ℝ) + (m' : ℕ) / (l + 1)
    have h1 : ((r.kappa m : ℕ) : ℝ) ≤ (r.kappa m' : ℕ) := by exact_mod_cast r.kappa.monotone h.le
    have h2 : ((m : ℕ) : ℝ) / (l + 1) < (m' : ℕ) / (l + 1) := by
      have : ((m : ℕ) : ℝ) < (m' : ℕ) := by exact_mod_cast h
      gcongr
    linarith
  refine ⟨fun h => ?_, key⟩
  by_contra! h'
  rcases h'.eq_or_lt with rfl | h'
  · exact lt_irrefl _ h
  · exact lt_asymm h (key h')

theorem pos_injective : Function.Injective r.pos := by
  intro s t h
  rcases s with m | a <;> rcases t with m' | b
  · have h1 := (r.pos_red_lt_red m m').not.1 h.not_lt
    have h2 := (r.pos_red_lt_red m' m).not.1 h.not_gt
    exact congrArg _ (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
  · have h1 := (r.pos_red_lt_black m b).not.1 h.not_lt
    have h2 := (r.pos_black_lt_red b m).not.1 h.not_gt
    omega
  · have h1 := (r.pos_red_lt_black m' a).not.1 h.not_gt
    have h2 := (r.pos_black_lt_red a m').not.1 h.not_lt
    omega
  · have h1 := (r.pos_black_lt_black a b).not.1 h.not_lt
    have h2 := (r.pos_black_lt_black b a).not.1 h.not_gt
    have h3 : r.order.symm a = r.order.symm b := Fin.ext (by omega)
    exact congrArg _ (r.order.symm.injective h3)

/-- The strands at the standard positions of a row stand in this row. -/
theorem fits_pos : r.Fits r.pos :=
  ⟨fun i j hij => (r.pos_black_lt_black _ _).2 (by simpa using hij), fun m j => by
    rw [pos_black_lt_red, Equiv.symm_apply_apply]⟩

/-- The permutation that exchanges the two strands of an event. -/
def swapOf : Sym2 (Strand l ν) → Equiv.Perm (Strand l ν) :=
  Sym2.lift ⟨fun s t => Equiv.swap s t, fun s t => Equiv.swap_comm s t⟩

@[simp]
theorem swapOf_mk (s t : Strand l ν) : swapOf s(s, t) = Equiv.swap s t := rfl

end StrandRow

namespace StendhalPicture.Pairing

variable {q q' : Equiv.Perm (Strand l ν)} {x x' x'' : Strand l ν → ℝ}

/-- Without partners nothing moves. -/
theorem one (hx : Function.Injective x) : Pairing 1 x x where
  involutive _ := rfl
  not_red _ _ h := (Sum.inl_injective h).symm
  injective := hx
  lt_iff_of_eq _ hs := absurd rfl hs
  lt_iff_of_ne _ _ _ := Iff.rfl
  lt_iff_lt _ _ _ _ := Iff.rfl

/-- The way back. -/
theorem symm (h : Pairing q x x') (hx' : Function.Injective x') : Pairing q x' x where
  involutive := h.involutive
  not_red := h.not_red
  injective := hx'
  lt_iff_of_eq s hs := by
    have := h.lt_iff_of_eq (q s) (by rw [h.involutive]; exact hs.symm)
    rw [h.involutive] at this
    exact this.symm
  lt_iff_of_ne s t hst := (h.lt_iff_of_ne s t hst).symm
  lt_iff_lt s t hts hst := by
    rw [← h.lt_iff_of_ne s t hst, h.lt_iff_lt s t hts hst,
      h.lt_iff_of_ne (q s) t (by rwa [h.involutive])]

/-- Partners on different strands can change places at the same time. -/
theorem mul (h : Pairing q x x') (h' : Pairing q' x' x'') (hq : ∀ s, q s = s ∨ q' s = s) :
    Pairing (q * q') x x'' := by
  have h1 : ∀ s, q' s = s → (q * q') s = q s := fun s hs => congrArg q hs
  have h2 : ∀ s, q' s ≠ s → q s = s ∧ (q * q') s = q' s := fun s hs => by
    refine ⟨(hq s).resolve_right hs, ((hq (q' s)).resolve_right fun e => hs ?_)⟩
    rw [h'.involutive] at e; exact e.symm
  refine ⟨fun s => ?_, fun m m' e => ?_, h.injective, fun s hs => ?_, fun s t hst => ?_,
    fun s t hts hst => ?_⟩
  · by_cases hs : q' s = s
    · rw [h1 s hs]
      by_cases hs' : q s = s
      · rw [hs', h1 s hs, hs']
      · rw [h1 (q s) ((hq (q s)).resolve_left fun e => hs' (by
          rw [h.involutive] at e; exact e.symm)), h.involutive]
    · rw [(h2 s hs).2, (h2 (q' s) fun e => hs (by
        rw [h'.involutive] at e; exact e.symm)).2, h'.involutive]
  · by_cases hs : q' (Sum.inl m) = Sum.inl m
    · rw [h1 _ hs] at e; exact h.not_red m m' e
    · rw [(h2 _ hs).2] at e; exact h'.not_red m m' e
  · by_cases hs' : q' s = s
    · rw [h1 s hs'] at hs ⊢
      rw [h.lt_iff_of_eq s hs]
      refine h'.lt_iff_of_ne _ _ fun e => hs ?_
      rw [← (hq (q s)).resolve_left fun e' => hs (by rw [h.involutive] at e'; exact e'.symm)]
      exact e.symm
    · rw [(h2 s hs').2]
      rw [h.lt_iff_of_ne s _ (by rw [(h2 s hs').1]; exact hs')]
      exact h'.lt_iff_of_eq s hs'
  · rcases eq_or_ne t s with rfl | hts
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    by_cases hs : q' s = s
    · rw [h1 s hs] at hst
      rw [h.lt_iff_of_ne s t hst, h'.lt_iff_of_ne s t (by rwa [hs])]
    · rw [(h2 s hs).2] at hst
      rw [h.lt_iff_of_ne s t (by rwa [(h2 s hs).1]), h'.lt_iff_of_ne s t hst]
  · by_cases hs : q' s = s
    · rw [h1 s hs] at hst ⊢
      exact h.lt_iff_lt s t hts hst
    · have h3 := h2 s hs
      rw [h3.2] at hst ⊢
      have h4 : q (q' s) = q' s := h3.2
      rw [h.lt_iff_of_ne s t (by rwa [h3.1]), h.lt_iff_of_ne (q' s) t (by rwa [h4])]
      exact h'.lt_iff_lt s t hts hst

/-- Two neighbouring strands that change places while the others keep their order are partners. -/
theorem of_swap {s t : Strand l ν} (hx : Function.Injective x)
    (hred : ∀ m m', s(s, t) ≠ s(Sum.inl m, Sum.inl m'))
    (h1 : ∀ u v, s(u, v) ≠ s(s, t) → (x u < x v ↔ x' u < x' v)) (h2 : x s < x t) (h2' : x' t < x' s)
    (h3 : ∀ u, u ≠ s → u ≠ t → (x u < x s ↔ x u < x t)) : Pairing (Equiv.swap s t) x x' := by
  have hst : s ≠ t := fun e => h2.ne (by rw [e])
  have hsym : ∀ u v, v ≠ Equiv.swap s t u → u ≠ v → s(u, v) ≠ s(s, t) := fun u v huv hne e => by
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv (Equiv.swap_apply_left _ _).symm
    · exact huv (Equiv.swap_apply_right _ _).symm
  have h3' : ∀ u, u ≠ s → u ≠ t → (x s < x u ↔ x t < x u) := fun u hus hut => by
    rw [← not_iff_not, not_lt, not_lt, (hx.ne hus).le_iff_lt, (hx.ne hut).le_iff_lt, h3 u hus hut]
  refine ⟨Equiv.swap_apply_self s t, fun m m' e => ?_, hx, fun u hu => ?_, fun u v huv => ?_,
    fun u v hvu huv => ?_⟩
  · by_contra hne
    have hu : Sum.inl m = s ∨ Sum.inl m = t := by
      by_contra! hu
      rw [Equiv.swap_apply_of_ne_of_ne hu.1 hu.2] at e
      exact hne (Sum.inl_injective e).symm
    rcases hu with rfl | rfl
    · rw [Equiv.swap_apply_left] at e
      exact hred m m' (by rw [e])
    · rw [Equiv.swap_apply_right] at e
      exact hred m' m (by rw [e])
  · have hu' : u = s ∨ u = t := by
      by_contra! hu'
      exact hu (Equiv.swap_apply_of_ne_of_ne hu'.1 hu'.2)
    rcases hu' with rfl | rfl
    · rw [Equiv.swap_apply_left]; exact iff_of_true h2 h2'
    · rw [Equiv.swap_apply_right]; exact iff_of_false (lt_asymm h2) (lt_asymm h2')
  · rcases eq_or_ne u v with rfl | hne
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · exact h1 u v (hsym u v huv hne)
  · rcases eq_or_ne u s with rfl | hus
    · rw [Equiv.swap_apply_left] at huv ⊢
      exact h3' v hvu huv
    · rcases eq_or_ne u t with rfl | hut
      · rw [Equiv.swap_apply_right] at huv ⊢
        exact (h3' v huv hvu).symm
      · rw [Equiv.swap_apply_of_ne_of_ne hus hut]

end StendhalPicture.Pairing

namespace StrandRow

variable {i : Seq ν} {r r' : StrandRow l ν} {e : Sym2 (Strand l ν)} {p : Piece lam ν}

/-- A black strand that crosses a red one is its partner. -/
theorem pairing_of_step (m : Fin l) (ho : r'.order = r.order)
    (h : (r.triple i : StendhalTriple lam ν).Step m (r'.triple i)) :
    Pairing (Equiv.swap (Sum.inl m) (Sum.inr (r.order h.strand))) r.pos r'.pos := by
  have hb : (r.order.symm (r.order h.strand) : ℕ) = r.kappa m := by
    rw [Equiv.symm_apply_apply]; rfl
  have hk : (r'.kappa m : ℕ) = r.kappa m + 1 := h.2.1
  have hk' : ∀ m', m' ≠ m → r'.kappa m' = r.kappa m' := h.2.2
  set b := r.order h.strand with hbdef
  refine Pairing.of_swap r.pos_injective (by simp) (fun u v huv => ?_) ?_ ?_ fun u hum hub => ?_
  · rcases u with m₁ | a <;> rcases v with m₂ | c
    · rw [pos_red_lt_red, pos_red_lt_red]
    · rw [pos_red_lt_black, pos_red_lt_black, ho]
      rcases eq_or_ne m₁ m with rfl | hm
      · have hc : (r.order.symm c : ℕ) ≠ r.kappa m₁ := fun e => huv (by
          have : r.order.symm c = r.order.symm b := Fin.ext (e.trans hb.symm)
          rw [r.order.symm.injective this])
        omega
      · rw [hk' m₁ hm]
    · rw [pos_black_lt_red, pos_black_lt_red, ho]
      rcases eq_or_ne m₂ m with rfl | hm
      · have hc : (r.order.symm a : ℕ) ≠ r.kappa m₂ := fun e => huv (by
          have : r.order.symm a = r.order.symm b := Fin.ext (e.trans hb.symm)
          rw [r.order.symm.injective this, Sym2.eq_swap])
        omega
      · rw [hk' m₂ hm]
    · rw [pos_black_lt_black, pos_black_lt_black, ho]
  · rw [pos_red_lt_black]; omega
  · rw [pos_black_lt_red, ho]; omega
  · rcases u with m₁ | a
    · rw [pos_red_lt_red, pos_red_lt_black, hb]
      have hm : m₁ ≠ m := fun e => hum (by rw [e])
      constructor
      · intro hlt
        exact_mod_cast r.kappa.monotone hlt.le
      · intro hle
        by_contra! hlt
        have h1 := r'.kappa.monotone hlt
        rw [hk' m₁ hm] at h1
        have h2 : (r'.kappa m : ℕ) ≤ r.kappa m₁ := h1
        omega
    · rw [pos_black_lt_red, pos_black_lt_black, hb]

/-- The strands of a crossing are partners that change places. -/
theorem Draws.pairing (h : Draws i r e p r') : Pairing (swapOf e) r.pos r'.pos := by
  cases h with
  | dot _ j => rw [swapOf_mk, Equiv.swap_self]; exact Pairing.one r.pos_injective
  | cross _ j hn =>
    have hm : ∀ m, (r.kappa m : ℕ) ≠ j + 1 := StendhalTriple.adjacent_of_neighbours hn
    set r' : StrandRow l ν := ⟨(Equiv.swap (lo j) (hi j)).trans r.order, r.kappa⟩ with hr'
    have ho : ∀ a, (r'.order.symm a : ℕ) = if (r.order.symm a : ℕ) = j then (j : ℕ) + 1 else
        if (r.order.symm a : ℕ) = j + 1 then (j : ℕ) else r.order.symm a := fun a => by
      rw [← val_swap]; rfl
    have hlo : (r.order.symm (r.order (lo j)) : ℕ) = j := by rw [Equiv.symm_apply_apply]; rfl
    have hhi : (r.order.symm (r.order (hi j)) : ℕ) = j + 1 := by rw [Equiv.symm_apply_apply]; rfl
    have hk : r'.kappa = r.kappa := rfl
    refine Pairing.of_swap r.pos_injective (by simp) (fun u v huv => ?_) ?_ ?_ fun u hua hub => ?_
    · rcases u with m₁ | a <;> rcases v with m₂ | c
      · rw [pos_red_lt_red, pos_red_lt_red]
      · rw [pos_red_lt_black, pos_red_lt_black, ho, hk]
        have := hm m₁
        split_ifs <;> omega
      · rw [pos_black_lt_red, pos_black_lt_red, ho, hk]
        have := hm m₂
        split_ifs <;> omega
      · rw [pos_black_lt_black, pos_black_lt_black, ho, ho]
        have h1 : ∀ {a}, (r.order.symm a : ℕ) = j → a = r.order (lo j) := fun {a} h => by
          rw [← Equiv.symm_apply_eq]; exact Fin.ext h
        have h2 : ∀ {a}, (r.order.symm a : ℕ) = j + 1 → a = r.order (hi j) := fun {a} h => by
          rw [← Equiv.symm_apply_eq]; exact Fin.ext h
        have h3 : ¬ ((r.order.symm a : ℕ) = j ∧ (r.order.symm c : ℕ) = j + 1) := fun h => huv (by
          rw [h1 h.1, h2 h.2])
        have h4 : ¬ ((r.order.symm a : ℕ) = j + 1 ∧ (r.order.symm c : ℕ) = j) := fun h => huv (by
          rw [h2 h.1, h1 h.2, Sym2.eq_swap])
        split_ifs <;> omega
    · rw [pos_black_lt_black, hlo, hhi]; exact Nat.lt_succ_self _
    · rw [pos_black_lt_black, ho, ho, hlo, hhi]; simp
    · rcases u with m₁ | a
      · rw [pos_red_lt_black, pos_red_lt_black, hlo, hhi]
        have := hm m₁
        omega
      · rw [pos_black_lt_black, pos_black_lt_black, hlo, hhi]
        have h1 : (r.order.symm a : ℕ) ≠ j := fun h => hua (by
          rw [show a = r.order (lo j) by rw [← Equiv.symm_apply_eq]; exact Fin.ext h])
        omega
  | left _ _ m ho h => exact pairing_of_step m ho h
  | right _ _ m ho h => exact (pairing_of_step m ho h).symm (pos_injective _)

end StrandRow

end KLR
