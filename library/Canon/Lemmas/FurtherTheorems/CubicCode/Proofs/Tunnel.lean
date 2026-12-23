/-
Independent generators of Haah's cubic code outside a straight tunnel.
-/
import Canon.Quantum.CubicCode.Proofs.LogicalQubits

/-!
# The generators of the cubic code outside a tunnel

A relation between the `Z`-type generators of the cubic code on the torus of side `L` is a set of
sites whose indicator obeys two recurrences. Together they determine it from its values on a
straight tunnel of length `L` and cross-section `1 × 2`. So the generators outside such a tunnel
are independent, and the quotient `R_L / I_L` has dimension between `1` and `2 L`.

## Main results

* `FurtherTheorems.CubicCode.linearIndepOn_zPattern`: the generators outside a tunnel.
* `FurtherTheorems.CubicCode.finrank_quotient_cubicIdeal_le`,
  `FurtherTheorems.CubicCode.one_le_finrank_quotient_cubicIdeal`: the bounds on the dimension.
-/

namespace FurtherTheorems.CubicCode

open Quantum.CubicCode Module

variable {L : ℕ} [NeZero L]

/-- A set of sites, given by its indicator modulo 2, that obeys the two recurrences of a relation
between the generators is empty if it does not meet the tunnel through `p` along the axis `k` that
is two sites wide along the axis `j`. -/
theorem eq_zero_of_tunnel {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (G : (Fin 3 → ZMod L) → ZMod 2)
    (h₁ : ∀ w, G w + G (w + Pi.single i 1) + G (w + Pi.single j 1) + G (w + Pi.single k 1) = 0)
    (h₂ : ∀ w, G w + G (w + Pi.single i 1 + Pi.single j 1) +
      G (w + Pi.single j 1 + Pi.single k 1) + G (w + Pi.single k 1 + Pi.single i 1) = 0)
    (p : Fin 3 → ZMod L) (hp : ∀ v, v i = p i → (v j = p j ∨ v j = p j + 1) → G v = 0) :
    G = 0 := by
  set a : Fin 3 → ZMod L := Pi.single i 1
  set b : Fin 3 → ZMod L := Pi.single j 1
  set c : Fin 3 → ZMod L := Pi.single k 1
  have ha : a i = 1 := by simp [a]
  have hbi : b i = 0 := by simp [b, hij]
  have hbj : b j = 1 := by simp [b]
  have hci : c i = 0 := by simp [c, hik]
  have hcj : c j = 0 := by simp [c, hjk]
  have two : (2 : ZMod 2) = 0 := rfl
  have h₃ : ∀ w, G (w + b + b) = G w + G (w + b) + G (w + c) + G (w + c + c) + G (w + b + c) := by
    intro w
    have e₁ := h₁ (w + b)
    have e₂ := h₁ (w + c)
    rw [add_right_comm w b a] at e₁
    rw [add_right_comm w c b] at e₂
    linear_combination e₁ + e₂ - h₂ w -
      (G (w + b + c) + G (w + b) + G (w + c) + G (w + c + c)) * two
  have hplane : ∀ n : ℕ, ∀ v, v i = p i → v j = p j + n → G v = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hi hj
      match n, ih, hj with
      | 0, _, hj => exact hp v hi (Or.inl (by simpa using hj))
      | 1, _, hj => exact hp v hi (Or.inr (by simpa using hj))
      | n + 2, ih, hj =>
        obtain ⟨w, rfl⟩ : ∃ w, v = w + b + b := ⟨v - b - b, by abel⟩
        have hwi : w i = p i := by simpa [hbi] using hi
        have hwj : w j = p j + n := by
          simp only [Pi.add_apply, hbj, Nat.cast_add, Nat.cast_ofNat] at hj
          linear_combination hj
        rw [h₃, ih n (by omega) w hwi hwj,
          ih (n + 1) (by omega) (w + b) (by simp [hwi, hbi]) (by simp [hwj, hbj, add_assoc]),
          ih n (by omega) (w + c) (by simp [hwi, hci]) (by simp [hwj, hcj]),
          ih n (by omega) (w + c + c) (by simp [hwi, hci]) (by simp [hwj, hcj]),
          ih (n + 1) (by omega) (w + b + c) (by simp [hwi, hbi, hci])
            (by simp [hwj, hbj, hcj, add_assoc])]
        simp
  have hspace : ∀ n : ℕ, ∀ v, v i = p i + n → G v = 0 := by
    intro n
    induction n with
    | zero =>
      intro v hi
      refine hplane (v j - p j).val v (by simpa using hi) ?_
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    | succ n ih =>
      intro v hi
      obtain ⟨w, rfl⟩ : ∃ w, v = w + a := ⟨v - a, by abel⟩
      have hw : w i = p i + n := by
        simp only [Pi.add_apply, ha, Nat.cast_add, Nat.cast_one] at hi
        linear_combination hi
      have h := h₁ w
      rwa [ih w hw, ih (w + b) (by simp [hw, hbi]), ih (w + c) (by simp [hw, hci]), zero_add,
        add_zero, add_zero] at h
  funext v
  refine hspace (v i - p i).val v ?_
  rw [ZMod.natCast_zmod_val, add_sub_cancel]

/-- The bit at the qubit `(w, j)` of a combination of the `Z`-type generators. -/
theorem sum_smul_zPattern_apply (G : (Fin 3 → ZMod L) → ZMod 2) (w : Fin 3 → ZMod L) (j : Fin 2) :
    (∑ v, G v • zPattern v) (w, j) = ((zOffsets j).map fun o => G (w - o)).sum := by
  rw [Finsupp.finsetSum_apply]
  have : ∀ v, (G v • zPattern v) (w, j) =
      ((zOffsets j).map fun o => if v = w - o then G v else 0).sum := by
    intro v
    rw [Finsupp.smul_apply, zPattern, finsetSum_single_apply, smul_eq_mul, ← List.sum_map_mul_left]
    simp [eq_sub_iff_add_eq]
  simp only [this]
  induction zOffsets (R := ZMod L) j with
  | nil => simp
  | cons o l ih => simp [Finset.sum_add_distrib, ih]

/-- The `Z`-type generators outside a straight tunnel of length `L` and cross-section `1 × 2` are
independent: the tunnel goes through `p`, is one site wide along the axis `i` and two sites wide
along the axis `j`. -/
theorem linearIndepOn_zPattern {i j : Fin 3} (hij : i ≠ j) (p : Fin 3 → ZMod L) :
    LinearIndepOn (ZMod 2) (zPattern (R := ZMod L))
      {v | ¬ (v i = p i ∧ (v j = p j ∨ v j = p j + 1))} := by
  rw [linearIndepOn_iff]
  intro l hl h0
  have h : ∑ v, l v • zPattern v = 0 := by
    rw [← h0, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    simp
  have key := fun w j => (sum_smul_zPattern_apply l w j).symm.trans (by rw [h])
  have h₁ : ∀ w, l w + l (w + Pi.single 0 1) + l (w + Pi.single 1 1) + l (w + Pi.single 2 1) = 0 :=
    fun w => by simpa [zOffsets, add_assoc] using key w 0
  have h₂ : ∀ w, l w + l (w + Pi.single 0 1 + Pi.single 1 1) +
      l (w + Pi.single 1 1 + Pi.single 2 1) + l (w + Pi.single 2 1 + Pi.single 0 1) = 0 := by
    intro w
    have e : ∀ x y : Fin 3 → ZMod L, w - (-x - y) = w + x + y := fun x y => by abel
    have := key w 1
    simp only [zOffsets, Matrix.cons_val_one, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, sub_zero, e, Matrix.cons_val_fin_one] at this
    simpa [add_assoc] using this
  have hl0 : ∀ v, v i = p i → (v j = p j ∨ v j = p j + 1) → l v = 0 := fun v hi hj => by
    by_contra h
    exact (hl (Finsupp.mem_support_iff.2 h)) ⟨hi, hj⟩
  have hc : ∀ w : Fin 3 → ZMod L, ∀ x y, l (w + x + y) = l (w + y + x) := fun w x y => by
    rw [add_right_comm]
  obtain ⟨k, hik, hjk, hk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧
      ((i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 0 ∧ j = 2 ∧ k = 1)) := by
    clear hl0 hl; revert i j; decide
  refine DFunLike.coe_injective (eq_zero_of_tunnel hij hik hjk l (fun w => ?_) (fun w => ?_) p hl0)
  · rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linear_combination h₁ w
  · rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    iterate 3 linear_combination h₂ w
    all_goals
      linear_combination h₂ w + hc w (Pi.single 1 1) (Pi.single 0 1) +
        hc w (Pi.single 0 1) (Pi.single 2 1) + hc w (Pi.single 2 1) (Pi.single 1 1)

/-- A straight tunnel of length `L` and cross-section `1 × 2` holds at most `2 L` sites. -/
theorem card_tunnel_le {i j : Fin 3} (hij : i ≠ j) (p : Fin 3 → ZMod L) :
    Nat.card {v : Fin 3 → ZMod L | v i = p i ∧ (v j = p j ∨ v j = p j + 1)} ≤ 2 * L := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, ∀ m, m = i ∨ m = j ∨ m = k := by
    revert i j; decide
  have : Function.Injective
      (fun v : {v : Fin 3 → ZMod L | v i = p i ∧ (v j = p j ∨ v j = p j + 1)} =>
        (decide (v.1 j = p j), v.1 k)) := by
    rintro ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩ h
    simp only [Prod.mk.injEq, decide_eq_decide] at h
    refine Subtype.ext (funext fun m => ?_)
    rcases hk m with rfl | rfl | rfl
    · exact hv.trans hw.symm
    · by_cases hh : v m = p m
      · exact hh.trans (h.1.1 hh).symm
      · exact (hv'.resolve_left hh).trans (hw'.resolve_left fun h' => hh (h.1.2 h')).symm
    · exact h.2
  refine (Nat.card_le_card_of_injective _ this).trans ?_
  simp

/-- The rank of the `Z`-type generators is `L ^ 3` less the dimension of `R_L / I_L`. -/
theorem finrank_span_zPattern_add :
    finrank (ZMod 2) (Submodule.span (ZMod 2)
        (Set.range fun v => (⇑(zPattern (R := ZMod L) v) : Qubit (ZMod L) → ZMod 2))) +
      finrank (ZMod 2) (torusRing L ⧸ cubicIdeal L) = L ^ 3 := by
  rw [finrank_torusRing_quotient, _root_.CubicCode.periodIdeal]
  exact _root_.CubicCode.finrank_span_zOffsets_add L
    (fun v => ⇑(zPattern (R := ZMod L) v)) fun v w j => by
      simpa only [zPattern, zOffsets, sub_eq_add_neg, ← neg_add] using
        finsetSum_single_apply (zOffsets (R := ZMod L)) v w j

/-- The quotient `R_L / I_L` has dimension at most `2 L`, as the `L ^ 3 - 2 L` generators outside
a tunnel are independent. -/
theorem finrank_quotient_cubicIdeal_le :
    finrank (ZMod 2) (torusRing L ⧸ cubicIdeal L) ≤ 2 * L := by
  classical
  have hb := finrank_span_zPattern_add (L := L)
  set S : Set (Fin 3 → ZMod L) := {v | v 0 = 0 ∧ (v 1 = 0 ∨ v 1 = 0 + 1)}
  have hli : LinearIndependent (ZMod 2) fun v : (Sᶜ : Set (Fin 3 → ZMod L)) =>
      (⇑(zPattern (R := ZMod L) v) : Qubit (ZMod L) → ZMod 2) :=
    (linearIndepOn_zPattern (i := 0) (j := 1) (by decide) (0 : Fin 3 → ZMod L)).map'
      (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Qubit (ZMod L))).toLinearMap
      (LinearEquiv.ker _)
  have hcard : Nat.card S + Nat.card (Sᶜ : Set (Fin 3 → ZMod L)) = L ^ 3 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set]
    have := Fintype.card_subtype_le (· ∈ S)
    simp at this ⊢
    omega
  have hS : Nat.card S ≤ 2 * L := card_tunnel_le (i := 0) (j := 1) (by decide) 0
  have hle : Nat.card (Sᶜ : Set (Fin 3 → ZMod L)) ≤
      finrank (ZMod 2) (Submodule.span (ZMod 2)
        (Set.range fun v => (⇑(zPattern (R := ZMod L) v) : Qubit (ZMod L) → ZMod 2))) := by
    rw [Nat.card_eq_fintype_card, ← finrank_span_eq_card hli]
    exact Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩))
  omega

/-- The quotient `R_L / I_L` is not zero, as the product of all `Z`-type generators is the
identity. -/
theorem one_le_finrank_quotient_cubicIdeal :
    1 ≤ finrank (ZMod 2) (torusRing L ⧸ cubicIdeal L) := by
  have hb := finrank_span_zPattern_add (L := L)
  by_contra! h
  have hli : LinearIndependent (ZMod 2)
      (fun v => (⇑(zPattern (R := ZMod L) v) : Qubit (ZMod L) → ZMod 2)) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank]
    simp
    omega
  refine one_ne_zero (Fintype.linearIndependent_iff.1 hli (fun _ => 1) ?_ 0)
  funext ⟨w, j⟩
  have := sum_smul_zPattern_apply (fun _ => 1) w j
  simp only [Finset.sum_apply, Pi.smul_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply] at this ⊢
  rw [this]
  fin_cases j <;> simp [zOffsets] <;> rfl

end FurtherTheorems.CubicCode
