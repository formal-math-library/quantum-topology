import Canon.Lemmas.Hecke.Bead.Rep
import Canon.Lemmas.Links.Proofs.Hecke.BeadPath
import Canon.Published.Hecke.WenzlRepresentation

/-!
# The path representation and Wenzl's representations

`HeckeAlgebraB.Bead.rep` is a representation of the Hecke algebra at `q = exp (2 π i / l)` on the
functions on the bead paths with `k` beads on a circle of `l` places, and
`Published.Hecke.wenzlRepresentation` is a representation on the span of the `(k, l)`-admissible
standard tableaux of one shape. For `k ≤ l` the bead paths are these tableaux, of all shapes, and
the first representation is the direct sum of the others over all shapes, after a change of the
signs of the basis vectors. For `k ≥ l` there are no paths of positive length, and no admissible
tableaux with a cell.

## Main results

* `Published.Links.WenzlRepresentation.genMat_pathEquiv`: the matrices of the generators.
* `Published.Links.WenzlRepresentation.rep_pathEquiv`: the representations.
-/

namespace Published.Links.WenzlRepresentation

open HeckeAlgebraB HeckeAlgebraB.Bead Published.Young Published.Hecke Published.Links.BeadPath
open Published.Hecke.OrthogonalForm (exchange difference)
open HeckeAlgebraB.TensorRep (posL posR)

variable {l : ℕ} [NeZero l]

/-! ### The coefficients -/

omit [NeZero l] in
/-- The square root of `q`. -/
theorem half_eq : half l = Complex.exp (Real.pi / l * Complex.I) := by
  rw [half]
  congr 1
  ring

omit [NeZero l] in
/-- The powers of the square root of `q`. -/
theorem half_zpow (d : ℤ) : half l ^ d = Complex.exp (d * Real.pi / l * Complex.I) := by
  rw [half, ← Complex.exp_int_mul]
  congr 1
  ring

/-- The phase of the residue of an integer. -/
theorem phase_intCast (d : ℤ) : phase (d : ZMod l) = half l ^ d * half l ^ d := by
  have h := ZMod.toCircle_intCast (N := l) d
  rw [half_zpow, ← Complex.exp_add, phase, h]
  congr 1
  ring

omit [NeZero l] in
/-- The diagonal coefficient `[d + 1] / ([2] [d])` of `Published.Hecke.wenzlMatrix` in terms of the
square root of `q`. -/
theorem ofReal_wenzlCoefficient (d : ℤ) : ((wenzlCoefficient l d : ℝ) : ℂ) =
    (half l * half l ^ d - (half l * half l ^ d)⁻¹) /
      ((half l + (half l)⁻¹) * (half l ^ d - (half l ^ d)⁻¹)) := by
  have h1 : half l * half l ^ d = Complex.exp ((d + 1) * Real.pi / l * Complex.I) := by
    rw [half_zpow, half, ← Complex.exp_add]
    congr 1
    ring
  have hI : -(Complex.I / 2) ≠ 0 := neg_ne_zero.2 (div_ne_zero Complex.I_ne_zero two_ne_zero)
  rw [h1, half_zpow, half_eq, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_neg,
    wenzlCoefficient, ← mul_div_mul_left _ _ hI]
  push_cast
  simp only [Complex.sin, Complex.cos, neg_mul]
  congr 1 <;> ring

omit [NeZero l] in
/-- The quantum integer `[2]`. -/
theorem half_add_inv : half l + (half l)⁻¹ = (2 * Real.cos (Real.pi / l) : ℝ) := by
  push_cast
  rw [Complex.two_cos, half_eq, ← Complex.exp_neg, neg_mul]

/-- The number `1 + q` is `[2]` times the square root of `q`. -/
theorem one_add_root : 1 + root l = half l * (2 * Real.cos (Real.pi / l) : ℝ) := by
  rw [← half_add_inv, ← half_mul_half, mul_add, mul_inv_cancel₀ half_ne_zero, add_comm]

/-- A diagonal coefficient `HeckeAlgebraB.Bead.diag` is `q - (1 + q) α` for the diagonal coefficient
`α` of the idempotent generator. -/
theorem diag_eq (hl : 3 ≤ l) (b d : ℤ) (hd : ¬ (l : ℤ) ∣ d) :
    diag ((b + d : ℤ) : ZMod l) (b : ZMod l) =
      root l - (1 + root l) * (wenzlCoefficient l d : ℝ) := by
  have hz := half_ne_zero (l := l)
  have hw : half l ^ d ≠ 0 := zpow_ne_zero d hz
  have hb : half l ^ b ≠ 0 := zpow_ne_zero b hz
  have h1 : 1 - half l ^ d * half l ^ d ≠ 0 := by
    rw [← phase_intCast, sub_ne_zero, ← phase_zero (l := l)]
    refine phase_injective.ne fun e => hd ?_
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd d l).1 e.symm
  have h2 : 1 + half l * half l ≠ 0 := by
    rw [half_mul_half, one_add_root]
    exact mul_ne_zero hz (Complex.ofReal_ne_zero.2
      (mul_pos two_pos (cos_pi_div_pos (Nat.lt_of_succ_le hl))).ne')
  rw [diag, ofReal_wenzlCoefficient, ← half_mul_half, phase_intCast, phase_intCast, zpow_add₀ hz]
  generalize half l ^ d = w at *
  generalize half l ^ b = y at *
  generalize half l = z at *
  have e1 : y * y - y * w * (y * w) = y * y * (1 - w * w) := by ring
  have e2 : (z + z⁻¹) * (w - w⁻¹) = -((1 + z * z) * (1 - w * w) / (z * w)) := by
    field_simp
    ring
  rw [← sq] at h1 h2
  rw [e1, e2]
  field_simp
  ring

/-- A coefficient `HeckeAlgebraB.Bead.off` is `(1 + q) β` for the coefficient `β = √(α (1 - α))` of
the idempotent generator. -/
theorem off_eq (hl : 3 ≤ l) (b d : ℤ) (hd : ¬ (l : ℤ) ∣ d) :
    off ((b + d : ℤ) : ZMod l) (b : ZMod l) =
      (1 + root l) * (√(wenzlCoefficient l d * (1 - wenzlCoefficient l d)) : ℝ) := by
  have hne : ((b + d : ℤ) : ZMod l) ≠ (b : ZMod l) := fun e => hd <| by
    rwa [Int.cast_add, add_eq_left, ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  have hc := mul_pos two_pos (cos_pi_div_pos (Nat.lt_of_succ_le hl))
  set A := diag ((b + d : ℤ) : ZMod l) (b : ZMod l) with hA
  have hA' : A = _ := diag_eq hl b d hd
  set r := √(1 - ‖A‖ ^ 2) with hr
  have ho : off ((b + d : ℤ) : ZMod l) (b : ZMod l) = half l * (r : ℂ) := rfl
  have h := off_mul_off hne
  rw [← hA, ho] at h
  have h' : r ^ 2 = (2 * Real.cos (Real.pi / l)) ^ 2 *
      (wenzlCoefficient l d * (1 - wenzlCoefficient l d)) := by
    refine Complex.ofReal_injective (mul_left_cancel₀ (pow_ne_zero 2 (half_ne_zero (l := l))) ?_)
    have e := one_add_root (l := l)
    push_cast at e ⊢
    have e' : half l ^ 2 * (2 * Complex.cos (Real.pi / l)) ^ 2 = (1 + root l) ^ 2 := by
      rw [e]; ring
    rw [← mul_assoc, e']
    linear_combination h + (root l - 1 - A - root l + (1 + root l) * wenzlCoefficient l d) * hA'
  have hr' : r = √(r ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
  rw [ho, one_add_root, mul_assoc, ← Complex.ofReal_mul, hr', h', Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hc.le]

/-! ### The matrices -/

variable {k K r n : ℕ} {μ : YoungDiagram}

/-- The sign of a tableau: the sign of the permutation from a fixed numbering of the cells of its
shape to the numbering of the tableau. -/
noncomputable def sign (t : AdmissibleTableau k r μ n) : ℂ :=
  ((Equiv.Perm.sign ((Fintype.equivFinOfCardEq ((Fintype.card_congr t.1.1).trans
    (Fintype.card_fin n))).symm.trans t.1.1) : ℤ) : ℂ)

/-- The square of a sign. -/
theorem sign_mul_self (t : AdmissibleTableau k r μ n) : sign t * sign t = 1 := by
  rw [sign, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- An exchange of two consecutive numbers changes the sign. -/
theorem sign_exchange {i : Fin (n - 1)} {s t : AdmissibleTableau k r μ n}
    (h : s.1.1 = exchange i t.1.1) : sign s = -sign t := by
  have e : (Fintype.equivFinOfCardEq ((Fintype.card_congr s.1.1).trans
      (Fintype.card_fin n))).symm.trans s.1.1 =
      Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ *
        (Fintype.equivFinOfCardEq ((Fintype.card_congr t.1.1).trans
          (Fintype.card_fin n))).symm.trans t.1.1 := by
    rw [h]
    rfl
  rw [sign, e, map_mul, Equiv.Perm.sign_swap (by simp [Fin.ext_iff]), neg_one_mul, sign]
  push_cast
  rfl

/-- An exchange of two consecutive numbers exchanges two neighbouring moves. -/
theorem word_exchange {s t : StandardTableau μ.cells n} {i : Fin (n - 1)}
    (h : s.1 = exchange i t.1) :
    word k r s = word k r t ∘ Equiv.swap (posL i) (posR i) := by
  funext j
  rw [word, h, exchange]
  rfl

/-- When no place of the circle is free, no bead can move, and there are no paths of positive
length. -/
theorem isEmpty_path [NeZero r] (h : r ≤ k) : IsEmpty (Path r k (n + 1)) :=
  ⟨fun p => (p.2 0).2 (Finset.mem_image.2 ⟨(p.1 0 + 1).val,
    Finset.mem_range.2 ((ZMod.val_lt _).trans_le h), ZMod.natCast_zmod_val _⟩)⟩

/-- Then there are no admissible tableaux with a cell either. -/
theorem isEmpty_admissibleTableau (hr : 2 < r) (h : r ≤ k) :
    IsEmpty (AdmissibleTableau k r μ (n + 1)) := by
  refine ⟨fun t => ?_⟩
  have hc := card_truncatedShape t.1 (Nat.le_add_left 1 n)
  have hw := (t.2 1 (Nat.le_add_left 1 n)).2
  set ν := truncatedShape t.1 1
  have h0 : (0, 0) ∈ ν := by
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_eq one_pos hc.symm)
    exact ν.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc
  have h1 : (k - 1, 0) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.2 <| by
    have := YoungDiagram.mem_iff_lt_rowLen.1 h0
    omega
  have := congrArg Prod.fst (Finset.card_le_one.1 hc.le _ h0 _ h1)
  omega

variable [NeZero (k + K)]

/-- The entries of the matrix of a crossing at the paths of two tableaux of one shape. -/
theorem genMat_path (hl : 3 ≤ k + K) (i : Fin (n - 1)) (s t : AdmissibleTableau k (k + K) μ n) :
    genMat i (path (by omega) s) (path (by omega) t) = sign s * sign t *
      (root (k + K) • 1 - (1 + root (k + K)) • (wenzlMatrix k (k + K) μ n i).map Complex.ofReal :
        Matrix (AdmissibleTableau k (k + K) μ n) (AdmissibleTableau k (k + K) μ n) ℂ) s t := by
  have h1 : k ≠ 1 ∨ K ≠ 0 := by omega
  set d := difference (fun x : μ.cells => content x) i t.1.1 with hd
  have hd0 : ¬ ((k + K : ℕ) : ℤ) ∣ d := not_dvd_difference (Nat.lt_of_succ_le hl) i t
  have hinj : ∀ {u v : AdmissibleTableau k (k + K) μ n}, path h1 u = path h1 v → u = v :=
    fun {u v} h => eq_of_heq (Sigma.mk.inj (path_injective h1 (a₁ := ⟨μ, u⟩) (a₂ := ⟨μ, v⟩) h)).2
  have hR : (path h1 t).1 (posR i) =
      ((content (t.1.1.symm ⟨i + 1, by omega⟩) + k - 1 : ℤ) : ZMod (k + K)) := rfl
  have hL : (path h1 t).1 (posL i) =
      ((content (t.1.1.symm ⟨i + 1, by omega⟩) + k - 1 + d : ℤ) : ZMod (k + K)) := by
    rw [hd, difference]
    change ((content (t.1.1.symm ⟨i, by omega⟩) + k - 1 : ℤ) : ZMod (k + K)) = _
    congr 1
    ring
  have hW : (root (k + K) • 1 - (1 + root (k + K)) • (wenzlMatrix k (k + K) μ n i).map
      Complex.ofReal : Matrix (AdmissibleTableau k (k + K) μ n) _ ℂ) s t =
      (if s = t then root (k + K) else 0) - (1 + root (k + K)) * (if s = t then
        wenzlCoefficient (k + K) d else if s.1.1 = exchange i t.1.1 then
          √(wenzlCoefficient (k + K) d * (1 - wenzlCoefficient (k + K) d)) else 0 : ℝ) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rfl
  rw [genMat, hW]
  by_cases hst : s = t
  · subst hst
    have h : ¬(path h1 s).1 = (path h1 s).1 ∘ Equiv.swap (posL i) (posR i) := fun h => by
      have h' := congrFun h (posL i)
      rw [Function.comp_apply, Equiv.swap_apply_left] at h'
      exact ne_posL_posR _ i h'
    rw [if_pos rfl, if_neg h, add_zero, hL, hR, diag_eq hl _ _ hd0, sign_mul_self, one_mul,
      if_pos rfl, if_pos rfl]
  · rw [if_neg fun h => hst (hinj h), zero_add, if_neg hst, if_neg hst]
    by_cases hx : s.1.1 = exchange i t.1.1
    · have h : (path h1 s).1 = (path h1 t).1 ∘ Equiv.swap (posL i) (posR i) := word_exchange hx
      rw [if_pos h, if_pos hx, hL, hR, off_eq hl _ _ hd0, sign_exchange hx]
      linear_combination (-(1 + root (k + K)) *
        (√(wenzlCoefficient (k + K) d * (1 - wenzlCoefficient (k + K) d)) : ℝ)) * sign_mul_self t
    · rw [if_neg hx, Complex.ofReal_zero, mul_zero, sub_zero, mul_zero]
      refine ite_eq_right_iff.2 fun h => off_eq_zero_of_adjacent (by omega) ?_
      have hn : exchange i t.1.1 ∉
          Set.range fun u : AdmissibleTableau k (k + K) μ n => u.1.1 := by
        rintro ⟨u, hu⟩
        refine hx ?_
        rw [← hu, hinj (Subtype.ext (h.trans (word_exchange hu).symm) : path h1 s = path h1 u)]
      rw [hL, hR]
      rcases t.2.dvd_of_exchange_notMem hn with h' | h'
      · right
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at h'
        rw [Int.cast_add, hd, h', Int.cast_one]
      · left
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_one] at h'
        rw [Int.cast_add, hd, add_assoc, h', add_zero]

omit [NeZero (k + K)] in
/-- The end of a path determines the shape of its tableau. -/
theorem eq_of_finish_eq (h1 : k ≠ 1 ∨ K ≠ 0) {ν : YoungDiagram}
    {s : AdmissibleTableau k (k + K) μ n} {t : AdmissibleTableau k (k + K) ν n}
    (h : (path h1 s).finish = (path h1 t).finish) : μ = ν := by
  rw [finish_path, finish_path, ← truncatedShape_self s.1, ← truncatedShape_self t.1] at h
  rw [← truncatedShape_self s.1, ← truncatedShape_self t.1]
  exact (isWenzlDiagram_iff.1 (s.2 n le_rfl)).eq_of_betaSet_eq (isWenzlDiagram_iff.1 (t.2 n le_rfl))
    (by rw [card_truncatedShape _ le_rfl, card_truncatedShape _ le_rfl]) h

/-- **The matrices of the generators**: in the basis of the admissible tableaux
`HeckeAlgebraB.Bead.genMat` is, up to the signs of the basis vectors, the block matrix of the
matrices `q - (1 + q) E` of all shapes, with the matrix `E` of the idempotent generator in
`Published.Hecke.wenzlMatrix`. -/
theorem genMat_pathEquiv [DecidableEq YoungDiagram] (hl : 3 ≤ k + K) (i : Fin (n - 1))
    (s t : Σ μ : YoungDiagram, AdmissibleTableau k (k + K) μ n) :
    genMat i (pathEquiv (by omega) s) (pathEquiv (by omega) t) = sign s.2 * sign t.2 *
      Matrix.blockDiagonal' (fun μ => (root (k + K) • 1 - (1 + root (k + K)) •
        (wenzlMatrix k (k + K) μ n i).map Complex.ofReal :
          Matrix (AdmissibleTableau k (k + K) μ n) (AdmissibleTableau k (k + K) μ n) ℂ)) s t := by
  obtain ⟨μ, s⟩ := s
  obtain ⟨ν, t⟩ := t
  by_cases h : μ = ν
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq]
    exact genMat_path hl i s t
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, mul_zero]
    exact genMat_apply_eq_zero hl i fun e => h (eq_of_finish_eq (by omega) e)

/-- The entries of the path representation at the paths of two tableaux of one shape. -/
theorem rep_path (hl : 3 ≤ k + K) (x : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n) :
    ∀ s t : AdmissibleTableau k (k + K) μ n,
      rep hl k n x (path (by omega) s) (path (by omega) t) = sign s * sign t *
        wenzlRepresentation k hl (Or.inl root_eq_exp) μ n x s t := by
  have h1 : k ≠ 1 ∨ K ≠ 0 := by omega
  have hinj : Function.Injective (path h1 : AdmissibleTableau k (k + K) μ n → _) := fun u v h =>
    eq_of_heq (Sigma.mk.inj (path_injective h1 (a₁ := ⟨μ, u⟩) (a₂ := ⟨μ, v⟩) h)).2
  induction x using Induced.induction_left with
  | h1 =>
    intro s t
    rw [map_one, map_one, Matrix.one_apply, Matrix.one_apply]
    by_cases h : s = t
    · rw [h, if_pos rfl, if_pos rfl, mul_one, sign_mul_self]
    · rw [if_neg h, if_neg (hinj.ne h), mul_zero]
  | hadd x y hx hy =>
    intro s t
    rw [map_add, map_add, Matrix.add_apply, Matrix.add_apply, hx, hy, mul_add]
  | hsmul c x hx =>
    intro s t
    rw [map_smul, map_smul, Matrix.smul_apply, Matrix.smul_apply, hx, mul_smul_comm]
  | hmul i x hx =>
    intro s t
    rw [map_mul, map_mul, rep_T, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    symm
    refine Fintype.sum_of_injective (path h1) hinj _ _ (fun p hp => ?_) fun u => ?_
    · rw [genMat_apply_eq_zero hl i, zero_mul]
      obtain ⟨⟨ν, u⟩, rfl⟩ := path_surjective h1 p
      intro h
      obtain rfl := eq_of_finish_eq h1 h
      exact hp ⟨u, rfl⟩
    · have hT : wenzlRepresentation k hl (Or.inl root_eq_exp) μ n (T _ _ i) = _ :=
        lift_T _ _ _ _ _ _ i
      have h (a b : ℂ) : sign s * sign t * (a * b) =
          sign s * sign u * a * (sign u * sign t * b) := by
        linear_combination (-(sign s * sign t * a * b)) * sign_mul_self u
      rw [hx, genMat_path hl, hT, h]

/-- **The representations**: in the basis of the admissible tableaux `HeckeAlgebraB.Bead.rep` is, up
to the signs of the basis vectors, the direct sum of the representations
`Published.Hecke.wenzlRepresentation` of all shapes. -/
theorem rep_pathEquiv [DecidableEq YoungDiagram] (hl : 3 ≤ k + K)
    (x : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n)
    (s t : Σ μ : YoungDiagram, AdmissibleTableau k (k + K) μ n) :
    rep hl k n x (pathEquiv (by omega) s) (pathEquiv (by omega) t) = sign s.2 * sign t.2 *
      Matrix.blockDiagonal'
        (fun μ => wenzlRepresentation k hl (Or.inl root_eq_exp) μ n x) s t := by
  obtain ⟨μ, s⟩ := s
  obtain ⟨ν, t⟩ := t
  by_cases h : μ = ν
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq]
    exact rep_path hl x s t
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, mul_zero]
    exact rep_apply_eq_zero hl x fun e => h (eq_of_finish_eq (by omega) e)

end Published.Links.WenzlRepresentation
