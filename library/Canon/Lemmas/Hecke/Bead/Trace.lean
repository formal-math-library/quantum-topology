import Canon.Lemmas.Hecke.Bead.Rep
import Canon.Lemmas.Hecke.Bead.Weight
import Canon.Lemmas.Hecke.ConjAnti
import Canon.Lemmas.Hecke.IsOcneanuTrace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Order

/-!
# The Markov trace of the path representation

The weighted trace of the path representation is, after normalisation, the Ocneanu trace of the
tower of Hecke algebras at `q = exp (2 π i / l)` with parameter `z = q ^ k (q - 1) / (q ^ k - 1)`.
The representation respects the star operations and the weights are positive, so the trace is
positive and its radical is the kernel of the representation.

## Main results

* `HeckeAlgebraB.Bead.isOcneanuTrace_trace`: the weighted trace is the Ocneanu trace.
* `HeckeAlgebraB.Bead.rep_starAnti`: the representation sends the star operation to the adjoint.
* `HeckeAlgebraB.Bead.trace_starAnti_mul_self`: the trace of `x* x` is a weighted sum of squares.
* `HeckeAlgebraB.Bead.trace_mul_eq_zero_iff`: the radical of the trace is the kernel of the
  representation.
-/

open scoped ComplexConjugate Matrix ComplexOrder

namespace HeckeAlgebraB

namespace Bead

open TensorRep Finset

variable {l k n : ℕ} [NeZero l]

/-- The index of a generator does not depend on the number of strands. -/
theorem castLE_posL_posR (i : Fin (n - 1)) :
    posL (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i : Fin (n + 1 - 1)) =
        (posL i).castSucc ∧
      posR (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i : Fin (n + 1 - 1)) =
        (posR i).castSucc :=
  ⟨Fin.ext rfl, Fin.ext rfl⟩

/-- A crossing among the first `n` moves, on paths with one more move. -/
theorem genMat_castLE_snoc (i : Fin (n - 1)) (p p' : Path l k n) (c : {c // Movable p.finish c})
    (c' : {c // Movable p'.finish c}) :
    genMat (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i : Fin (n + 1 - 1))
        (snocEquiv ⟨p, c⟩) (snocEquiv ⟨p', c'⟩) =
      if c.1 = c'.1 then genMat i p p' else 0 := by
  classical
  obtain ⟨hL, hR⟩ := castLE_posL_posR i
  have hvL : (snocEquiv ⟨p', c'⟩).1 (posL i).castSucc = p'.1 (posL i) :=
    Fin.snoc_castSucc (α := fun _ => ZMod l) ..
  have hvR : (snocEquiv ⟨p', c'⟩).1 (posR i).castSucc = p'.1 (posR i) :=
    Fin.snoc_castSucc (α := fun _ => ZMod l) ..
  have heq : snocEquiv ⟨p, c⟩ = snocEquiv ⟨p', c'⟩ ↔ p = p' ∧ c.1 = c'.1 := by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact Fin.snoc_inj (α := fun _ => ZMod l)
  have hsw : (snocEquiv ⟨p, c⟩).1 =
      (snocEquiv ⟨p', c'⟩).1 ∘ Equiv.swap (posL i).castSucc (posR i).castSucc ↔
      p.1 = p'.1 ∘ Equiv.swap (posL i) (posR i) ∧ c.1 = c'.1 := by
    have h0 : (Fin.snoc p'.1 c'.1 : Fin (n + 1) → ZMod l) ∘
        Equiv.swap (posL i).castSucc (posR i).castSucc =
          Fin.snoc (p'.1 ∘ Equiv.swap (posL i) (posR i)) c'.1 := by
      funext x
      induction x using Fin.lastCases with
      | last =>
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne'
          (Fin.castSucc_lt_last _).ne', Fin.snoc_last, Fin.snoc_last]
      | cast x =>
        rw [Function.comp_apply, ← (Fin.castSucc_injective n).map_swap, Fin.snoc_castSucc,
          Fin.snoc_castSucc, Function.comp_apply]
    show Fin.snoc p.1 c.1 = (Fin.snoc p'.1 c'.1 : Fin (n + 1) → ZMod l) ∘ _ ↔ _
    rw [h0]
    exact Fin.snoc_inj
  simp only [genMat, hL, hR, hvL, hvR, heq, hsw]
  by_cases h : c.1 = c'.1 <;> simp [h]

omit [NeZero l] in
/-- The end of a path with one more move. -/
theorem finish_snocEquiv (p : Path l k n) (c : {c // Movable p.finish c}) :
    (snocEquiv ⟨p, c⟩).finish = move p.finish c.1 :=
  Path.finish_snoc p c.1 c.2

/-- An element of the algebra on fewer strands acts on the first moves only. -/
theorem rep_incl_snoc (hl : 3 ≤ l) (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    ∀ (p p' : Path l k n) (c : {c // Movable p.finish c}) (c' : {c // Movable p'.finish c}),
      rep hl k (n + 1) (incl _ _ (Nat.le_succ n) x) (snocEquiv ⟨p, c⟩) (snocEquiv ⟨p', c'⟩) =
        if c.1 = c'.1 then rep hl k n x p p' else 0 := by
  classical
  induction x using Induced.induction_left with
  | h1 =>
    intro p p' c c'
    rw [map_one, map_one, map_one, Matrix.one_apply, Matrix.one_apply]
    by_cases h : p = p'
    · subst h
      simp [← Subtype.ext_iff]
    · rw [if_neg h, if_neg fun e => h (congrArg Sigma.fst (snocEquiv.injective e))]
      simp
  | hadd x y hx hy =>
    intro p p' c c'
    rw [map_add, map_add, map_add, Matrix.add_apply, Matrix.add_apply, hx, hy]
    split <;> simp
  | hsmul r x hx =>
    intro p p' c c'
    rw [map_smul, map_smul, map_smul, Matrix.smul_apply, Matrix.smul_apply, hx]
    split <;> simp
  | hmul i x hx =>
    intro p p' c c'
    rw [map_mul, map_mul, map_mul, incl_T, rep_T, rep_T, Matrix.mul_apply, Matrix.mul_apply,
      ← snocEquiv.sum_comp, Fintype.sum_sigma]
    simp only [genMat_castLE_snoc, hx]
    have hterm : ∀ m : Path l k n, (∑ d : {d // Movable m.finish d},
        (if c.1 = d.1 then genMat i p m else 0) * if d.1 = c'.1 then rep hl k n x m p' else 0) =
          if c.1 = c'.1 then genMat i p m * rep hl k n x m p' else 0 := by
      intro m
      by_cases hm : p.finish = m.finish
      · rw [Finset.sum_eq_single (⟨c.1, hm ▸ c.2⟩ : {d // Movable m.finish d})]
        · by_cases h : c.1 = c'.1 <;> simp [h]
        · intro d _ hd
          rw [if_neg fun e => hd (Subtype.ext e.symm), zero_mul]
        · simp
      · simp [genMat_apply_eq_zero hl i hm]
    simp only [hterm]
    by_cases h : c.1 = c'.1 <;> simp [h]

/-- The crossing of the last two moves does not change the last move, so it is diagonal on the
paths that share it. -/
theorem genMat_last_snoc (p p' : Path l k (n + 1)) (c : {c // Movable p.finish c})
    (c' : {c // Movable p'.finish c}) (h : c.1 = c'.1) :
    genMat (Fin.last n : Fin (n + 2 - 1)) (snocEquiv ⟨p, c⟩) (snocEquiv ⟨p', c'⟩) =
      if p = p' then diag p.last c.1 else 0 := by
  classical
  have hL : posL (Fin.last n : Fin (n + 2 - 1)) = (Fin.last n).castSucc := Fin.ext rfl
  have hR : posR (Fin.last n : Fin (n + 2 - 1)) = Fin.last (n + 1) := Fin.ext rfl
  have hvL : (snocEquiv ⟨p', c'⟩).1 (Fin.last n).castSucc = p'.last :=
    Fin.snoc_castSucc (α := fun _ => ZMod l) ..
  have hvR : (snocEquiv ⟨p', c'⟩).1 (Fin.last (n + 1)) = c'.1 :=
    Fin.snoc_last (α := fun _ => ZMod l) ..
  have heq : snocEquiv ⟨p, c⟩ = snocEquiv ⟨p', c'⟩ ↔ p = p' := by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact (Fin.snoc_inj (α := fun _ => ZMod l)).trans ⟨And.left, fun e => ⟨e, h⟩⟩
  have hne : ¬(snocEquiv ⟨p, c⟩).1 =
      (snocEquiv ⟨p', c'⟩).1 ∘ Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) := by
    intro e
    have e' := congrFun e (Fin.last (n + 1))
    rw [Function.comp_apply, Equiv.swap_apply_right, hvL] at e'
    have e'' : (snocEquiv ⟨p, c⟩).1 (Fin.last (n + 1)) = c.1 :=
      Fin.snoc_last (α := fun _ => ZMod l) ..
    have hp := (snocEquiv ⟨p', c'⟩).2.ne_succ (i := (Fin.last n).castSucc)
      (j := Fin.last (n + 1)) rfl
    rw [hvL, hvR] at hp
    exact hp (e'.symm.trans (e''.trans h))
  simp only [genMat, hL, hR, hvL, hvR, heq, if_neg hne, add_zero, h]
  split <;> simp [*]

/-- The parameter `q ^ k (q - 1) / (q ^ k - 1)` of the trace. -/
noncomputable def markovParam (l k : ℕ) [NeZero l] : ℂ :=
  root l ^ k * (root l - 1) / (root l ^ k - 1)

omit [NeZero l] in
/-- The last bead at the start can move. -/
theorem movable_start (hk : 1 ≤ k) (hkl : k < l) :
    Movable (start l k) ((k - 1 : ℕ) : ZMod l) := by
  refine ⟨mem_image.2 ⟨k - 1, mem_range.2 (by omega), rfl⟩, fun h => ?_⟩
  obtain ⟨a, ha, e⟩ := mem_image.1 h
  rw [mem_range] at ha
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hk, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (ha.trans hkl), Nat.mod_eq_of_lt hkl] at e
  omega

omit [NeZero l] in
/-- The start has `k` beads. -/
theorem card_start (hkl : k ≤ l) : (start l k).card = k :=
  IsPath.card_beads (f := Fin.elim0) (fun i => i.elim0) hkl 0 le_rfl

/-- The quantum integer `[k]` is a positive real number. -/
theorem dimension_pos (hk : 1 ≤ k) (hkl : k < l) : 0 < dimension l k := by
  have hw : (0 : ℂ) < weight (start l k) := by exact_mod_cast weight_pos _
  have h := sum_weight_move (by omega : 2 ≤ l) (card_start hkl.le)
  rw [← mul_div_cancel_right₀ (dimension l k) hw.ne', ← h]
  refine div_pos (sum_pos (fun c _ => ?_) ?_) hw
  · exact_mod_cast weight_pos _
  · exact univ_nonempty_iff.2 ⟨⟨_, movable_start hk hkl⟩⟩

/-- The weighted trace of the path representation, normalised. -/
noncomputable def pathTrace (hl : 3 ≤ l) (k n : ℕ) :
    HeckeAlgebraB ℂ (root l - 1) (root l) n →ₗ[ℂ] ℂ where
  toFun x := (∑ p : Path l k n, (weight p.finish : ℂ) * rep hl k n x p p) /
    (dimension l k ^ n * weight (start l k))
  map_add' x y := by simp [mul_add, sum_add_distrib, add_div]
  map_smul' r x := by
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ r,
      ← mul_sum, mul_div_assoc]

/-- The trace as a sum over paths. -/
theorem trace_apply (hl : 3 ≤ l) (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    pathTrace hl k n x = (∑ p : Path l k n, (weight p.finish : ℂ) * rep hl k n x p p) /
      (dimension l k ^ n * weight (start l k)) :=
  rfl

/-- The sum over the paths with one more move of the weighted diagonal of an element of the
smaller algebra. -/
theorem sum_weight_rep_incl (hl : 3 ≤ l) (hkl : k ≤ l)
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    ∑ g : Path l k (n + 1), (weight g.finish : ℂ) *
        rep hl k (n + 1) (incl _ _ (Nat.le_succ n) x) g g =
      dimension l k * ∑ p : Path l k n, (weight p.finish : ℂ) * rep hl k n x p p := by
  rw [← snocEquiv.sum_comp, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [rep_incl_snoc, if_true]
  rw [← mul_assoc, ← sum_weight_move (B := p.finish) (by omega : 2 ≤ l)
    (p.2.card_beads hkl n le_rfl), sum_mul]
  exact sum_congr rfl fun c _ => by rw [finish_snocEquiv]

/-- The trace is compatible with the tower. -/
theorem trace_incl (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    pathTrace hl k (n + 1) (incl _ _ (Nat.le_succ n) x) = pathTrace hl k n x := by
  rw [trace_apply, trace_apply, sum_weight_rep_incl hl hkl.le, pow_succ', mul_assoc,
    mul_div_mul_left _ _ (dimension_pos hk hkl).ne']

/-- The trace is normalised. -/
theorem trace_one (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) : ∀ n, pathTrace hl k n 1 = 1
  | 0 => by
    have : Unique (Path l k 0) :=
      { default := ⟨Fin.elim0, fun i => i.elim0⟩
        uniq := fun p => Subtype.ext (funext fun i => i.elim0) }
    rw [trace_apply, map_one, Fintype.sum_unique, Matrix.one_apply_eq, mul_one, pow_zero, one_mul]
    exact div_self (by exact_mod_cast (weight_pos _).ne')
  | n + 1 => by
    rw [← map_one (incl (root l - 1) (root l) (Nat.le_succ n)), trace_incl hl hk hkl,
      trace_one hl hk hkl n]

/-- The partial trace of the last crossing. -/
theorem markovParam_mul_dimension (hk : 1 ≤ k) (hkl : k < l) :
    markovParam l k * dimension l k = (half l ^ (k - 1))⁻¹ * root l ^ k := by
  have h2 : 2 ≤ l := by omega
  have h1 : root l ^ k - 1 ≠ 0 := fun h => by
    have := (dimension_pos (l := l) hk hkl).ne'
    simp [dimension, h] at this
  have h0 := sub_ne_zero.2 (root_ne_one h2)
  rw [markovParam, dimension]
  field_simp

/-- The trace has the Markov property. -/
theorem trace_markov (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    (u v : HeckeAlgebraB ℂ (root l - 1) (root l) (n + 1)) :
    pathTrace hl k (n + 2) (incl _ _ (Nat.le_succ (n + 1)) u * T _ _ (n := n + 2) (Fin.last n) *
        incl _ _ (Nat.le_succ (n + 1)) v) =
      markovParam l k * pathTrace hl k (n + 1) (u * v) := by
  classical
  rw [trace_apply, trace_apply, mul_div_assoc', pow_succ' _ (n + 1), mul_assoc (dimension l k),
    ← mul_div_mul_left (markovParam l k * _) _ (dimension_pos hk hkl).ne',
    ← mul_assoc (dimension l k) (markovParam l k), mul_comm (dimension l k) (markovParam l k),
    markovParam_mul_dimension hk hkl]
  congr 1
  rw [← snocEquiv.sum_comp, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hdiag : ∀ c : {c // Movable p.finish c},
      rep hl k (n + 2) (incl _ _ (Nat.le_succ (n + 1)) u * T _ _ (n := n + 2) (Fin.last n) *
          incl _ _ (Nat.le_succ (n + 1)) v) (snocEquiv ⟨p, c⟩) (snocEquiv ⟨p, c⟩) =
        ∑ m : Path l k (n + 1),
          rep hl k (n + 1) u p m * rep hl k (n + 1) v m p * diag m.last c.1 := by
    intro c
    rw [map_mul, map_mul, rep_T, Matrix.mul_apply, ← snocEquiv.sum_comp, Fintype.sum_sigma]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m.finish = p.finish
    · have hc : Movable m.finish c.1 := hm.symm ▸ c.2
      rw [Finset.sum_eq_single (⟨c.1, hc⟩ : {d // Movable m.finish d})]
      · rw [rep_incl_snoc hl v, if_pos rfl, Matrix.mul_apply, ← snocEquiv.sum_comp,
          Fintype.sum_sigma, Finset.sum_eq_single m]
        · rw [Finset.sum_eq_single (⟨c.1, hc⟩ : {d // Movable m.finish d}),
            rep_incl_snoc hl u, if_pos rfl, genMat_last_snoc m m _ _ rfl, if_pos rfl]
          · ring
          · intro d _ hd
            rw [rep_incl_snoc hl u, if_neg fun e => hd (Subtype.ext e.symm), zero_mul]
          · simp
        · intro m' _ hm'
          refine sum_eq_zero fun d _ => ?_
          rw [rep_incl_snoc hl u]
          split
          · next e => rw [genMat_last_snoc m' m d _ e.symm, if_neg hm', mul_zero]
          · rw [zero_mul]
        · simp
      · intro d _ hd
        rw [rep_incl_snoc hl v, if_neg fun e => hd (Subtype.ext e), mul_zero]
      · simp
    · rw [rep_apply_eq_zero hl v hm, mul_zero, zero_mul]
      exact sum_eq_zero fun d _ => by
        rw [rep_incl_snoc hl v, rep_apply_eq_zero hl v hm, ite_self, mul_zero]
  simp only [hdiag, mul_sum]
  rw [sum_comm, map_mul, Matrix.mul_apply, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rcases ne_or_eq p.finish m.finish with hm | hm
  · simp [rep_apply_eq_zero hl u hm]
  have hmove : m.finish = move m.init.finish m.last := by
    conv_lhs => rw [← snocEquiv.apply_symm_apply m]
    exact finish_snocEquiv m.init ⟨m.last, m.movable_last⟩
  have ha : m.last + 1 ∈ p.finish := by rw [hm, hmove]; exact mem_move.2 (Or.inl rfl)
  have ha' : m.last ∉ p.finish := by
    rw [hm, hmove, mem_move]
    rintro (e | ⟨h, -⟩)
    · exact m.movable_last.2 (e ▸ m.movable_last.1)
    · exact h rfl
  have hs := sum_weight_move_diag (by omega : 2 ≤ l) (p.2.card_beads hkl.le _ le_rfl) ha ha'
  rw [← mul_assoc, show (weight p.finish : ℂ) = weight (beads k p.1 (n + 1)) from rfl, ← hs,
    sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [finish_snocEquiv]
  show _ = (weight (move p.finish c.1) : ℂ) * _ * _
  ring

/-- **The weighted trace is the Ocneanu trace** with parameter `q ^ k (q - 1) / (q ^ k - 1)`. -/
theorem isOcneanuTrace_trace (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) :
    IsOcneanuTrace (root l - 1) (root l) (markovParam l k) (pathTrace hl k) :=
  IsOcneanuTrace.of_markov (trace_one hl hk hkl) (fun _ => trace_incl hl hk hkl)
    fun _ => trace_markov hl hk hkl

/-- The parameter is of modulus one. -/
theorem root_mul_conj : root l * conj (root l) = 1 := by
  rw [root, conj_phase, mul_inv_cancel₀ (phase_ne_zero _)]

/-- The parameter is not `-1`. -/
theorem one_add_root_ne_zero (hl : 3 ≤ l) : 1 + root l ≠ 0 := by
  intro h
  have h2 : phase ((1 : ZMod l) + 1) = phase (0 : ZMod l) := by
    rw [phase_add_one, phase_zero, ← root]
    linear_combination (root l - 1) * h
  have h3 : ((2 : ℕ) : ZMod l) = 0 := by
    push_cast
    rw [← one_add_one_eq_two]
    exact phase_injective h2
  rw [ZMod.natCast_eq_zero_iff] at h3
  have := Nat.le_of_dvd two_pos h3
  omega

/-- The star operation on the algebra at `q = exp (2 π i / l)`. -/
noncomputable abbrev conjStar (hl : 3 ≤ l) (n : ℕ)
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :=
  starAnti (root l) (one_add_root_ne_zero hl) (Or.inr root_mul_conj) n x

/-- **The representation respects the star operations.** -/
theorem rep_starAnti (hl : 3 ≤ l) (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    rep hl k n (conjStar hl n x) = (rep hl k n x)ᴴ := by
  induction x using Induced.induction_left with
  | h1 => rw [conjStar, starAnti_one, map_one, Matrix.conjTranspose_one]
  | hadd x y hx hy =>
    rw [conjStar, starAnti_add, map_add, hx, hy, map_add, Matrix.conjTranspose_add]
  | hsmul c x hx =>
    rw [conjStar, starAnti_smul, map_smul, hx, map_smul, Matrix.conjTranspose_smul]
    rfl
  | hmul i x hx =>
    rw [conjStar, starAnti_mul, map_mul, hx, map_mul, Matrix.conjTranspose_mul, starAnti_T, rep_T]
    congr 1
    have h1 := one_add_root_ne_zero hl
    have hc : conj (root l) = (root l)⁻¹ :=
      (eq_inv_of_mul_eq_one_right root_mul_conj)
    have h0 : root l ≠ 0 := root_ne_zero
    rw [starGen, star_genMat, map_add, map_smul, map_smul, map_one, rep_T, smul_sub, smul_smul]
    match_scalars <;>
      · simp only [starA, starB, hc]
        field_simp
        ring

/-- **The trace of `x* x`** is a sum of squared lengths with positive weights. -/
theorem trace_starAnti_mul_self (hl : 3 ≤ l) (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    pathTrace hl k n (conjStar hl n x * x) =
      (∑ p : Path l k n, ∑ m : Path l k n,
          (weight p.finish : ℂ) * (Complex.normSq (rep hl k n x m p) : ℂ)) /
        (dimension l k ^ n * weight (start l k)) := by
  rw [trace_apply, map_mul, rep_starAnti]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_apply, mul_sum]
  exact sum_congr rfl fun m _ => by
    rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
    rfl

/-- **Positivity of the trace.** -/
theorem trace_starAnti_mul_self_nonneg (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    0 ≤ pathTrace hl k n (conjStar hl n x * x) := by
  rw [trace_starAnti_mul_self]
  refine div_nonneg (sum_nonneg fun p _ => sum_nonneg fun m _ => mul_nonneg ?_ ?_)
    (mul_nonneg (pow_nonneg (dimension_pos hk hkl).le _) ?_)
  · exact_mod_cast (weight_pos _).le
  · exact_mod_cast Complex.normSq_nonneg _
  · exact_mod_cast (weight_pos _).le

/-- **The null space of the trace** is the kernel of the representation. -/
theorem trace_starAnti_mul_self_eq_zero_iff (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    pathTrace hl k n (conjStar hl n x * x) = 0 ↔ rep hl k n x = 0 := by
  have hw : ∀ B : Finset (ZMod l), (0 : ℂ) < weight B := fun B => by exact_mod_cast weight_pos B
  have hn : ∀ p m : Path l k n,
      (0 : ℂ) ≤ (weight p.finish : ℂ) * (Complex.normSq (rep hl k n x m p) : ℂ) :=
    fun p m => mul_nonneg (hw _).le (by exact_mod_cast Complex.normSq_nonneg _)
  rw [trace_starAnti_mul_self,
    div_eq_zero_iff, or_iff_left (mul_ne_zero (pow_ne_zero _ (dimension_pos hk hkl).ne') (hw _).ne'),
    sum_eq_zero_iff_of_nonneg fun p _ => sum_nonneg fun m _ => hn p m]
  constructor
  · intro h
    ext m p
    have := (sum_eq_zero_iff_of_nonneg fun m _ => hn p m).1 (h p (mem_univ _)) m (mem_univ _)
    rcases mul_eq_zero.1 this with e | e
    · exact absurd e (hw _).ne'
    · exact Complex.normSq_eq_zero.1 (by exact_mod_cast e)
  · intro h p _
    simp [h]

/-- **The radical of the trace** is the kernel of the representation. -/
theorem trace_mul_eq_zero_iff (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    (∀ y, pathTrace hl k n (x * y) = 0) ↔ rep hl k n x = 0 := by
  refine ⟨fun h => (trace_starAnti_mul_self_eq_zero_iff hl hk hkl x).1 ?_, fun h y => ?_⟩
  · rw [(isOcneanuTrace_trace hl hk hkl).map_mul_comm]
    exact h _
  · simp [trace_apply, h]

end Bead

end HeckeAlgebraB
