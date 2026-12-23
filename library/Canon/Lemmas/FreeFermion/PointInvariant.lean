import Canon.Lemmas.FreeFermion.PointModel
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Invariants of phases at a point

The difference of the signatures is an invariant for every symmetry.  For a particle-hole
conjugation `C` of square one the sign of the determinant of a real matrix (one commuting with `C`)
carrying one flattened Hamiltonian to the other is an invariant with values in `ZMod 2`.

## Main definitions

* `FreeFermion.Point.signature`: the difference of the traces of the flattenings.
* `FreeFermion.Point.chargeParity`: the `ZMod 2` invariant of class D.
-/

namespace FreeFermion

open Matrix Filter
open scoped unitInterval Topology

namespace Point

variable {G : Symm} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- A function on the interval which is locally constant has equal end values. -/
theorem eq_ends_of_eventually {α : Type*} (f : I → α) (h : ∀ s, ∀ᶠ t in 𝓝 s, f t = f s) :
    f 0 = f 1 :=
  ((IsLocallyConstant.iff_eventually_eq f).2 h).apply_eq_of_preconnectedSpace 0 1

/-- Along a path of invertible Hermitian matrices nearby signs have invertible sum. -/
theorem eventually_isUnit_path {H : Unit × I → Matrix n n ℂ} (hc : Continuous H)
    (hh : ∀ p, (H p).IsHermitian) (hu : ∀ p, IsUnit (H p)) (s : I) :
    ∀ᶠ t in 𝓝 s, IsUnit (flat (H ((), t)) + flat (H ((), s))) := by
  have hcont : Continuous fun t : I => H ((), t) := hc.comp (continuous_const.prodMk continuous_id)
  filter_upwards [(hcont.tendsto s).eventually
    (eventually_isUnit_flat_add_flat (hh _) (hu _))] with t ht
  exact ht (hh _) (hu _)

/-! ### The signature -/

/-- The difference of the traces of the flattened Hamiltonians. -/
noncomputable def signature : PointPhases G →+ ℝ :=
  Phases.lift (fun d => (flat (d.H ())).trace.re - (flat (d.H₀ ())).trace.re)
    (fun {k l _ _ _ _ d d'} W h => by
      have key : ∀ (A : Matrix k k ℂ) (B : Matrix l l ℂ), A.IsHermitian → B.IsHermitian →
          W * B = A * W → (flat A).trace = (flat B).trace := fun A B hA hB hAB => by
        have e := flat_intertwine hA hB hAB
        calc (flat A).trace = (flat A * (W * Wᴴ)).trace := by rw [h.coisometry, Matrix.mul_one]
          _ = (W * flat B * Wᴴ).trace := by rw [e, Matrix.mul_assoc]
          _ = _ := by rw [trace_mul_comm, ← Matrix.mul_assoc, h.isometry, Matrix.one_mul]
      rw [key _ _ (d.ham.herm _) (d'.ham.herm _) (h.ham ()),
        key _ _ (d.ham₀.herm _) (d'.ham₀.herm _) (h.ham₀ ())])
    (fun d h => by rw [h, sub_self])
    (fun d d' => by
      simp only [Data.sum_H, Data.sum_H₀, flat_fromBlocks (d.ham.herm _) (d'.ham.herm _),
        flat_fromBlocks (d.ham₀.herm _) (d'.ham₀.herm _)]
      simp [Matrix.trace]
      ring)
    fun {k _ _} P => by
      have key : ∀ {H : Unit × I → Matrix k k ℂ}, Continuous H → (∀ p, (H p).IsHermitian) →
          (∀ p, IsUnit (H p)) →
          (flat (H ((), 0))).trace = (flat (H ((), 1))).trace := fun {H} hc hh hu => by
        refine eq_ends_of_eventually (fun t => (flat (H ((), t))).trace) fun s => ?_
        filter_upwards [eventually_isUnit_path hc hh hu s] with t ht
        set A := flat (H ((), s))
        set B := flat (H ((), t))
        obtain ⟨u, hu'⟩ := ht
        have e : (B + A) * A = B * (B + A) := by
          rw [Matrix.add_mul, Matrix.mul_add, flat_mul_flat (hh _) (hu _),
            flat_mul_flat (hh _) (hu _), add_comm]
        calc B.trace =
            (B * ((u : Matrix k k ℂ) * ((u⁻¹ : (Matrix k k ℂ)ˣ) : Matrix k k ℂ))).trace :=
              by rw [Units.mul_inv, Matrix.mul_one]
          _ = ((u : Matrix k k ℂ) * A * ((u⁻¹ : (Matrix k k ℂ)ˣ) : Matrix k k ℂ)).trace := by
              rw [hu', e, Matrix.mul_assoc]
          _ = A.trace := by rw [trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      show (flat (P.H ((), 0))).trace.re - (flat (P.H₀ ((), 0))).trace.re =
        (flat (P.H ((), 1))).trace.re - (flat (P.H₀ ((), 1))).trace.re
      rw [key P.ham.continuous P.ham.herm P.ham.unit, key P.ham₀.continuous P.ham₀.herm P.ham₀.unit]

/-- The signature of a class. -/
theorem signature_cls (d : Data G (pointAct G) (∅ : Set Unit) n) :
    signature (Phases.cls d) = (flat (d.H ())).trace.re - (flat (d.H₀ ())).trace.re :=
  Phases.lift_cls _ _ _ _ _ d

/-- A flattened matrix is its own sign. -/
theorem flat_of_mul_self {h : Matrix n n ℂ} (hh : h.IsHermitian) (h2 : h * h = 1) : flat h = h := by
  refine (flat_eq_aeval hh (p := Polynomial.X) fun x hx => ?_).trans (Polynomial.aeval_X h)
  rw [Polynomial.eval_X]
  have hx2 : x * x = 1 := by
    by_contra hne
    have hu : IsUnit (algebraMap ℝ (Matrix n n ℂ) x - h) := by
      have c : Commute (algebraMap ℝ (Matrix n n ℂ) x) h := Algebra.commutes x h
      have e : (algebraMap ℝ (Matrix n n ℂ) x - h) * (algebraMap ℝ (Matrix n n ℂ) x + h) =
          algebraMap ℝ (Matrix n n ℂ) (x * x - 1) := by
        rw [← c.mul_self_sub_mul_self_eq', map_sub, map_mul, map_one, h2]
      have hc : Commute (algebraMap ℝ (Matrix n n ℂ) x - h) (algebraMap ℝ (Matrix n n ℂ) x + h) :=
        (((Commute.refl _).add_right c).sub_left (c.symm.add_right (Commute.refl _)))
      exact (hc.isUnit_mul_iff.1 (e ▸ (IsUnit.mk0 _ (sub_ne_zero.2 hne)).map _)).1
    exact hx hu
  rcases mul_self_eq_one_iff.1 hx2 with rfl | rfl <;>
    simp [Real.sign_of_neg, Real.sign_of_pos]

/-- The signature of a flat pair. -/
theorem signature_flatData {R : Rep G n} {h : Matrix n n ℂ} (hf : IsFlat R h) :
    signature (Phases.cls (flatData hf)) = 2 * h.trace.re := by
  rw [signature_cls]
  simp only [flatData, pair]
  rw [flat_neg hf.herm, flat_of_mul_self hf.herm hf.mul_self, trace_neg, Complex.neg_re]
  ring

/-! ### The parity in class D -/

/-- `g` is real for the conjugation `v ↦ U (conj v)` and carries `A` to `B`. -/
structure Transport (U A B g : Matrix n n ℂ) : Prop where
  /-- Invertible. -/
  unit : IsUnit g
  /-- Real. -/
  comm : U * cj true g = g * U
  /-- Intertwining. -/
  mul : g * A = B * g

/-- A Hermitian involution anticommuting with the conjugation `v ↦ U (conj v)`. -/
structure Swaps (U A : Matrix n n ℂ) : Prop where
  /-- The conjugation is unitary. -/
  unitary : Uᴴ * U = 1
  /-- The conjugation is an involution. -/
  sq : U * cj true U = 1
  /-- Hermitian. -/
  herm : A.IsHermitian
  /-- An involution. -/
  mul_self : A * A = 1
  /-- Anticommuting. -/
  anti : U * cj true A = -(A * U)

variable {U A B C : Matrix n n ℂ} {g g' : Matrix n n ℂ}

/-- The determinant of a real matrix is real. -/
theorem det_im_eq_zero (hU : Uᴴ * U = 1) (h : U * cj true g = g * U) : g.det.im = 0 := by
  have hd := congrArg det h
  rw [det_mul, det_mul, cj_true, show (g.map (starRingEnd ℂ)).det = (starRingEnd ℂ) g.det from
    ((starRingEnd ℂ).map_det g).symm, mul_comm g.det] at hd
  exact Complex.conj_eq_iff_im.1 (mul_left_cancel₀
    ((isUnit_iff_isUnit_det U).1 ⟨⟨U, Uᴴ, mul_eq_one_comm.1 hU, hU⟩, rfl⟩).ne_zero hd)

/-- An invertible real matrix has nonzero real determinant. -/
theorem det_re_ne_zero (hU : Uᴴ * U = 1) (hu : IsUnit g) (h : U * cj true g = g * U) :
    g.det.re ≠ 0 := fun h0 =>
  ((isUnit_iff_isUnit_det g).1 hu).ne_zero (Complex.ext h0 (det_im_eq_zero hU h))

/-- A frame adapted to an involution and the conjugation. -/
theorem exists_frame (hA : Swaps U A) : ∃ (k : ℕ) (W : Matrix n (Fin k ⊕ Fin k) ℂ),
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ W * fromBlocks 1 0 0 (-1) = A * W ∧
      W * fromBlocks 0 1 1 0 = U * cj true W := by
  set P : Matrix n n ℂ := (1 / 2 : ℂ) • (1 + A) with hP
  have hPh : P.IsHermitian := by
    rw [IsHermitian, hP, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hA.herm.eq]
    simp
  have hPP : P * P = P := by
    rw [hP, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one, hA.mul_self]
    module
  obtain ⟨k, V, hV, hVV⟩ := exists_isometry hPh hPP
  have hAV : A * V = V := by
    have : P * V = V := by rw [← hVV, Matrix.mul_assoc, hV, Matrix.mul_one]
    have h2 : A = (2 : ℂ) • P - 1 := by rw [hP]; module
    rw [h2, Matrix.sub_mul, Matrix.smul_mul, this, Matrix.one_mul]; module
  set V' := U * cj true V
  have hAV' : A * V' = -V' := by
    have e : A * U = -(U * cj true A) := by rw [hA.anti, neg_neg]
    rw [← Matrix.mul_assoc, e, Matrix.neg_mul, Matrix.mul_assoc, ← cj_mul, hAV]
  have hUV' : U * cj true V' = V := by
    rw [cj_mul, cj_cj, ← Matrix.mul_assoc, hA.sq, Matrix.one_mul]
  have hV' : V'ᴴ * V' = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hA.unitary, Matrix.one_mul,
      ← cj_conjTranspose, ← cj_mul, hV, cj_one]
  have hsum : V' * V'ᴴ = 1 - V * Vᴴ := by
    have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hA.unitary
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U, ← cj_conjTranspose, ← cj_mul,
      hVV, hP, cj_smul, cj_add, cj_one, Matrix.mul_smul, Matrix.mul_add, hA.anti, Matrix.mul_one,
      Matrix.smul_mul, Matrix.add_mul, hU', Matrix.neg_mul, Matrix.mul_assoc A, hU', Matrix.mul_one]
    simp [Complex.conj_ofNat]
    module
  refine ⟨k, fromCols V V', ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, hV, hV',
      (orth_of_eigen hA.herm hAV hAV').1, (orth_of_eigen hA.herm hAV hAV').2, fromBlocks_one]
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, hsum]
    abel
  · rw [fromCols_mul_fromBlocks, Matrix.mul_fromCols, hAV, hAV']
    simp
  · have : cj true (fromCols V V') = fromCols (cj true V) (cj true V') := by
      ext a (b | b) <;> rfl
    rw [this, fromCols_mul_fromBlocks, Matrix.mul_fromCols, hUV']
    simp [V']

/-- A real matrix commuting with the involution has positive determinant. -/
theorem det_pos_of_commute (hA : Swaps U A) (hu : IsUnit g) (hg : U * cj true g = g * U)
    (hgA : g * A = A * g) : 0 < g.det.re := by
  obtain ⟨k, W, hW, hW', hWA, hWU⟩ := exists_frame hA
  set D := Wᴴ * g * W with hD
  have hWD : W * D = g * W := by
    rw [hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW', Matrix.one_mul]
  set Z : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := fromBlocks 1 0 0 (-1) with hZ
  set S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := fromBlocks 0 1 1 0 with hS
  have hDZ : D * Z = Z * D := by
    refine Rep.isometry_cancel hW ?_
    rw [← Matrix.mul_assoc, hWD, Matrix.mul_assoc, hWA, ← Matrix.mul_assoc, hgA, Matrix.mul_assoc,
      ← hWD, ← Matrix.mul_assoc, ← hWA, Matrix.mul_assoc]
  have hDS : S * cj true D = D * S := by
    refine Rep.isometry_cancel hW ?_
    rw [← Matrix.mul_assoc, hWU, Matrix.mul_assoc, ← cj_mul, hWD, cj_mul, ← Matrix.mul_assoc, hg,
      ← Matrix.mul_assoc W, hWD, Matrix.mul_assoc, ← hWU, Matrix.mul_assoc]
  rw [← fromBlocks_toBlocks D, hZ, fromBlocks_multiply, fromBlocks_multiply] at hDZ
  rw [← fromBlocks_toBlocks D, hS, cj_fromBlocks, fromBlocks_multiply, fromBlocks_multiply] at hDS
  simp only [fromBlocks_inj, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add] at hDZ hDS
  have h12 : D.toBlocks₁₂ = 0 := by
    ext a b; exact CharZero.eq_neg_self_iff.1 (congrFun₂ hDZ.2.1 a b).symm
  have hdet : g.det = D.det := by
    rw [← det_conj_of_mul_eq_one (M := W) (M' := Wᴴ) hW' hW (N := D)]
    · rw [hWD, Matrix.mul_assoc, hW', Matrix.mul_one]
  rw [hdet, ← fromBlocks_toBlocks D, h12, det_fromBlocks_zero₁₂, ← hDS.2.2.1, cj_true,
    show (D.toBlocks₁₁.map (starRingEnd ℂ)).det = (starRingEnd ℂ) D.toBlocks₁₁.det from
      ((starRingEnd ℂ).map_det _).symm, Complex.mul_conj, Complex.ofReal_re]
  refine Complex.normSq_pos.2 fun h0 => ?_
  refine ((isUnit_iff_isUnit_det g).1 hu).ne_zero ?_
  rw [hdet, ← fromBlocks_toBlocks D, h12, det_fromBlocks_zero₁₂, h0, zero_mul]

/-- Two involutions are carried into each other. -/
theorem exists_transport (hA : Swaps U A) (hB : Swaps U B) : ∃ g, Transport U A B g := by
  obtain ⟨k, W, hW, hW', hWA, hWU⟩ := exists_frame hA
  obtain ⟨l, V, hV, hV', hVB, hVU⟩ := exists_frame hB
  have hkl : k = l := by
    have h1 := congrArg Matrix.trace hW'
    have h2 := congrArg Matrix.trace hV'
    rw [trace_mul_comm, hW, trace_one, trace_one, Fintype.card_sum, Fintype.card_fin] at h1
    rw [trace_mul_comm, hV, trace_one, trace_one, Fintype.card_sum, Fintype.card_fin] at h2
    have : k + k = l + l := Nat.cast_injective (h1.trans h2.symm)
    omega
  subst hkl
  have hWU' : Wᴴ * U = fromBlocks 0 1 1 0 * cj true Wᴴ := by
    calc Wᴴ * U = Wᴴ * (U * cj true W) * cj true Wᴴ := by
          rw [Matrix.mul_assoc Wᴴ (U * _), Matrix.mul_assoc U, ← cj_mul, hW', cj_one,
            Matrix.mul_one]
      _ = _ := by rw [← hWU, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  have hWA' : Wᴴ * A = fromBlocks 1 0 0 (-1) * Wᴴ := by
    calc Wᴴ * A = Wᴴ * (A * W) * Wᴴ := by
          rw [Matrix.mul_assoc Wᴴ (A * W), Matrix.mul_assoc A, hW', Matrix.mul_one]
      _ = _ := by rw [← hWA, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  refine ⟨V * Wᴴ, ⟨⟨⟨V * Wᴴ, W * Vᴴ, ?_, ?_⟩, rfl⟩, ?_, ?_⟩⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, hV']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, hW']
  · rw [cj_mul, ← Matrix.mul_assoc, ← hVU, Matrix.mul_assoc, ← hWU', Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hWA', ← Matrix.mul_assoc, hVB, Matrix.mul_assoc]

open scoped Classical in
/-- One if a real matrix of negative determinant carries `A` to `B`. -/
noncomputable def flipped (U A B : Matrix n n ℂ) : ZMod 2 :=
  if ∃ g, Transport U A B g ∧ g.det.re < 0 then 1 else 0

/-- Any transport computes `flipped`. -/
theorem flipped_eq (hA : Swaps U A) (h : Transport U A B g) :
    flipped U A B = if g.det.re < 0 then 1 else 0 := by
  classical
  have key : ∀ {g g'}, Transport U A B g → Transport U A B g' → g.det.re < 0 → g'.det.re < 0 := by
    intro g g' h h' hlt
    obtain ⟨u, rfl⟩ := h.unit
    set v : Matrix n n ℂ := ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)
    have huv : (u : Matrix n n ℂ) * v = 1 := u.mul_inv
    have hvu : v * u = 1 := u.inv_mul
    have hv : U * cj true v = v * U := by
      calc U * cj true v = v * ((u : Matrix n n ℂ) * U) * cj true v := by
            rw [← Matrix.mul_assoc v, hvu, Matrix.one_mul]
        _ = v * U * cj true ((u : Matrix n n ℂ) * v) := by
            rw [← h.comm, cj_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [huv, cj_one, Matrix.mul_one]
    have hcomm : U * cj true (v * g') = v * g' * U := by
      rw [cj_mul, ← Matrix.mul_assoc, hv, Matrix.mul_assoc, h'.comm, Matrix.mul_assoc]
    have hAc : v * g' * A = A * (v * g') := by
      calc v * g' * A = v * B * (u * v) * g' := by
            rw [huv, Matrix.mul_one, Matrix.mul_assoc, h'.mul, Matrix.mul_assoc]
        _ = v * ((u : Matrix n n ℂ) * A) * v * g' := by rw [h.mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← Matrix.mul_assoc v, hvu, Matrix.one_mul, Matrix.mul_assoc]
    have hpos := det_pos_of_commute hA ((u⁻¹).isUnit.mul h'.unit) hcomm hAc
    have hd : g'.det = (u : Matrix n n ℂ).det * (v * g').det := by
      rw [← det_mul, ← Matrix.mul_assoc, huv, Matrix.one_mul]
    rw [hd, Complex.mul_re, det_im_eq_zero hA.unitary h.comm, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos hlt hpos
  unfold flipped
  by_cases hlt : g.det.re < 0
  · rw [if_pos hlt, if_pos ⟨g, h, hlt⟩]
  · rw [if_neg hlt, if_neg fun ⟨g', h', hlt'⟩ => hlt (key h' h hlt')]

/-- The parities of a product multiply. -/
theorem flip_mul_re {x y : ℂ} (hx : x.im = 0) (hx0 : x.re ≠ 0) (hy0 : y.re ≠ 0) :
    (if (x * y).re < 0 then (1 : ZMod 2) else 0) =
      (if x.re < 0 then 1 else 0) + if y.re < 0 then 1 else 0 := by
  rw [Complex.mul_re, hx, zero_mul, sub_zero]
  rcases hx0.lt_or_gt with h | h <;> rcases hy0.lt_or_gt with h' | h'
  · rw [if_neg (mul_pos_of_neg_of_neg h h').le.not_gt, if_pos h, if_pos h']; rfl
  · rw [if_pos (mul_neg_of_neg_of_pos h h'), if_pos h, if_neg h'.le.not_gt, add_zero]
  · rw [if_pos (mul_neg_of_pos_of_neg h h'), if_neg h.le.not_gt, if_pos h', zero_add]
  · rw [if_neg (mul_pos h h').le.not_gt, if_neg h.le.not_gt, if_neg h'.le.not_gt, add_zero]

/-- Parities add along a composition. -/
theorem flipped_trans (hA : Swaps U A) (hB : Swaps U B) (hC : Swaps U C) :
    flipped U A C = flipped U A B + flipped U B C := by
  obtain ⟨g, hg⟩ := exists_transport hA hB
  obtain ⟨g', hg'⟩ := exists_transport hB hC
  have h : Transport U A C (g' * g) :=
    ⟨hg'.unit.mul hg.unit,
      by rw [cj_mul, ← Matrix.mul_assoc, hg'.comm, Matrix.mul_assoc, hg.comm, Matrix.mul_assoc],
      by rw [Matrix.mul_assoc, hg.mul, ← Matrix.mul_assoc, hg'.mul, Matrix.mul_assoc]⟩
  rw [flipped_eq hA h, flipped_eq hA hg, flipped_eq hB hg', det_mul,
    flip_mul_re (det_im_eq_zero hA.unitary hg'.comm) (det_re_ne_zero hA.unitary hg'.unit hg'.comm)
      (det_re_ne_zero hA.unitary hg.unit hg.comm), add_comm]

/-- An involution is not flipped to itself. -/
theorem flipped_self (hA : Swaps U A) : flipped U A A = 0 := by
  rw [flipped_eq hA (g := 1) ⟨isUnit_one, by simp, by simp⟩]
  simp

/-- Involutions with invertible sum are not flipped. -/
theorem flipped_eq_zero (hA : Swaps U A) (hB : Swaps U B) (hu : IsUnit (B + A)) :
    flipped U A B = 0 := by
  have hg : ∀ r : ℝ,
      U * cj true (1 + (r : ℂ) • (B * A)) = (1 + (r : ℂ) • (B * A)) * U := fun r => by
    rw [cj_add, cj_one, cj_real_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, cj_mul,
      ← Matrix.mul_assoc, hB.anti, Matrix.neg_mul, Matrix.mul_assoc B U, hA.anti, Matrix.mul_neg,
      neg_neg, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have h1 : IsUnit (1 + B * A) := by
    have : 1 + B * A = B * (B + A) := by rw [Matrix.mul_add, hB.mul_self]
    rw [this]
    exact (IsUnit.mul ⟨⟨B, B, hB.mul_self, hB.mul_self⟩, rfl⟩ hu)
  have hT : Transport U A B (1 + B * A) :=
    ⟨h1, by simpa using hg 1, by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
        hA.mul_self, Matrix.mul_one, ← Matrix.mul_assoc, hB.mul_self, Matrix.one_mul, add_comm]⟩
  rw [flipped_eq hA hT, if_neg]
  have hunit : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsUnit (1 + (r : ℂ) • (B * A)) := by
    intro r hr
    rcases hr.2.eq_or_lt with rfl | hlt
    · simpa using h1
    refine isUnit_of_injective fun v hv => ?_
    rw [add_mulVec, one_mulVec, smul_mulVec, add_eq_zero_iff_eq_neg] at hv
    have hnorm : star ((B * A) *ᵥ v) ⬝ᵥ ((B * A) *ᵥ v) = star v ⬝ᵥ v := by
      have : (B * A)ᴴ * (B * A) = 1 := by
        rw [conjTranspose_mul, hA.herm.eq, hB.herm.eq, Matrix.mul_assoc, ← Matrix.mul_assoc B,
          hB.mul_self, Matrix.one_mul, hA.mul_self]
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, this, one_mulVec]
    have h2 : star v ⬝ᵥ v = ((r * r : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
      nth_rewrite 1 [hv]
      nth_rewrite 2 [hv]
      rw [star_neg, star_smul, Complex.star_def, Complex.conj_ofReal, neg_dotProduct_neg,
        smul_dotProduct, dotProduct_smul, hnorm, smul_eq_mul, smul_eq_mul]
      push_cast; ring
    have hne : ((r * r : ℝ) : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero, Ne, ← Complex.ofReal_one, Complex.ofReal_inj]
      exact (mul_lt_one_of_nonneg_of_lt_one_left hr.1 hlt hr.2).ne
    have h0 : star v ⬝ᵥ v = 0 := by
      refine (mul_eq_zero.1 (?_ : (((r * r : ℝ) : ℂ) - 1) * (star v ⬝ᵥ v) = 0)).resolve_left hne
      linear_combination -h2
    open ComplexOrder in exact dotProduct_star_self_eq_zero.1 h0
  intro hlt
  have hcont : Continuous fun r : ℝ => (1 + (r : ℂ) • (B * A)).det.re :=
    Complex.continuous_re.comp (continuous_const.add
      (Complex.continuous_ofReal.smul continuous_const)).matrix_det
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by simpa using hlt.le, by simp⟩)
  exact det_re_ne_zero hA.unitary (hunit r hr) (hg r) hr0

/-- Parities of involutions related by a real unitary agree. -/
theorem flipped_iso {U' A' B' : Matrix m m ℂ} {W : Matrix n m ℂ} (hA : Swaps U A)
    (hA' : Swaps U' A') (hB' : Swaps U' B') (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    (hU : W * U' = U * cj true W) (hWA : W * A' = A * W) (hWB : W * B' = B * W) :
    flipped U A B = flipped U' A' B' := by
  obtain ⟨g, hg⟩ := exists_transport hA' hB'
  have hUW : Wᴴ * U = U' * cj true Wᴴ := by
    calc Wᴴ * U = Wᴴ * (U * cj true W) * cj true Wᴴ := by
          rw [Matrix.mul_assoc Wᴴ (U * _), Matrix.mul_assoc U, ← cj_mul, hW', cj_one,
            Matrix.mul_one]
      _ = _ := by rw [← hU, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  have hAW : Wᴴ * A = A' * Wᴴ := by
    calc Wᴴ * A = Wᴴ * (A * W) * Wᴴ := by
          rw [Matrix.mul_assoc Wᴴ (A * W), Matrix.mul_assoc A, hW', Matrix.mul_one]
      _ = _ := by rw [← hWA, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  have h : Transport U A B (W * g * Wᴴ) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [isUnit_iff_isUnit_det, det_conj_of_mul_eq_one hW' hW]
      exact (isUnit_iff_isUnit_det g).1 hg.unit
    · rw [cj_mul, cj_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hU, Matrix.mul_assoc W,
        hg.comm, Matrix.mul_assoc (W * g), hUW, Matrix.mul_assoc W, Matrix.mul_assoc g,
        ← Matrix.mul_assoc W]
    · rw [Matrix.mul_assoc _ Wᴴ, hAW, ← Matrix.mul_assoc, Matrix.mul_assoc W, hg.mul,
        ← Matrix.mul_assoc W, hWB, Matrix.mul_assoc B, Matrix.mul_assoc B]
  rw [flipped_eq hA h, flipped_eq hA' hg, det_conj_of_mul_eq_one hW' hW]

/-- Parities add under block sums. -/
theorem flipped_sum {U' A' B' : Matrix m m ℂ} (hA : Swaps U A) (hB : Swaps U B)
    (hA' : Swaps U' A') (hB' : Swaps U' B') :
    flipped (fromBlocks U 0 0 U') (fromBlocks A 0 0 A') (fromBlocks B 0 0 B') =
      flipped U A B + flipped U' A' B' := by
  obtain ⟨g, hg⟩ := exists_transport hA hB
  obtain ⟨g', hg'⟩ := exists_transport hA' hB'
  have hS : Swaps (fromBlocks U 0 0 U') (fromBlocks A 0 0 A') :=
    ⟨by simp [fromBlocks_conjTranspose, fromBlocks_multiply, hA.unitary, hA'.unitary],
      by simp [cj_fromBlocks, fromBlocks_multiply, hA.sq, hA'.sq],
      hA.herm.fromBlocks (by simp) hA'.herm,
      by simp [fromBlocks_multiply, hA.mul_self, hA'.mul_self],
      by simp [cj_fromBlocks, fromBlocks_multiply, hA.anti, hA'.anti, fromBlocks_neg]⟩
  have h : Transport (fromBlocks U 0 0 U') (fromBlocks A 0 0 A') (fromBlocks B 0 0 B')
      (fromBlocks g 0 0 g') := by
    refine ⟨?_, by simp [cj_fromBlocks, fromBlocks_multiply, hg.comm, hg'.comm],
      by simp [fromBlocks_multiply, hg.mul, hg'.mul]⟩
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁]
    exact ((isUnit_iff_isUnit_det g).1 hg.unit).mul ((isUnit_iff_isUnit_det g').1 hg'.unit)
  rw [flipped_eq hS h, flipped_eq hA hg, flipped_eq hA' hg', det_fromBlocks_zero₂₁,
    flip_mul_re (det_im_eq_zero hA.unitary hg.comm) (det_re_ne_zero hA.unitary hg.unit hg.comm)
      (det_re_ne_zero hA'.unitary hg'.unit hg'.comm)]

/-- The flattened Hamiltonians of class D anticommute with the conjugation. -/
theorem swaps_flat (R : Rep (chargeSymm 1) n) {H : Matrix n n ℂ} (hh : H.IsHermitian)
    (hu : IsUnit H) (he : EquivAt R () H H) : Swaps (R.U ()) (flat H) :=
  ⟨R.unitary (), by simpa using R.sq_mul (), isHermitian_flat hh, flat_mul_flat hh hu, by
    simpa [EquivAt] using equivAt_flat hh hh he⟩

/-- The parity of a pair in class D. -/
noncomputable def chargeParity : PointPhases (chargeSymm 1) →+ ZMod 2 :=
  Phases.lift (fun d => flipped (d.rep.U ()) (flat (d.H₀ ())) (flat (d.H ())))
    (fun {k l _ _ _ _ d d'} W h =>
      flipped_iso (swaps_flat _ (d.ham₀.herm _) (d.ham₀.unit _) (d.ham₀.equiv () ()))
        (swaps_flat _ (d'.ham₀.herm _) (d'.ham₀.unit _) (d'.ham₀.equiv () ()))
        (swaps_flat _ (d'.ham.herm _) (d'.ham.unit _) (d'.ham.equiv () ()))
        h.isometry h.coisometry (h.rep ())
        (flat_intertwine (d.ham₀.herm _) (d'.ham₀.herm _) (h.ham₀ ()))
        (flat_intertwine (d.ham.herm _) (d'.ham.herm _) (h.ham ())))
    (fun d h => by
      rw [h]
      exact flipped_self (swaps_flat _ (d.ham₀.herm _) (d.ham₀.unit _) (d.ham₀.equiv () ())))
    (fun d d' => by
      simp only [Data.sum_H, Data.sum_H₀, Data.sum_rep, Rep.sum,
        flat_fromBlocks (d.ham.herm _) (d'.ham.herm _),
        flat_fromBlocks (d.ham₀.herm _) (d'.ham₀.herm _)]
      exact flipped_sum (swaps_flat _ (d.ham₀.herm _) (d.ham₀.unit _) (d.ham₀.equiv () ()))
        (swaps_flat _ (d.ham.herm _) (d.ham.unit _) (d.ham.equiv () ()))
        (swaps_flat _ (d'.ham₀.herm _) (d'.ham₀.unit _) (d'.ham₀.equiv () ()))
        (swaps_flat _ (d'.ham.herm _) (d'.ham.unit _) (d'.ham.equiv () ())))
    fun {k _ _} P => by
      have hH : ∀ t, Swaps (P.rep.U ()) (flat (P.H ((), t))) := fun t =>
        swaps_flat _ (P.ham.herm _) (P.ham.unit _) (P.ham.equiv () ((), t))
      have hH₀ : ∀ t, Swaps (P.rep.U ()) (flat (P.H₀ ((), t))) := fun t =>
        swaps_flat _ (P.ham₀.herm _) (P.ham₀.unit _) (P.ham₀.equiv () ((), t))
      refine eq_ends_of_eventually
        (fun t => flipped (P.rep.U ()) (flat (P.H₀ ((), t))) (flat (P.H ((), t)))) fun s => ?_
      filter_upwards [eventually_isUnit_path P.ham.continuous P.ham.herm P.ham.unit s,
        eventually_isUnit_path P.ham₀.continuous P.ham₀.herm P.ham₀.unit s] with t ht ht₀
      rw [flipped_trans (hH₀ t) (hH₀ s) (hH t), flipped_trans (hH₀ s) (hH s) (hH t),
        flipped_eq_zero (hH s) (hH t) ht,
        flipped_eq_zero (hH₀ t) (hH₀ s) (by rwa [add_comm]), zero_add, add_zero]

/-- The parity of a flat pair. -/
theorem chargeParity_flatData {R : Rep (chargeSymm 1) n} {h : Matrix n n ℂ} (hf : IsFlat R h) :
    chargeParity (Phases.cls (flatData hf)) = flipped (R.U ()) (-h) h := by
  refine (Phases.lift_cls _ _ _ _ _ (flatData hf)).trans ?_
  simp only [flatData, pair, flat_neg hf.herm, flat_of_mul_self hf.herm hf.mul_self]

end Point

end FreeFermion
