/-
The torsion of regular cells of the three-fibre space with transports.
-/
import Canon.Lemmas.Gauge.CellTorsion.Incidence
import Canon.Lemmas.Gauge.CellTorsion.Regauge
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.EdgeGauge
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Incidence

/-!
# The torsion of the cells of the three-fibre space

Let regular cells be named by the capped cells, so that the staircase boundaries are supported on
the cells below, and let `u` be an orthogonal cocycle of transports from centre to centre.  If the
transport around the fibre over the root is trivial and the transports `T i` around the boundary
circles are rotations of orders dividing `βᵢ`, with no common invariant vector and with
`(T i) ^ cᵢ ≠ 1`, then the twisted complex of the cells is acyclic and the inverse of the absolute
value of its torsion is `∏ (3 - trace ((T i) ^ cᵢ)) / βᵢ`.

* `Gauge.SeifertTorsion.edgeTransport`, `Gauge.SeifertTorsion.cellBoundary`: transports along the
  edges, and the twisted complex.
* `Gauge.SeifertTorsion.isIncidence_integerBoundary`: the integral incidence.
* `Gauge.SeifertTorsion.acyclic_and_inv_abs_torsion_cells`: the theorem.
-/

open Matrix

set_option synthInstance.maxSize 512

noncomputable section

namespace Gauge.SeifertTorsion

/-- The boundary of an edge of the product is its end with the twist minus its start. -/
theorem productBoundaryOne_apply {A : Type*} [Ring A] {n m : ℕ} (hm : m ≠ 0) (P : Fin 3 → A)
    {mid : Fin (n + 1)} (hn : n ≠ 0) (hmid : mid ≠ 0) (x : PantsNode n × Fin (m + 1))
    (e : ProductEdge n m) :
    productBoundaryOne P mid m x e =
        (if x = edgeHead mid e then edgeTwist P e else 0) - (if x = edgeTail e then 1 else 0) ∧
      edgeHead mid e ≠ edgeTail e := by
  have hone : (1 : Fin (n + 1)) ≠ 0 := by simp [Fin.ext_iff, Nat.one_mod_eq_zero_iff, hn]
  have hone' : (1 : Fin (m + 1)) ≠ 0 := by simp [Fin.ext_iff, Nat.one_mod_eq_zero_iff, hm]
  obtain ⟨y, l⟩ := x
  rcases e with ⟨⟨i, j⟩ | i, k⟩ | ⟨z, k⟩
  · constructor
    · by_cases h : l = k <;>
        simp [productBoundaryOne, tensorMatrix, pantsEdgeBoundary, edgeHead, edgeTail, edgeTwist,
          pantsHead, pantsTail, h]
    · simp [edgeHead, edgeTail, pantsHead, pantsTail, hone]
  · constructor
    · by_cases h : l = k <;>
        simp [productBoundaryOne, tensorMatrix, pantsEdgeBoundary, edgeHead, edgeTail, edgeTwist,
          pantsHead, pantsTail, h]
    · simp [edgeHead, edgeTail, pantsHead, pantsTail, hmid]
  · constructor
    · by_cases h : y = z <;>
        simp [productBoundaryOne, tensorMatrix, polygonBoundary, edgeHead, edgeTail, edgeTwist, h,
          sub_smul]
    · simp [edgeHead, edgeTail, hone']

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Type} [Fintype C] [DecidableEq C]
  {R : Topology.RegularCells X C} {n : ℕ} {s : Fin 3 → Slope} {mid : Fin (n + 1)}
  (κ : ∀ q, CappedCells n n q ≃ {c // R.dim c = q})
  (u : C → C → Matrix (Fin 3) (Fin 3) ℝ)

/-- The transport along an edge, through its centre. -/
def edgeTransport (mid : Fin (n + 1)) (e : ProductEdge n n) : Matrix (Fin 3) (Fin 3) ℝ :=
  (u (κ 0 (edgeHead mid e)).1 (κ 1 e).1)ᵀ * u (κ 0 (edgeTail e)).1 (κ 1 e).1

/-- The twisted boundaries of the cells. -/
def cellBoundary (s : Fin 3 → Slope) (mid : Fin (n + 1)) (q : ℕ) :
    Matrix (CappedCells n n q × Fin 3) (CappedCells n n (q + 1) × Fin 3) ℝ :=
  blockMatrix (of fun a b => integerBoundary s mid q a b • (u (κ q a).1 (κ (q + 1) b).1)ᵀ)

omit [T2Space X] [Fintype C] [DecidableEq C] in
/-- The entries of the twisted boundaries, read from the incidence on all cells. -/
theorem cellBoundary_apply (q : ℕ) (a : CappedCells n n q) (i : Fin 3)
    (b : CappedCells n n (q + 1)) (j : Fin 3) :
    cellBoundary κ u s mid q (a, i) (b, j) =
      CellTorsion.totalMatrix R κ (integerBoundary s mid) (κ q a).1 (κ (q + 1) b).1 *
        u (κ q a).1 (κ (q + 1) b).1 j i := by
  rw [CellTorsion.totalMatrix_apply]
  simp [cellBoundary, blockMatrix, Matrix.smul_apply, ← zsmul_eq_mul]

variable (hmid : 2 * (mid : ℕ) = n + 1) (hs : ∀ i, (s i).β ≤ (mid : ℕ) ∧ |(s i).α| ≤ (mid : ℕ))
  (hbelow : ∀ q a b, integerBoundary s mid q a b ≠ 0 → R.Below (κ q a).1 (κ (q + 1) b).1)

include hmid hs hbelow in
omit [T2Space X] [DecidableEq C] in
/-- **The integral incidence of the cells.** -/
theorem isIncidence_integerBoundary :
    R.IsIncidence (CellTorsion.totalMatrix R κ (integerBoundary s mid)) :=
  CellTorsion.isIncidence_totalMatrix κ _ hbelow (integerBoundary_mul hmid hs)
    sum_integerBoundary_zero (exists_integerBoundary_unit hmid hs)

variable (horth : ∀ a c, R.Below a c → (u a c)ᵀ * u a c = 1)
  (hcoc : ∀ a b c, R.Below a b → R.Below b c → u b c * u a b = u a c)

include hmid hs hbelow hcoc in
omit [Fintype C] [DecidableEq C] [T2Space X] in
/-- The twisted boundaries form a complex. -/
theorem cellBoundary_mul (q : ℕ) :
    cellBoundary κ u s mid q * cellBoundary κ u s mid (q + 1) = 0 := by
  rw [cellBoundary, cellBoundary, ← blockMatrix_mul]
  suffices h : (of fun a b => integerBoundary s mid q a b • (u (κ q a).1 (κ (q + 1) b).1)ᵀ) *
      (of fun a b =>
        integerBoundary s mid (q + 1) a b • (u (κ (q + 1) a).1 (κ (q + 1 + 1) b).1)ᵀ) = 0 by
    rw [h]
    ext
    simp [blockMatrix]
  ext a c : 1
  rw [Matrix.mul_apply, Matrix.zero_apply]
  calc _ = ∑ b, (integerBoundary s mid q a b * integerBoundary s mid (q + 1) b c) •
        (u (κ q a).1 (κ (q + 1 + 1) c).1)ᵀ := Finset.sum_congr rfl fun b _ => by
          rcases eq_or_ne (integerBoundary s mid q a b) 0 with h | h
          · simp [h]
          rcases eq_or_ne (integerBoundary s mid (q + 1) b c) 0 with h' | h'
          · simp [h']
          rw [of_apply, of_apply, smul_mul_smul_comm, ← transpose_mul,
            hcoc _ _ _ (hbelow _ _ _ h) (hbelow _ _ _ h')]
    _ = 0 := by
      rw [← Finset.sum_smul, ← Matrix.mul_apply, integerBoundary_mul hmid hs, Matrix.zero_apply,
        zero_smul]

include hmid hbelow in
omit [Fintype C] [DecidableEq C] [T2Space X] in
/-- The ends of an edge lie below it. -/
theorem below_edgeHead_edgeTail (e : ProductEdge n n) :
    R.Below (κ 0 (edgeHead mid e)).1 (κ 1 e).1 ∧ R.Below (κ 0 (edgeTail e)).1 (κ 1 e).1 := by
  have hn : n ≠ 0 := by omega
  have hm : mid ≠ 0 := fun h => by rw [h, Fin.val_zero] at hmid; omega
  obtain ⟨-, hne⟩ := productBoundaryOne_apply hn (1 : Fin 3 → ℤ) hn hm (edgeHead mid e) e
  have hQ : edgeTwist (1 : Fin 3 → ℤ) e = 1 := by
    rcases e with ⟨⟨i, j⟩ | i, k⟩ | ⟨z, k⟩ <;> simp [edgeTwist]
  refine ⟨hbelow 0 _ _ ?_, hbelow 0 _ _ ?_⟩ <;>
    show productBoundaryOne (1 : Fin 3 → ℤ) mid n _ e ≠ 0 <;>
    rw [(productBoundaryOne_apply hn (1 : Fin 3 → ℤ) hn hm _ e).1]
  · simp [hne, hQ]
  · simp [Ne.symm hne]

include hmid hbelow horth hcoc in
omit [Fintype C] [DecidableEq C] in
/-- The transports along the edges are read from frames in each face. -/
theorem isEdgeTransport_edgeTransport : IsEdgeTransport mid (edgeTransport κ u mid) := by
  have hend := below_edgeHead_edgeTail κ hmid hbelow
  refine ⟨fun e => ?_, fun F => ⟨fun x => u (κ 0 x).1 (κ 2 (Sum.inl F)).1, fun e he => ?_⟩⟩
  · exact orth_mul (orth_transpose (horth _ _ (hend e).1)) (horth _ _ (hend e).2)
  · have hF : R.Below (κ 1 e).1 (κ 2 (Sum.inl F)).1 := hbelow 1 e (Sum.inl F) he
    refine ⟨horth _ _ ((hend e).1.trans hF), ?_⟩
    dsimp only
    rw [← hcoc _ _ _ (hend e).1 hF, ← hcoc _ _ _ (hend e).2 hF, edgeTransport, Matrix.mul_assoc,
      ← Matrix.mul_assoc (u (κ 0 (edgeHead mid e)).1 (κ 1 e).1),
      mul_eq_one_comm.1 (horth _ _ (hend e).1), Matrix.one_mul]

/-- A conjugate of a rotation is one of the same order. -/
theorem IsAxis.conj {T K : Matrix (Fin 3) (Fin 3) ℝ} {a : Fin 3 → ℝ} {q : ℕ} (h : IsAxis T a q)
    (hK : Kᵀ * K = 1) :
    IsAxis (Kᵀ * T * K) (Kᵀ *ᵥ a) q ∧
      ∀ l, (Kᵀ * T * K) ^ l = Kᵀ * T ^ l * K := by
  have hK' : K * Kᵀ = 1 := mul_eq_one_comm.1 hK
  have hpow : ∀ l, (Kᵀ * T * K) ^ l = Kᵀ * T ^ l * K := by
    intro l
    induction l with
    | zero => simp [hK]
    | succ l ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc K Kᵀ, hK', Matrix.one_mul]
  refine ⟨⟨orth_mul (orth_mul (orth_transpose hK) h.orth) hK, ?_, ?_, ?_, fun v hv => ?_, ?_,
    h.ne_zero⟩, hpow⟩
  · have hd := congrArg det hK
    rw [det_mul, det_one] at hd
    rw [det_mul, det_mul, h.det_eq_one, mul_one, hd]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ K, hK', one_mulVec, h.mulVec_axis]
  · rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hK', one_mulVec, h.dotProduct_self]
  · obtain ⟨t, ht⟩ := h.exists_eq_smul (K *ᵥ v) (by
      have := congrArg (K *ᵥ ·) hv
      simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hK', Matrix.one_mul] using this)
    refine ⟨t, ?_⟩
    rw [← one_mulVec v, ← hK, ← mulVec_mulVec, ht, mulVec_smul]
  · rw [hpow, h.pow_eq_one, Matrix.mul_one, hK]

/-- The unimodular matrices. -/
def unimodular : Submonoid (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {W | W.det * W.det = 1}
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, det_mul] at hA hB ⊢
    rw [mul_mul_mul_comm, hA, hB, one_mul]
  one_mem' := by simp

include hmid hs hbelow horth hcoc in
/-- **The torsion of the cells.** -/
theorem acyclic_and_inv_abs_torsion_cells {a : Fin 3 → Fin 3 → ℝ}
    (hfib : fibreTransport (edgeTransport κ u mid) (0, 0) (n + 1) = 1)
    (hax : ∀ i, IsAxis (circleTransport (edgeTransport κ u mid) i) (a i) (s i).β.toNat)
    (hfix : ∀ w : PantsNode n × Fin (n + 1) → Fin 3 → ℝ,
      (∀ e, edgeTransport κ u mid e *ᵥ w (edgeTail e) = w (edgeHead mid e)) → w ((0, 0), 0) = 0)
    (hne : ∀ i, circleTransport (edgeTransport κ u mid) i ^ ((s i).b % (s i).β).toNat ≠ 1)
    (hM : ∀ q, cellBoundary κ u s mid q * cellBoundary κ u s mid (q + 1) = 0)
    {N : ℕ → ℕ} (e : ∀ q, CappedCells n n q × Fin 3 ≃ Fin (N q)) :
    (Torsion.matrixComplex (cellBoundary κ u s mid) hM).Acyclic ∧
      |Torsion.acyclicTorsion (Torsion.matrixComplex (cellBoundary κ u s mid) hM)
          (Torsion.matrixBasis (cellBoundary κ u s mid) hM e)|⁻¹ =
        ∏ i, (3 - (circleTransport (edgeTransport κ u mid) i ^
          ((s i).b % (s i).β).toNat).trace) / (s i).β.toNat := by
  classical
  have hn : n ≠ 0 := by omega
  have hm : mid ≠ 0 := fun h => by rw [h, Fin.val_zero] at hmid; omega
  have hτ := isEdgeTransport_edgeTransport κ u hmid hbelow horth hcoc
  obtain ⟨P, K, hK, hframed, hP, hconj⟩ := exists_edgeGauge hτ hn hn hm hfib
  let T := circleTransport (edgeTransport κ u mid)
  let A : Fin 3 → Fin 3 → ℝ := fun i => (K ((i, 0), 0))ᵀ *ᵥ a i
  have haxP : ∀ i, IsAxis (P i) (A i) (s i).β.toNat := fun i => by
    rw [hconj i]
    exact ((hax i).conj (hK _)).1
  have hpow : ∀ i l, P i ^ l = (K ((i, 0), 0))ᵀ * T i ^ l * K ((i, 0), 0) := fun i l => by
    rw [hconj i]
    exact ((hax i).conj (hK _)).2 l
  have hneP : ∀ i, P i ^ ((s i).b % (s i).β).toNat ≠ 1 := fun i h => hne i (by
    rw [hpow] at h
    have h1 := congrArg (fun W => K ((i, 0), 0) * W * (K ((i, 0), 0))ᵀ) h
    simp only [← Matrix.mul_assoc, mul_eq_one_comm.1 (hK _), Matrix.one_mul, Matrix.mul_one] at h1
    rwa [Matrix.mul_assoc, mul_eq_one_comm.1 (hK _), Matrix.mul_one] at h1)
  have htr : ∀ i l, (P i ^ l).trace = (T i ^ l).trace := fun i l => by
    rw [hpow, trace_mul_cycle, mul_eq_one_comm.1 (hK _), Matrix.one_mul]
  have hfixP : ∀ v, P 0 *ᵥ v = v → P 1 *ᵥ v = v → v = 0 := by
    intro v h0 h1
    have h2 : P 2 *ᵥ v = v := by
      conv_lhs => rw [← h1, ← h0, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
        mul_eq_one_comm.1 hP]
      exact one_mulVec v
    have hall : ∀ i, P i *ᵥ v = v := Fin.forall_fin_succ.2
      ⟨h0, Fin.forall_fin_succ.2 ⟨h1, Fin.forall_fin_one.2 h2⟩⟩
    have hw := hfix (fun x => K x *ᵥ v) fun e => by
      have h := congrArg (· *ᵥ v) (hframed e)
      simp only [← mulVec_mulVec] at h
      have hQ : edgeTwist P e *ᵥ v = v := by
        rcases e with ⟨⟨i, j⟩ | i, k⟩ | x
        · simp only [edgeTwist]
          split_ifs
          exacts [hall i, one_mulVec v]
        · exact one_mulVec v
        · exact one_mulVec v
      rw [hQ] at h
      exact h
    have := congrArg ((K (((0 : Fin 3), 0), 0))ᵀ *ᵥ ·) hw
    simpa [mulVec_mulVec, hK] using this
  have hcap := isCapping_meridians (P := P) hmid fun i => (haxP i).pow_eq_one
  have hB := hcap.cappedBoundary_mul hP hm
  let B := cappedBoundary P mid (meridians s P mid) (bands s P mid) (capExponent s)
  have hBmat : ∀ q, blockMatrix (B q) * blockMatrix (B (q + 1)) = 0 := fun q => by
    rw [← blockMatrix_mul, hB q]
    ext
    simp [blockMatrix]
  have hBtwist : ∀ q x y, IsTwistOf unimodular (B q x y) (integerBoundary s mid q x y) :=
    isTwistOf_cappedBoundary (fun i => show (P i).det * (P i).det = 1 by
      rw [(haxP i).det_eq_one, one_mul]) hmid hs
  let ε := CellTorsion.totalMatrix R κ (integerBoundary s mid)
  let v : C → C → Matrix (Fin 3) (Fin 3) ℝ := fun f c => (u f c)ᵀ
  let K₀ : C → Matrix (Fin 3) (Fin 3) ℝ := fun c =>
    if h : R.dim c = 0 then K ((κ 0).symm ⟨c, h⟩) else if h : R.dim c = 1 then
      u (κ 0 (edgeTail ((κ 1).symm ⟨c, h⟩))).1 c * K (edgeTail ((κ 1).symm ⟨c, h⟩)) else 1
  have hK₀0 : ∀ x, K₀ (κ 0 x).1 = K x := fun x => by simp [K₀, (κ 0 x).2]
  have hK₀1 : ∀ e, K₀ (κ 1 e).1 = u (κ 0 (edgeTail e)).1 (κ 1 e).1 * K (edgeTail e) := fun e => by
    simp [K₀, (κ 1 e).2]
  obtain ⟨L, hL, -, hLB⟩ := CellTorsion.exists_gauge_of_edges (R := R)
    (B := CellTorsion.totalMatrix R κ B) (v := v) (K₀ := K₀)
    (isIncidence_integerBoundary κ hmid hs hbelow) (fun f c h => orth_transpose (horth f c h))
    (fun g f c hgf hfc => by simp only [v, ← transpose_mul, hcoc g f c hgf hfc])
    (fun f c h => by
      obtain ⟨q, x, y, rfl, rfl, hxy⟩ := CellTorsion.of_totalMatrix_ne_zero κ h
      refine ⟨by rw [(κ q x).2, (κ (q + 1) y).2], hbelow q x y fun h0 => hxy ?_⟩
      obtain ⟨W, -, hW⟩ := hBtwist q x y
      rw [hW, h0, zero_smul])
    (CellTorsion.totalMatrix_mul_self κ B hB)
    (fun f c _ hfc => by
      have h0 : CellTorsion.totalMatrix R κ (integerBoundary s mid) f c ≠ 0 := fun h => by
        simp [h] at hfc
      obtain ⟨q, x, y, rfl, rfl, -⟩ := CellTorsion.of_totalMatrix_ne_zero κ h0
      rw [CellTorsion.totalMatrix_apply] at hfc ⊢
      exact (hBtwist q x y).det_mul_self (fun W hW => hW) hfc)
    (fun c hc => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h | h
      · obtain ⟨x, rfl⟩ : ∃ x, (κ 0 x).1 = c := ⟨(κ 0).symm ⟨c, h⟩, by simp⟩
        refine ⟨by rw [hK₀0]; exact CellTorsion.det_mul_self_of_orth (hK x), fun f => ?_⟩
        simp [CellTorsion.twistedIncidence, CellTorsion.totalMatrix, (κ 0 x).2]
      · obtain ⟨e, rfl⟩ : ∃ e, (κ (0 + 1) e).1 = c := ⟨(κ 1).symm ⟨c, h⟩, by simp⟩
        obtain ⟨h1, hne⟩ := productBoundaryOne_apply hn P hn hm (edgeTail e) e
        have hend : R.Below (κ 0 (edgeTail e)).1 (κ 1 e).1 := hbelow 0 _ _ (by
          show productBoundaryOne (1 : Fin 3 → ℤ) mid n _ e ≠ 0
          rw [(productBoundaryOne_apply hn (1 : Fin 3 → ℤ) hn hm _ e).1]
          simp [Ne.symm hne])
        refine ⟨by
          rw [hK₀1]
          exact CellTorsion.det_mul_self_of_orth (orth_mul (horth _ _ hend) (hK _)), fun f => ?_⟩
        by_cases hf : ∃ x, (κ 0 x).1 = f
        swap
        · have hd : R.dim f ≠ 0 := fun hd => hf ⟨(κ 0).symm ⟨f, hd⟩, by simp⟩
          simp [CellTorsion.twistedIncidence, CellTorsion.totalMatrix, (κ 1 e).2, hd]
        obtain ⟨x, rfl⟩ := hf
        simp only [CellTorsion.twistedIncidence, of_apply]
        rw [CellTorsion.totalMatrix_apply, CellTorsion.totalMatrix_apply, hK₀0, hK₀1]
        show productBoundaryOne (1 : Fin 3 → ℤ) mid n x e • v _ _ * _ =
          K x * productBoundaryOne P mid n x e
        rw [(productBoundaryOne_apply hn P hn hm x e).1,
          (productBoundaryOne_apply hn (1 : Fin 3 → ℤ) hn hm x e).1]
        have hQ : edgeTwist (1 : Fin 3 → ℤ) e = 1 := by
          rcases e with ⟨⟨i, j⟩ | i, k⟩ | ⟨z, k⟩ <;> simp [edgeTwist]
        rw [hQ]
        by_cases hxh : x = edgeHead mid e
        · subst hxh
          simp only [if_true, if_neg hne, sub_zero, one_smul, v, ← Matrix.mul_assoc]
          exact hframed e
        by_cases hxt : x = edgeTail e
        · subst hxt
          simp only [if_neg hxh, if_true, zero_sub, neg_smul, one_smul, Matrix.neg_mul, v,
            ← Matrix.mul_assoc, horth _ _ hend, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one]
        · simp [hxh, hxt])
  let e₀ : ∀ q, CappedCells n n q × Fin 3 ≃ Fin (Fintype.card (CappedCells n n q × Fin 3)) :=
    fun q => Fintype.equivFin _
  have hN : ∀ i, 3 < i → N i = 0 := by
    intro i hi
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 4 := ⟨i - 4, by omega⟩
    simpa using (Fintype.card_congr (e (l + 4))).symm
  have hcmp := CellTorsion.abs_acyclicTorsion_gauge (κ := CappedCells n n)
    (fun q => blockMatrix (B q)) hBmat (cellBoundary κ u s mid) hM
    (fun q x => L (κ q x).1) (fun q x => hL _) (fun q x y => by
      have h := hLB (κ q x).1 (κ (q + 1) y).1
      simp only [CellTorsion.twistedIncidence, of_apply] at h
      rw [CellTorsion.totalMatrix_apply, CellTorsion.totalMatrix_apply] at h
      exact h) e₀ e 3 hN
  have hval := hcap.acyclic_and_inv_abs_torsion haxP hP hfixP hneP hm hBmat e₀
  refine ⟨hcmp.1.2 hval.1, ?_⟩
  rw [hcmp.2 hval.1, hval.2]
  exact Finset.prod_congr rfl fun i _ => by rw [htr]

end Gauge.SeifertTorsion
