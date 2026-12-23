/-
Frames at the nodes in which the transports along the edges are the three loops.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Product
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Frames at the nodes of the pants times a polygon

Let each edge of the pants times a polygon carry an orthogonal transport `τ` that is read from
frames in every face, and let the transport around the fibre over the root be trivial.  Then there
are frames at the nodes in which every transport is the one of the three loops `P i`, and `P i` is
conjugate to the transport `circleTransport` around the boundary circle `i`.

* `Gauge.SeifertTorsion.IsEdgeTransport`: the hypothesis.
* `Gauge.SeifertTorsion.exists_edgeGauge`: the frames.
-/

open Matrix

noncomputable section

namespace Gauge.SeifertTorsion

variable {n m : ℕ}

/-- The start of an edge of the pants. -/
def pantsTail : PantsEdge n → PantsNode n
  | .inl x => x
  | .inr i => (i, 0)

/-- The end of an edge of the pants. -/
def pantsHead (mid : Fin (n + 1)) : PantsEdge n → PantsNode n
  | .inl (i, j) => (i, j + 1)
  | .inr i => (i - 1, mid)

/-- The start of an edge of the product. -/
def edgeTail : ProductEdge n m → PantsNode n × Fin (m + 1)
  | .inl (e, k) => (pantsTail e, k)
  | .inr x => x

/-- The end of an edge of the product. -/
def edgeHead (mid : Fin (n + 1)) : ProductEdge n m → PantsNode n × Fin (m + 1)
  | .inl (e, k) => (pantsHead mid e, k)
  | .inr (x, k) => (x, k + 1)

/-- The holonomy that an edge carries in the boundary matrices. -/
def edgeTwist {A : Type*} [One A] (P : Fin 3 → A) : ProductEdge n m → A
  | .inl (.inl (i, j), _) => if j = 0 then P i else 1
  | _ => 1

/-- Transports along the edges that are read from frames in each face: the frame of the end times
the transport is the frame of the start. -/
structure IsEdgeTransport (mid : Fin (n + 1))
    (τ : ProductEdge n m → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  /-- The transports are orthogonal. -/
  orth : ∀ e, (τ e)ᵀ * τ e = 1
  /-- Every face has frames at its nodes that read the transports of its edges. -/
  exists_frame : ∀ F, ∃ a : PantsNode n × Fin (m + 1) → Matrix (Fin 3) (Fin 3) ℝ,
    ∀ e, productBoundaryTwo (1 : Fin 3 → ℤ) mid m e F ≠ 0 →
      (a (edgeHead mid e))ᵀ * a (edgeHead mid e) = 1 ∧ a (edgeHead mid e) * τ e = a (edgeTail e)

variable (τ : ProductEdge n m → Matrix (Fin 3) (Fin 3) ℝ)

/-- The transport along the first arcs of a boundary circle at the level `0`. -/
def arcTransport (i : Fin 3) : ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => 1
  | l + 1 => τ (.inl (.inl (i, Fin.ofNat (n + 1) l), 0)) * arcTransport i l

/-- The transport around a boundary circle at the level `0`. -/
def circleTransport (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ := arcTransport τ i (n + 1)

/-- The transport along the first edges of a polygon. -/
def fibreTransport (x : PantsNode n) : ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => 1
  | l + 1 => τ (.inr (x, Fin.ofNat (m + 1) l)) * fibreTransport x l

/-- The transport agrees with the twist in the frames `K`. -/
def IsFramed (mid : Fin (n + 1)) (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (K : PantsNode n × Fin (m + 1) → Matrix (Fin 3) (Fin 3) ℝ) (e : ProductEdge n m) : Prop :=
  τ e * K (edgeTail e) = K (edgeHead mid e) * edgeTwist P e

variable {τ}

/-- Products of orthogonal matrices are orthogonal. -/
theorem orth_mul {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    (A * B)ᵀ * (A * B) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ A, hA, Matrix.one_mul, hB]

/-- The transpose of an orthogonal matrix is orthogonal. -/
theorem orth_transpose {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1) : Aᵀᵀ * Aᵀ = 1 := by
  rw [transpose_transpose]
  exact mul_eq_one_comm.1 hA

/-- The transports along the arcs are orthogonal. -/
theorem orth_arcTransport (hτ : ∀ e, (τ e)ᵀ * τ e = 1) (i : Fin 3) :
    ∀ l, (arcTransport τ i l)ᵀ * arcTransport τ i l = 1
  | 0 => by simp [arcTransport]
  | l + 1 => orth_mul (hτ _) (orth_arcTransport hτ i l)

/-- The transports along the polygons are orthogonal. -/
theorem orth_fibreTransport (hτ : ∀ e, (τ e)ᵀ * τ e = 1) (x : PantsNode n) :
    ∀ l, (fibreTransport τ x l)ᵀ * fibreTransport τ x l = 1
  | 0 => by simp [fibreTransport]
  | l + 1 => orth_mul (hτ _) (orth_fibreTransport hτ x l)

variable {mid : Fin (n + 1)} {P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
  {K : PantsNode n × Fin (m + 1) → Matrix (Fin 3) (Fin 3) ℝ} {F : ProductFace n m}
  {a : PantsNode n × Fin (m + 1) → Matrix (Fin 3) (Fin 3) ℝ}

/-- An edge is framed exactly when the frames in a face agree at its ends. -/
theorem isFramed_iff
    (ha : ∀ e, productBoundaryTwo (1 : Fin 3 → ℤ) mid m e F ≠ 0 →
      (a (edgeHead mid e))ᵀ * a (edgeHead mid e) = 1 ∧ a (edgeHead mid e) * τ e = a (edgeTail e))
    {e : ProductEdge n m} (he : productBoundaryTwo (1 : Fin 3 → ℤ) mid m e F ≠ 0) :
    IsFramed τ mid P K e ↔ a (edgeHead mid e) * K (edgeHead mid e) * edgeTwist P e =
      a (edgeTail e) * K (edgeTail e) := by
  obtain ⟨h1, h2⟩ := ha e he
  rw [IsFramed, ← h2, Matrix.mul_assoc, Matrix.mul_assoc]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  simpa [← Matrix.mul_assoc, h1] using (congrArg ((a (edgeHead mid e))ᵀ * ·) h).symm

/-- **Squares.**  A framed edge of the pants and framed polygon edges at its ends give the framed
edge one level higher, and the polygon edge at one end is framed when the other three are. -/
theorem isFramed_square (hτ : IsEdgeTransport mid τ) (hn : n ≠ 0) (hm : m ≠ 0)
    (hP : ∀ i, (P i)ᵀ * P i = 1) (hmid : mid ≠ 0) (e : PantsEdge n) (k : Fin (m + 1))
    (h : IsFramed τ mid P K (.inl (e, k))) :
    (IsFramed τ mid P K (.inr (pantsTail e, k)) → IsFramed τ mid P K (.inr (pantsHead mid e, k)) →
      IsFramed τ mid P K (.inl (e, k + 1))) ∧
    (IsFramed τ mid P K (.inl (e, k + 1)) →
      (IsFramed τ mid P K (.inr (pantsTail e, k)) ↔
        IsFramed τ mid P K (.inr (pantsHead mid e, k)))) := by
  obtain ⟨a, ha⟩ := hτ.exists_frame (.inr (e, k))
  have hone : (1 : Fin (m + 1)) ≠ 0 := by simp [Fin.ext_iff, Nat.one_mod_eq_zero_iff, hm]
  have hone' : (1 : Fin (n + 1)) ≠ 0 := by simp [Fin.ext_iff, Nat.one_mod_eq_zero_iff, hn]
  have h1 : productBoundaryTwo (1 : Fin 3 → ℤ) mid m (.inl (e, k)) (.inr (e, k)) ≠ 0 := by
    simp [productBoundaryTwo, tensorMatrix, polygonBoundary, hone]
  have h2 : productBoundaryTwo (1 : Fin 3 → ℤ) mid m (.inl (e, k + 1)) (.inr (e, k)) ≠ 0 := by
    simp [productBoundaryTwo, tensorMatrix, polygonBoundary, hone]
  have h3 : productBoundaryTwo (1 : Fin 3 → ℤ) mid m (.inr (pantsTail e, k)) (.inr (e, k)) ≠ 0 := by
    rcases e with ⟨i, j⟩ | i <;>
      simp [productBoundaryTwo, tensorMatrix, pantsEdgeBoundary, pantsTail, hone', Ne.symm hmid]
  have h4 : productBoundaryTwo (1 : Fin 3 → ℤ) mid m (.inr (pantsHead mid e, k)) (.inr (e, k)) ≠
      0 := by
    rcases e with ⟨i, j⟩ | i <;>
      simp [productBoundaryTwo, tensorMatrix, pantsEdgeBoundary, pantsHead, hone', hmid]
  rw [isFramed_iff ha h1] at h
  rw [isFramed_iff ha h2, isFramed_iff ha h3, isFramed_iff ha h4]
  have hQ : edgeTwist P (.inl (e, k + 1) : ProductEdge n m) = edgeTwist P (.inl (e, k)) := by
    rcases e with ⟨i, j⟩ | i <;> rfl
  have hQo : (edgeTwist P (.inl (e, k) : ProductEdge n m))ᵀ *
      edgeTwist P (.inl (e, k) : ProductEdge n m) = 1 := by
    rcases e with ⟨i, j⟩ | i
    · simp only [edgeTwist]
      split_ifs <;> simp [hP]
    · simp [edgeTwist]
  simp only [edgeTail, edgeHead, hQ] at h ⊢
  simp only [show ∀ x, edgeTwist P (.inr x : ProductEdge n m) = 1 from fun _ => rfl,
    Matrix.mul_one]
  refine ⟨fun ht hh => by rw [hh, h, ht], fun he => ⟨fun ht => ?_, fun hh => ?_⟩⟩
  · have := he.trans (ht.trans h.symm)
    simpa [Matrix.mul_assoc, mul_eq_one_comm.1 hQo] using
      congrArg (· * (edgeTwist P (.inl (e, k) : ProductEdge n m))ᵀ) this
  · rw [← he, ← h, hh]

/-- **Frames at the nodes.**  Every edge transport is one of three loops in suitable frames, and
these are conjugate to the transports around the boundary circles. -/
theorem exists_edgeGauge (hτ : IsEdgeTransport mid τ) (hn : n ≠ 0) (hm : m ≠ 0) (hmid : mid ≠ 0)
    (hfib : fibreTransport τ (0, 0) (m + 1) = 1) :
    ∃ (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
      (K : PantsNode n × Fin (m + 1) → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ x, (K x)ᵀ * K x = 1) ∧ (∀ e, IsFramed τ mid P K e) ∧ P 1 * P 0 * P 2 = 1 ∧
        ∀ i, P i = (K ((i, 0), 0))ᵀ * circleTransport τ i * K ((i, 0), 0) := by
  let A := arcTransport τ
  let T := circleTransport τ
  let g1 := (τ (.inl (.inr 1, 0)))ᵀ * (A 0 mid.val * (T 0)ᵀ)
  let g2 := (τ (.inl (.inr 2, 0)))ᵀ * (A 1 mid.val * (T 1)ᵀ * g1)
  let G₀ : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := ![1, g1, g2]
  let G : PantsNode n → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    if x.2 = 0 then G₀ x.1 else A x.1 x.2.val * (T x.1)ᵀ * G₀ x.1
  let K : PantsNode n × Fin (m + 1) → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    fibreTransport τ x.1 x.2.val * G x.1
  let P₀ := (G₀ 0)ᵀ * T 0 * G₀ 0
  let P₁ := (G₀ 1)ᵀ * T 1 * G₀ 1
  let P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := ![P₀, P₁, (P₁ * P₀)ᵀ]
  have hA : ∀ i l, (A i l)ᵀ * A i l = 1 := orth_arcTransport hτ.orth
  have hT : ∀ i, (T i)ᵀ * T i = 1 := fun i => hA i _
  have hg1 : g1ᵀ * g1 = 1 :=
    orth_mul (orth_transpose (hτ.orth _)) (orth_mul (hA _ _) (orth_transpose (hT _)))
  have hG₀ : ∀ i, (G₀ i)ᵀ * G₀ i = 1 := by
    intro i
    fin_cases i
    · show (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1 = 1
      simp
    · exact hg1
    · exact orth_mul (orth_transpose (hτ.orth _))
        (orth_mul (orth_mul (hA _ _) (orth_transpose (hT _))) hg1)
  have hG : ∀ x, (G x)ᵀ * G x = 1 := fun x => by
    simp only [G]
    split_ifs
    exacts [hG₀ _, orth_mul (orth_mul (hA _ _) (orth_transpose (hT _))) (hG₀ _)]
  have hK : ∀ x, (K x)ᵀ * K x = 1 := fun x =>
    orth_mul (orth_fibreTransport hτ.orth _ _) (hG _)
  have hP₀₁ : (P₁ * P₀)ᵀ * (P₁ * P₀) = 1 :=
    orth_mul (orth_mul (orth_mul (orth_transpose (hG₀ _)) (hT _)) (hG₀ _))
      (orth_mul (orth_mul (orth_transpose (hG₀ _)) (hT _)) (hG₀ _))
  have hP : ∀ i, (P i)ᵀ * P i = 1 := by
    intro i
    fin_cases i
    · exact orth_mul (orth_mul (orth_transpose (hG₀ _)) (hT _)) (hG₀ _)
    · exact orth_mul (orth_mul (orth_transpose (hG₀ _)) (hT _)) (hG₀ _)
    · exact orth_transpose hP₀₁
  have hval : ∀ l, l < n + 1 → (Fin.ofNat (n + 1) l).val = l := fun l hl => Nat.mod_eq_of_lt hl
  have hG0 : ∀ x, K (x, 0) = G x := fun x => Matrix.one_mul _
  have hmid1 : 1 ≤ mid.val := Nat.one_le_iff_ne_zero.2 fun h => hmid (Fin.ext h)
  -- arcs
  have harc : ∀ i (j : Fin (n + 1)), j ≠ 0 →
      IsFramed τ mid P K (.inl (.inl (i, j), 0)) := by
    intro i j hj
    simp only [IsFramed, edgeTail, edgeHead, edgeTwist, pantsTail, pantsHead, if_neg hj,
      Matrix.mul_one, hG0]
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hstep : τ (.inl (.inl (i, j), 0)) * A i j.val = A i (j.val + 1) := by
      simp only [A, arcTransport, Fin.ofNat_val_eq_self]
    simp only [G, if_neg hj]
    by_cases hlast : j = Fin.last n
    · subst hlast
      simp only [Fin.last_add_one, if_true, ← Matrix.mul_assoc, hstep]
      rw [show A i ((Fin.last n).val + 1) = T i from rfl, mul_eq_one_comm.1 (hT i), Matrix.one_mul]
    · have h1 : (j + 1).val = j.val + 1 := by rw [Fin.val_add_one, if_neg hlast]
      rw [if_neg fun h => by rw [h] at h1; simp at h1, h1, ← hstep]
      simp only [Matrix.mul_assoc]
  have hfirst : ∀ i, IsFramed τ mid P K (.inl (.inl (i, 0), 0)) ↔
      P i = (G₀ i)ᵀ * T i * G₀ i := by
    intro i
    have hone : (1 : Fin (n + 1)) ≠ 0 := by simp [Fin.ext_iff, Nat.one_mod_eq_zero_iff, hn]
    have hone1 : (1 : Fin (n + 1)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hA1 : A i 1 = τ (.inl (.inl (i, 0), 0)) := by
      simp [A, arcTransport]
    simp only [IsFramed, edgeTail, edgeHead, edgeTwist, pantsTail, pantsHead, hG0, zero_add,
      if_true, G, if_neg hone, hone1]
    rw [← hA1]
    have hu := hA i 1
    constructor
    · intro h
      have h2 := congrArg ((G₀ i)ᵀ * T i * (A i 1)ᵀ * ·) h
      simp only [Matrix.mul_assoc] at h2
      rw [← Matrix.mul_assoc (A i 1)ᵀ, hu, Matrix.one_mul, ← Matrix.mul_assoc (A i 1)ᵀ (A i 1), hu,
        Matrix.one_mul, ← Matrix.mul_assoc (T i) (T i)ᵀ, mul_eq_one_comm.1 (hT i), Matrix.one_mul,
        ← Matrix.mul_assoc (G₀ i)ᵀ (G₀ i), hG₀, Matrix.one_mul] at h2
      rw [← h2, Matrix.mul_assoc]
    · intro h
      rw [h]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (G₀ i) (G₀ i)ᵀ, mul_eq_one_comm.1 (hG₀ i), Matrix.one_mul,
        ← Matrix.mul_assoc (T i)ᵀ, hT, Matrix.one_mul]
  have hseam : ∀ i : Fin 3, i ≠ 0 → IsFramed τ mid P K (.inl (.inr i, 0)) := by
    intro i hi
    simp only [IsFramed, edgeTail, edgeHead, edgeTwist, pantsTail, pantsHead, hG0, Matrix.mul_one,
      G, if_true, if_neg hmid]
    fin_cases i
    · exact absurd rfl hi
    · show τ (.inl (.inr 1, 0)) * g1 = A 0 mid.val * (T 0)ᵀ * 1
      rw [Matrix.mul_one, ← Matrix.mul_assoc, mul_eq_one_comm.1 (hτ.orth _), Matrix.one_mul]
    · show τ (.inl (.inr 2, 0)) * g2 = A 1 mid.val * (T 1)ᵀ * g1
      rw [← Matrix.mul_assoc, mul_eq_one_comm.1 (hτ.orth _), Matrix.one_mul]
  -- the two faces at the level `0`
  have hup : ∀ f e, pantsFaceBoundary (1 : Fin 3 → ℤ) mid e f ≠ 0 →
      productBoundaryTwo (1 : Fin 3 → ℤ) mid m (.inl (e, 0)) (.inl (f, 0)) ≠ 0 := fun f e h => by
    simpa [productBoundaryTwo, tensorMatrix] using h
  have hseam0 : ∀ (f : PantsFace) i, pantsFaceBoundary (1 : Fin 3 → ℤ) mid (.inr i) f ≠ 0 := by
    intro f i
    cases f
    · fin_cases i <;> simp [pantsFaceBoundary, arcSuffix]
    · simp [pantsFaceBoundary]
  -- a function along arcs without holonomy is constant
  have hchain : ∀ (f : PantsFace) (a : PantsNode n × Fin (m + 1) → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ e, productBoundaryTwo (1 : Fin 3 → ℤ) mid m e (.inl (f, 0)) ≠ 0 →
        (a (edgeHead mid e))ᵀ * a (edgeHead mid e) = 1 ∧
          a (edgeHead mid e) * τ e = a (edgeTail e)) →
      ∀ (i : Fin 3) (p d : ℕ), 1 ≤ p → p + d ≤ n + 1 →
        (∀ l (hl : l < n + 1), p ≤ l → l < p + d →
          pantsFaceBoundary (1 : Fin 3 → ℤ) mid (.inl (i, ⟨l, hl⟩)) f ≠ 0) →
        a ((i, Fin.ofNat (n + 1) p), 0) * K ((i, Fin.ofNat (n + 1) p), 0) =
          a ((i, Fin.ofNat (n + 1) (p + d)), 0) * K ((i, Fin.ofNat (n + 1) (p + d)), 0) := by
    intro f a ha i p d hp
    induction d with
    | zero => simp
    | succ d ih =>
      intro hle hl
      rw [ih (by omega) fun l hl' h1 h2 => hl l hl' h1 (by omega)]
      have hlt : p + d < n + 1 := by omega
      have hne : (⟨p + d, hlt⟩ : Fin (n + 1)) ≠ 0 := fun h => by
        have := congrArg Fin.val h
        simp at this
        omega
      have h1 := (isFramed_iff ha (hup f _ (hl _ hlt (by omega) (by omega)))).1 (harc i _ hne)
      have h2 : (⟨p + d, hlt⟩ : Fin (n + 1)) = Fin.ofNat (n + 1) (p + d) :=
        Fin.ext (hval _ hlt).symm
      have h3 : Fin.ofNat (n + 1) (p + d) + 1 = Fin.ofNat (n + 1) (p + (d + 1)) := by
        apply Fin.ext
        simp [Fin.val_add, Nat.add_assoc]
      simp only [edgeTail, edgeHead, edgeTwist, pantsTail, pantsHead] at h1
      rw [if_neg hne, Matrix.mul_one] at h1
      simp only [h2, h3] at h1
      exact h1.symm
  have hofmid : Fin.ofNat (n + 1) mid.val = mid := Fin.ofNat_val_eq_self mid
  have hseam_zero : IsFramed τ mid P K (.inl (.inr 0, 0)) := by
    obtain ⟨a, ha⟩ := hτ.exists_frame (.inl (true, 0))
    have hc : ∀ i, a ((i, mid), 0) * K ((i, mid), 0) = a ((i, 0), 0) * K ((i, 0), 0) := by
      intro i
      have h := hchain true a ha i mid.val (n + 1 - mid.val) hmid1 (by omega)
        fun l hl h1 _ => by
          simp only [pantsFaceBoundary, of_apply]
          rw [if_pos (show mid ≤ ⟨l, hl⟩ from h1)]
          exact one_ne_zero
      rw [hofmid, show mid.val + (n + 1 - mid.val) = n + 1 by omega,
        show Fin.ofNat (n + 1) (n + 1) = 0 from Fin.ext (Nat.mod_self _)] at h
      exact h
    have hs : ∀ i : Fin 3, i ≠ 0 → a ((i - 1, mid), 0) * K ((i - 1, mid), 0) =
        a ((i, 0), 0) * K ((i, 0), 0) := fun i hi => by
      simpa [edgeTail, edgeHead, edgeTwist, pantsTail, pantsHead] using
        (isFramed_iff ha (hup true _ (hseam0 true i))).1 (hseam i hi)
    rw [isFramed_iff ha (hup true _ (hseam0 true 0))]
    simp only [edgeTail, edgeHead, edgeTwist, pantsTail, pantsHead, Matrix.mul_one]
    have h1 := hs 1 (by decide)
    have h2 := hs 2 (by decide)
    rw [show (1 : Fin 3) - 1 = 0 from rfl] at h1
    rw [show (2 : Fin 3) - 1 = 1 from rfl] at h2
    rw [show (0 : Fin 3) - 1 = 2 from rfl, hc 2, ← h2, hc 1, ← h1, hc 0]
  have hfirst₂ : IsFramed τ mid P K (.inl (.inl (2, 0), 0)) := by
    obtain ⟨a, ha⟩ := hτ.exists_frame (.inl (false, 0))
    have hone : Fin.ofNat (n + 1) 1 = 1 := Fin.ext (by simp)
    let c : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun i => a ((i, 1), 0) * K ((i, 1), 0)
    let b : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun i => a ((i, 0), 0) * K ((i, 0), 0)
    have hc : ∀ i, a ((i, mid), 0) * K ((i, mid), 0) = c i := by
      intro i
      have h := hchain false a ha i 1 (mid.val - 1) le_rfl (by omega) fun l hl h1 h2 => by
        have : ¬ mid ≤ (⟨l, hl⟩ : Fin (n + 1)) := by
          rw [Fin.le_def]
          simp only
          omega
        simp only [pantsFaceBoundary, of_apply, if_neg this]
        split_ifs <;> fin_cases i <;> simp [arcPrefix, arcSuffix]
      rw [show 1 + (mid.val - 1) = mid.val by omega, hofmid, hone] at h
      exact h.symm
    have hmem : ∀ i, pantsFaceBoundary (1 : Fin 3 → ℤ) mid (.inl (i, 0)) false ≠ 0 := fun i => by
      simp only [pantsFaceBoundary, of_apply, Fin.le_zero_iff, if_neg hmid, if_true]
      fin_cases i <;> simp [arcPrefix]
    have hmem' : ∀ i, IsFramed τ mid P K (.inl (.inl (i, 0), 0)) ↔ c i * P i = b i := fun i => by
      rw [isFramed_iff ha (hup false _ (hmem i))]
      simp [edgeTail, edgeHead, edgeTwist, pantsTail, pantsHead, c, b]
    have hs : ∀ i : Fin 3, c (i - 1) = b i := fun i => by
      rw [← hc]
      have h : IsFramed τ mid P K (.inl (.inr i, 0)) := by
        rcases eq_or_ne i 0 with rfl | hi
        exacts [hseam_zero, hseam i hi]
      simpa [edgeTail, edgeHead, edgeTwist, pantsTail, pantsHead, b] using
        (isFramed_iff ha (hup false _ (hseam0 false i))).1 h
    have h0 := (hmem' 0).1 ((hfirst 0).2 rfl)
    have h1 := (hmem' 1).1 ((hfirst 1).2 rfl)
    have e0 : c 2 = b 0 := hs 0
    have e1 : c 0 = b 1 := hs 1
    have e2 : c 1 = b 2 := hs 2
    refine (hmem' 2).2 ?_
    have h2 : c 1 * (P₁ * P₀) = c 2 := by
      rw [← Matrix.mul_assoc, show c 1 * P₁ = b 1 from h1, ← e1, show c 0 * P₀ = b 0 from h0, e0]
    show c 2 * (P₁ * P₀)ᵀ = b 2
    rw [← h2, Matrix.mul_assoc, mul_eq_one_comm.1 hP₀₁, Matrix.mul_one, e2]
  -- all edges
  have hzero : ∀ e, IsFramed τ mid P K (.inl (e, 0)) := by
    rintro (⟨i, j⟩ | i)
    · rcases eq_or_ne j 0 with rfl | hj
      · fin_cases i
        exacts [(hfirst 0).2 rfl, (hfirst 1).2 rfl, hfirst₂]
      · exact harc i j hj
    · rcases eq_or_ne i 0 with rfl | hi
      exacts [hseam_zero, hseam i hi]
  have hpoly : ∀ x (k : Fin (m + 1)), k ≠ Fin.last m → IsFramed τ mid P K (.inr (x, k)) := by
    intro x k hk
    have h1 : (k + 1).val = k.val + 1 := by rw [Fin.val_add_one, if_neg hk]
    simp only [IsFramed, edgeTail, edgeHead, edgeTwist, Matrix.mul_one, K, h1, fibreTransport,
      Fin.ofNat_val_eq_self, Matrix.mul_assoc]
  have hedge : ∀ e (k : Fin (m + 1)), IsFramed τ mid P K (.inl (e, k)) := by
    intro e k
    induction k using Fin.induction with
    | zero => exact hzero e
    | succ k ih =>
      rw [← Fin.coeSucc_eq_succ]
      exact (isFramed_square hτ hn hm hP hmid e _ ih).1 (hpoly _ _ (Fin.castSucc_lt_last k).ne)
        (hpoly _ _ (Fin.castSucc_lt_last k).ne)
  have hlast : ∀ e, IsFramed τ mid P K (.inr (pantsTail e, Fin.last m)) ↔
      IsFramed τ mid P K (.inr (pantsHead mid e, Fin.last m)) := fun e =>
    (isFramed_square hτ hn hm hP hmid e _ (hedge e _)).2 (hedge e _)
  have hroot : IsFramed τ mid P K (.inr ((0, 0), Fin.last m)) := by
    simp only [IsFramed, edgeTail, edgeHead, edgeTwist, Matrix.mul_one, K, Fin.last_add_one]
    rw [← Matrix.mul_assoc, show τ (.inr ((0, 0), Fin.last m)) * fibreTransport τ (0, 0)
      (Fin.last m).val = fibreTransport τ (0, 0) (m + 1) by
        simp only [fibreTransport, Fin.val_last]
        rw [show Fin.ofNat (m + 1) m = Fin.last m from Fin.ext (Nat.mod_eq_of_lt m.lt_succ_self)],
      hfib]
    rfl
  have hcircle : ∀ i (j : Fin (n + 1)), IsFramed τ mid P K (.inr ((i, 0), Fin.last m)) →
      IsFramed τ mid P K (.inr ((i, j), Fin.last m)) := by
    intro i j hi
    induction j using Fin.induction with
    | zero => exact hi
    | succ j ih =>
      have h := (hlast (.inl (i, j.castSucc))).1 ih
      rwa [pantsHead, Fin.coeSucc_eq_succ] at h
  have hlast' : ∀ x, IsFramed τ mid P K (.inr (x, Fin.last m)) := by
    have h1 : IsFramed τ mid P K (.inr ((1, 0), Fin.last m)) :=
      (hlast (.inr 1)).2 (hcircle 0 mid hroot)
    have h2 : IsFramed τ mid P K (.inr ((2, 0), Fin.last m)) :=
      (hlast (.inr 2)).2 (hcircle 1 mid h1)
    rintro ⟨i, j⟩
    fin_cases i
    exacts [hcircle _ j hroot, hcircle _ j h1, hcircle _ j h2]
  refine ⟨P, K, hK, ?_, ?_, fun i => ?_⟩
  · rintro (⟨e, k⟩ | ⟨x, k⟩)
    · exact hedge e k
    · rcases eq_or_ne k (Fin.last m) with rfl | hk
      exacts [hlast' x, hpoly x k hk]
  · show P₁ * P₀ * (P₁ * P₀)ᵀ = 1
    exact mul_eq_one_comm.1 hP₀₁
  · rw [hG0, show G (i, 0) = G₀ i from if_pos rfl]
    exact (hfirst i).1 (hzero (.inl (i, 0)))

end Gauge.SeifertTorsion
