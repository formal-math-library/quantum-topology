/-
The exchange of two arrows of a quiver acting on one strand.
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentReflection
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Exchange

/-!
# The exchange of two arrows on one strand

The matrices of the arrows of the doubled quiver act on the first of two strands, each resting at a
vertex, and the strands are braided by the R-matrices of the vertices.  Each arrow has a place at
its source, where a strand enters it, and one at its target, where the strand comes out.  All
relations of `D_q(Mat(Q, d))` say the same: two arrows are exchanged when the strands are braided,
positively or negatively as the order of these places tells, up to a constant for the two matrices
of an arrow between different vertices.

* `FurtherProofs.QuiverAzumaya.braiding`: the braiding of two strands and its inverse.
* `FurtherProofs.QuiverAzumaya.strand`: a matrix between two vertices on the first strand.
* `FurtherProofs.QuiverAzumaya.letter_exchange`: the exchange.
-/

noncomputable section

universe u v

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver
open scoped Kronecker

variable {k : Type*} [CommRing k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B] {V : Type*}
  [DecidableEq V] (d : V → ℕ)

/-- The pairs of basis vectors at two vertices. -/
abbrev Pairs : Type _ := (Σ v, Fin (d v)) × (Σ v, Fin (d v))

variable (B) in
/-- The braiding of the vector representations at two vertices, `R P` for `true`, and its inverse
`P R⁻¹` for `false`. -/
def braidingAt (s : Bool) (v w : V) : Matrix (Fin (d v) × Fin (d w)) (Fin (d w) × Fin (d v)) B :=
  if s then vertexRMatrix q d v w * flipMat B (d v) (d w)
  else flipMat B (d v) (d w) * vertexRMatrix q⁻¹ d w v

variable (B) in
/-- The braiding on the pairs of basis vectors at all the vertices, and its inverse. -/
def braiding (s : Bool) : Matrix (Pairs d) (Pairs d) B := Matrix.of fun x y =>
  if h : y.1.1 = x.2.1 ∧ y.2.1 = x.1.1 then
    braidingAt q B d s x.1.1 x.2.1 (x.1.2, x.2.2)
      (Fin.cast (congrArg d h.1) y.1.2, Fin.cast (congrArg d h.2) y.2.2)
  else 0

variable {d} in
/-- A matrix between two vertices, acting on the first of two strands. -/
def strand {r c : V} (P : Matrix (Fin (d r)) (Fin (d c)) B) : Matrix (Pairs d) (Pairs d) B :=
  Matrix.of fun x y =>
    if h : x.1.1 = r ∧ y.1.1 = c ∧ x.2 = y.2 then
      P (Fin.cast (congrArg d h.1) x.1.2) (Fin.cast (congrArg d h.2.1) y.1.2)
    else 0

variable (B) in
/-- The rows at two vertices. -/
def pairRows (v w : V) : Matrix (Fin (d v) × Fin (d w)) (Pairs d) B :=
  Matrix.of fun x y => if y = (⟨v, x.1⟩, ⟨w, x.2⟩) then 1 else 0

variable {d}

/-- The rows of a matrix at two vertices. -/
theorem pairRows_mul_apply [Fintype V] {v w : V} (M : Matrix (Pairs d) (Pairs d) B)
    (x : Fin (d v) × Fin (d w)) (y : Pairs d) :
    (pairRows B d v w * M) x y = M (⟨v, x.1⟩, ⟨w, x.2⟩) y := by
  simp [Matrix.mul_apply, pairRows]

/-- Matrices on pairs are equal if their rows at any two vertices are. -/
theorem ext_pairRows [Fintype V] {M N : Matrix (Pairs d) (Pairs d) B}
    (h : ∀ v w, pairRows B d v w * M = pairRows B d v w * N) : M = N := by
  ext ⟨⟨v, i⟩, w, j⟩ y
  simpa only [pairRows_mul_apply] using congrFun (congrFun (h v w) (i, j)) y

/-- The columns of `M * pairRows B d v w` at `v` and `w` are those of `M`. -/
theorem mul_pairRows_apply {ι : Type*} {v w : V}
    (M : Matrix ι (Fin (d v) × Fin (d w)) B) (x : ι) (y : Fin (d v) × Fin (d w)) :
    (M * pairRows B d v w) x (⟨v, y.1⟩, ⟨w, y.2⟩) = M x y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · simp [pairRows]
  · intro z _ h
    rw [pairRows, Matrix.of_apply, if_neg, mul_zero]
    exact fun e => h (by simpa [Prod.ext_iff, eq_comm] using e)
  · simp

/-- The columns of `M * pairRows B d v w` at other vertices are zero. -/
theorem mul_pairRows_ne {ι : Type*} {v w : V} (M : Matrix ι (Fin (d v) × Fin (d w)) B) (x : ι)
    {y : Pairs d} (h : ¬(y.1.1 = v ∧ y.2.1 = w)) : (M * pairRows B d v w) x y = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [pairRows, Matrix.of_apply, if_neg, mul_zero]
  rintro rfl
  exact h ⟨rfl, rfl⟩

/-- The braiding in its rows at two vertices. -/
theorem pairRows_mul_braiding [Fintype V] (s : Bool) (v w : V) :
    pairRows B d v w * braiding q B d s = braidingAt q B d s v w * pairRows B d w v := by
  ext x ⟨⟨a, i⟩, b, j⟩
  rw [pairRows_mul_apply]
  by_cases h : a = w ∧ b = v
  · obtain ⟨rfl, rfl⟩ := h
    exact (dif_pos ⟨rfl, rfl⟩).trans (mul_pairRows_apply _ x (i, j)).symm
  · exact (dif_neg h).trans (mul_pairRows_ne _ x h).symm

/-- A matrix on the first strand in its rows at its first vertex. -/
theorem pairRows_mul_strand [Fintype V] {r c : V} (P : Matrix (Fin (d r)) (Fin (d c)) B) (w : V) :
    pairRows B d r w * strand P = legOne P (d w) * pairRows B d c w := by
  ext x ⟨⟨a, i⟩, b, j⟩
  rw [pairRows_mul_apply]
  by_cases h : a = c ∧ b = w
  · obtain ⟨rfl, rfl⟩ := h
    refine Eq.trans ?_ ((mul_pairRows_apply _ x (i, j)).trans (kronecker_one_apply P x (i, j))).symm
    by_cases hj : x.2 = j
    · rw [if_pos hj]
      exact dif_pos ⟨rfl, rfl, congrArg (Sigma.mk b) hj⟩
    · rw [if_neg hj]
      exact dif_neg fun e => hj (sigma_mk_injective (β := fun v => Fin (d v)) e.2.2)
  · refine (dif_neg fun e => h ⟨e.2.1, ?_⟩).trans (mul_pairRows_ne _ x h).symm
    exact (congrArg Sigma.fst e.2.2).symm

/-- A matrix on the first strand in its rows at other vertices. -/
theorem pairRows_mul_strand_ne [Fintype V] {v r c : V} (h : v ≠ r)
    (P : Matrix (Fin (d r)) (Fin (d c)) B) (w : V) : pairRows B d v w * strand P = 0 := by
  ext x y
  rw [pairRows_mul_apply]
  exact dif_neg fun e => h e.1

section Exchange

variable [Fintype V] {r c r' c' : V} (P : Matrix (Fin (d r)) (Fin (d c)) B)
  (P' : Matrix (Fin (d r')) (Fin (d c')) B) (s t : Bool)

theorem pairRows_braiding_assoc (v w : V) (Z : Matrix (Pairs d) (Pairs d) B) :
    pairRows B d v w * (braiding q B d s * Z) =
      braidingAt q B d s v w * (pairRows B d w v * Z) := by
  rw [← Matrix.mul_assoc, pairRows_mul_braiding, Matrix.mul_assoc]

theorem pairRows_strand_assoc (w : V) (Z : Matrix (Pairs d) (Pairs d) B) :
    pairRows B d r w * (strand P * Z) = legOne P (d w) * (pairRows B d c w * Z) := by
  rw [← Matrix.mul_assoc, pairRows_mul_strand, Matrix.mul_assoc]

theorem pairRows_strand_assoc_ne {v : V} (h : v ≠ r) (w : V) (Z : Matrix (Pairs d) (Pairs d) B) :
    pairRows B d v w * (strand P * Z) = 0 := by
  rw [← Matrix.mul_assoc, pairRows_mul_strand_ne h, Matrix.zero_mul]

/-- The exchange of two matrices on the first strand, from the exchange at their vertices. -/
theorem exchange_of_braidingAt {s₁ s₂ s₃ s₄ : Bool} {K : Matrix (Pairs d) (Pairs d) B}
    (hK : ∀ v w, ¬(v = r ∧ w = r') → pairRows B d v w * K = 0)
    (h : legOne P (d r') * (braidingAt q B d s₁ c r' * (legOne P' (d c) *
        (braidingAt q B d s₂ c' c * pairRows B d c c'))) =
      braidingAt q B d s₃ r r' * (legOne P' (d r) * (braidingAt q B d s₄ c' r *
        (legOne P (d c') * pairRows B d c c'))) + pairRows B d r r' * K) :
    strand P * (braiding q B d s₁ * (strand P' * braiding q B d s₂)) =
      braiding q B d s₃ * (strand P' * (braiding q B d s₄ * strand P)) + K := by
  refine ext_pairRows fun v w => ?_
  rw [Matrix.mul_add]
  rcases ne_or_eq v r with hv | rfl
  · rw [pairRows_strand_assoc_ne P hv, pairRows_braiding_assoc, hK _ _ fun e => hv e.1, add_zero]
    rcases ne_or_eq w r' with hw | rfl
    · rw [pairRows_strand_assoc_ne P' hw, Matrix.mul_zero]
    · rw [pairRows_strand_assoc, pairRows_braiding_assoc, pairRows_mul_strand_ne hv]
      simp only [Matrix.mul_zero]
  · rw [pairRows_strand_assoc, pairRows_braiding_assoc, pairRows_braiding_assoc]
    rcases ne_or_eq w r' with hw | rfl
    · rw [pairRows_strand_assoc_ne P' hw, pairRows_strand_assoc_ne P' hw, hK _ _ fun e => hw e.2]
      simp only [Matrix.mul_zero, add_zero]
    · rw [pairRows_strand_assoc, pairRows_strand_assoc, pairRows_braiding_assoc,
        pairRows_mul_braiding, pairRows_mul_strand, h]

end Exchange

section Inverse

theorem flipMat_mul_flipMat (m n : ℕ) : flipMat B m n * flipMat B n m = 1 := by
  ext x y
  simp [Matrix.mul_apply, flipMat, Fintype.sum_prod_type, Matrix.one_apply, Prod.ext_iff, ite_and]

theorem braidingAt_mul_not (s : Bool) (v w : V) :
    braidingAt q B d s v w * braidingAt q B d (!s) w v = 1 := by
  cases s
  · change flipMat B (d v) (d w) * vertexRMatrix q⁻¹ d w v *
      (vertexRMatrix q d w v * flipMat B (d w) (d v)) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (vertexRMatrix q⁻¹ d w v), vertexRMatrix_inv_mul,
      Matrix.one_mul, flipMat_mul_flipMat]
  · change vertexRMatrix q d v w * flipMat B (d v) (d w) *
      (flipMat B (d w) (d v) * vertexRMatrix q⁻¹ d v w) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (flipMat B (d v) (d w)), flipMat_mul_flipMat,
      Matrix.one_mul, vertexRMatrix_mul_inv]

theorem braiding_mul_not [Fintype V] (s : Bool) : braiding q B d s * braiding q B d (!s) = 1 :=
  ext_pairRows fun v w => by
    rw [pairRows_braiding_assoc, pairRows_mul_braiding, ← Matrix.mul_assoc, braidingAt_mul_not,
      Matrix.one_mul, Matrix.mul_one]

/-- The signs do not matter at two different vertices. -/
theorem braidingAt_ne {v w : V} (h : v ≠ w) (s : Bool) :
    braidingAt q B d s v w = flipMat B (d v) (d w) := by
  cases s
  · exact (congrArg _ (vertexRMatrix_ne _ _ h.symm)).trans (Matrix.mul_one _)
  · exact (congrArg (· * _) (vertexRMatrix_ne _ _ h)).trans (Matrix.one_mul _)

theorem braidingAt_self_sub (v : V) : braidingAt q B d true v v - braidingAt q B d false v v =
    ((q : k) - ((q⁻¹ : kˣ) : k)) • (1 : Matrix _ _ B) := by
  change vertexRMatrix q d v v * flipMat B (d v) (d v) -
    flipMat B (d v) (d v) * vertexRMatrix q⁻¹ d v v = _
  rw [vertexRMatrix_self, vertexRMatrix_self]
  have h := congrArg (· * flipMat B (d v) (d v))
    (FurtherTheory.QuiverAzumaya.rMat_sub_rMat21 q (B := B) (n := d v))
  simpa only [Matrix.sub_mul, rMat21_eq_flip_conj, Matrix.mul_assoc, flipMat_mul_self,
    Matrix.mul_one, Matrix.smul_mul] using h

variable (B d) in
/-- The projection to the pairs of basis vectors at one vertex. -/
def sameVertex : Matrix (Pairs d) (Pairs d) B :=
  Matrix.of fun x y => if x = y ∧ x.1.1 = x.2.1 then 1 else 0

theorem pairRows_mul_sameVertex [Fintype V] (v w : V) :
    pairRows B d v w * sameVertex B d = if v = w then pairRows B d v w else 0 := by
  ext x y
  rw [pairRows_mul_apply]
  by_cases h : v = w
  · subst h
    rw [if_pos rfl]
    exact if_congr ⟨fun e => e.1.symm, fun e => ⟨e.symm, rfl⟩⟩ rfl rfl
  · rw [if_neg h]
    exact if_neg fun e => h e.2

/-- The quadratic relation of the braiding. -/
theorem braiding_sub [Fintype V] : braiding q B d true - braiding q B d false =
    ((q : k) - ((q⁻¹ : kˣ) : k)) • sameVertex B d := by
  refine ext_pairRows fun v w => ?_
  rw [Matrix.mul_sub, pairRows_mul_braiding, pairRows_mul_braiding, Matrix.mul_smul,
    pairRows_mul_sameVertex, ← Matrix.sub_mul]
  rcases ne_or_eq v w with h | rfl
  · rw [braidingAt_ne q h, braidingAt_ne q h, sub_self, Matrix.zero_mul, if_neg h, smul_zero]
  · rw [braidingAt_self_sub, Matrix.smul_mul, Matrix.one_mul, if_pos rfl]

end Inverse

section Relations

theorem legOne_flipMat_assoc {n m m' : ℕ} {ι : Type*} (T : Matrix (Fin m') (Fin m) B)
    (Z : Matrix (Fin m × Fin n) ι B) :
    flipMat B n m' * (legOne T n * Z) = legTwo n T * (flipMat B n m * Z) := by
  rw [← Matrix.mul_assoc, ← legTwo_mul_flipMat, Matrix.mul_assoc]

theorem flipMat_flipMat_assoc {m n : ℕ} {ι : Type*} (Z : Matrix (Fin m × Fin n) ι B) :
    flipMat B m n * (flipMat B n m * Z) = Z := by
  rw [← Matrix.mul_assoc, flipMat_mul_flipMat, Matrix.one_mul]

/-- Two arrows of a braided tensor product, the smaller one first. -/
theorem braid_exchange {r c r' c' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' : Matrix (Fin (d r')) (Fin (d c')) B} (h : IsBraidPair q d P P') :
    legOne P (d r') * (braidingAt q B d true c r' *
        (legOne P' (d c) * braidingAt q B d false c' c)) =
      braidingAt q B d true r r' * (legOne P' (d r) *
        (braidingAt q B d false c' r * legOne P (d c'))) := by
  simp only [IsBraidPair, Matrix.mul_assoc] at h
  simp only [braidingAt, if_true, Bool.false_eq_true, if_false, Matrix.mul_assoc,
    legOne_flipMat_assoc, flipMat_flipMat_assoc, h]

/-- The matrix of an arrow between different vertices with itself. -/
theorem edge_exchange_self {r c : V} (hrc : r ≠ c) {X : Matrix (Fin (d r)) (Fin (d c)) B}
    (h : rMat q (d r) * legTwo (d r) X * legOne X (d c) =
      legOne X (d r) * legTwo (d c) X * rMat21 q (d c)) (s t : Bool) :
    legOne X (d r) * (braidingAt q B d s c r * (legOne X (d c) * braidingAt q B d true c c)) =
      braidingAt q B d true r r * (legOne X (d r) *
        (braidingAt q B d t c r * legOne X (d c))) := by
  rw [braidingAt_ne q hrc.symm, braidingAt_ne q hrc.symm]
  simp only [braidingAt, if_true, vertexRMatrix_self, Matrix.mul_assoc]
  simp only [rMat21_eq_flip_conj, Matrix.mul_assoc] at h
  rw [legOne_flipMat_assoc, legOne_flipMat_assoc, flipMat_flipMat_assoc, h]

/-- The two matrices of an arrow between different vertices. -/
theorem edge_exchange {r c : V} (hrc : r ≠ c) {X : Matrix (Fin (d r)) (Fin (d c)) B}
    {D : Matrix (Fin (d c)) (Fin (d r)) B} (h : IsEdgePair q X D) (s t : Bool) :
    legOne D (d r) * (braidingAt q B d false r r * (legOne X (d r) * braidingAt q B d s c r)) =
      braidingAt q B d t c r * (legOne X (d c) * (braidingAt q B d true c c * legOne D (d c))) +
        flipMat B (d c) (d r) := by
  rw [braidingAt_ne q hrc.symm, braidingAt_ne q hrc.symm]
  have e := congrArg (fun Z => flipMat B (d c) (d r) * (Z * flipMat B (d c) (d r))) h.dx
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, flipMat_mul_flipMat, Matrix.mul_one,
    legTwo_mul_flipMat] at e
  simp only [braidingAt, if_true, Bool.false_eq_true, if_false, vertexRMatrix_self,
    Matrix.mul_assoc]
  rw [← e, ← Matrix.mul_assoc (legOne D (d r)), legOne_mul_flipMat, Matrix.mul_assoc]

/-- The two matrices of an arrow between different vertices, the other way round. -/
theorem edge_exchange' {r c : V} (hrc : r ≠ c) {X : Matrix (Fin (d r)) (Fin (d c)) B}
    {D : Matrix (Fin (d c)) (Fin (d r)) B} (h : IsEdgePair q X D) (s t : Bool) :
    legOne X (d c) * (braidingAt q B d true c c * (legOne D (d c) * braidingAt q B d s r c)) =
      braidingAt q B d t r c * (legOne D (d r) * (braidingAt q B d false r r * legOne X (d r))) -
        flipMat B (d r) (d c) := by
  have e := congrArg (fun Z => flipMat B (d r) (d c) * (Z * flipMat B (d r) (d c)))
    (edge_exchange q hrc h s t)
  rw [braidingAt_ne q hrc.symm, braidingAt_ne q hrc.symm] at e
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, flipMat_mul_flipMat, Matrix.mul_one,
    flipMat_flipMat_assoc] at e
  rw [braidingAt_ne q hrc, braidingAt_ne q hrc, e, add_sub_cancel_right]

/-- A matrix of a loop with itself. -/
theorem loop_exchange_self {v : V} {A : Matrix (Fin (d v)) (Fin (d v)) B}
    (h : rMat21 q (d v) * legOne A (d v) * rMat q (d v) * legTwo (d v) A =
      legTwo (d v) A * rMat21 q (d v) * legOne A (d v) * rMat q (d v)) :
    legOne A (d v) * (braidingAt q B d true v v * (legOne A (d v) * braidingAt q B d true v v)) =
      braidingAt q B d true v v * (legOne A (d v) *
        (braidingAt q B d true v v * legOne A (d v))) := by
  have e := congrArg (fun Z => flipMat B (d v) (d v) * (Z * flipMat B (d v) (d v))) h
  simp only [rMat21_eq_flip_conj, legTwo_eq_flip_conj, Matrix.mul_assoc, flipMat_mul_cancel,
    flipMat_mul_self, Matrix.mul_one] at e
  simp only [braidingAt, if_true, vertexRMatrix_self, Matrix.mul_assoc, e]

/-- The two matrices of a loop. -/
theorem loop_exchange {v : V} {A D : Matrix (Fin (d v)) (Fin (d v)) B} (h : IsLoopPair q A D) :
    legOne A (d v) * (braidingAt q B d true v v * (legOne D (d v) * braidingAt q B d false v v)) =
      braidingAt q B d true v v * (legOne D (d v) *
        (braidingAt q B d true v v * legOne A (d v))) := by
  have e := congrArg (fun Z => flipMat B (d v) (d v) * (Z * flipMat B (d v) (d v))) h.da
  simp only [rMat21_eq_flip_conj, legTwo_eq_flip_conj, Matrix.mul_assoc, flipMat_mul_cancel,
    flipMat_mul_self, Matrix.mul_one] at e
  simp only [braidingAt, if_true, Bool.false_eq_true, if_false, vertexRMatrix_self,
    Matrix.mul_assoc, e]

end Relations

section Strands

variable [Fintype V]

variable (B d) in
/-- The flip on the pairs of basis vectors at `v` and `w`, in this order, and zero on others. -/
def flipAt (v w : V) : Matrix (Pairs d) (Pairs d) B :=
  Matrix.of fun x y => if x.1.1 = v ∧ x.2.1 = w ∧ y = x.swap then 1 else 0

theorem pairRows_mul_flipAt (v w : V) :
    pairRows B d v w * flipAt B d v w = flipMat B (d v) (d w) * pairRows B d w v := by
  ext x ⟨⟨a, i⟩, b, j⟩
  rw [pairRows_mul_apply]
  by_cases h : a = w ∧ b = v
  · obtain ⟨rfl, rfl⟩ := h
    refine Eq.trans ?_ (mul_pairRows_apply _ x (i, j)).symm
    refine if_congr ?_ rfl rfl
    simp [Prod.ext_iff, eq_comm, and_comm]
  · refine (if_neg fun e => h ?_).trans (mul_pairRows_ne _ x h).symm
    exact ⟨congrArg (fun z => z.1.1) e.2.2, congrArg (fun z => z.2.1) e.2.2⟩

theorem pairRows_mul_flipAt_ne {v w v' w' : V} (h : ¬(v' = v ∧ w' = w)) :
    pairRows B d v' w' * flipAt B d v w = 0 := by
  ext x y
  rw [pairRows_mul_apply]
  exact if_neg fun e => h ⟨e.1, e.2.1⟩

/-- The exchange of two strands from that in the other order. -/
theorem exchange_symm {A A' : Matrix (Pairs d) (Pairs d) B} {s₁ s₂ s₃ s₄ : Bool}
    (h : A * (braiding q B d s₁ * (A' * braiding q B d s₂)) =
      braiding q B d s₃ * (A' * (braiding q B d s₄ * A))) :
    A' * (braiding q B d s₄ * (A * braiding q B d (!s₂))) =
      braiding q B d (!s₃) * (A * (braiding q B d s₁ * A')) := by
  have e := congrArg (fun Z => braiding q B d (!s₃) * (Z * braiding q B d (!s₂))) h
  have e' := braiding_mul_not q (B := B) (d := d) (!s₃)
  rw [Bool.not_not] at e'
  simp only [Matrix.mul_assoc, braiding_mul_not, Matrix.mul_one] at e
  rw [e, ← Matrix.mul_assoc _ (braiding q B d s₃), e', Matrix.one_mul]

variable {q}

/-- Two arrows of a braided tensor product, the smaller one first, on one strand. -/
theorem strand_exchange_braid {r c r' c' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' : Matrix (Fin (d r')) (Fin (d c')) B} (h : IsBraidPair q d P P') :
    strand P * (braiding q B d true * (strand P' * braiding q B d false)) =
      braiding q B d true * (strand P' * (braiding q B d false * strand P)) := by
  refine (exchange_of_braidingAt q P P' (K := 0) (fun _ _ _ => Matrix.mul_zero _) ?_).trans
    (add_zero _)
  have := congrArg (· * pairRows B d c c') (braid_exchange q h)
  simpa only [Matrix.mul_zero, add_zero, Matrix.mul_assoc] using this

/-- The matrix of an arrow between different vertices with itself, on one strand. -/
theorem strand_exchange_edge_self {r c : V} (hrc : r ≠ c) {X : Matrix (Fin (d r)) (Fin (d c)) B}
    (h : rMat q (d r) * legTwo (d r) X * legOne X (d c) =
      legOne X (d r) * legTwo (d c) X * rMat21 q (d c)) (s t : Bool) :
    strand X * (braiding q B d s * (strand X * braiding q B d true)) =
      braiding q B d true * (strand X * (braiding q B d t * strand X)) := by
  refine (exchange_of_braidingAt q X X (K := 0) (fun _ _ _ => Matrix.mul_zero _) ?_).trans
    (add_zero _)
  have := congrArg (· * pairRows B d c c) (edge_exchange_self q hrc h s t)
  simpa only [Matrix.mul_zero, add_zero, Matrix.mul_assoc] using this

/-- The two matrices of an arrow between different vertices, on one strand. -/
theorem strand_exchange_edge {r c : V} (hrc : r ≠ c) {X : Matrix (Fin (d r)) (Fin (d c)) B}
    {D : Matrix (Fin (d c)) (Fin (d r)) B} (h : IsEdgePair q X D) (s t : Bool) :
    strand D * (braiding q B d false * (strand X * braiding q B d s)) =
      braiding q B d t * (strand X * (braiding q B d true * strand D)) + flipAt B d c r := by
  refine exchange_of_braidingAt q D X (fun _ _ => pairRows_mul_flipAt_ne) ?_
  have := congrArg (· * pairRows B d r c) (edge_exchange q hrc h s t)
  simpa only [pairRows_mul_flipAt, Matrix.add_mul, Matrix.mul_assoc] using this

/-- The two matrices of an arrow between different vertices the other way round, on one strand. -/
theorem strand_exchange_edge' {r c : V} (hrc : r ≠ c) {X : Matrix (Fin (d r)) (Fin (d c)) B}
    {D : Matrix (Fin (d c)) (Fin (d r)) B} (h : IsEdgePair q X D) (s t : Bool) :
    strand X * (braiding q B d true * (strand D * braiding q B d s)) =
      braiding q B d t * (strand D * (braiding q B d false * strand X)) + -flipAt B d r c := by
  refine exchange_of_braidingAt q X D
    (fun _ _ h => (Matrix.mul_neg _ _).trans (by rw [pairRows_mul_flipAt_ne h, neg_zero])) ?_
  have := congrArg (· * pairRows B d c r) (edge_exchange' q hrc h s t)
  simpa only [pairRows_mul_flipAt, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg,
    Matrix.mul_assoc] using this

/-- A matrix of a loop with itself, on one strand. -/
theorem strand_exchange_loop_self {v : V} {A : Matrix (Fin (d v)) (Fin (d v)) B}
    (h : rMat21 q (d v) * legOne A (d v) * rMat q (d v) * legTwo (d v) A =
      legTwo (d v) A * rMat21 q (d v) * legOne A (d v) * rMat q (d v)) :
    strand A * (braiding q B d true * (strand A * braiding q B d true)) =
      braiding q B d true * (strand A * (braiding q B d true * strand A)) := by
  refine (exchange_of_braidingAt q A A (K := 0) (fun _ _ _ => Matrix.mul_zero _) ?_).trans
    (add_zero _)
  have := congrArg (· * pairRows B d v v) (loop_exchange_self q h)
  simpa only [Matrix.mul_zero, add_zero, Matrix.mul_assoc] using this

/-- The two matrices of a loop, on one strand. -/
theorem strand_exchange_loop {v : V} {A D : Matrix (Fin (d v)) (Fin (d v)) B}
    (h : IsLoopPair q A D) :
    strand A * (braiding q B d true * (strand D * braiding q B d false)) =
      braiding q B d true * (strand D * (braiding q B d true * strand A)) := by
  refine (exchange_of_braidingAt q A D (K := 0) (fun _ _ _ => Matrix.mul_zero _) ?_).trans
    (add_zero _)
  have := congrArg (· * pairRows B d v v) (loop_exchange q h)
  simpa only [Matrix.mul_zero, add_zero, Matrix.mul_assoc] using this

/-- The matrices of a loop, on one strand. -/
theorem strand_exchange_of_eq {r c : V} (hrc : r = c) {A : Matrix (Fin (d r)) (Fin (d c)) B}
    {D : Matrix (Fin (d c)) (Fin (d r)) B}
    (h : IsLoopPair q (A.submatrix id (Fin.cast (congrArg d hrc)))
      (D.submatrix (Fin.cast (congrArg d hrc)) id)) :
    (strand A * (braiding q B d true * (strand A * braiding q B d true)) =
      braiding q B d true * (strand A * (braiding q B d true * strand A))) ∧
    (strand D * (braiding q B d true * (strand D * braiding q B d true)) =
      braiding q B d true * (strand D * (braiding q B d true * strand D))) ∧
    strand A * (braiding q B d true * (strand D * braiding q B d false)) =
      braiding q B d true * (strand D * (braiding q B d true * strand A)) := by
  subst hrc
  exact ⟨strand_exchange_loop_self h.aa, strand_exchange_loop_self h.dd, strand_exchange_loop h⟩

end Strands

section Quiver

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₀] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} {q} {G : Q.MatrixFamily d B}

/-- The place at its source of an arrow of the doubled quiver. -/
def outPoint : Q.I₁ ⊕ Q.I₁ → Q.I₁ ×ₗ ℕ
  | .inl e => toLex (e, if Q.s e = Q.t e then 2 else 0)
  | .inr e => toLex (e, 3)

/-- The place at its target of an arrow of the doubled quiver. -/
def inPoint : Q.I₁ ⊕ Q.I₁ → Q.I₁ ×ₗ ℕ
  | .inl e => toLex (e, if Q.s e = Q.t e then 0 else 1)
  | .inr e => toLex (e, if Q.s e = Q.t e then 1 else 2)

/-- The sign of the constant term in the exchange of two arrows of the doubled quiver. -/
def contractionSign : Q.I₁ ⊕ Q.I₁ → Q.I₁ ⊕ Q.I₁ → ℤ
  | .inr e, .inl f => if e = f ∧ Q.s e ≠ Q.t e then 1 else 0
  | .inl e, .inr f => if e = f ∧ Q.s e ≠ Q.t e then -1 else 0
  | _, _ => 0

variable (q) in
/-- The braiding or its inverse, as `a ≤ b` or not. -/
def crossing (B : Type*) [Ring B] [Algebra k B] (d : Q.I₀ → ℕ) (a b : Q.I₁ ×ₗ ℕ) :
    Matrix (Pairs d) (Pairs d) B := braiding q B d (decide (a ≤ b))

omit [Fintype Q.I₀] in
theorem crossing_of_le {a b : Q.I₁ ×ₗ ℕ} (h : a ≤ b) :
    crossing q B d a b = braiding q B d true := congrArg _ (decide_eq_true h)

omit [Fintype Q.I₀] in
theorem crossing_of_lt {a b : Q.I₁ ×ₗ ℕ} (h : b < a) :
    crossing q B d a b = braiding q B d false := congrArg _ (decide_eq_false h.not_ge)

/-- The exchange of a smaller with a greater arrow. -/
theorem letter_exchange_of_lt (h : IsQuiverFamily q G) {x y : Q.I₁ ⊕ Q.I₁}
    (hxy : Sum.elim id id x < Sum.elim id id y) :
    strand (G x) * (crossing q B d (inPoint x) (outPoint y) *
        (strand (G y) * crossing q B d (inPoint y) (inPoint x))) =
      crossing q B d (outPoint x) (outPoint y) * (strand (G y) *
        (crossing q B d (inPoint y) (outPoint x) * strand (G x))) := by
  have h₁ : inPoint x < outPoint y := by
    rcases x with e | e <;> rcases y with f | f <;> exact Prod.Lex.toLex_lt_toLex.2 (.inl hxy)
  have h₂ : inPoint x < inPoint y := by
    rcases x with e | e <;> rcases y with f | f <;> exact Prod.Lex.toLex_lt_toLex.2 (.inl hxy)
  have h₃ : outPoint x < outPoint y := by
    rcases x with e | e <;> rcases y with f | f <;> exact Prod.Lex.toLex_lt_toLex.2 (.inl hxy)
  have h₄ : outPoint x < inPoint y := by
    rcases x with e | e <;> rcases y with f | f <;> exact Prod.Lex.toLex_lt_toLex.2 (.inl hxy)
  rw [crossing_of_le h₁.le, crossing_of_lt h₂, crossing_of_le h₃.le, crossing_of_lt h₄]
  exact strand_exchange_braid (h.braid x y hxy)

/-- The exchange of two arrows of the doubled quiver in the other order. -/
theorem letter_exchange_symm {x y : Q.I₁ ⊕ Q.I₁} (hin : inPoint x ≠ inPoint y)
    (hout : outPoint x ≠ outPoint y)
    (h : strand (G x) * (crossing q B d (inPoint x) (outPoint y) *
        (strand (G y) * crossing q B d (inPoint y) (inPoint x))) =
      crossing q B d (outPoint x) (outPoint y) * (strand (G y) *
        (crossing q B d (inPoint y) (outPoint x) * strand (G x)))) :
    strand (G y) * (crossing q B d (inPoint y) (outPoint x) *
        (strand (G x) * crossing q B d (inPoint x) (inPoint y))) =
      crossing q B d (outPoint y) (outPoint x) * (strand (G x) *
        (crossing q B d (inPoint x) (outPoint y) * strand (G y))) := by
  have key {a b : Q.I₁ ×ₗ ℕ} (hab : a ≠ b) : decide (a ≤ b) = !decide (b ≤ a) := by
    rcases hab.lt_or_gt with h | h
    · rw [decide_eq_true h.le, decide_eq_false h.not_ge, Bool.not_false]
    · rw [decide_eq_false h.not_ge, decide_eq_true h.le, Bool.not_true]
  have e := exchange_symm q h
  rw [← key hin, ← key hout.symm] at e
  exact e

omit [Fintype Q.I₀] in
theorem crossing_toLex (e : Q.I₁) (m n : ℕ) :
    crossing q B d (toLex (e, m)) (toLex (e, n)) = braiding q B d (decide (m ≤ n)) := by
  simp [crossing, Prod.Lex.toLex_le_toLex]

omit [Fintype Q.I₀] in
/-- There is a constant term only for the two matrices of an arrow between different vertices. -/
theorem contractionSign_eq_zero {x y : Q.I₁ ⊕ Q.I₁}
    (h : Sum.elim id id x = Sum.elim id id y → Q.s (Sum.elim id id x) = Q.t (Sum.elim id id x)) :
    contractionSign x y = 0 := by
  rcases x with e | e <;> rcases y with f | f
  exacts [rfl, if_neg fun h' => h'.2 (h h'.1), if_neg fun h' => h'.2 (h h'.1), rfl]

/-- The exchange of the two matrices of a loop with each other and themselves. -/
theorem letter_exchange_loop (h : IsQuiverFamily q G) {e : Q.I₁} (he : Q.s e = Q.t e)
    {x y : Q.I₁ ⊕ Q.I₁} (hx : Sum.elim id id x = e) (hy : Sum.elim id id y = e) :
    strand (G x) * (crossing q B d (inPoint x) (outPoint y) *
        (strand (G y) * crossing q B d (inPoint y) (inPoint x))) =
      crossing q B d (outPoint x) (outPoint y) * (strand (G y) *
        (crossing q B d (inPoint y) (outPoint x) * strand (G x))) := by
  obtain ⟨haa, hdd, had⟩ := strand_exchange_of_eq (q := q) he (h.loop e he)
  rcases x with x | x <;> rcases y with y | y <;> obtain rfl : x = e := hx <;>
    obtain rfl : y = x := hy
  · simpa [inPoint, outPoint, he, crossing_toLex] using haa
  · simpa [inPoint, outPoint, he, crossing_toLex] using had
  · simpa [inPoint, outPoint, he, crossing_toLex] using exchange_symm q had
  · simpa [inPoint, outPoint, he, crossing_toLex] using hdd

/-- The exchange of the two matrices of an arrow between different vertices. -/
theorem letter_exchange_edge (h : IsQuiverFamily q G) {e : Q.I₁} (he : Q.s e ≠ Q.t e)
    {x y : Q.I₁ ⊕ Q.I₁} (hx : Sum.elim id id x = e) (hy : Sum.elim id id y = e) :
    strand (G x) * (crossing q B d (inPoint x) (outPoint y) *
        (strand (G y) * crossing q B d (inPoint y) (inPoint x))) =
      crossing q B d (outPoint x) (outPoint y) * (strand (G y) *
        (crossing q B d (inPoint y) (outPoint x) * strand (G x))) +
          contractionSign x y • flipAt B d (Q.doubledSource x) (Q.doubledSource y) := by
  rcases x with x | x <;> rcases y with y | y <;> obtain rfl : x = e := hx <;>
    obtain rfl : y = x := hy
  · simpa [inPoint, outPoint, he, crossing_toLex, contractionSign] using
      strand_exchange_edge_self he (h.edge y he).xx false false
  · simpa [inPoint, outPoint, he, crossing_toLex, contractionSign] using
      strand_exchange_edge' he (h.edge y he) false true
  · simpa [inPoint, outPoint, he, crossing_toLex, contractionSign] using
      strand_exchange_edge he (h.edge y he) true false
  · simpa [inPoint, outPoint, he, crossing_toLex, contractionSign] using
      strand_exchange_edge_self he.symm (h.edge y he).dd true true

/-- **The exchange of two arrows on one strand.** -/
theorem letter_exchange (h : IsQuiverFamily q G) (x y : Q.I₁ ⊕ Q.I₁) :
    strand (G x) * (crossing q B d (inPoint x) (outPoint y) *
        (strand (G y) * crossing q B d (inPoint y) (inPoint x))) =
      crossing q B d (outPoint x) (outPoint y) * (strand (G y) *
        (crossing q B d (inPoint y) (outPoint x) * strand (G x))) +
          contractionSign x y • flipAt B d (Q.doubledSource x) (Q.doubledSource y) := by
  have hin : ∀ {x y : Q.I₁ ⊕ Q.I₁}, inPoint x = inPoint y →
      Sum.elim id id x = Sum.elim id id y := by
    rintro (e | e) (f | f) h <;> exact congrArg (fun z => (ofLex z).1) h
  have hout : ∀ {x y : Q.I₁ ⊕ Q.I₁}, outPoint x = outPoint y →
      Sum.elim id id x = Sum.elim id id y := by
    rintro (e | e) (f | f) h <;> exact congrArg (fun z => (ofLex z).1) h
  rcases lt_trichotomy (Sum.elim id id x) (Sum.elim id id y) with hxy | hxy | hxy
  · rw [contractionSign_eq_zero fun e => (hxy.ne e).elim, zero_smul, add_zero,
      letter_exchange_of_lt h hxy]
  · by_cases he : Q.s (Sum.elim id id x) = Q.t (Sum.elim id id x)
    · rw [contractionSign_eq_zero fun _ => he, zero_smul, add_zero,
        letter_exchange_loop h he rfl hxy.symm]
    · exact letter_exchange_edge h he rfl hxy.symm
  · rw [contractionSign_eq_zero fun e => (hxy.ne' e).elim, zero_smul, add_zero]
    exact letter_exchange_symm (fun e => hxy.ne (hin e)) (fun e => hxy.ne (hout e))
      (letter_exchange_of_lt h hxy)

end Quiver

end FurtherProofs.QuiverAzumaya

end
