import Canon.Lemmas.FurtherNotions.FredholmK.Difference
import Canon.Lemmas.FurtherNotions.FredholmK.SignClass

/-!
# Compressions of second gradations

A second gradation of a twisted Hilbert bundle is compressed along a contraction from a band of
finite rank. If the contraction captures the difference of the two gradations well enough, the
compressed field is gapped, and its sign gives a class in Karoubi's group.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.IsBandMap`: equivariant graded contractions from a band.
* `FurtherNotions.TwistedHilbertBundle.SecondGradation.compress`: the compressed field.
-/

noncomputable section

open KTheory Matrix Bundle
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

namespace TwistedHilbertBundle

open FreeFermion (cj cjVec sgn)

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m]

/-- A continuous equivariant family of linear maps from a band to a twisted Hilbert bundle, given by
the images of the basis vectors, which carries a sign field of the band to the gradation. -/
structure IsBandHom (H : TwistedHilbertBundle τ) (B : BandFrame τ n) (s : τ.space → Matrix n n ℂ)
    (u : τ.space → n → H.fiber) : Prop where
  /-- The field of the band is a sign field. -/
  sign : B.IsSign s
  /-- The images of the basis vectors are continuous. -/
  continuous : Continuous u
  /-- The complement of the band is sent to zero. -/
  proj : ∀ x j, ∑ i, B.P x i j • u x i = u x j
  /-- The maps commute with the actions. -/
  equivariant : ∀ e x j, H.op e x (u x j) = ∑ i, B.U e x i j • u (τ.liftAct e x) i
  /-- The maps carry the sign field to the gradation. -/
  graded : ∀ x j, H.grading x (u x j) = ∑ i, s x i j • u x i

/-- A continuous equivariant family of contractions from a band to a twisted Hilbert bundle which
carries a sign field of the band to the gradation. -/
structure IsBandMap (H : TwistedHilbertBundle τ) (B : BandFrame τ n) (s : τ.space → Matrix n n ℂ)
    (u : τ.space → n → H.fiber) : Prop extends H.IsBandHom B s u where
  /-- The maps are contractions. -/
  contraction : ∀ x w, ∑ j, ‖⟪u x j, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2

section Comb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [DecidableEq n] [DecidableEq m] in
/-- A combination with coefficients multiplied by a matrix. -/
lemma sum_mulVec_smul (A : Matrix m n ℂ) (z : n → ℂ) (u : m → E) :
    ∑ i, (A *ᵥ z) i • u i = ∑ j, z j • ∑ i, A i j • u i := by
  simp only [mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

omit [DecidableEq n] in
/-- The square of the norm of a vector as a product. -/
lemma star_dotProduct_self (z : n → ℂ) : star z ⬝ᵥ z = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- The matrix of an operator between the vectors of a family. -/
def gram (k : E →L[ℂ] E) (u : n → E) : Matrix n n ℂ := Matrix.of fun i j => ⟪u i, k (u j)⟫_ℂ

omit [DecidableEq n] in
/-- The matrix applied to a vector. -/
lemma gram_mulVec (k : E →L[ℂ] E) (u : n → E) (z : n → ℂ) (i : n) :
    (gram k u *ᵥ z) i = ⟪u i, k (∑ j, z j • u j)⟫_ℂ := by
  simp only [gram, mulVec, dotProduct, Matrix.of_apply, map_sum, map_smul, inner_sum,
    inner_smul_right]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [DecidableEq n] in
/-- The matrix of an operator that maps the family to combinations of it. -/
lemma gram_eq_mul {k : E →L[ℂ] E} {u : n → E} {A : Matrix n n ℂ}
    (h : ∀ j, k (u j) = ∑ i, A i j • u i) : gram k u = gram 1 u * A := by
  ext i j
  rw [mul_apply, gram, Matrix.of_apply, h, inner_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, mul_comm]; rfl

omit [DecidableEq n] in
/-- Bessel's inequality for the vectors of a family bounds the combinations. -/
lemma norm_sum_smul_le {u : n → E} (h : ∀ w, ∑ j, ‖⟪u j, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2) (z : n → ℂ) :
    ‖∑ j, z j • u j‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2 := by
  set Z := ∑ j, z j • u j with hZ
  have h1 : ‖Z‖ ^ 2 = ‖∑ j, z j * ⟪Z, u j⟫_ℂ‖ := by
    have : ⟪Z, Z⟫_ℂ = ∑ j, z j * ⟪Z, u j⟫_ℂ := by
      conv_lhs => rw [hZ, inner_sum]
      exact Finset.sum_congr rfl fun j _ => inner_smul_right _ _ _
    rw [← this, inner_self_eq_norm_sq_to_K]
    simp
  have h2 : ‖∑ j, z j * ⟪Z, u j⟫_ℂ‖ ≤ ∑ j, ‖z j‖ * ‖⟪u j, Z⟫_ℂ‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
      rw [norm_mul, norm_inner_symm]))
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖z j‖) fun j => ‖⟪u j, Z⟫_ℂ‖
  have h4 : (‖Z‖ ^ 2) ^ 2 ≤ (∑ j, ‖z j‖ ^ 2) * ‖Z‖ ^ 2 :=
    (pow_le_pow_left₀ (by positivity) (h1.trans_le h2) 2).trans
      (h3.trans (mul_le_mul_of_nonneg_left (h Z) (by positivity)))
  rcases eq_or_lt_of_le (sq_nonneg ‖Z‖) with h0 | h0
  · rw [← h0]; positivity
  · rw [pow_two] at h4
    exact le_of_mul_le_mul_right h4 h0

end Comb

variable {H : TwistedHilbertBundle τ}

namespace SecondGradation

variable (η : H.SecondGradation)

/-- The vectors of a family capture the difference of the two gradations up to a half. -/
def IsCaptured (u : τ.space → n → H.fiber) : Prop :=
  ∀ x v, ‖η.diff x v‖ ^ 2 ≤ ∑ j, ‖⟪u x j, η.diff x v⟫_ℂ‖ ^ 2 + 1 / 2 * ‖v‖ ^ 2

/-- The second gradation compressed to a band. -/
def compress (s : τ.space → Matrix n n ℂ) (u : τ.space → n → H.fiber) (x : τ.space) :
    Matrix n n ℂ :=
  s x + gram (η.diff x) (u x)

end SecondGradation

namespace IsBandHom

variable {B : BandFrame τ n} {s : τ.space → Matrix n n ℂ} {u : τ.space → n → H.fiber}
  (h : H.IsBandHom B s u)

include h

/-- The combination of the images with the coefficients of a projected vector. -/
lemma sum_proj_smul (x : τ.space) (z : n → ℂ) :
    ∑ i, (B.P x *ᵥ z) i • u x i = ∑ i, z i • u x i := by
  rw [sum_mulVec_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [h.proj]

/-- The gradation of a combination. -/
lemma grading_sum (x : τ.space) (z : n → ℂ) :
    H.grading x (∑ i, z i • u x i) = ∑ i, (s x *ᵥ z) i • u x i := by
  rw [sum_mulVec_smul, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h.graded]

/-- The matrix of an operator vanishes on the complement of the band. -/
lemma gram_mul_proj (x : τ.space) (k : H.fiber →L[ℂ] H.fiber) :
    gram k (u x) * B.P x = gram k (u x) :=
  Matrix.ext_of_mulVec_single fun j => funext fun i => by
    rw [← mulVec_mulVec, gram_mulVec, gram_mulVec, h.sum_proj_smul]

/-- The values of the matrix of an operator lie in the band. -/
lemma proj_mul_gram (x : τ.space) (k : H.fiber →L[ℂ] H.fiber) :
    B.P x * gram k (u x) = gram k (u x) := by
  ext i j
  rw [mul_apply]
  conv_rhs => rw [gram, Matrix.of_apply, ← h.proj x i, sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left]
  exact congrArg (· * _) ((B.herm x).apply i l).symm

/-- The matrices of a continuous family of operators are continuous. -/
lemma continuous_gram {k : τ.space → H.fiber →L[ℂ] H.fiber} (hk : Continuous k) :
    Continuous fun x => gram (k x) (u x) :=
  continuous_matrix fun i j => ((continuous_apply i).comp h.continuous).inner
    (hk.clm_apply ((continuous_apply j).comp h.continuous))

/-- The action carries the matrix of an operator to that of the operator which it carries along. -/
lemma gram_equiv (e : τ.extension.carrier) (x : τ.space) {k k' : H.fiber →L[ℂ] H.fiber} {c : ℂ}
    (hk : ∀ v, H.op e x (k v) = c • k' (H.op e x v)) :
    B.U e x * cj (τ.antiFlag e) (gram k (u x)) =
      c • (gram k' (u (τ.liftAct e x)) * B.U e x) := by
  set y := τ.liftAct e x with hy
  ext i j
  set W := H.op e x (k (u x j)) with hW
  have hl : ∀ l, cj (τ.antiFlag e) (gram k (u x)) l j =
      ∑ i, (starRingEnd ℂ) (B.U e x i l) * ⟪u y i, W⟫_ℂ := fun l => by
    have h₁ : cj (τ.antiFlag e) (gram k (u x)) l j =
        signConj (τ.antilinearSign (τ.extension.ext.rightHom e)) ⟪u x l, k (u x j)⟫_ℂ := by
      rw [τ.signConj_apply]
      cases τ.antiFlag e <;> rfl
    rw [h₁, ← H.inner_op, h.equivariant, sum_inner]
    exact Finset.sum_congr rfl fun k _ => inner_smul_left _ _ _
  have hP : ∑ l, B.P y i l * ⟪u y l, W⟫_ℂ = ⟪u y i, W⟫_ℂ := by
    conv_rhs => rw [← h.proj y i, sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_smul_left]
    exact congrArg (· * _) ((B.herm y).apply i l).symm
  calc (B.U e x * cj (τ.antiFlag e) (gram k (u x))) i j
      = ∑ l, (B.U e x * (B.U e x)ᴴ) i l * ⟪u y l, W⟫_ℂ := by
        simp only [mul_apply, hl, Finset.mul_sum, Finset.sum_mul, conjTranspose_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
          (mul_assoc _ _ _).symm
    _ = ⟪u y i, W⟫_ℂ := by rw [B.coisometry, hP]
    _ = _ := by
        rw [hW, hk, h.equivariant, map_sum, Matrix.smul_apply, mul_apply, inner_smul_right,
          inner_sum, smul_eq_mul]
        refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
        rw [map_smul, inner_smul_right, mul_comm]
        rfl

variable (η : H.SecondGradation)

/-- The compressed field is Hermitian. -/
lemma isHermitian_compress (x : τ.space) : (η.compress s u x).IsHermitian := by
  refine (h.sign.herm x).add (Matrix.ext fun i j => ?_)
  simp only [gram, conjTranspose_apply, Matrix.of_apply]
  rw [← η.inner_diff]
  exact inner_conj_symm _ _

omit η in
/-- The matrices of operators of the parity `c` form an odd field. -/
lemma isOddField_gram {k : τ.space → H.fiber →L[ℂ] H.fiber} (hc : Continuous k)
    (hk : ∀ e x v, H.op e x (k x v) = ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
      k (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v)) :
    B.IsOddField fun x => gram (k x) (u x) :=
  ⟨h.continuous_gram hc, fun x => h.proj_mul_gram x _, fun x => h.gram_mul_proj x _,
    fun e x => h.gram_equiv e x (hk e x)⟩

/-- The compressed field is odd. -/
lemma isOddField_compress : B.IsOddField (η.compress s u) := by
  have hd := h.isOddField_gram η.continuous_diff η.op_diff
  refine ⟨h.sign.odd.continuous.add hd.continuous, fun x => ?_, fun x => ?_, fun e x => ?_⟩
  · rw [SecondGradation.compress, Matrix.mul_add, h.sign.odd.proj_mul, hd.proj_mul]
  · rw [SecondGradation.compress, Matrix.add_mul, h.sign.odd.mul_proj, hd.mul_proj]
  · rw [SecondGradation.compress, FreeFermion.cj_add, Matrix.mul_add, hd.equiv, h.sign.odd.equiv,
      SecondGradation.compress, Matrix.add_mul, smul_add]

omit h in
/-- Real multiples of a family of maps. -/
lemma smul (h : H.IsBandHom B s u) (r : ℝ) : H.IsBandHom B s fun x i => (r : ℂ) • u x i where
  sign := h.sign
  continuous := h.continuous.const_smul (r : ℂ)
  proj x j := by simp only [smul_comm _ (r : ℂ), ← Finset.smul_sum, h.proj]
  equivariant e x j := by
    rw [Complex.coe_smul, map_smul, ← Complex.coe_smul, h.equivariant]
    simp only [smul_comm _ (r : ℂ), ← Finset.smul_sum]
  graded x j := by
    simp only [map_smul, smul_comm _ (r : ℂ), ← Finset.smul_sum, h.graded]

omit h in
/-- Two families of maps give one on the block sum. -/
lemma sum {B' : BandFrame τ m} {s' : τ.space → Matrix m m ℂ} {u' : τ.space → m → H.fiber}
    (h : H.IsBandHom B s u) (h' : H.IsBandHom B' s' u') :
    H.IsBandHom (B.sum B') (fun x => fromBlocks (s x) 0 0 (s' x)) fun x =>
      Sum.elim (u x) (u' x) where
  sign := h.sign.sum h'.sign
  continuous := continuous_pi fun j => by
    rcases j with j | j
    exacts [(continuous_apply j).comp h.continuous, (continuous_apply j).comp h'.continuous]
  proj x j := by rcases j with j | j <;> simp [Fintype.sum_sum_type, h.proj, h'.proj]
  equivariant e x j := by
    rcases j with j | j <;> simp [Fintype.sum_sum_type, h.equivariant, h'.equivariant]
  graded x j := by rcases j with j | j <;> simp [Fintype.sum_sum_type, h.graded, h'.graded]

end IsBandHom

namespace IsBandMap

variable {B : BandFrame τ n} {s : τ.space → Matrix n n ℂ} {u : τ.space → n → H.fiber}
  (h : H.IsBandMap B s u) (η : H.SecondGradation)

include h

/-- The compressed field is bounded below on the band. -/
lemma norm_compress_mulVec (hη : η.IsCaptured u) (x : τ.space) {z : n → ℂ} (hz : B.P x *ᵥ z = z) :
    1 / 2 * ∑ i, ‖z i‖ ^ 2 ≤ ∑ i, ‖(η.compress s u x *ᵥ z) i‖ ^ 2 := by
  set Z := ∑ j, z j • u x j with hZ
  set K := η.diff x Z with hK
  let a : EuclideanSpace ℂ n := WithLp.toLp 2 (s x *ᵥ z)
  let b : EuclideanSpace ℂ n := WithLp.toLp 2 fun i => ⟪u x i, K⟫_ℂ
  have hab : WithLp.toLp 2 (η.compress s u x *ᵥ z) = a + b := by
    refine PiLp.ext fun i => ?_
    show (η.compress s u x *ᵥ z) i = (s x *ᵥ z) i + ⟪u x i, K⟫_ℂ
    rw [SecondGradation.compress, add_mulVec, Pi.add_apply, gram_mulVec]
  have hn : ∀ w : n → ℂ, ‖(WithLp.toLp 2 w : EuclideanSpace ℂ n)‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 :=
    fun w => EuclideanSpace.norm_sq_eq _
  have ha : ‖a‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
    refine (hn _).trans (Complex.ofReal_injective ?_)
    rw [← star_dotProduct_self, ← star_dotProduct_self, star_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec, (h.sign.herm x).eq, h.sign.sq, hz]
  have hi : ⟪a, b⟫_ℂ = ⟪H.grading x Z, K⟫_ℂ := by
    rw [hZ, h.grading_sum, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [inner_smul_left]; exact mul_comm _ _
  have key := norm_add_sq (𝕜 := ℂ) a b
  rw [← hab, hn, ha, hi] at key
  have h₁ := η.re_inner_grading_diff x Z
  have h₂ : ‖b‖ ^ 2 = ∑ i, ‖⟪u x i, K⟫_ℂ‖ ^ 2 := hn _
  have h₃ := hη x Z
  have h₄ := norm_sum_smul_le (h.contraction x) z
  have h₅ : RCLike.re ⟪H.grading x Z, K⟫_ℂ = (⟪H.grading x Z, K⟫_ℂ).re := rfl
  rw [key, h₂, h₅]
  linarith

/-- The compressed field is gapped if the vectors capture the difference. -/
lemma isGapped_compress (hη : η.IsCaptured u) : B.IsGapped (η.compress s u) := by
  refine isGapped_of_injective (h.isOddField_compress η) (h.isHermitian_compress η)
    fun x z hz h1 => ?_
  have h2 := h.norm_compress_mulVec η hη x hz
  simp only [h1, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] at h2
  have h3 : ∑ i, ‖z i‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖z i‖).1 h3 i (Finset.mem_univ i)
  simpa using this

/-- The class of a second gradation compressed to a band whose vectors capture it. -/
def cls (hη : η.IsCaptured u) : KaroubiK τ :=
  signClass h.sign (h.isGapped_compress η hη).isSign_flatField

omit h

variable {B' : BandFrame τ m} {s' : τ.space → Matrix m m ℂ} {u' : τ.space → m → H.fiber}

/-- Two families of vectors, weighted by the cosine and the sine of an angle. -/
def turn (u : τ.space → n → H.fiber) (u' : τ.space → m → H.fiber) (θ : ℝ) (x : τ.space) :
    n ⊕ m → H.fiber :=
  Sum.elim (fun i => (Real.cos θ : ℂ) • u x i) fun i => (Real.sin θ : ℂ) • u' x i

omit [DecidableEq n] [DecidableEq m] in
/-- The sum of the squared pairings with the turned vectors. -/
lemma sum_turn (θ : ℝ) (x : τ.space) (w : H.fiber) :
    ∑ j, ‖⟪turn u u' θ x j, w⟫_ℂ‖ ^ 2 = Real.cos θ ^ 2 * ∑ j, ‖⟪u x j, w⟫_ℂ‖ ^ 2 +
      Real.sin θ ^ 2 * ∑ j, ‖⟪u' x j, w⟫_ℂ‖ ^ 2 := by
  simp only [Fintype.sum_sum_type, turn, Sum.elim_inl, Sum.elim_inr, inner_smul_left, norm_mul,
    mul_pow, Finset.mul_sum, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Turned band maps are band maps from the block sum. -/
lemma isBandMap_turn (h : H.IsBandMap B s u) (h' : H.IsBandMap B' s' u') (θ : ℝ) :
    H.IsBandMap (B.sum B') (fun x => fromBlocks (s x) 0 0 (s' x)) (turn u u' θ) where
  toIsBandHom := (h.smul (Real.cos θ)).sum (h'.smul (Real.sin θ))
  contraction x w := by
    rw [sum_turn]
    nlinarith [h.contraction x w, h'.contraction x w, Real.cos_sq_add_sin_sq θ,
      sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]

omit [DecidableEq n] [DecidableEq m] in
/-- Turned vectors capture what both families capture. -/
lemma isCaptured_turn (hη : η.IsCaptured u) (hη' : η.IsCaptured u') (θ : ℝ) :
    η.IsCaptured (turn u u' θ) := fun x v => by
  rw [sum_turn]
  nlinarith [hη x v, hη' x v, Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ),
    sq_nonneg (Real.sin θ)]

/-- **The class of a compression does not depend on the compression.** -/
theorem cls_eq (h : H.IsBandMap B s u) (hη : η.IsCaptured u) (h' : H.IsBandMap B' s' u')
    (hη' : η.IsCaptured u') : h.cls η hη = h'.cls η hη' := by
  let θ : I → ℝ := fun t => t * (Real.pi / 2)
  have hθ : Continuous θ := continuous_subtype_val.mul continuous_const
  have hs := h.sign.sum h'.sign
  have hg : ∀ t, (B.sum B').IsGapped (η.compress (fun x => fromBlocks (s x) 0 0 (s' x))
      (turn u u' (θ t))) := fun t =>
    (isBandMap_turn h h' (θ t)).isGapped_compress η (isCaptured_turn η hη hη' (θ t))
  have hc : Continuous fun p : I × τ.space =>
      η.compress (fun x => fromBlocks (s x) 0 0 (s' x)) (turn u u' (θ p.1)) p.2 := by
    refine (hs.odd.continuous.comp continuous_snd).add (continuous_matrix fun i j => ?_)
    have hv : ∀ i : n ⊕ m, Continuous fun p : I × τ.space => turn u u' (θ p.1) p.2 i := by
      rintro (i | i)
      · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (hθ.comp
          continuous_fst))).smul (((continuous_apply i).comp h.continuous).comp continuous_snd)
      · exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (hθ.comp
          continuous_fst))).smul (((continuous_apply i).comp h'.continuous).comp continuous_snd)
    exact (hv i).inner ((η.continuous_diff.comp continuous_snd).clm_apply (hv j))
  have key := signClass_path hs (BandFrame.continuous_flatField hc hg)
    fun t => (hg t).isSign_flatField
  have e0 : η.compress (fun x => fromBlocks (s x) 0 0 (s' x)) (turn u u' (θ 0)) =
      fun x => fromBlocks (η.compress s u x) 0 0 (s' x) := funext fun x => by
    ext (i | i) (j | j) <;> simp [SecondGradation.compress, gram, turn, θ]
  have e1 : η.compress (fun x => fromBlocks (s x) 0 0 (s' x)) (turn u u' (θ 1)) =
      fun x => fromBlocks (s x) 0 0 (η.compress s' u' x) := funext fun x => by
    ext (i | i) (j | j) <;> simp [SecondGradation.compress, gram, turn, θ]
  have k := (h.isGapped_compress η hη).isSign_flatField
  have k' := (h'.isGapped_compress η hη').isSign_flatField
  have c0 : signClass hs (hg 0).isSign_flatField = h.cls η hη := by
    rw [signClass_congr hs _ (k.sum h'.sign) (by
      rw [e0, flatField_fromBlocks (h.isGapped_compress η hη) h'.sign.isGapped,
        h'.sign.flatField_eq])]
    exact (signClass_sum h.sign k h'.sign h'.sign).trans (by
      rw [signClass_self h'.sign h'.sign, add_zero]; rfl)
  have c1 : signClass hs (hg 1).isSign_flatField = h'.cls η hη' := by
    rw [signClass_congr hs _ (h.sign.sum k') (by
      rw [e1, flatField_fromBlocks h.sign.isGapped (h'.isGapped_compress η hη'),
        h.sign.flatField_eq])]
    exact (signClass_sum h.sign h.sign h'.sign k').trans (by
      rw [signClass_self h.sign h.sign, zero_add]; rfl)
  rw [← c0, key, c1]

/-- The class is constant along paths of second gradations which the vectors capture. -/
theorem cls_path (h : H.IsBandMap B s u) {F : I → H.SecondGradation}
    (hc : Continuous fun p : I × τ.space => (F p.1).toFun p.2) (hF : ∀ t, (F t).IsCaptured u) :
    h.cls (F 0) (hF 0) = h.cls (F 1) (hF 1) := by
  have hd : Continuous fun p : I × τ.space => (F p.1).diff p.2 :=
    hc.sub (H.grading.continuous.comp continuous_snd)
  have hu : ∀ i, Continuous fun p : I × τ.space => u p.2 i := fun i =>
    ((continuous_apply i).comp h.continuous).comp continuous_snd
  exact signClass_path h.sign (BandFrame.continuous_flatField
    ((h.sign.odd.continuous.comp continuous_snd).add (continuous_matrix fun i j =>
      (hu i).inner (hd.clm_apply (hu j)))) fun t => h.isGapped_compress (F t) (hF t))
    fun t => (h.isGapped_compress (F t) (hF t)).isSign_flatField

end IsBandMap

end TwistedHilbertBundle

end FurtherNotions

end
