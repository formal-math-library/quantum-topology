import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Adjoint
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Degree

/-!
# The derivations and scalings on the Nichols algebra

The skew derivations and the scalings of the free algebra keep the null ideal, so they act on the
Nichols algebra, with the same rules.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.scaleQ`, `rightQ`, `leftQ`, `adQ`: the operators.
* `GarsideBaxter.FiniteGeneration.Pointed.gen`: the image of a generator.
-/

noncomputable section

open FreeAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [DecidableEq ι] (q : ι → ι → k)

/-- The image of a generator. -/
def gen (j : ι) : NullQuotient q := nullMk q (FreeAlgebra.ι k j)

/-- The scaling on the quotient. -/
def scaleQ (c : ι → k) : NullQuotient q →ₐ[k] NullQuotient q :=
  RingQuot.liftAlgHom k ⟨(nullMk q).comp (scaleHom c), fun x y h => by
    rw [h.2, map_zero, AlgHom.comp_apply, nullMk_eq_zero_iff]
    exact h.1.scaleHom c⟩

/-- A linear map of the free algebra keeping the null elements, on the quotient. -/
def descend (f : FreeAlgebra k ι →ₗ[k] FreeAlgebra k ι)
    (hf : ∀ u, IsNull q u → IsNull q (f u)) : NullQuotient q →ₗ[k] NullQuotient q :=
  (LinearMap.ker (nullMk q).toLinearMap).liftQ ((nullMk q).toLinearMap ∘ₗ f)
      (fun _ hu => nullMk_eq_zero_iff.2 (hf _ (nullMk_eq_zero_iff.1 hu))) ∘ₗ
    ((nullMk q).toLinearMap.quotKerEquivOfSurjective (nullMk_surjective q)).symm.toLinearMap

variable {q} in
/-- The descended map on representatives. -/
theorem descend_nullMk {f : FreeAlgebra k ι →ₗ[k] FreeAlgebra k ι}
    (hf : ∀ u, IsNull q u → IsNull q (f u)) (u : FreeAlgebra k ι) :
    descend q f hf (nullMk q u) = nullMk q (f u) := by
  have h : ((nullMk q).toLinearMap.quotKerEquivOfSurjective (nullMk_surjective q)).symm
      (nullMk q u) = Submodule.Quotient.mk u := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [descend, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  erw [h, Submodule.liftQ_apply]

/-- The right derivation on the quotient. -/
def rightQ (i : ι) : NullQuotient q →ₗ[k] NullQuotient q :=
  descend q (rightD q i) fun _ hu => hu.rightD i

/-- The left derivation on the quotient. -/
def leftQ (i : ι) : NullQuotient q →ₗ[k] NullQuotient q :=
  descend q (leftD q i) fun _ hu => hu.leftD i

/-- The braided adjoint on the quotient. -/
def adQ (i : ι) : NullQuotient q →ₗ[k] NullQuotient q :=
  LinearMap.mulLeft k (gen q i) - LinearMap.mulRight k (gen q i) ∘ₗ (scaleQ q (q i)).toLinearMap

variable {q}

@[simp] theorem scaleQ_nullMk (c : ι → k) (u : FreeAlgebra k ι) :
    scaleQ q c (nullMk q u) = nullMk q (scaleHom c u) :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ u

@[simp] theorem rightQ_nullMk (i : ι) (u : FreeAlgebra k ι) :
    rightQ q i (nullMk q u) = nullMk q (rightD q i u) :=
  descend_nullMk _ u

@[simp] theorem leftQ_nullMk (i : ι) (u : FreeAlgebra k ι) :
    leftQ q i (nullMk q u) = nullMk q (leftD q i u) :=
  descend_nullMk _ u

/-- The adjoint is a braided commutator on the Nichols algebra. -/
theorem adQ_apply (i : ι) (a : NullQuotient q) :
    adQ q i a = gen q i * a - scaleQ q (q i) a * gen q i := rfl

@[simp] theorem adQ_nullMk (i : ι) (u : FreeAlgebra k ι) :
    adQ q i (nullMk q u) = nullMk q (adL q i u) := by
  simp [adQ_apply, adL_apply, gen]

@[simp] theorem scaleQ_gen (c : ι → k) (j : ι) : scaleQ q c (gen q j) = c j • gen q j := by
  simp [gen]

@[simp] theorem rightQ_gen (i j : ι) :
    rightQ q i (gen q j) = if j = i then 1 else 0 := by
  rw [gen, rightQ_nullMk, rightD_ι]
  split_ifs <;> simp

@[simp] theorem leftQ_gen (i j : ι) :
    leftQ q i (gen q j) = if j = i then 1 else 0 := by
  rw [gen, leftQ_nullMk, leftD_ι]
  split_ifs <;> simp

@[simp] theorem rightQ_one (i : ι) : rightQ q i 1 = 0 := by
  rw [← map_one (nullMk q), rightQ_nullMk, ← map_one (algebraMap k (FreeAlgebra k ι)),
    rightD_algebraMap, map_zero]

@[simp] theorem leftQ_one (i : ι) : leftQ q i 1 = 0 := by
  rw [← map_one (nullMk q), leftQ_nullMk, ← map_one (algebraMap k (FreeAlgebra k ι)),
    leftD_algebraMap, map_zero]

/-- The rule of Leibniz on the right. -/
theorem rightQ_mul (i : ι) (a b : NullQuotient q) :
    rightQ q i (a * b) = rightQ q i a * scaleQ q (q i) b + a * rightQ q i b := by
  obtain ⟨u, rfl⟩ := nullMk_surjective q a
  obtain ⟨v, rfl⟩ := nullMk_surjective q b
  simp [← map_mul, rightD_mul]

/-- The rule of Leibniz on the left. -/
theorem leftQ_mul (i : ι) (a b : NullQuotient q) :
    leftQ q i (a * b) = leftQ q i a * b + scaleQ q (fun j => q j i) a * leftQ q i b := by
  obtain ⟨u, rfl⟩ := nullMk_surjective q a
  obtain ⟨v, rfl⟩ := nullMk_surjective q b
  simp [← map_mul, leftD_mul]

/-- The rule of Leibniz for the adjoint. -/
theorem adQ_mul (i : ι) (a b : NullQuotient q) :
    adQ q i (a * b) = adQ q i a * b + scaleQ q (q i) a * adQ q i b := by
  simp only [adQ_apply, map_mul, sub_mul, mul_sub, mul_assoc]
  abel

/-- Scalings multiply. -/
theorem scaleQ_scaleQ (c c' : ι → k) (a : NullQuotient q) :
    scaleQ q c (scaleQ q c' a) = scaleQ q (c * c') a := by
  obtain ⟨u, rfl⟩ := nullMk_surjective q a
  have h : (scaleHom c).comp (scaleHom c') = (scaleHom (c * c') : FreeAlgebra k ι →ₐ[k] _) := by
    ext j
    simp [smul_smul, mul_comm]
  simp [← h]

/-- The scaling by one is the identity. -/
theorem scaleQ_one (a : NullQuotient q) : scaleQ q 1 a = a := by
  obtain ⟨u, rfl⟩ := nullMk_surjective q a
  have h : scaleHom (1 : ι → k) = AlgHom.id k (FreeAlgebra k ι) := by
    ext j
    simp
  simp [h]

/-- The right derivation commutes with scalings up to a scalar. -/
theorem rightQ_scaleQ (i : ι) (c : ι → k) (a : NullQuotient q) :
    rightQ q i (scaleQ q c a) = c i • scaleQ q c (rightQ q i a) := by
  obtain ⟨u, rfl⟩ := nullMk_surjective q a
  simp [rightD_scaleHom]

/-- The left derivation commutes with scalings up to a scalar. -/
theorem leftQ_scaleQ (i : ι) (c : ι → k) (a : NullQuotient q) :
    leftQ q i (scaleQ q c a) = c i • scaleQ q c (leftQ q i a) := by
  obtain ⟨u, rfl⟩ := nullMk_surjective q a
  simp [leftD_scaleHom]

/-- The adjoint commutes with scalings up to a scalar. -/
theorem adQ_scaleQ (i : ι) (c : ι → k) (a : NullQuotient q) :
    c i • adQ q i (scaleQ q c a) = scaleQ q c (adQ q i a) := by
  simp only [adQ_apply, map_sub, map_mul, scaleQ_gen, scaleQ_scaleQ, mul_comm c (q i),
    smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Left and right derivations commute. -/
theorem leftQ_rightQ (i j : ι) (a : NullQuotient q) :
    leftQ q i (rightQ q j a) = rightQ q j (leftQ q i a) := by
  obtain ⟨u, rfl⟩ := nullMk_surjective q a
  simp [leftD_rightD]

/-- The right derivation at `i` passes through the adjoint. -/
theorem rightQ_adQ (i : ι) (a : NullQuotient q) :
    rightQ q i (adQ q i a) = gen q i * rightQ q i a -
      (q i i * q i i) • (scaleQ q (q i) (rightQ q i a) * gen q i) := by
  obtain ⟨u, rfl⟩ := nullMk_surjective q a
  simp [rightD_adL, gen]

/-- The commutation of the left derivation with the adjoint. -/
theorem leftQ_adQ (i : ι) (a : NullQuotient q) :
    leftQ q i (adQ q i a) = a - scaleQ q (fun j => q j i) (scaleQ q (q i) a) +
      q i i • adQ q i (leftQ q i a) := by
  simp only [adQ_apply, map_sub, leftQ_mul, leftQ_gen, if_true, one_mul, mul_one, scaleQ_gen,
    leftQ_scaleQ, smul_mul_assoc, smul_sub]
  abel

end GarsideBaxter.FiniteGeneration.Pointed
