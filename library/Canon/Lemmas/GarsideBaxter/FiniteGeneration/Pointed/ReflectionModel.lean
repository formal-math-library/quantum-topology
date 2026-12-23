import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.ReflectionOperators
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The model of a reflected Nichols algebra

The free module on the powers of a new generator over the Nichols algebra is acted on by the free
algebra, the generator at `i` by the shift and the others by the tops of their strings.  The
derivations of the reflection act compatibly, so an element acting by zero on the unit is null
for the reflected braiding.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.modelD_modelRep`: the compatibility.
* `GarsideBaxter.FiniteGeneration.Pointed.isNull_of_modelRep_eq_zero`: the kernel is null.
* `GarsideBaxter.FiniteGeneration.Pointed.exists_modelRep_eq_mulModel`: the kernel of the
  derivation is in the image.
-/

noncomputable section

open FreeAlgebra Finset

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [DecidableEq ι] (q : ι → ι → k) (i : ι)

/-- The shift of the powers of the new generator. -/
def shiftModel : (ℕ →₀ NullQuotient q) →ₗ[k] ℕ →₀ NullQuotient q :=
  Finsupp.lmapDomain (NullQuotient q) k (· + 1)

/-- The left product of an element with the `n`-th power of the new generator. -/
def mulPower : ℕ → (NullQuotient q →ₗ[k] NullQuotient q →ₗ[k] ℕ →₀ NullQuotient q)
  | 0 => (LinearMap.mul k (NullQuotient q)).compr₂ (Finsupp.lsingle 0)
  | n + 1 => ((mulPower n).comp (twistQ q i).toLinearMap).compr₂ (shiftModel q) +
      (mulPower n).comp (lowerQ q i)

/-- The left product with an element. -/
def mulModel (a : NullQuotient q) : (ℕ →₀ NullQuotient q) →ₗ[k] ℕ →₀ NullQuotient q :=
  Finsupp.lsum k fun n => mulPower q i n a

/-- The action of the free algebra on the model. -/
def modelRep : FreeAlgebra k ι →ₐ[k] Module.End k (ℕ →₀ NullQuotient q) :=
  lift k fun j =>
    if j = i then shiftModel q else mulModel q i (string q i j (stringLength q i j))

variable {q i}

@[simp] theorem shiftModel_single (n : ℕ) (b : NullQuotient q) :
    shiftModel q (Finsupp.single n b) = Finsupp.single (n + 1) b := by
  simp [shiftModel]

/-- The action of an element on a monomial of the model. -/
theorem mulModel_single (a : NullQuotient q) (n : ℕ) (b : NullQuotient q) :
    mulModel q i a (Finsupp.single n b) = mulPower q i n a b := by
  simp [mulModel]

@[simp] theorem mulModel_single_zero (a b : NullQuotient q) :
    mulModel q i a (Finsupp.single 0 b) = Finsupp.single 0 (a * b) := by
  simp [mulModel_single, mulPower]

/-- The relation of the product with the shift. -/
theorem mulModel_shiftModel (a : NullQuotient q) (m : ℕ →₀ NullQuotient q) :
    mulModel q i a (shiftModel q m) =
      shiftModel q (mulModel q i (twistQ q i a) m) + mulModel q i (lowerQ q i a) m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single n b => simp [shiftModel_single, mulModel_single, mulPower]

/-- The action on the model is additive. -/
theorem mulModel_add (a a' : NullQuotient q) :
    mulModel q i (a + a') = mulModel q i a + mulModel q i a' := by
  ext n b : 2
  simp [mulModel_single]

/-- The action on the model commutes with scalars. -/
theorem mulModel_smul (r : k) (a : NullQuotient q) :
    mulModel q i (r • a) = r • mulModel q i a := by
  ext n b : 2
  simp [mulModel_single]

/-- The product is associative. -/
theorem mulModel_mul (hq : IsLargeBraiding q) (a a' : NullQuotient q)
    (m : ℕ →₀ NullQuotient q) :
    mulModel q i (a * a') m = mulModel q i a (mulModel q i a' m) := by
  induction m using Finsupp.induction_linear generalizing a a' with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single n b =>
    induction n generalizing a a' with
    | zero => simp [mul_assoc]
    | succ n ih =>
      rw [← shiftModel_single, mulModel_shiftModel, mulModel_shiftModel, map_add (mulModel q i a),
        mulModel_shiftModel, map_mul, lowerQ_mul hq, mulModel_add, LinearMap.add_apply, ih, ih, ih]
      abel

/-- The unit acts trivially on the model. -/
theorem mulModel_one (m : ℕ →₀ NullQuotient q) : mulModel q i 1 m = m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single n b =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← shiftModel_single, mulModel_shiftModel, map_one, ih, lowerQ_apply, map_one, leftQ_one]
      simp [show mulModel q i 0 = 0 from by simpa using mulModel_smul (q := q) (i := i) 0 0]

/-- The generator at the vertex shifts the model. -/
theorem modelRep_ι_self : modelRep q i (FreeAlgebra.ι k i) = shiftModel q := by
  simp [modelRep]

/-- The other generators act by the top strings. -/
theorem modelRep_ι_of_ne {j : ι} (hj : j ≠ i) :
    modelRep q i (FreeAlgebra.ι k j) = mulModel q i (string q i j (stringLength q i j)) := by
  simp [modelRep, hj]

variable [Fintype ι]

variable (q i) in
/-- The scaling of the reflected generator `a` on the model. -/
def modelScale (a : ι) : (ℕ →₀ NullQuotient q) →ₗ[k] ℕ →₀ NullQuotient q :=
  Finsupp.lsum k fun n =>
    reflectTwist q i a ^ n • (Finsupp.lsingle n ∘ₗ (scaleQ q (reflectScale q i a)).toLinearMap)

variable (q i) in
/-- The derivation of the reflected generator `a` on the model. -/
def modelD (a : ι) : (ℕ →₀ NullQuotient q) →ₗ[k] ℕ →₀ NullQuotient q :=
  Finsupp.lsum k fun n =>
    Finsupp.lsingle n ∘ₗ reflectD q i a +
      (if a = i then ∑ r ∈ range n, q i i ^ r else 0) •
        (Finsupp.lsingle (n - 1) ∘ₗ (scaleQ q (reflectScale q i a)).toLinearMap)

/-- The scaling on a monomial of the model. -/
theorem modelScale_single (a : ι) (n : ℕ) (b : NullQuotient q) :
    modelScale q i a (Finsupp.single n b) =
      reflectTwist q i a ^ n • Finsupp.single n (scaleQ q (reflectScale q i a) b) := by
  simp [modelScale]

/-- The derivation on a monomial of the model. -/
theorem modelD_single (a : ι) (n : ℕ) (b : NullQuotient q) :
    modelD q i a (Finsupp.single n b) = Finsupp.single n (reflectD q i a b) +
      (if a = i then ∑ r ∈ range n, q i i ^ r else 0) •
        Finsupp.single (n - 1) (scaleQ q (reflectScale q i a) b) := by
  simp only [modelD]
  split_ifs <;> simp

/-- Scalings commute with the shift up to a scalar. -/
theorem modelScale_shiftModel (a : ι) (m : ℕ →₀ NullQuotient q) :
    modelScale q i a (shiftModel q m) =
      reflectTwist q i a • shiftModel q (modelScale q i a m) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | single n b =>
    rw [shiftModel_single, modelScale_single, modelScale_single, map_smul, shiftModel_single,
      pow_succ, mul_comm, mul_smul]

/-- The commutation of the derivations with the shift. -/
theorem modelD_shiftModel (a : ι) (m : ℕ →₀ NullQuotient q) :
    modelD q i a (shiftModel q m) =
      (if a = i then modelScale q i a m else 0) + shiftModel q (modelD q i a m) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    split_ifs <;> abel
  | single n b =>
    rw [shiftModel_single, modelD_single, modelD_single, modelScale_single, map_add, map_smul,
      shiftModel_single, shiftModel_single, Nat.add_sub_cancel]
    by_cases ha : a = i
    · subst ha
      rw [if_pos rfl, if_pos rfl, if_pos rfl, reflectTwist_self]
      rcases n with _ | n
      · simp [add_comm]
      · rw [Nat.add_sub_cancel, sum_range_succ]
        module
    · simp [ha]

/-- The scaling through the product. -/
theorem modelScale_mulModel (hq : IsLargeBraiding q) (a : ι) (b : NullQuotient q)
    (m : ℕ →₀ NullQuotient q) :
    modelScale q i a (mulModel q i b m) =
      mulModel q i (scaleQ q (reflectScale q i a) b) (modelScale q i a m) := by
  induction m using Finsupp.induction_linear generalizing b with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single n c =>
    induction n generalizing b with
    | zero => simp [modelScale_single]
    | succ n ih =>
      rw [← shiftModel_single, mulModel_shiftModel, map_add, modelScale_shiftModel, ih, ih,
        modelScale_shiftModel, map_smul, mulModel_shiftModel, smul_add]
      have h1 : twistQ q i (scaleQ q (reflectScale q i a) b) =
          scaleQ q (reflectScale q i a) (twistQ q i b) := by
        rw [twistQ, scaleQ_scaleQ, mul_comm, ← scaleQ_scaleQ]
      have h2 : reflectTwist q i a • lowerQ q i (scaleQ q (reflectScale q i a) b) =
          scaleQ q (reflectScale q i a) (lowerQ q i b) := by
        rw [lowerQ_apply, h1, leftQ_scaleQ, smul_smul, mul_comm,
          reflectTwist_mul_reflectScale hq, one_smul, lowerQ_apply]
      rw [h1, ← h2, mulModel_smul, LinearMap.smul_apply]

variable (q i) in
/-- The elements of the model with values in the kernel. -/
def modelKer : Submodule k (ℕ →₀ NullQuotient q) where
  carrier := {m | ∀ n, m n ∈ derivKer q i}
  zero_mem' _ := zero_mem _
  add_mem' hx hy n := add_mem (hx n) (hy n)
  smul_mem' r _ hx n := Subalgebra.smul_mem _ (hx n) r

omit [Fintype ι] in
/-- Monomials with coefficient in the kernel lie in the kernel of the model. -/
theorem single_mem_modelKer {b : NullQuotient q} (hb : b ∈ derivKer q i) (n : ℕ) :
    Finsupp.single n b ∈ modelKer q i := fun l => by
  rw [Finsupp.single_apply]
  split_ifs
  exacts [hb, zero_mem _]

omit [Fintype ι] in
/-- The shift keeps the kernel of the model. -/
theorem shiftModel_mem_modelKer {m : ℕ →₀ NullQuotient q} (hm : m ∈ modelKer q i) :
    shiftModel q m ∈ modelKer q i := by
  rintro (_ | n)
  · rw [shiftModel, Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    exact zero_mem _
  · rw [shiftModel, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_apply (add_left_injective 1)]
    exact hm n

omit [Fintype ι] in
/-- The product keeps the kernel. -/
theorem mulModel_mem_modelKer {b : NullQuotient q} (hb : b ∈ derivKer q i)
    {m : ℕ →₀ NullQuotient q} (hm : m ∈ modelKer q i) : mulModel q i b m ∈ modelKer q i := by
  rw [← Finsupp.sum_single m, Finsupp.sum, map_sum]
  refine sum_mem fun n _ => ?_
  suffices h : ∀ (n : ℕ), ∀ b ∈ derivKer q i, ∀ c ∈ derivKer q i,
      mulModel q i b (Finsupp.single n c) ∈ modelKer q i from h n b hb _ (hm n)
  intro n
  clear! m
  induction n with
  | zero => exact fun b hb c hc => by simpa using single_mem_modelKer (mul_mem hb hc) 0
  | succ n ih =>
    intro b hb c hc
    rw [← shiftModel_single, mulModel_shiftModel]
    exact add_mem (shiftModel_mem_modelKer (ih _ (twistQ_mem_derivKer hb) c hc))
      (ih _ (lowerQ_mem_derivKer hb) c hc)

omit [Fintype ι] in
/-- The model with coefficients in the kernel is stable. -/
theorem modelRep_mem_modelKer (u : FreeAlgebra k ι) :
    ∀ m ∈ modelKer q i, modelRep q i u m ∈ modelKer q i := by
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    intro m hm
    simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ r hm
  | grade1 j =>
    intro m hm
    by_cases hj : j = i
    · rw [hj, modelRep_ι_self]; exact shiftModel_mem_modelKer hm
    · rw [modelRep_ι_of_ne hj]
      exact mulModel_mem_modelKer (string_mem_derivKer hj _) hm
  | mul u v hu hv => intro m hm; rw [map_mul]; exact hu _ (hv m hm)
  | add u v hu hv => intro m hm; rw [map_add]; exact add_mem (hu m hm) (hv m hm)

/-- Scalings intertwine the action with the scaled action. -/
theorem modelScale_modelRep (hq : IsLargeBraiding q) (a : ι) (u : FreeAlgebra k ι) :
    ∀ m, modelScale q i a (modelRep q i u m) =
      modelRep q i (scaleHom (reflect q i a) u) (modelScale q i a m) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => intro m; simp [Algebra.algebraMap_eq_smul_one]
  | grade1 j =>
    intro m
    rw [scaleHom_ι, map_smul, LinearMap.smul_apply]
    by_cases hj : j = i
    · subst hj
      rw [modelRep_ι_self, modelScale_shiftModel, reflect, reflectBasis_self, reflectTwist]
    · rw [modelRep_ι_of_ne hj, modelScale_mulModel hq, scaleQ_string, mulModel_smul,
        LinearMap.smul_apply]
      congr 1
      simp only [reflect, reflectScale, reflectBasis_of_ne q hj, bichar_add_right hq.ne_zero,
        bichar_zsmul_right, zpow_natCast]
      ring
  | mul u v hu hv => intro m; rw [map_mul, map_mul, map_mul]; simp [hu, hv]
  | add u v hu hv => intro m; simp [hu, hv]

variable [Module.Finite k (NullQuotient q)] [CharZero k]

omit [Module.Finite k (NullQuotient q)] [CharZero k] in
/-- The derivation through the product. -/
theorem modelD_mulModel (hq : IsLargeBraiding q) (a : ι) {b : NullQuotient q}
    (hb : b ∈ derivKer q i) {m : ℕ →₀ NullQuotient q} (hm : m ∈ modelKer q i) :
    modelD q i a (mulModel q i b m) =
      mulModel q i (reflectD q i a b) (modelScale q i a m) + mulModel q i b (modelD q i a m) := by
  rw [← Finsupp.sum_single m, Finsupp.sum]
  simp only [map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  suffices h : ∀ (n : ℕ), ∀ b ∈ derivKer q i, ∀ c ∈ derivKer q i,
      modelD q i a (mulModel q i b (Finsupp.single n c)) =
        mulModel q i (reflectD q i a b) (modelScale q i a (Finsupp.single n c)) +
          mulModel q i b (modelD q i a (Finsupp.single n c)) from h n b hb _ (hm n)
  intro n
  clear! m
  induction n with
  | zero =>
    intro b hb c hc
    rw [mulModel_single_zero, modelD_single, modelD_single, modelScale_single,
      reflectD_mul hq a hb hc]
    simp
  | succ n ih =>
    intro b hb c hc
    set m := Finsupp.single n c
    rw [← shiftModel_single, mulModel_shiftModel, map_add, modelD_shiftModel,
      ih _ (twistQ_mem_derivKer hb) c hc, ih _ (lowerQ_mem_derivKer hb) c hc, modelScale_shiftModel,
      modelD_shiftModel, map_add (shiftModel q), map_add (mulModel q i b), mulModel_shiftModel,
      map_smul, mulModel_shiftModel, smul_add, reflectD_twistQ hq, mulModel_smul,
      LinearMap.smul_apply, map_smul]
    have h := congrArg (fun y => mulModel q i y (modelScale q i a m))
      (reflectD_lowerQ (i := i) hq a b)
    by_cases ha : a = i
    · simp only [if_pos ha, mulModel_add, mulModel_smul, LinearMap.add_apply,
        LinearMap.smul_apply] at h ⊢
      rw [modelScale_mulModel hq]
      generalize modelScale q i a m = s, modelD q i a m = d at h ⊢
      calc _ = (mulModel q i (reflectD q i a (lowerQ q i b)) s +
              mulModel q i (scaleQ q (reflectScale q i a) (twistQ q i b)) s) +
            (reflectTwist q i a • shiftModel q (mulModel q i (twistQ q i (reflectD q i a b)) s) +
              shiftModel q (mulModel q i (twistQ q i b) d) +
              mulModel q i (lowerQ q i b) d) := by abel
        _ = _ := by rw [h]; abel
    · simp only [if_neg ha, add_zero, mulModel_smul, LinearMap.smul_apply, map_zero] at h ⊢
      rw [h]
      abel

/-- **The derivations of the reflection act compatibly.** -/
theorem modelD_modelRep (hq : IsLargeBraiding q) (a : ι) (u : FreeAlgebra k ι) :
    ∀ m ∈ modelKer q i, modelD q i a (modelRep q i u m) =
      modelRep q i (rightD (reflect q i) a u) (modelScale q i a m) +
        modelRep q i u (modelD q i a m) := by
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    intro m _
    rw [rightD_algebraMap, map_zero, LinearMap.zero_apply, zero_add, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, LinearMap.smul_apply,
      Module.End.one_apply, Module.End.one_apply, map_smul]
  | grade1 j =>
    intro m hm
    rw [rightD_ι]
    by_cases hj : j = i
    · subst hj
      rw [modelRep_ι_self, modelD_shiftModel]
      by_cases ha : a = j <;> simp [ha, Ne.symm]
    · rw [modelRep_ι_of_ne hj, modelD_mulModel hq a (string_mem_derivKer hj _) hm,
        reflectD_string a hj]
      by_cases ha : j = a
      · simp [ha, mulModel_one]
      · simp [ha, show mulModel q i 0 = 0 from by
          simpa using mulModel_smul (q := q) (i := i) 0 0]
  | mul u v hu hv =>
    intro m hm
    rw [rightD_mul, map_mul, map_add, map_mul, map_mul, Module.End.mul_apply,
      LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
      hu _ (modelRep_mem_modelKer v m hm), hv m hm, map_add, modelScale_modelRep hq]
    abel
  | add u v hu hv =>
    intro m hm
    simp [hu m hm, hv m hm]
    abel

omit [Fintype ι] [Module.Finite k (NullQuotient q)] [CharZero k] in
/-- The constant term of a left derivative of a member of the kernel vanishes. -/
theorem constTerm_lowerQ {v : FreeAlgebra k ι} (hv : nullMk q v ∈ derivKer q i) :
    ∃ w, nullMk q w = lowerQ q i (nullMk q v) ∧ algebraMapInv w = 0 := by
  refine ⟨leftD q i (scaleHom (fun l => (q l i)⁻¹) v), by simp [lowerQ_apply, twistQ], ?_⟩
  rw [algebraMapInv_leftD]
  have h := twistQ_mem_derivKer hv
  rw [mem_derivKer, twistQ, scaleQ_nullMk, rightQ_nullMk, nullMk_eq_zero_iff] at h
  simpa using h []

variable (q) in
omit [Fintype ι] [Module.Finite k (NullQuotient q)] [CharZero k] in
/-- The constant term on the quotient. -/
theorem exists_constTerm : ∃ ε : NullQuotient q →ₐ[k] k, ∀ u, ε (nullMk q u) = algebraMapInv u :=
  ⟨RingQuot.liftAlgHom k ⟨algebraMapInv, fun x y h => by
    rw [h.2, map_zero]; simpa using h.1 []⟩, fun u => RingQuot.liftAlgHom_mkAlgHom_apply k _ _ u⟩

omit [Fintype ι] [Module.Finite k (NullQuotient q)] [CharZero k] in
/-- The constant term of the value on the unit is that of the element. -/
theorem constTerm_modelRep {ε : NullQuotient q →ₐ[k] k}
    (hε : ∀ u, ε (nullMk q u) = algebraMapInv u) (u : FreeAlgebra k ι) :
    ∀ m ∈ modelKer q i, ε (modelRep q i u m 0) = algebraMapInv u * ε (m 0) := by
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    intro m _
    simp [Algebra.algebraMap_eq_smul_one, algebraMapInv]
  | grade1 j =>
    intro m hm
    have hj' : algebraMapInv (FreeAlgebra.ι k j) = (0 : k) := by simp [algebraMapInv]
    rw [hj', zero_mul]
    by_cases hj : j = i
    · rw [hj, modelRep_ι_self, shiftModel, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), map_zero]
    · rw [modelRep_ι_of_ne hj, ← Finsupp.sum_single m, Finsupp.sum, map_sum,
        Finsupp.finsetSum_apply, map_sum]
      refine sum_eq_zero fun n _ => ?_
      suffices h : ∀ (n : ℕ), ∀ b ∈ derivKer q i, ∀ c,
          ε (mulModel q i b (Finsupp.single n c) 0) = if n = 0 then ε b * ε c else 0 by
        rw [h n _ (string_mem_derivKer hj _)]
        split_ifs
        · have h0 : algebraMapInv (adString q i j (stringLength q i j)) = (0 : k) := by
            cases stringLength q i j <;>
              simp [adString, adL_apply, algebraMapInv, mul_comm]
          rw [string, hε, h0, zero_mul]
        · rfl
      clear! m
      intro n b hb c
      induction n generalizing b c with
      | zero => simp
      | succ n ih =>
        rw [← shiftModel_single, mulModel_shiftModel, Finsupp.add_apply, map_add, shiftModel,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp), map_zero,
          zero_add, ih _ (lowerQ_mem_derivKer hb) c, if_neg (Nat.succ_ne_zero n)]
        split_ifs with hn
        · obtain ⟨v, rfl⟩ := nullMk_surjective q b
          obtain ⟨w, hw, hw'⟩ := constTerm_lowerQ hb
          rw [← hw, hε, hw', zero_mul]
        · rfl
  | mul u v hu hv =>
    intro m hm
    rw [map_mul, Module.End.mul_apply, hu _ (modelRep_mem_modelKer v m hm), hv m hm, map_mul,
      mul_assoc]
  | add u v hu hv =>
    intro m hm
    simp [hu m hm, hv m hm, add_mul]

/-- **An element that kills the unit of the model is null for the reflected braiding.** -/
theorem isNull_of_modelRep_eq_zero (hq : IsLargeBraiding q) {u : FreeAlgebra k ι}
    (hu : modelRep q i u (Finsupp.single 0 1) = 0) : IsNull (reflect q i) u := by
  obtain ⟨ε, hε⟩ := exists_constTerm q
  have h1 : Finsupp.single 0 (1 : NullQuotient q) ∈ modelKer q i :=
    single_mem_modelKer (one_mem _) 0
  intro w
  suffices h : modelRep q i (rightDWord (reflect q i) w u) (Finsupp.single 0 1) = 0 by
    have h' := constTerm_modelRep hε (rightDWord (reflect q i) w u) _ h1
    rw [h] at h'
    simpa using h'.symm
  induction w with
  | nil => exact hu
  | cons a w ih =>
    have h := modelD_modelRep hq a (rightDWord (reflect q i) w u) _ h1
    rw [ih, map_zero, modelD_single, modelScale_single] at h
    simpa [reflectD_one] using h.symm

omit [Fintype ι] in
/-- The kernel of the derivation is in the image of the free algebra. -/
theorem exists_modelRep_eq_mulModel (hq : IsLargeBraiding q) {b : NullQuotient q}
    (hb : b ∈ derivKer q i) : ∃ u, modelRep q i u = mulModel q i b := by
  rw [derivKer_eq_adjoin] at hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, n, hj, rfl⟩ := hx
    have h1 := diag_ne_one (q := q) i
    have hN := orderOf_diag_pos (q := q) i
    have hz : ∀ p, stringLength q i j < p → ∃ u, modelRep q i u = mulModel q i (string q i j p) :=
      fun p hp => ⟨0, by
        rw [string_eq_zero hj h1 hN hp, map_zero]
        simpa using (mulModel_smul (q := q) (i := i) 0 0).symm⟩
    rcases le_or_gt n (stringLength q i j) with hn | hn
    swap
    · exact hz n hn
    induction hn using Nat.decreasingInduction with
    | self => exact ⟨_, modelRep_ι_of_ne hj⟩
    | of_succ p hp ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨hlt, -, hedge⟩ := stringLength_spec h1 hN j
      set t := (q i i)⁻¹ ^ (p + 1) * (q j i)⁻¹
      set d := t * ((∑ r ∈ range (p + 1), q i i ^ r) * (1 - q i i ^ p * (q i j * q j i)))
      have hd : d ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hq.ne_zero i i)))
          (inv_ne_zero (hq.ne_zero j i))) (mul_ne_zero (geom_sum_ne_zero (by omega))
          (sub_ne_zero.2 (hedge p hp).symm))
      refine ⟨d⁻¹ • (u * FreeAlgebra.ι k i + (-t) • (FreeAlgebra.ι k i * u)),
        LinearMap.ext fun m => ?_⟩
      have hl : lowerQ q i (string q i j (p + 1)) = d • string q i j p := by
        rw [lowerQ_apply, twistQ_string, map_smul, leftQ_string_succ hj, smul_smul]
      rw [map_smul, map_add, map_smul, map_mul, map_mul, hu, modelRep_ι_self,
        LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
        Module.End.mul_apply, mulModel_shiftModel, twistQ_string, hl, mulModel_smul,
        mulModel_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, add_right_comm,
        ← add_smul, show (q i i)⁻¹ ^ (p + 1) * (q j i)⁻¹ = t from rfl, add_neg_cancel, zero_smul,
        zero_add, smul_smul, inv_mul_cancel₀ hd, one_smul]
  | algebraMap r =>
    refine ⟨algebraMap k _ r, LinearMap.ext fun m => ?_⟩
    simp [Algebra.algebraMap_eq_smul_one, mulModel_smul, mulModel_one]
  | add x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, hu, hv, mulModel_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u * v, LinearMap.ext fun m => by
      rw [map_mul, hu, hv, Module.End.mul_apply, mulModel_mul hq]⟩

end GarsideBaxter.FiniteGeneration.Pointed
