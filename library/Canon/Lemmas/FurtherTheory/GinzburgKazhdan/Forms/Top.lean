/-
The component of highest weight of a linear form with a weight decomposition.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Basic
import Mathlib.Order.Interval.Finset.Defs

/-!
# Top components

A finite group `W` acts on the domain `H` with invariants `R`, and the orbits of some characters
`O →ₐ[R] H` are numbered by a linear order.  A form with values in `R` whose weights lie in the
orbits up to `i` has a component for the `i`-th character; after multiplication by a fixed
denominator this component has values in `H`.

## Main definitions

* `WeightSystem`: the characters, their denominators and the condition at the walls.
* `WeightSystem.HasTop`: the relation between a form and its top component.
-/

noncomputable section

namespace FurtherTheory.GinzburgKazhdan

variable {R H O W L : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]
  [Group W] [MulSemiringAction W H] [SMulCommClass W R H]

variable (W) in
/-- Divisibility in `H` of elements of the invariant ring. -/
theorem dvd_of_algebraMap_dvd [Algebra.IsInvariant R H W] [IsDomain H] [FaithfulSMul R H]
    {r s : R} (hr : algebraMap R H r ≠ 0) (h : algebraMap R H r ∣ algebraMap R H s) : r ∣ s := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, rfl⟩ := Algebra.IsInvariant.isInvariant (A := R) (G := W) x fun w ↦ by
    have := congrArg (w • ·) hx
    simp only [smul_mul', smul_algebraMap] at this
    exact mul_left_cancel₀ hr (this.symm.trans hx)
  exact ⟨y, FaithfulSMul.algebraMap_injective R H (by rw [hx, map_mul])⟩

/-- The character `x ↦ w • χ x`. -/
def conjChar (w : W) (χ : O →ₐ[R] H) : O →ₐ[R] H :=
  (MulSemiringAction.toAlgHom R H w).comp χ

/-- Values of a conjugate character. -/
@[simp]
theorem conjChar_apply (w : W) (χ : O →ₐ[R] H) (x : O) : conjChar w χ x = w • χ x :=
  rfl

/-- Conjugation by a product. -/
theorem conjChar_mul (w w' : W) (χ : O →ₐ[R] H) :
    conjChar (w * w') χ = conjChar w (conjChar w' χ) :=
  AlgHom.ext fun _ ↦ mul_smul _ _ _

/-- Conjugation by one. -/
@[simp]
theorem conjChar_one (χ : O →ₐ[R] H) : conjChar (1 : W) χ = χ :=
  AlgHom.ext fun _ ↦ one_smul _ _

/-- Conjugation is injective. -/
theorem conjChar_injective (w : W) :
    Function.Injective (conjChar w : (O →ₐ[R] H) → O →ₐ[R] H) := fun χ ψ h ↦ by
  have := congrArg (conjChar w⁻¹) h
  rwa [← conjChar_mul, ← conjChar_mul, inv_mul_cancel, conjChar_one, conjChar_one] at this

open scoped Classical in
variable (W) in
/-- The conjugates of the characters with index in a finite set. -/
def orbitChars [Fintype W] (char : L → O →ₐ[R] H) (s : Finset L) : Finset (O →ₐ[R] H) :=
  (s ×ˢ (Finset.univ : Finset W)).image fun p ↦ conjChar p.2 (char p.1)

/-- Membership in the conjugates of characters. -/
theorem mem_orbitChars [Fintype W] {char : L → O →ₐ[R] H} {s : Finset L} {χ : O →ₐ[R] H} :
    χ ∈ orbitChars W char s ↔ ∃ j ∈ s, ∃ w : W, conjChar w (char j) = χ := by
  simp [orbitChars]

open scoped Classical in
variable (R H O W L) in
/-- Characters of `O` with values in `H`, indexed by a linear order with finite lower sets and
pairwise not conjugate under `W`, with denominators.  The condition at the walls: up to elements
`a 0`, `a 1` of the invariant ring `R` without common divisor in `H`, the denominator of a
character is a multiple of the product of its differences with the other characters of the orbits
up to its own. -/
structure WeightSystem [Fintype W] [LinearOrder L] [LocallyFiniteOrderBot L] where
  /-- The characters. -/
  char : L → O →ₐ[R] H
  /-- Characters of different indices are not conjugate. -/
  eq_of_conjChar_eq : ∀ i j (w : W), conjChar w (char i) = char j → i = j
  /-- The denominators. -/
  denom : L → H
  /-- The denominators do not vanish. -/
  denom_ne_zero : ∀ i, denom i ≠ 0
  /-- The denominators are invariant under the stabilisers of the characters. -/
  smul_denom : ∀ i (w : W), conjChar w (char i) = char i → w • denom i = denom i
  /-- The condition at the walls. -/
  exists_wall : ∀ i, ∃ (ξ : Fin 2 → O) (f : Fin 2 → H) (a : Fin 2 → R),
    (∀ k (w : W), conjChar w (char i) = char i → w • f k = f k) ∧
    (∀ k, Set.InjOn (fun χ : O →ₐ[R] H ↦ χ (ξ k)) (orbitChars W char (Finset.Iic i))) ∧
    (∀ k, algebraMap R H (a k) * denom i =
      f k * ∏ χ ∈ (orbitChars W char (Finset.Iic i)).erase (char i), (char i (ξ k) - χ (ξ k))) ∧
    algebraMap R H (a 0) ≠ 0 ∧
    ∀ h : H, algebraMap R H (a 0) ∣ algebraMap R H (a 1) * h → algebraMap R H (a 0) ∣ h

/-- In a linear order with finite lower sets the elements below a given one are those up to the
largest of them. -/
theorem exists_Iio_eq_Iic [LinearOrder L] [LocallyFiniteOrderBot L] {i : L}
    (hi : (Finset.Iio i).Nonempty) : ∃ k < i, Finset.Iio i = Finset.Iic k := by
  have hk := Finset.mem_Iio.mp ((Finset.Iio i).max'_mem hi)
  refine ⟨_, hk, Finset.ext fun x ↦ ⟨fun hx ↦ Finset.mem_Iic.mpr (Finset.le_max' _ _ hx),
    fun hx ↦ Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hx).trans_lt hk)⟩⟩

/-- Induction along the lower sets of a linear order with finite lower sets. -/
theorem induction_Iic [LinearOrder L] [LocallyFiniteOrderBot L] {P : Finset L → Prop} (h₀ : P ∅)
    (h : ∀ i, P (Finset.Iio i) → P (Finset.Iic i)) (i : L) :
    P (Finset.Iio i) ∧ P (Finset.Iic i) := by
  suffices hP : P (Finset.Iio i) from ⟨hP, h i hP⟩
  induction hn : (Finset.Iio i).card using Nat.strong_induction_on generalizing i with
  | _ n ih =>
  rcases (Finset.Iio i).eq_empty_or_nonempty with hi | hi
  · rwa [hi]
  · obtain ⟨k, hk, hki⟩ := exists_Iio_eq_Iic hi
    exact hki ▸ h k (ih _ (hn ▸ Finset.card_lt_card (Finset.Iio_ssubset_Iio hk)) k rfl)

section

variable {C : Type*} [AddCommGroup C] [Module R C] [Module O C]

/-- The form `c ↦ z (x • c)`. -/
def precomp [IsScalarTower R O C] (x : O) (z : C →ₗ[R] H) : C →ₗ[R] H :=
  z ∘ₗ Algebra.lsmul R R C x

/-- Values of a form precomposed with an operator. -/
@[simp]
theorem precomp_apply [IsScalarTower R O C] (x : O) (z : C →ₗ[R] H) (c : C) :
    precomp x z c = z (x • c) :=
  rfl

/-- The form `c ↦ w • z c`. -/
def conjForm (w : W) (z : C →ₗ[R] H) : C →ₗ[R] H :=
  (MulSemiringAction.toAlgHom R H w).toLinearMap ∘ₗ z

/-- Values of a conjugate form. -/
@[simp]
theorem conjForm_apply (w : W) (z : C →ₗ[R] H) (c : C) : conjForm w z c = w • z c :=
  rfl

/-- Conjugation moves the weight of an eigenform. -/
theorem conjForm_mem_eigenforms {w : W} {χ : O →ₐ[R] H} {z : C →ₗ[R] H}
    (h : z ∈ eigenforms C χ) : conjForm w z ∈ eigenforms C (conjChar w χ) := fun x c ↦ by
  rw [conjForm_apply, conjForm_apply, h x c, smul_mul', conjChar_apply]

variable [IsDomain H]

open scoped Classical in
/-- Conjugation moves the weights of a form. -/
theorem conjForm_mem_weightForms {w : W} {F : Finset (O →ₐ[R] H)} {z : C →ₗ[R] H}
    (h : z ∈ weightForms C F) : conjForm w z ∈ weightForms C (F.image (conjChar w)) := by
  obtain ⟨d, hd, y, hy, hz⟩ := h
  refine ⟨w • d, fun h ↦ hd ((smul_eq_zero_iff_eq w).mp h),
    fun χ ↦ conjForm w (y (conjChar w⁻¹ χ)), fun χ ↦ ?_, ?_⟩
  · have := conjForm_mem_eigenforms (w := w) (hy (conjChar w⁻¹ χ))
    rwa [← conjChar_mul, mul_inv_cancel, conjChar_one] at this
  · rw [Finset.sum_image (conjChar_injective w).injOn]
    ext c
    have := congrArg (w • ·) (LinearMap.congr_fun hz c)
    simp only [LinearMap.smul_apply, smul_eq_mul, smul_mul', LinearMap.sum_apply,
      Finset.smul_sum] at this
    simp only [LinearMap.smul_apply, smul_eq_mul, conjForm_apply, LinearMap.sum_apply, this,
      ← conjChar_mul, inv_mul_cancel, conjChar_one]

variable [IsScalarTower R O C]

open scoped Classical in
/-- The difference of an operator and its eigenvalue removes a weight. -/
theorem precomp_sub_mem_weightForms {F : Finset (O →ₐ[R] H)} {z : C →ₗ[R] H}
    (h : z ∈ weightForms C F) (χ : O →ₐ[R] H) (x : O) :
    precomp x z - χ x • z ∈ weightForms C (F.erase χ) := by
  obtain ⟨d, hd, y, hy, hz⟩ := h
  refine ⟨d, hd, fun φ ↦ (φ x - χ x) • y φ, fun φ ↦ Submodule.smul_mem _ _ (hy φ), ?_⟩
  have h0 : ∑ φ ∈ F.erase χ, (φ x - χ x) • y φ = ∑ φ ∈ F, (φ x - χ x) • y φ :=
    Finset.sum_subset (Finset.erase_subset _ _) fun φ hφ hφ' ↦ by
      rw [show φ = χ from by_contra fun h ↦ hφ' (Finset.mem_erase.mpr ⟨h, hφ⟩), sub_self,
        zero_smul]
  rw [h0]
  ext c
  have h₁ := LinearMap.congr_fun hz (x • c)
  have h₂ := LinearMap.congr_fun hz c
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, fun φ ↦ hy φ x c] at h₁ h₂
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, precomp_apply, smul_eq_mul, mul_sub,
    LinearMap.sum_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination h₁ - χ x * h₂

/-- Operators keep the weights. -/
theorem precomp_mem_weightForms {F : Finset (O →ₐ[R] H)} {z : C →ₗ[R] H}
    (h : z ∈ weightForms C F) (x : O) : precomp x z ∈ weightForms C F := by
  obtain ⟨d, hd, y, hy, hz⟩ := h
  refine ⟨d, hd, fun φ ↦ φ x • y φ, fun φ ↦ Submodule.smul_mem _ _ (hy φ), ?_⟩
  ext c
  have h₁ := LinearMap.congr_fun hz (x • c)
  simpa only [LinearMap.smul_apply, precomp_apply, smul_eq_mul, LinearMap.sum_apply,
    fun φ ↦ hy φ x c] using h₁

end

namespace WeightSystem

variable [Fintype W] [LinearOrder L] [LocallyFiniteOrderBot L] (S : WeightSystem R H O W L)

/-- The characters in the orbits with index in `s`. -/
abbrev weights (s : Finset L) : Finset (O →ₐ[R] H) :=
  orbitChars W S.char s

/-- The orbits up to `i` contain the character `i`. -/
theorem char_mem_weights {i : L} {s : Finset L} (h : i ∈ s) : S.char i ∈ S.weights s :=
  mem_orbitChars.mpr ⟨i, h, 1, conjChar_one _⟩

/-- More indices give more weights. -/
theorem weights_mono {s t : Finset L} (h : s ⊆ t) : S.weights s ⊆ S.weights t := fun _ hχ ↦ by
  obtain ⟨j, hj, hw⟩ := mem_orbitChars.mp hχ
  exact mem_orbitChars.mpr ⟨j, h hj, hw⟩

open scoped Classical in
/-- The set of weights is stable under conjugation. -/
theorem image_weights (w : W) (s : Finset L) :
    (S.weights s).image (conjChar w) = S.weights s := by
  refine Finset.eq_of_subset_of_card_le (fun χ hχ ↦ ?_)
    (Finset.card_image_of_injective _ (conjChar_injective w)).ge
  obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hχ
  obtain ⟨j, hj, w', rfl⟩ := mem_orbitChars.mp hψ
  exact mem_orbitChars.mpr ⟨j, hj, w * w', conjChar_mul _ _ _⟩

variable {C : Type*} [AddCommGroup C] [Module R C] [Module O C] [IsDomain H]

open scoped Classical in
/-- The eigenform `α` is the top component of the form `z` at the index `i`, multiplied by the
denominator. -/
def HasTop (i : L) (z α : C →ₗ[R] H) : Prop :=
  α ∈ eigenforms C (S.char i) ∧
    S.denom i • z - α ∈ weightForms C ((S.weights (Finset.Iic i)).erase (S.char i))

variable {S}

namespace HasTop

variable {i : L} {z z' α α' : C →ₗ[R] H}

/-- The top component is unique. -/
theorem unique (h : S.HasTop i z α) (h' : S.HasTop i z α') : α = α' := by
  classical
  have := sub_mem h'.2 h.2
  rw [sub_sub_sub_cancel_left] at this
  exact sub_eq_zero.mp (eq_zero_of_mem_eigenforms_of_mem_weightForms (sub_mem h.1 h'.1) this
    fun h ↦ (Finset.mem_erase.mp h).1 rfl)

/-- Top components add up. -/
theorem add (h : S.HasTop i z α) (h' : S.HasTop i z' α') : S.HasTop i (z + z') (α + α') :=
  ⟨add_mem h.1 h'.1, by
    have := add_mem h.2 h'.2
    rwa [sub_add_sub_comm, ← smul_add] at this⟩

/-- Top components and multiplication by scalars. -/
theorem smul (h : S.HasTop i z α) (a : H) : S.HasTop i (a • z) (a • α) :=
  ⟨Submodule.smul_mem _ _ h.1, by
    have := Submodule.smul_mem _ a h.2
    rwa [smul_sub, smul_comm] at this⟩

/-- Top components and division by scalars. -/
theorem of_smul {a : H} (ha : a ≠ 0) (h : S.HasTop i (a • z) (a • α)) : S.HasTop i z α :=
  ⟨mem_eigenforms_of_smul_mem ha h.1, mem_weightForms_of_smul_mem ha (by
    rw [smul_sub, smul_comm]
    exact h.2)⟩

/-- Top components and differences. -/
theorem sub (h : S.HasTop i z α) (h' : S.HasTop i z' α') : S.HasTop i (z - z') (α - α') :=
  ⟨sub_mem h.1 h'.1, by
    rw [smul_sub, sub_sub_sub_comm]
    exact sub_mem h.2 h'.2⟩

/-- A form with a top component has its weights in the orbits up to the index. -/
theorem mem_weightForms (h : S.HasTop i z α) : z ∈ weightForms C (S.weights (Finset.Iic i)) := by
  classical
  refine mem_weightForms_of_smul_mem (S.denom_ne_zero i) ?_
  have := add_mem (weightForms_mono (Finset.erase_subset _ _) h.2)
    (eigenforms_le_weightForms (S.char_mem_weights (Finset.mem_Iic.mpr le_rfl)) h.1)
  rwa [sub_add_cancel] at this

end HasTop

end WeightSystem

section

variable {C : Type*} [AddCommGroup C] [Module R C] [Module O C] [IsScalarTower R O C] [IsDomain H]

open scoped Classical in
/-- The product of the differences of an operator and its eigenvalues at the characters in `T`
removes these weights and multiplies the component of any other character `χ` by the product of
the differences of the eigenvalues. -/
theorem exists_sub_prod_smul_mem_weightForms {F : Finset (O →ₐ[R] H)} {z : C →ₗ[R] H}
    (h : z ∈ weightForms C F) (χ : O →ₐ[R] H) (ξ : O) (T : Finset (O →ₐ[R] H)) :
    ∃ β ∈ weightForms C (F \ T), β - (∏ ψ ∈ T, (χ ξ - ψ ξ)) • z ∈ weightForms C (F.erase χ) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨z, by simpa using h, by simp⟩
  | insert φ T hφ ih =>
    obtain ⟨β, hβ, hβz⟩ := ih
    refine ⟨precomp ξ β - φ ξ • β, ?_, ?_⟩
    · rw [Finset.sdiff_insert]
      exact precomp_sub_mem_weightForms hβ φ ξ
    · have h₁ := sub_mem (precomp_mem_weightForms hβz ξ) (Submodule.smul_mem _ (φ ξ) hβz)
      have h₂ := Submodule.smul_mem _ (∏ ψ ∈ T, (χ ξ - ψ ξ)) (precomp_sub_mem_weightForms h χ ξ)
      refine (congrArg (· ∈ weightForms C (F.erase χ)) (LinearMap.ext fun c ↦ ?_)).mp
        (add_mem h₁ h₂)
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, precomp_apply,
        smul_eq_mul, Finset.prod_insert hφ]
      ring

namespace WeightSystem

variable [Fintype W] [LinearOrder L] [LocallyFiniteOrderBot L] (S : WeightSystem R H O W L)

/-- A form with weights in the orbits up to `i` has a top component with values in `H`. -/
theorem exists_hasTop {i : L} {z : C →ₗ[R] H}
    (h : z ∈ weightForms C (S.weights (Finset.Iic i))) : ∃ α, S.HasTop i z α := by
  classical
  obtain ⟨ξ, f, a, -, -, hwall, ha, hdvd⟩ := S.exists_wall i
  have hi := S.char_mem_weights (Finset.mem_Iic.mpr (le_refl i))
  have key : ∀ k, ∃ γ ∈ eigenforms C (S.char i), γ - (algebraMap R H (a k) * S.denom i) • z ∈
      weightForms C ((S.weights (Finset.Iic i)).erase (S.char i)) := fun k ↦ by
    obtain ⟨β, hβ, hβz⟩ := exists_sub_prod_smul_mem_weightForms h (S.char i) (ξ k)
      ((S.weights (Finset.Iic i)).erase (S.char i))
    rw [Finset.sdiff_erase_self hi] at hβ
    refine ⟨f k • β, Submodule.smul_mem _ _ (mem_eigenforms_of_mem_weightForms_singleton hβ), ?_⟩
    have := Submodule.smul_mem _ (f k) hβz
    rwa [smul_sub, smul_smul, ← hwall k] at this
  choose γ hγ hγz using key
  have h01 : algebraMap R H (a 1) • γ 0 - algebraMap R H (a 0) • γ 1 = 0 := by
    refine eq_zero_of_mem_eigenforms_of_mem_weightForms
      (sub_mem (Submodule.smul_mem _ _ (hγ 0)) (Submodule.smul_mem _ _ (hγ 1))) ?_
      (Finset.notMem_erase (S.char i) (S.weights (Finset.Iic i)))
    refine (congrArg (· ∈ weightForms C _) (LinearMap.ext fun c ↦ ?_)).mp
      (sub_mem (Submodule.smul_mem _ (algebraMap R H (a 1)) (hγz 0))
        (Submodule.smul_mem _ (algebraMap R H (a 0)) (hγz 1)))
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨α, hα⟩ := exists_smul_eq_of_forall_dvd ha (z := γ 0) fun c ↦ hdvd _
    ⟨γ 1 c, sub_eq_zero.mp (LinearMap.congr_fun h01 c)⟩
  refine ⟨α, mem_eigenforms_of_smul_mem ha (hα ▸ hγ 0), ?_⟩
  refine mem_weightForms_of_smul_mem ha ?_
  rw [← neg_mem_iff]
  refine (congrArg (· ∈ weightForms C _) (LinearMap.ext fun c ↦ ?_)).mp (hγz 0)
  rw [← hα]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.neg_apply]
  ring

end WeightSystem

end

section

variable {C : Type*} [AddCommGroup C] [Module R C]

variable (H) in
/-- A form with values in `R`, seen in `H`. -/
def extendForm : (C →ₗ[R] R) →ₗ[R] C →ₗ[R] H :=
  LinearMap.llcomp R C R H (Algebra.linearMap R H)

/-- Values of a form seen in `H`. -/
@[simp]
theorem extendForm_apply (z : C →ₗ[R] R) (c : C) : extendForm H z c = algebraMap R H (z c) :=
  rfl

/-- A form with values in `R` is invariant under `W`. -/
theorem conjForm_extendForm (w : W) (z : C →ₗ[R] R) :
    conjForm w (extendForm H z) = extendForm H z :=
  LinearMap.ext fun _ ↦ smul_algebraMap _ _

namespace WeightSystem

variable [Fintype W] [LinearOrder L] [LocallyFiniteOrderBot L] {S : WeightSystem R H O W L}
  [Module O C] [IsDomain H]

/-- The top component of a form with values in `R` is invariant under the stabiliser of the
character. -/
theorem HasTop.smul_apply {i : L} {z : C →ₗ[R] R} {α : C →ₗ[R] H}
    (h : S.HasTop i (extendForm H z) α) {w : W} (hw : conjChar w (S.char i) = S.char i) (c : C) :
    w • α c = α c := by
  classical
  have h' : S.HasTop i (extendForm H z) (conjForm w α) := by
    refine ⟨hw ▸ conjForm_mem_eigenforms h.1, ?_⟩
    have := conjForm_mem_weightForms (w := w) h.2
    rw [Finset.image_erase (conjChar_injective w), hw, S.image_weights] at this
    refine (congrArg (· ∈ weightForms C _) (LinearMap.ext fun c ↦ ?_)).mp this
    simp only [conjForm_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, smul_sub,
      smul_mul', S.smul_denom i w hw, extendForm_apply, smul_algebraMap]
  exact (LinearMap.congr_fun (h.unique h') c).symm

/-- A form with weights in the orbits below an index has top component zero there. -/
theorem hasTop_zero {i : L} {z : C →ₗ[R] H} (h : z ∈ weightForms C (S.weights (Finset.Iio i))) :
    S.HasTop i z 0 := by
  classical
  refine ⟨zero_mem _, ?_⟩
  rw [sub_zero]
  refine Submodule.smul_mem _ _ (weightForms_mono (fun χ hχ ↦ ?_) h)
  obtain ⟨j, hj, w, rfl⟩ := mem_orbitChars.mp hχ
  have hj := Finset.mem_Iio.mp hj
  exact Finset.mem_erase.mpr ⟨fun h ↦ hj.ne (S.eq_of_conjChar_eq j i w h),
    mem_orbitChars.mpr ⟨j, Finset.mem_Iic.mpr hj.le, w, rfl⟩⟩

/-- A form with values in `R` with top component zero has its weights in the orbits below. -/
theorem HasTop.mem_weightForms_Iio {i : L} {z : C →ₗ[R] R}
    (h : S.HasTop i (extendForm H z) 0) :
    extendForm H z ∈ weightForms C (S.weights (Finset.Iio i)) := by
  classical
  have h0 : extendForm H z ∈ weightForms C ((S.weights (Finset.Iic i)).erase (S.char i)) := by
    have := h.2
    rw [sub_zero] at this
    exact mem_weightForms_of_smul_mem (S.denom_ne_zero i) this
  have key (T : Finset W) : extendForm H z ∈
      weightForms C (S.weights (Finset.Iic i) \ T.image fun w ↦ conjChar w (S.char i)) := by
    induction T using Finset.induction_on with
    | empty => simpa using h.mem_weightForms
    | insert w T _ ih =>
      have := conjForm_mem_weightForms (w := w) h0
      rw [conjForm_extendForm, Finset.image_erase (conjChar_injective w), S.image_weights] at this
      refine weightForms_mono (fun χ hχ ↦ ?_) (mem_weightForms_inter ih this)
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase] at hχ
      rw [Finset.mem_sdiff, Finset.image_insert, Finset.mem_insert, not_or]
      exact ⟨hχ.1.1, hχ.2.1, hχ.1.2⟩
  refine weightForms_mono (fun χ hχ ↦ ?_) (key Finset.univ)
  obtain ⟨hχ, hχ'⟩ := Finset.mem_sdiff.mp hχ
  obtain ⟨j, hj, w, rfl⟩ := mem_orbitChars.mp hχ
  refine mem_orbitChars.mpr ⟨j, Finset.mem_Iio.mpr ?_, w, rfl⟩
  refine lt_of_le_of_ne (Finset.mem_Iic.mp hj) fun hij ↦ hχ' ?_
  exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, by rw [hij]⟩

end WeightSystem

end

end FurtherTheory.GinzburgKazhdan
