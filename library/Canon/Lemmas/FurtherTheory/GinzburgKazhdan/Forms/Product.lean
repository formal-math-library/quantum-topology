/-
Top components of the forms on a tensor product.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Bezout

/-!
# Modules with all top components

Let `S` be a weight system.  A module over `O` is full when every possible top component is the
top component of a form with values in `R`, and when the possible top components at each index
have a finite dual basis.  The tensor product over `O` of two full modules is full.

## Main definitions

* `WeightSystem.IsTopForm`: the possible top components.
* `WeightSystem.IsFull`: full modules.

## Main results

* `WeightSystem.IsFull.tensor`: tensor products of full modules are full.
-/

noncomputable section

open TensorProduct

namespace FurtherTheory.GinzburgKazhdan

namespace WeightSystem

variable {R H O W L : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]
  [Group W] [MulSemiringAction W H] [SMulCommClass W R H] [Fintype W] [LinearOrder L]
  [LocallyFiniteOrderBot L] (S : WeightSystem R H O W L)

/-- The element `h` is fixed by the stabiliser of the character `i`. -/
def IsStable (i : L) (h : H) : Prop :=
  ∀ w : W, conjChar w (S.char i) = S.char i → w • h = h

variable {S} in
/-- Sums of stable elements are stable. -/
theorem IsStable.add {i : L} {h h' : H} (hh : S.IsStable i h) (hh' : S.IsStable i h') :
    S.IsStable i (h + h') := fun w hw ↦ by rw [smul_add, hh w hw, hh' w hw]

variable {S} in
/-- Products of stable elements are stable. -/
theorem IsStable.mul {i : L} {h h' : H} (hh : S.IsStable i h) (hh' : S.IsStable i h') :
    S.IsStable i (h * h') := fun w hw ↦ by rw [smul_mul', hh w hw, hh' w hw]

/-- Zero is stable. -/
theorem isStable_zero (i : L) : S.IsStable i 0 := fun _ _ ↦ smul_zero _

variable {A B C : Type*} [AddCommGroup C] [Module R C] [Module O C]

/-- The possible top components at the index `i`: the eigenforms for the character `i` with
values fixed by its stabiliser. -/
structure IsTopForm (i : L) (α : C →ₗ[R] H) : Prop where
  /-- The form is an eigenform. -/
  mem_eigenforms : α ∈ eigenforms C (S.char i)
  /-- The values are fixed by the stabiliser. -/
  isStable : ∀ c, S.IsStable i (α c)

variable (C) in
/-- A module over `O` is full when the possible top components at each index have a finite dual
basis and every one of them is the top component of a form with values in `R`. -/
structure IsFull [IsDomain H] : Prop where
  /-- The possible top components have a finite dual basis. -/
  exists_basis : ∀ i, ∃ (n : ℕ) (β : Fin n → C →ₗ[R] H) (t : Fin n → C →₀ H),
    (∀ j, S.IsTopForm i (β j)) ∧ (∀ j c, S.IsStable i (t j c)) ∧
      ∀ α, S.IsTopForm i α → α = ∑ j, ((t j).sum fun c h ↦ h * α c) • β j
  /-- Every possible top component occurs. -/
  exists_hasTop : ∀ i α, S.IsTopForm i α → ∃ z : C →ₗ[R] R, S.HasTop i (extendForm H z) α

variable {S}

namespace IsTopForm

variable {i : L} {α α' : C →ₗ[R] H}

/-- Sums of possible top components. -/
theorem add (h : S.IsTopForm i α) (h' : S.IsTopForm i α') : S.IsTopForm i (α + α') :=
  ⟨add_mem h.1 h'.1, fun c ↦ (h.2 c).add (h'.2 c)⟩

/-- Stable multiples of possible top components. -/
theorem smul (h : S.IsTopForm i α) {a : H} (ha : S.IsStable i a) : S.IsTopForm i (a • α) :=
  ⟨Submodule.smul_mem _ _ h.1, fun c ↦ ha.mul (h.2 c)⟩

/-- A possible top component may be divided by an element of `R`. -/
theorem of_smul [IsDomain H] {r : R} (hr : algebraMap R H r ≠ 0)
    (h : S.IsTopForm i (algebraMap R H r • α)) : S.IsTopForm i α :=
  ⟨mem_eigenforms_of_smul_mem hr h.1, fun c w hw ↦ by
    have := h.2 c w hw
    rw [LinearMap.smul_apply, smul_eq_mul, smul_mul', smul_algebraMap] at this
    exact mul_left_cancel₀ hr this⟩

end IsTopForm

/-- Zero is a possible top component. -/
theorem isTopForm_zero (i : L) : S.IsTopForm i (0 : C →ₗ[R] H) :=
  ⟨zero_mem _, fun _ ↦ S.isStable_zero i⟩

/-- Finite sums of possible top components. -/
theorem isTopForm_sum {ι : Type*} (s : Finset ι) {i : L} {α : ι → C →ₗ[R] H}
    (h : ∀ j ∈ s, S.IsTopForm i (α j)) : S.IsTopForm i (∑ j ∈ s, α j) :=
  Finset.sum_induction _ _ (fun _ _ ↦ IsTopForm.add) (isTopForm_zero i) h

variable [IsDomain H]

/-- The top component of a finite sum. -/
theorem hasTop_sum {ι : Type*} (s : Finset ι) {i : L} {z α : ι → C →ₗ[R] H}
    (h : ∀ j ∈ s, S.HasTop i (z j) (α j)) : S.HasTop i (∑ j ∈ s, z j) (∑ j ∈ s, α j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact hasTop_zero (zero_mem _)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun l hl ↦ h l (Finset.mem_insert_of_mem hl))

/-- The top component of a form with values in `R` is a possible one. -/
theorem HasTop.isTopForm {i : L} {z : C →ₗ[R] R} {α : C →ₗ[R] H}
    (h : S.HasTop i (extendForm H z) α) : S.IsTopForm i α :=
  ⟨h.1, fun c _ hw ↦ h.smul_apply hw c⟩

open scoped Classical in
/-- A form with a top component as a sum of eigenforms. -/
theorem HasTop.exists_sum {i : L} {z α : C →ₗ[R] H} (h : S.HasTop i z α) :
    ∃ d : H, d ≠ 0 ∧ ∃ y : (O →ₐ[R] H) → C →ₗ[R] H, (∀ χ, y χ ∈ eigenforms C χ) ∧
      y (S.char i) = d • α ∧ (d * S.denom i) • z = ∑ χ ∈ S.weights (Finset.Iic i), y χ := by
  obtain ⟨d, hd, y, hy, hz⟩ := h.2
  refine ⟨d, hd, Function.update y (S.char i) (d • α), fun χ ↦ ?_, Function.update_self .., ?_⟩
  · rcases eq_or_ne χ (S.char i) with rfl | hχ
    · rw [Function.update_self]
      exact Submodule.smul_mem _ _ h.1
    · rw [Function.update_of_ne hχ]
      exact hy χ
  · rw [← Finset.add_sum_erase _ _ (S.char_mem_weights (Finset.mem_Iic.mpr le_rfl)),
      Function.update_self, Finset.sum_congr rfl fun χ hχ ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hχ) _ _, ← hz, smul_sub, mul_smul,
      add_sub_cancel]

variable [FaithfulSMul R H] [Algebra.IsInvariant R H W] [AddCommGroup A] [Module R A] [Module O A]
  [IsScalarTower R O A] [AddCommGroup B] [Module R B] [Module O B] [IsScalarTower R O B]

open scoped Classical in
/-- The Bezout product has as top component a multiple of the product of the top components. -/
theorem exists_hasTop_bezout {i : L} {ξ : O} {f : H} {r : R}
    (hξ : Set.InjOn (fun χ : O →ₐ[R] H ↦ χ ξ) (S.weights (Finset.Iic i)))
    (hr : algebraMap R H r * S.denom i =
      f * ∏ χ ∈ (S.weights (Finset.Iic i)).erase (S.char i), (S.char i ξ - χ ξ))
    {a : A →ₗ[R] R} {b : B →ₗ[R] R} {α : A →ₗ[R] H} {β : B →ₗ[R] H}
    (hα : α ∈ eigenforms A (S.char i)) (hβ : β ∈ eigenforms B (S.char i))
    (ha : S.HasTop i (extendForm H a) (f • α)) (hb : S.HasTop i (extendForm H b) β) :
    ∃ m : A ⊗[O] B →ₗ[R] R,
      S.HasTop i (extendForm H m) (algebraMap R H r • tensorForm hα hβ) := by
  obtain ⟨d, hd, y, hy, hyi, hyz⟩ := ha.exists_sum
  obtain ⟨d', hd', y', hy', hyi', hyz'⟩ := hb.exists_sum
  have he := S.denom_ne_zero i
  obtain ⟨m, hm⟩ := exists_bezoutForm (fun w : W ↦ S.image_weights w (Finset.Iic i)) hξ
    (mul_ne_zero hd he) (mul_ne_zero hd' he) hy hy' hyz hyz'
  refine ⟨m, Submodule.smul_mem _ _ (tensorForm_mem_eigenforms hα hβ), d * d' * S.denom i,
    mul_ne_zero (mul_ne_zero hd hd') he, fun χ ↦
      (∏ ψ ∈ (S.weights (Finset.Iic i)).erase χ, (χ ξ - ψ ξ)) • tensorForm (hy χ) (hy' χ),
    fun χ ↦ Submodule.smul_mem _ _ (tensorForm_mem_eigenforms _ _), ?_⟩
  rw [← Finset.add_sum_erase _ _ (S.char_mem_weights (Finset.mem_Iic.mpr le_rfl))] at hm
  refine ext_balanced fun u v ↦ ?_
  have h := LinearMap.congr_fun hm (u ⊗ₜ v)
  have h₁ := LinearMap.congr_fun hyi u
  have h₂ := LinearMap.congr_fun hyi' v
  simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, tensorForm_tmul] at h h₁ h₂
  rw [h₁, h₂] at h
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, tensorForm_tmul]
  linear_combination h - d * d' * α u * β v * hr

omit [FaithfulSMul R H] [Algebra.IsInvariant R H W] [Module R B] [IsScalarTower R O B]
  [IsDomain H] in
/-- The restriction of a possible top component to a slice `A ⊗ b`. -/
theorem IsTopForm.pull {i : L} {τ : A →ₗ[R] H} (h : S.IsTopForm i τ) {A' : Type*}
    [AddCommGroup A'] [Module R A'] [Module O A'] [IsScalarTower R O A'] (g : A' →ₗ[O] A) :
    S.IsTopForm i (pullForm g τ) :=
  ⟨pullForm_mem_eigenforms g h.1, fun a ↦ h.2 (g a)⟩

omit [Algebra.IsInvariant R H W] [FaithfulSMul R H] [IsScalarTower R O A] in
/-- If the top components of two forms satisfy a relation with coefficients `r₀` and `r₁` without
common divisor, the combination of the forms is one of forms with lower weights. -/
theorem exists_lower_of_smul_add_smul_eq_zero (hA : S.IsFull A) {r₀ r₁ : R}
    (hr₀ : algebraMap R H r₀ ≠ 0)
    (hdvd : ∀ h : H, algebraMap R H r₀ ∣ algebraMap R H r₁ * h → algebraMap R H r₀ ∣ h) {k : L}
    {p q : A →ₗ[R] R} {P Q : A →ₗ[R] H} (hp : S.HasTop k (extendForm H p) P)
    (hq : S.HasTop k (extendForm H q) Q)
    (h : algebraMap R H r₀ • P + algebraMap R H r₁ • Q = 0) :
    ∃ p' q' : A →ₗ[R] R, extendForm H p' ∈ weightForms _ (S.weights (Finset.Iio k)) ∧
      extendForm H q' ∈ weightForms _ (S.weights (Finset.Iio k)) ∧
        r₀ • p + r₁ • q = r₀ • p' + r₁ • q' := by
  have h (a : A) : algebraMap R H r₀ * P a + algebraMap R H r₁ * Q a = 0 := by
    simpa [Algebra.smul_def] using LinearMap.congr_fun h a
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_forall_dvd hr₀ (z := Q) fun a ↦ hdvd _
    ⟨-P a, by linear_combination h a⟩
  obtain ⟨y, hy⟩ := hA.exists_hasTop k ρ (IsTopForm.of_smul hr₀ (hρ ▸ hq.isTopForm))
  have hP : P + algebraMap R H r₁ • ρ = 0 := LinearMap.ext fun a ↦ mul_left_cancel₀ hr₀ (by
    have h₁ := LinearMap.congr_fun hρ a
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h₁ ⊢
    linear_combination h a + algebraMap R H r₁ * h₁)
  refine ⟨p + r₁ • y, q - r₀ • y, HasTop.mem_weightForms_Iio (i := k) ?_,
    HasTop.mem_weightForms_Iio (i := k) ?_, ?_⟩
  · have := hp.add (hy.smul (algebraMap R H r₁))
    rw [hP] at this
    simpa [algebraMap_smul] using this
  · have := hq.sub (hy.smul (algebraMap R H r₀))
    rw [hρ, sub_self] at this
    simpa [algebraMap_smul] using this
  · module

omit [Algebra.IsInvariant R H W] in
/-- Let a form on `A ⊗[O] B` have its weights in the orbits below `i`, where products of possible
top components occur.  If it is a combination of `r₀` and `r₁` on every slice `A ⊗ b`, with
coefficients that have their weights in the orbits below `i`, it is such a combination itself. -/
theorem exists_eq_smul_add_smul (hA : S.IsFull A) (hB : S.IsFull B) {r₀ r₁ : R}
    (hr₀ : algebraMap R H r₀ ≠ 0)
    (hdvd : ∀ h : H, algebraMap R H r₀ ∣ algebraMap R H r₁ * h → algebraMap R H r₀ ∣ h) (i : L)
    (ih : ∀ k < i, ∀ (α : A →ₗ[R] H) (β : B →ₗ[R] H) (hα : S.IsTopForm k α)
      (hβ : S.IsTopForm k β), ∃ m : A ⊗[O] B →ₗ[R] R,
        S.HasTop k (extendForm H m) (tensorForm hα.1 hβ.1))
    (z : A ⊗[O] B →ₗ[R] R) (hz : extendForm H z ∈ weightForms _ (S.weights (Finset.Iio i)))
    (hzb : ∀ b, ∃ p q : A →ₗ[R] R, extendForm H p ∈ weightForms _ (S.weights (Finset.Iio i)) ∧
      extendForm H q ∈ weightForms _ (S.weights (Finset.Iio i)) ∧
        pullForm ((TensorProduct.mk O A B).flip b) z = r₀ • p + r₁ • q) :
    ∃ p q : A ⊗[O] B →ₗ[R] R, extendForm H p ∈ weightForms _ (S.weights (Finset.Iio i)) ∧
      extendForm H q ∈ weightForms _ (S.weights (Finset.Iio i)) ∧ z = r₀ • p + r₁ • q := by
  classical
  induction hn : (Finset.Iio i).card using Nat.strong_induction_on generalizing i z with
  | _ n IH =>
  rcases (Finset.Iio i).eq_empty_or_nonempty with hi | hi
  · have h0 : extendForm H z = 0 := by
      refine eq_zero_of_mem_weightForms_empty (O := O) ?_
      rw [hi] at hz
      exact hz
    refine ⟨0, 0, by simp, by simp, LinearMap.ext fun c ↦ ?_⟩
    simpa using FaithfulSMul.algebraMap_injective R H ((LinearMap.congr_fun h0 c).trans
      (map_zero (algebraMap R H)).symm)
  obtain ⟨k, hki, hkI⟩ := exists_Iio_eq_Iic hi
  rw [hkI] at hz hzb
  obtain ⟨τ, hτ⟩ := S.exists_hasTop hz
  obtain ⟨N, β, t, hβ, ht, hβt⟩ := hB.exists_basis k
  choose p q hp hq hpq using hzb
  choose P hP using fun b ↦ S.exists_hasTop (hp b)
  choose Q hQ using fun b ↦ S.exists_hasTop (hq b)
  have hα (j : Fin N) : S.IsTopForm k ((t j).sum fun b h ↦ h • P b) :=
    isTopForm_sum _ fun b _ ↦ (hP b).isTopForm.smul (ht j b)
  have hα' (j : Fin N) : S.IsTopForm k ((t j).sum fun b h ↦ h • Q b) :=
    isTopForm_sum _ fun b _ ↦ (hQ b).isTopForm.smul (ht j b)
  choose m hm using fun j ↦ ih k hki _ _ (hα j) (hβ j)
  choose m' hm' using fun j ↦ ih k hki _ _ (hα' j) (hβ j)
  have hM := hasTop_sum Finset.univ fun j _ ↦ hm j
  have hM' := hasTop_sum Finset.univ fun j _ ↦ hm' j
  rw [← map_sum] at hM hM'
  have hzb (b : B) : pullForm ((TensorProduct.mk O A B).flip b) (extendForm H z) =
      algebraMap R H r₀ • extendForm H (p b) + algebraMap R H r₁ • extendForm H (q b) :=
    LinearMap.ext fun a ↦ by
      simpa [Algebra.smul_def] using congrArg (algebraMap R H) (LinearMap.congr_fun (hpq b) a)
  have hτb (a : A) (b : B) :
      τ (a ⊗ₜ b) = algebraMap R H r₀ * P b a + algebraMap R H r₁ * Q b a := by
    have := hτ.pull ((TensorProduct.mk O A B).flip b)
    rw [hzb] at this
    exact LinearMap.congr_fun (this.unique (((hP b).smul _).add ((hQ b).smul _))) a
  have hτs : τ = algebraMap R H r₀ • ∑ j, tensorForm (hα j).1 (hβ j).1 +
      algebraMap R H r₁ • ∑ j, tensorForm (hα' j).1 (hβ j).1 := by
    refine ext_balanced fun a b ↦ ?_
    have h := LinearMap.congr_fun (hβt _ (hτ.isTopForm.pull (TensorProduct.mk O A B a))) b
    simp only [pullForm_apply, TensorProduct.mk_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, hτb, Finsupp.sum] at h
    rw [hτb, h]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
      tensorForm_tmul, Finsupp.sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hz' : S.HasTop k (extendForm H (z - r₀ • ∑ j, m j - r₁ • ∑ j, m' j)) 0 := by
    have := (hτ.sub (hM.smul (algebraMap R H r₀))).sub (hM'.smul (algebraMap R H r₁))
    rw [hτs, add_sub_cancel_left, sub_self] at this
    simpa [algebraMap_smul] using this
  have hcard : (Finset.Iio k).card < n :=
    hn ▸ Finset.card_lt_card (Finset.Iio_ssubset_Iio hki)
  obtain ⟨p', q', hp', hq', hpq'⟩ := IH _ hcard k (fun l hl ↦ ih l (hl.trans hki)) _
    hz'.mem_weightForms_Iio (fun b ↦ by
      have h₁ := (hP b).sub (hM.pull ((TensorProduct.mk O A B).flip b))
      have h₂ := (hQ b).sub (hM'.pull ((TensorProduct.mk O A B).flip b))
      obtain ⟨p', q', hp', hq', h⟩ := exists_lower_of_smul_add_smul_eq_zero hA hr₀ hdvd
        (p := p b - pullForm ((TensorProduct.mk O A B).flip b) (∑ j, m j))
        (q := q b - pullForm ((TensorProduct.mk O A B).flip b) (∑ j, m' j))
        (by rwa [map_sub]) (by rwa [map_sub]) (LinearMap.ext fun a ↦ by
          have h := LinearMap.congr_fun hτs (a ⊗ₜ b)
          rw [hτb] at h
          simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
            pullForm_apply, TensorProduct.mk_apply, LinearMap.flip_apply,
            LinearMap.zero_apply] at h ⊢
          linear_combination h)
      refine ⟨p', q', hp', hq', h ▸ ?_⟩
      rw [map_sub, map_sub, hpq, map_smul, map_smul]
      module) rfl
  have hle := weightForms_mono (C := A ⊗[O] B)
    (S.weights_mono (Finset.Iio_subset_Iic_self (a := k)))
  rw [hkI]
  refine ⟨p' + ∑ j, m j, q' + ∑ j, m' j, ?_, ?_, ?_⟩
  · rw [map_add]
    exact add_mem (hle hp') hM.mem_weightForms
  · rw [map_add]
    exact add_mem (hle hq') hM'.mem_weightForms
  · rw [smul_add, smul_add, add_add_add_comm, ← hpq']
    module

/-- The product of two possible top components is the top component of a form on the tensor
product. -/
theorem exists_hasTop_tensorForm (hA : S.IsFull A) (hB : S.IsFull B) (i : L) {α : A →ₗ[R] H}
    {β : B →ₗ[R] H} (hα : S.IsTopForm i α) (hβ : S.IsTopForm i β) :
    ∃ m : A ⊗[O] B →ₗ[R] R, S.HasTop i (extendForm H m) (tensorForm hα.1 hβ.1) := by
  induction hn : (Finset.Iio i).card using Nat.strong_induction_on generalizing i α β with
  | _ n IH =>
  have ih : ∀ k < i, ∀ (α : A →ₗ[R] H) (β : B →ₗ[R] H) (hα : S.IsTopForm k α)
      (hβ : S.IsTopForm k β), ∃ m : A ⊗[O] B →ₗ[R] R,
        S.HasTop k (extendForm H m) (tensorForm hα.1 hβ.1) := fun k hk α β hα hβ ↦
    IH _ (hn ▸ Finset.card_lt_card (Finset.Iio_ssubset_Iio hk)) k hα hβ rfl
  obtain ⟨ξ, f, r, hf, hξ, hr, hr₀, hdvd⟩ := S.exists_wall i
  choose a ha using fun k ↦ hA.exists_hasTop i (f k • α) (hα.smul (hf k))
  obtain ⟨b, hb⟩ := hB.exists_hasTop i β hβ
  choose m hm using fun k ↦ exists_hasTop_bezout (hξ k) (hr k) hα.1 hβ.1 (ha k) hb
  have hz : S.HasTop i (extendForm H (r 1 • m 0 - r 0 • m 1)) 0 := by
    have := ((hm 0).smul (algebraMap R H (r 1))).sub ((hm 1).smul (algebraMap R H (r 0)))
    rw [smul_comm, sub_self] at this
    simpa [algebraMap_smul] using this
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_eq_smul_add_smul hA hB hr₀ hdvd i ih _
    hz.mem_weightForms_Iio fun b ↦ by
      obtain ⟨u, hu⟩ := hA.exists_hasTop i (β b • α) (hα.smul (hβ.2 b))
      have hmu (k : Fin 2) : S.HasTop i (extendForm H
          (pullForm ((TensorProduct.mk O A B).flip b) (m k) - r k • u)) 0 := by
        have h₁ := ((hm k).pull ((TensorProduct.mk O A B).flip b)).sub
          (hu.smul (algebraMap R H (r k)))
        have h₂ : pullForm ((TensorProduct.mk O A B).flip b)
            (algebraMap R H (r k) • tensorForm hα.1 hβ.1) =
              algebraMap R H (r k) • β b • α := LinearMap.ext fun a ↦ by
          simp only [pullForm_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
            LinearMap.smul_apply, tensorForm_tmul, smul_eq_mul]
          ring
        rw [h₂, sub_self] at h₁
        rw [map_sub, map_smul, ← algebraMap_smul H (r k)]
        exact h₁
      refine ⟨-(pullForm ((TensorProduct.mk O A B).flip b) (m 1) - r 1 • u),
        pullForm ((TensorProduct.mk O A B).flip b) (m 0) - r 0 • u, ?_,
        (hmu 0).mem_weightForms_Iio, ?_⟩
      · rw [map_neg]
        exact neg_mem (hmu 1).mem_weightForms_Iio
      · rw [map_sub, map_smul, map_smul]
        module
  have hR : IsDomain R := (FaithfulSMul.algebraMap_injective R H).isDomain (algebraMap R H)
  have hr₀' : r 0 ≠ 0 := fun h ↦ hr₀ (by rw [h, map_zero])
  obtain ⟨y, hy⟩ := exists_smul_eq_of_forall_dvd hr₀' (z := m 0 - q) fun c ↦
    dvd_of_algebraMap_dvd W hr₀ (hdvd _ ⟨algebraMap R H ((m 1 + p) c), by
      rw [← map_mul, ← map_mul]
      have := LinearMap.congr_fun hpq c
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        at this ⊢
      congr 1
      linear_combination this⟩)
  refine ⟨y, HasTop.of_smul hr₀ ?_⟩
  have := (hm 0).sub (hasTop_zero hq)
  rw [← map_sub, ← hy, sub_zero, map_smul, ← algebraMap_smul H (r 0)] at this
  exact this

omit [FaithfulSMul R H] [Algebra.IsInvariant R H W] in
/-- A possible top component on a tensor product is a sum of products. -/
theorem IsTopForm.exists_eq_sum (hB : S.IsFull B) {i : L} {τ : A ⊗[O] B →ₗ[R] H}
    (hτ : S.IsTopForm i τ) : ∃ (n : ℕ) (α : Fin n → A →ₗ[R] H) (β : Fin n → B →ₗ[R] H)
      (hα : ∀ j, S.IsTopForm i (α j)) (hβ : ∀ j, S.IsTopForm i (β j)),
        τ = ∑ j, tensorForm (hα j).1 (hβ j).1 := by
  obtain ⟨n, β, t, hβ, ht, hβt⟩ := hB.exists_basis i
  refine ⟨n, fun j ↦ (t j).sum fun b h ↦ h • pullForm ((TensorProduct.mk O A B).flip b) τ, β,
    fun j ↦ isTopForm_sum _ fun b _ ↦ (hτ.pull _).smul (ht j b), hβ,
    ext_balanced fun a b ↦ ?_⟩
  have h := LinearMap.congr_fun (hβt _ (hτ.pull (TensorProduct.mk O A B a))) b
  simpa [LinearMap.sum_apply, Finsupp.sum] using h

omit [FaithfulSMul R H] [Algebra.IsInvariant R H W] [IsDomain H] in
/-- Finite sums of stable elements are stable. -/
theorem isStable_sum {ι : Type*} (s : Finset ι) {i : L} {h : ι → H}
    (hh : ∀ j ∈ s, S.IsStable i (h j)) : S.IsStable i (∑ j ∈ s, h j) :=
  Finset.sum_induction _ _ (fun _ _ ↦ IsStable.add) (S.isStable_zero i) hh

omit [FaithfulSMul R H] [Algebra.IsInvariant R H W] [IsDomain H] [IsScalarTower R O B] in
/-- A product of possible top components is a possible top component. -/
theorem IsTopForm.tensor {i : L} {α : A →ₗ[R] H} {β : B →ₗ[R] H} (hα : S.IsTopForm i α)
    (hβ : S.IsTopForm i β) : S.IsTopForm i (tensorForm hα.1 hβ.1) :=
  ⟨tensorForm_mem_eigenforms _ _, fun c ↦ by
    induction c using TensorProduct.induction_on with
    | zero => exact map_zero (tensorForm hα.1 hβ.1) ▸ S.isStable_zero i
    | add x y hx hy => exact map_add (tensorForm hα.1 hβ.1) x y ▸ hx.add hy
    | tmul a b => exact (hα.2 a).mul (hβ.2 b)⟩

/-- Tensor products of full modules are full. -/
theorem IsFull.tensor (hA : S.IsFull A) (hB : S.IsFull B) : S.IsFull (A ⊗[O] B) where
  exists_basis i := by
    obtain ⟨n, α, s, hα, hs, hαs⟩ := hA.exists_basis i
    obtain ⟨n', β, t, hβ, ht, hβt⟩ := hB.exists_basis i
    refine ⟨n * n', fun l ↦ tensorForm (hα (finProdFinEquiv.symm l).1).1
      (hβ (finProdFinEquiv.symm l).2).1, fun l ↦ (s (finProdFinEquiv.symm l).1).sum fun a h ↦
        (t (finProdFinEquiv.symm l).2).sum fun b h' ↦ Finsupp.single (a ⊗ₜ b) (h * h'),
      fun l ↦ (hα _).tensor (hβ _), fun l c ↦ ?_, fun τ hτ ↦ ext_balanced fun a b ↦ ?_⟩
    · classical
      simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
      refine isStable_sum _ fun a _ ↦ isStable_sum _ fun b _ ↦ ?_
      split_ifs
      exacts [(hs _ a).mul (ht _ b), S.isStable_zero i]
    · have h₁ := LinearMap.congr_fun (hβt _ (hτ.pull (TensorProduct.mk O A B a))) b
      have h₂ (b' : B) := LinearMap.congr_fun
        (hαs _ (hτ.pull ((TensorProduct.mk O A B).flip b'))) a
      simp only [pullForm_apply, TensorProduct.mk_apply, LinearMap.flip_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul] at h₁ h₂
      have h₃ (x : A ⊗[O] B →₀ H) : (x.sum fun c h ↦ h * τ c) = Finsupp.linearCombination H τ x :=
        rfl
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, tensorForm_tmul, h₃,
        map_finsuppSum, Finsupp.linearCombination_single]
      rw [h₁, finProdFinEquiv.symm.sum_comp fun l : Fin n × Fin n' ↦ ((s l.1).sum fun a h ↦
        (t l.2).sum fun b h' ↦ h * h' * τ (a ⊗ₜ b)) * (α l.1 a * β l.2 b),
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [h₂, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring
  exists_hasTop i τ hτ := by
    obtain ⟨n, α, β, hα, hβ, rfl⟩ := hτ.exists_eq_sum hB
    choose m hm using fun j ↦ exists_hasTop_tensorForm hA hB i (hα j) (hβ j)
    refine ⟨∑ j, m j, ?_⟩
    rw [map_sum]
    exact hasTop_sum _ fun j _ ↦ hm j

end WeightSystem

end FurtherTheory.GinzburgKazhdan
