import Canon.Lemmas.FurtherTheory.ReductiveCartan
import Canon.Lemmas.Lie.StandardRMatrix

/-!
# The standard r-matrix of a reductive Lie algebra

Let `L` be a reductive Lie algebra over a field of characteristic zero, `H` a split Cartan
subalgebra, `α` a base of the roots and `κ` a nondegenerate symmetric invariant form.  Then `L` is
the sum of `𝔫₊`, `𝔫₋` and `H`, and the form is zero on `𝔫₊`, on `𝔫₋` and between them and `H`.  So
there is exactly one standard r-matrix: `½ t₀ + ∑ e_β ⊗ f_β` over the positive roots `β`, for any
root vectors `e_β` of `β` and `f_β` of `-β` with `κ (e_β, f_β) = 1`.  It solves the classical
Yang-Baxter equation.

## Main results

* `LieAlgebra.ReductiveCartan.isStandardRMatrix_iff_eq_sum`: the formula.
* `LieAlgebra.ReductiveCartan.existsUnique_isStandardRMatrix`: existence and uniqueness.
* `LieAlgebra.ReductiveCartan.isClassicalYangBaxter`: the classical Yang-Baxter equation.
-/

open LieModule TensorProduct

noncomputable section

namespace LieAlgebra.ReductiveCartan

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L} {ι : Type*} [Fintype ι] {α : ι → Module.Dual K H}
  {κ : LinearMap.BilinForm K L}

omit [CharZero K] in
/-- Common eigenvectors are orthogonal unless their weights are opposite. -/
theorem apply_eq_zero (hinv : κ.lieInvariant L) {χ ψ : Module.Dual K H} (hne : χ + ψ ≠ 0) {x y : L}
    (hx : ∀ h : H, ⁅(h : L), x⁆ = χ h • x) (hy : ∀ h : H, ⁅(h : L), y⁆ = ψ h • y) : κ x y = 0 := by
  obtain ⟨h, hh⟩ := DFunLike.ne_iff.1 hne
  have e := hinv h x y
  rw [hx, hy, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at e
  have e' : (χ h + ψ h) * κ x y = 0 := by linear_combination e
  exact (mul_eq_zero.1 e').resolve_left hh

/-- A positive combination of independent forms is not zero. -/
theorem sum_smul_ne_zero (hli : LinearIndependent K α) {c : ι → ℕ} (hc : c ≠ 0) :
    ∑ i, c i • α i ≠ 0 := fun h => hc <| funext fun i => by
  have := Fintype.linearIndependent_iff.1 hli (fun i => (c i : K))
    (by simpa [Nat.cast_smul_eq_nsmul] using h) i
  exact_mod_cast this

omit [CharZero K] [Fintype ι] in
/-- The opposite forms are independent. -/
theorem linearIndependent_neg (hli : LinearIndependent K α) : LinearIndependent K (-α) := by
  have := hli.units_smul (fun _ => (-1 : Kˣ))
  convert this using 1
  ext i : 1
  simp

omit [CharZero K] in
/-- The span of the positive root vectors is spanned by common eigenvectors. -/
theorem mem_positiveRootSpan_of_eigenvector {c : ι → ℕ} (hc : c ≠ 0) {x : L}
    (hx : ∀ h : H, ⁅(h : L), x⁆ = (∑ i, c i • α i) h • x) : x ∈ H.positiveRootSpan α :=
  Submodule.subset_span ⟨c, hc, fun h => by
    rw [hx h, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]⟩

omit [CharZero K] in
/-- Induction on the span of the positive root vectors. -/
theorem positiveRootSpan_induction {p : L → Prop} (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (a : K) x, p x → p (a • x))
    (h : ∀ (c : ι → ℕ), c ≠ 0 → ∀ x : L,
      (∀ h : H, ⁅(h : L), x⁆ = (∑ i, c i • α i) h • x) → p x)
    {x : L} (hx : x ∈ H.positiveRootSpan α) : p x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, hc, hy⟩ := hy
    exact h c hc y fun t => by
      rw [hy t, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply]
  | zero => exact h0
  | add y z _ _ py pz => exact hadd y z py pz
  | smul a y _ py => exact hsmul a y py

/-- The span of the positive root vectors is isotropic. -/
theorem apply_positive_positive (hinv : κ.lieInvariant L) (hli : LinearIndependent K α) {x y : L}
    (hx : x ∈ H.positiveRootSpan α) (hy : y ∈ H.positiveRootSpan α) : κ x y = 0 := by
  refine positiveRootSpan_induction (p := fun x => κ x y = 0) (by simp)
    (fun a b ha hb => by simp [ha, hb]) (fun t a ha => by simp [ha]) (fun c hc a ha => ?_) hx
  refine positiveRootSpan_induction (p := fun y => κ a y = 0) (by simp)
    (fun u v hu hv => by simp [hu, hv]) (fun t u hu => by simp [hu]) (fun d _ u hu => ?_) hy
  refine apply_eq_zero hinv ?_ ha hu
  rw [← Finset.sum_add_distrib]
  simp only [← add_smul]
  exact sum_smul_ne_zero hli fun h => hc <| funext fun i => by
    have := congrFun h i
    simp only [Pi.zero_apply] at this ⊢
    omega

variable [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The Cartan subalgebra is orthogonal to the span of the positive root vectors. -/
theorem apply_positive_cartan (hL : IsReductive K L) (hinv : κ.lieInvariant L)
    (hli : LinearIndependent K α) {x : L} (hx : x ∈ H.positiveRootSpan α) (h : H) :
    κ x (h : L) = 0 := by
  refine positiveRootSpan_induction (p := fun x => κ x (h : L) = 0) (by simp)
    (fun a b ha hb => by simp [ha, hb]) (fun t a ha => by simp [ha]) (fun c hc a ha => ?_) hx
  refine apply_eq_zero hinv (ψ := 0) ?_ ha fun h' => ?_
  · rw [add_zero]
    exact sum_smul_ne_zero hli hc
  · rw [lie_eq_zero hL, LinearMap.zero_apply, zero_smul]

omit [H.IsCartanSubalgebra] [IsTriangularizable K H L] in
/-- A root vector is positive or negative. -/
theorem mem_positive_or_negative (hα : H.IsRootBase α) {χ : Module.Dual K H} (hχ : χ ≠ 0) {x : L}
    (hx : ∀ h : H, ⁅(h : L), x⁆ = χ h • x) :
    x ∈ H.positiveRootSpan α ∨ x ∈ H.positiveRootSpan (-α) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Or.inl (zero_mem _)
  obtain ⟨c, hc, rfl⟩ := hα.2.2.2 χ ⟨hχ, x, LieSubmodule.mem_top x, hx0, hx⟩
  rcases hc with hc | hc
  · have e : ∑ i, c i • α i = ∑ i, (c i).toNat • α i := Finset.sum_congr rfl fun i _ => by
      rw [← natCast_zsmul, Int.toNat_of_nonneg (hc i)]
    rw [e] at hx hχ
    exact Or.inl (mem_positiveRootSpan_of_eigenvector
      (fun h => hχ (by simp [funext_iff.1 h])) hx)
  · have e : ∑ i, c i • α i = ∑ i, (-c i).toNat • (-α) i := Finset.sum_congr rfl fun i _ => by
      rw [← natCast_zsmul, Int.toNat_of_nonneg (neg_nonneg.2 (hc i)), Pi.neg_apply]
      simp
    rw [e] at hx hχ
    exact Or.inr (mem_positiveRootSpan_of_eigenvector
      (fun h => hχ (by simp [funext_iff.1 h])) hx)

/-- **Triangular decomposition**: a reductive Lie algebra is the sum of the spans of the positive
and of the negative root vectors and of the Cartan subalgebra. -/
theorem exists_triangular (hL : IsReductive K L) (hα : H.IsRootBase α) (x : L) :
    ∃ p ∈ H.positiveRootSpan α, ∃ m ∈ H.positiveRootSpan (-α), ∃ h : H, x = p + m + (h : L) := by
  have hx : x ∈ Submodule.span K
      {x : L | ∃ χ : Module.Dual K H, ∀ h : H, ⁅(h : L), x⁆ = χ h • x} := by
    rw [span_eq_top hL]; trivial
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨p, hp, m, hm, h, rfl⟩ := ha
    obtain ⟨p', hp', m', hm', h', rfl⟩ := hb
    exact ⟨p + p', add_mem hp hp', m + m', add_mem hm hm', h + h', by push_cast; abel⟩
  | smul t a _ ha =>
    obtain ⟨p, hp, m, hm, h, rfl⟩ := ha
    exact ⟨t • p, Submodule.smul_mem _ t hp, t • m, Submodule.smul_mem _ t hm, t • h, by
      rw [smul_add, smul_add]; rfl⟩
  | mem y hy =>
    obtain ⟨χ, hχ⟩ := hy
    rcases eq_or_ne χ 0 with rfl | h0
    · exact ⟨0, zero_mem _, 0, zero_mem _, ⟨y, mem_of_forall_lie_eq_zero fun h => by
        rw [hχ, LinearMap.zero_apply, zero_smul]⟩, by simp⟩
    rcases mem_positive_or_negative hα h0 hχ with hp | hm
    · exact ⟨y, hp, 0, zero_mem _, 0, by simp⟩
    · exact ⟨0, zero_mem _, y, hm, 0, by simp⟩

variable [FiniteDimensional K L]

/-- **The standard r-matrix of a reductive Lie algebra solves the classical Yang-Baxter
equation.** -/
theorem isClassicalYangBaxter (hL : IsReductive K L) (hα : H.IsRootBase α) (hκ : κ.Nondegenerate)
    (hs : κ.IsSymm) (hinv : κ.lieInvariant L) {r : L ⊗[K] L} (hr : H.IsStandardRMatrix κ α r) :
    IsClassicalYangBaxter K r :=
  hr.isClassicalYangBaxter hκ hs hinv (lie_eq_zero hL) (exists_triangular hL hα)
    (fun _ hx _ hy => apply_positive_positive hinv hα.2.2.1 hx hy)
    (fun _ hx _ hy => apply_positive_positive hinv (linearIndependent_neg hα.2.2.1) hx hy)
    (fun _ hx h => apply_positive_cartan hL hinv hα.2.2.1 hx h)
    (fun _ hx h => apply_positive_cartan hL hinv (linearIndependent_neg hα.2.2.1) hx h)

omit [FiniteDimensional K L] in
/-- A root vector pairs with a root vector of the opposite root. -/
theorem exists_apply_ne_zero (hL : IsReductive K L) (hκ : κ.Nondegenerate)
    (hinv : κ.lieInvariant L) {χ : Module.Dual K H} {x : L} (hx0 : x ≠ 0)
    (hx : ∀ h : H, ⁅(h : L), x⁆ = χ h • x) :
    ∃ y : L, (∀ h : H, ⁅(h : L), y⁆ = -(χ h • y)) ∧ κ x y = 1 := by
  suffices h : ∃ y : L, (∀ h : H, ⁅(h : L), y⁆ = -(χ h • y)) ∧ κ x y ≠ 0 by
    obtain ⟨y, hy, hne⟩ := h
    exact ⟨(κ x y)⁻¹ • y, fun h => by rw [lie_smul, hy, smul_neg, smul_comm],
      by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]⟩
  by_contra! hall
  refine hx0 (hκ.1 x fun y => ?_)
  have hy : y ∈ Submodule.span K
      {x : L | ∃ χ : Module.Dual K H, ∀ h : H, ⁅(h : L), x⁆ = χ h • x} := by
    rw [span_eq_top hL]; trivial
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨ψ, hψ⟩ := hz
    by_cases h : χ + ψ = 0
    · refine hall z fun t => ?_
      rw [hψ, eq_neg_of_add_eq_zero_right h, LinearMap.neg_apply, neg_smul]
    · exact apply_eq_zero hinv h hx hψ
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul t a _ ha => rw [map_smul, ha, smul_zero]

/-- **A reductive Lie algebra has at most one standard r-matrix.** -/
theorem eq_of_isStandardRMatrix (hL : IsReductive K L) (hα : H.IsRootBase α) (hκ : κ.Nondegenerate)
    (hs : κ.IsSymm) (hinv : κ.lieInvariant L) {r r' : L ⊗[K] L} (hr : H.IsStandardRMatrix κ α r)
    (hr' : H.IsStandardRMatrix κ α r') : r = r' := by
  have hbij : Function.Bijective κ := (LinearMap.BilinForm.toDual κ hκ).bijective
  obtain ⟨z, hz⟩ := hr.2
  obtain ⟨z', hz'⟩ := hr'.2
  have hsub : r - r' = TensorProduct.map (H.positiveRootSpan α).subtype
      (H.positiveRootSpan (-α)).subtype (z - z') := by rw [map_sub, hz, hz']; abel
  have hzero : ∀ x, (∀ p ∈ H.positiveRootSpan α, κ p x = 0) →
      κ.tensorOperator (r - r') x = 0 := fun x hx => by
    rw [hsub]
    induction z - z' using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hx a.1 a.2]
    | add a b ha hb => simp [ha, hb]
  have hmem : ∀ x, κ.tensorOperator (r - r') x ∈ H.positiveRootSpan (-α) := fun x => by
    rw [hsub]
    induction z - z' using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa using Submodule.smul_mem _ _ b.2
    | add a b ha hb => simpa using add_mem ha hb
  have hskew : ∀ x y, κ (κ.tensorOperator (r - r') x) y + κ x (κ.tensorOperator (r - r') y) = 0 :=
    fun x y => by
      have h := (LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hbij hs r).1 hr.1 x y
      have h' := (LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hbij hs r').1 hr'.1 x y
      simp only [map_sub, LinearMap.sub_apply]
      linear_combination h - h'
  have hP : ∀ p ∈ H.positiveRootSpan α, κ.tensorOperator (r - r') p = 0 := fun p hp =>
    hzero p fun a ha => apply_positive_positive hinv hα.2.2.1 ha hp
  have hH : ∀ h : H, κ.tensorOperator (r - r') (h : L) = 0 := fun h =>
    hzero h fun a ha => apply_positive_cartan hL hinv hα.2.2.1 ha h
  rw [← sub_eq_zero]
  refine (LinearMap.BilinForm.tensorOperator_bijective hbij).injective (LinearMap.ext fun x => ?_)
  rw [map_zero, LinearMap.zero_apply]
  obtain ⟨p, hp, m, hm, h, rfl⟩ := exists_triangular hL hα x
  rw [map_add, map_add, hP p hp, hH h, zero_add, add_zero]
  refine hκ.1 _ fun y => ?_
  obtain ⟨p', hp', m', hm', h', rfl⟩ := exists_triangular hL hα y
  have e := hskew m (p' + m' + h')
  rw [map_add (κ.tensorOperator (r - r')), map_add (κ.tensorOperator (r - r')), hP p' hp', hH h',
    zero_add, add_zero, apply_positive_positive hinv (linearIndependent_neg hα.2.2.1) hm (hmem m'),
    add_zero] at e
  exact e

/-- The restriction of the form to the Cartan subalgebra is a bijection with the dual. -/
theorem bijective_restrict (hL : IsReductive K L) (hκ : κ.Nondegenerate)
    (hinv : κ.lieInvariant L) :
    Function.Bijective (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)) := by
  have : FiniteDimensional K H := inferInstanceAs (Module.Finite K H.toSubmodule)
  have hinj : Function.Injective (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)) := by
    refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
    by_contra h0
    obtain ⟨y, hy, hne⟩ := exists_apply_ne_zero (χ := 0) (H := H) hL hκ hinv
      (fun e => h0 (Subtype.ext e)) fun h' => by
        rw [lie_eq_zero hL, LinearMap.zero_apply, zero_smul]
    have hmem : y ∈ H := mem_of_forall_lie_eq_zero fun h => by
      rw [hy, LinearMap.zero_apply, zero_smul, neg_zero]
    exact zero_ne_one ((LinearMap.congr_fun hh ⟨y, hmem⟩).symm.trans hne)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj⟩

omit [CharZero K] [IsTriangularizable K H L] [H.IsCartanSubalgebra] [FiniteDimensional K L] in
/-- A tensor of the Cartan subalgebra is zero on what is orthogonal to it. -/
theorem tensorOperator_map_eq_zero {x : L} (hx : ∀ h : H, κ (h : L) x = 0) (t : H ⊗[K] H) :
    κ.tensorOperator (TensorProduct.map (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) t) x = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [hx a]
  | add a b ha hb => simp [ha, hb]

omit [CharZero K] [IsTriangularizable K H L] [H.IsCartanSubalgebra] [FiniteDimensional K L] in
/-- A tensor of the Cartan subalgebra acts there through the restricted form. -/
theorem tensorOperator_map_apply (h : H) (t : H ⊗[K] H) :
    κ.tensorOperator (TensorProduct.map (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) t) (h : L) =
      (LinearMap.BilinForm.tensorOperator
        (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)) t h : L) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp [ha, hb]

/-- **The standard r-matrix of a reductive Lie algebra**: half the Casimir tensor of the Cartan
subalgebra and the sum of `e_β ⊗ f_β` over the positive roots. -/
theorem isStandardRMatrix_sum (hL : IsReductive K L) (hα : H.IsRootBase α) (hκ : κ.Nondegenerate)
    (hs : κ.IsSymm) (hinv : κ.lieInvariant L) {Φ : Finset (Module.Dual K H)}
    (hΦ : ∀ β, β ∈ Φ ↔ H.IsRootOf ⊤ β ∧ ∃ c : ι → ℕ, β = ∑ i, c i • α i)
    {e f : Module.Dual K H → L} (he : ∀ β ∈ Φ, ∀ h : H, ⁅(h : L), e β⁆ = β h • e β)
    (hf : ∀ β ∈ Φ, ∀ h : H, ⁅(h : L), f β⁆ = -(β h • f β)) (hef : ∀ β ∈ Φ, κ (e β) (f β) = 1) :
    H.IsStandardRMatrix κ α ((2 : K)⁻¹ • TensorProduct.map (H.incl : H →ₗ[K] L)
      (H.incl : H →ₗ[K] L) (casimirTensor (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))) +
        ∑ β ∈ Φ, e β ⊗ₜ[K] f β) := by
  classical
  have hbij : Function.Bijective κ := (LinearMap.BilinForm.toDual κ hκ).bijective
  have : FiniteDimensional K H := inferInstanceAs (Module.Finite K H.toSubmodule)
  have hf' : ∀ β ∈ Φ, ∀ h : H, ⁅(h : L), f β⁆ = (-β) h • f β := fun β hβ h => by
    rw [hf β hβ, LinearMap.neg_apply, neg_smul]
  have hpos : ∀ β ∈ Φ, e β ∈ H.positiveRootSpan α := fun β hβ => by
    obtain ⟨⟨h0, -⟩, c, rfl⟩ := (hΦ β).1 hβ
    exact mem_positiveRootSpan_of_eigenvector (fun h => h0 (by simp [h])) (he _ hβ)
  have hneg : ∀ β ∈ Φ, f β ∈ H.positiveRootSpan (-α) := fun β hβ => by
    obtain ⟨⟨h0, -⟩, c, rfl⟩ := (hΦ β).1 hβ
    refine mem_positiveRootSpan_of_eigenvector (c := c) (fun h => h0 (by simp [h])) fun h => ?_
    rw [hf' _ hβ]
    simp
  set T := TensorProduct.map (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)
    (casimirTensor (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))) with hT
  set r := (2 : K)⁻¹ • T + ∑ β ∈ Φ, e β ⊗ₜ[K] f β with hr
  have hF : ∀ x, κ.tensorOperator r x =
      (2 : K)⁻¹ • κ.tensorOperator T x + ∑ β ∈ Φ, κ (e β) x • f β := fun x => by
    simp [hr, LinearMap.sum_apply]
  -- the values on the three parts
  have hFP : ∀ p ∈ H.positiveRootSpan α, κ.tensorOperator r p = 0 := fun p hp => by
    rw [hF, tensorOperator_map_eq_zero (fun h => by
      rw [hs.eq]; exact apply_positive_cartan hL hinv hα.2.2.1 hp h), smul_zero, zero_add]
    exact Finset.sum_eq_zero fun β hβ => by
      rw [apply_positive_positive hinv hα.2.2.1 (hpos β hβ) hp, zero_smul]
  have hFH : ∀ h : H, κ.tensorOperator r (h : L) = (2 : K)⁻¹ • (h : L) := fun h => by
    rw [hF, hT, tensorOperator_map_apply,
      LinearMap.BilinForm.tensorOperator_casimirTensor (bijective_restrict hL hκ hinv),
      Finset.sum_eq_zero fun β hβ => by
        rw [apply_positive_cartan hL hinv hα.2.2.1 (hpos β hβ) h, zero_smul], add_zero]
    rfl
  have hFf : ∀ β ∈ Φ, κ.tensorOperator r (f β) = f β := fun β hβ => by
    rw [hF, tensorOperator_map_eq_zero (fun h => by
      rw [hs.eq]; exact apply_positive_cartan hL hinv (linearIndependent_neg hα.2.2.1)
        (hneg β hβ) h), smul_zero, zero_add, Finset.sum_eq_single β, hef β hβ, one_smul]
    · intro γ hγ hne
      rw [apply_eq_zero hinv (fun h => hne (add_neg_eq_zero.1 h)) (he γ hγ) (hf' β hβ), zero_smul]
    · exact fun h => absurd hβ h
  have hFN : ∀ m ∈ H.positiveRootSpan (-α), κ.tensorOperator r m = m := fun m hm => by
    refine positiveRootSpan_induction (p := fun m => κ.tensorOperator r m = m) (map_zero _)
      (fun a b ha hb => by rw [map_add, ha, hb]) (fun t a ha => by rw [map_smul, ha])
      (fun c hc a ha => ?_) hm
    rcases eq_or_ne a 0 with rfl | ha0
    · exact map_zero _
    have ec : ∑ i, c i • (-α) i = -∑ i, c i • α i := by simp
    rw [ec] at ha
    obtain ⟨y, hy, hay⟩ := exists_apply_ne_zero hL hκ hinv ha0 ha
    have hβ : ∑ i, c i • α i ∈ Φ := (hΦ _).2 ⟨⟨sum_smul_ne_zero hα.2.2.1 hc, y,
      LieSubmodule.mem_top y, fun h => by simp [h] at hay, fun h => by
        rw [hy, LinearMap.neg_apply, neg_smul, neg_neg]⟩, c, rfl⟩
    obtain ⟨t, rfl⟩ := exists_smul_eq hL (neg_ne_zero.2 (sum_smul_ne_zero hα.2.2.1 hc))
      (fun h => by have := hef _ hβ; simp [h] at this) (hf' _ hβ) ha
    rw [map_smul, hFf _ hβ]
  refine ⟨(LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hbij hs r).2 fun x y => ?_, ?_⟩
  · obtain ⟨p, hp, m, hm, h, rfl⟩ := exists_triangular hL hα x
    obtain ⟨q, hq, n, hn, k, rfl⟩ := exists_triangular hL hα y
    have hli := hα.2.2.1
    have hli' := linearIndependent_neg hα.2.2.1
    simp only [map_add, hFP p hp, hFP q hq, hFN m hm, hFN n hn, hFH, zero_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, apply_positive_positive hinv hli hp hq,
      apply_positive_positive hinv hli' hm hn, apply_positive_cartan hL hinv hli hp k,
      apply_positive_cartan hL hinv hli' hm k, hs.eq (h : L) q, hs.eq (h : L) n,
      apply_positive_cartan hL hinv hli hq h, apply_positive_cartan hL hinv hli' hn h]
    ring
  · rw [hr, add_sub_cancel_left]
    exact sum_mem fun β hβ => ⟨⟨e β, hpos β hβ⟩ ⊗ₜ ⟨f β, hneg β hβ⟩, rfl⟩

/-- **The formula of the standard r-matrix**: it is `½ t₀ + ∑ e_β ⊗ f_β`, for any root vectors `e_β`
of the positive roots `β` and `f_β` of `-β` with `κ (e_β, f_β) = 1`, and no other tensor. -/
theorem isStandardRMatrix_iff_eq_sum (hL : IsReductive K L) (hα : H.IsRootBase α)
    (hκ : κ.Nondegenerate) (hs : κ.IsSymm) (hinv : κ.lieInvariant L)
    {Φ : Finset (Module.Dual K H)}
    (hΦ : ∀ β, β ∈ Φ ↔ H.IsRootOf ⊤ β ∧ ∃ c : ι → ℕ, β = ∑ i, c i • α i)
    {e f : Module.Dual K H → L} (he : ∀ β ∈ Φ, ∀ h : H, ⁅(h : L), e β⁆ = β h • e β)
    (hf : ∀ β ∈ Φ, ∀ h : H, ⁅(h : L), f β⁆ = -(β h • f β)) (hef : ∀ β ∈ Φ, κ (e β) (f β) = 1)
    (r : L ⊗[K] L) :
    H.IsStandardRMatrix κ α r ↔ r = (2 : K)⁻¹ • TensorProduct.map (H.incl : H →ₗ[K] L)
      (H.incl : H →ₗ[K] L) (casimirTensor (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))) +
        ∑ β ∈ Φ, e β ⊗ₜ[K] f β :=
  ⟨fun hr => eq_of_isStandardRMatrix hL hα hκ hs hinv hr
    (isStandardRMatrix_sum hL hα hκ hs hinv hΦ he hf hef),
  fun hr => hr ▸ isStandardRMatrix_sum hL hα hκ hs hinv hΦ he hf hef⟩

omit [CharZero K] [IsTriangularizable K H L] in
/-- There are finitely many roots. -/
theorem finite_roots : {β : Module.Dual K H | H.IsRootOf ⊤ β}.Finite := by
  refine Set.Finite.of_finite_image (f := fun β : Module.Dual K H => (β : H → K))
    ((finite_genWeightSpace_ne_bot K H L).subset ?_) DFunLike.coe_injective.injOn
  rintro _ ⟨β, ⟨-, x, -, hx0, hx⟩, rfl⟩ h0
  exact hx0 <| (LieSubmodule.mem_bot x).1 (h0 ▸ weightSpace_le_genWeightSpace L _
    ((mem_weightSpace _ _).2 hx))

/-- The positive roots and normalised root vectors exist. -/
theorem exists_rootVectors (hL : IsReductive K L) (hκ : κ.Nondegenerate) (hinv : κ.lieInvariant L)
    (α : ι → Module.Dual K H) :
    ∃ (Φ : Finset (Module.Dual K H)) (e f : Module.Dual K H → L),
      (∀ β, β ∈ Φ ↔ H.IsRootOf ⊤ β ∧ ∃ c : ι → ℕ, β = ∑ i, c i • α i) ∧
      (∀ β ∈ Φ, ∀ h : H, ⁅(h : L), e β⁆ = β h • e β) ∧
      (∀ β ∈ Φ, ∀ h : H, ⁅(h : L), f β⁆ = -(β h • f β)) ∧ ∀ β ∈ Φ, κ (e β) (f β) = 1 := by
  classical
  have hfin : {β : Module.Dual K H | H.IsRootOf ⊤ β ∧ ∃ c : ι → ℕ, β = ∑ i, c i • α i}.Finite :=
    finite_roots.subset fun β hβ => hβ.1
  have hex : ∀ β : Module.Dual K H, H.IsRootOf ⊤ β → ∃ e f : L, (∀ h : H, ⁅(h : L), e⁆ = β h • e) ∧
      (∀ h : H, ⁅(h : L), f⁆ = -(β h • f)) ∧ κ e f = 1 := fun β ⟨_, x, _, hx0, hx⟩ => by
    obtain ⟨y, hy, hxy⟩ := exists_apply_ne_zero hL hκ hinv hx0 hx
    exact ⟨x, y, hx, hy, hxy⟩
  choose! e f he hf hef using hex
  refine ⟨hfin.toFinset, e, f, fun β => hfin.mem_toFinset, fun β hβ => he β ?_, fun β hβ => hf β ?_,
    fun β hβ => hef β ?_⟩ <;> exact (hfin.mem_toFinset.1 hβ).1

/-- **A reductive Lie algebra has exactly one standard r-matrix.** -/
theorem existsUnique_isStandardRMatrix (hL : IsReductive K L) (hα : H.IsRootBase α)
    (hκ : κ.Nondegenerate) (hs : κ.IsSymm) (hinv : κ.lieInvariant L) :
    ∃! r : L ⊗[K] L, H.IsStandardRMatrix κ α r := by
  obtain ⟨Φ, e, f, hΦ, he, hf, hef⟩ := exists_rootVectors hL hκ hinv α
  exact ⟨_, isStandardRMatrix_sum hL hα hκ hs hinv hΦ he hf hef,
    fun r hr => (isStandardRMatrix_iff_eq_sum hL hα hκ hs hinv hΦ he hf hef r).1 hr⟩

/-- The Cartan subalgebra acts by zero on the standard r-matrix. -/
theorem lie_standardRMatrix_eq_zero (hL : IsReductive K L) (hα : H.IsRootBase α)
    (hκ : κ.Nondegenerate) (hs : κ.IsSymm) (hinv : κ.lieInvariant L) {r : L ⊗[K] L}
    (hr : H.IsStandardRMatrix κ α r) (h : H) : ⁅(h : L), r⁆ = 0 := by
  obtain ⟨Φ, e, f, hΦ, he, hf, hef⟩ := exists_rootVectors hL hκ hinv α
  rw [(isStandardRMatrix_iff_eq_sum hL hα hκ hs hinv hΦ he hf hef r).1 hr, lie_add, lie_smul,
    lie_sum, Finset.sum_eq_zero fun β hβ => ?_, add_zero]
  · refine (congrArg _ ?_).trans (smul_zero _)
    generalize casimirTensor (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.map_tmul, TensorProduct.LieModule.lie_tmul_right]
      have ha : ⁅(h : L), (H.incl : H →ₗ[K] L) a⁆ = 0 := lie_eq_zero hL h a
      have hb : ⁅(h : L), (H.incl : H →ₗ[K] L) b⁆ = 0 := lie_eq_zero hL h b
      rw [ha, hb, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    | add a b ha hb => rw [map_add, lie_add, ha, hb, add_zero]
  · rw [TensorProduct.LieModule.lie_tmul_right, he β hβ, hf β hβ, TensorProduct.tmul_neg,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', add_neg_cancel]

end LieAlgebra.ReductiveCartan
