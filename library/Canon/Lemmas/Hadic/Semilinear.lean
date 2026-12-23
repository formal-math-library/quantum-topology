/-
Semilinear maps between modules and algebras over two rings of power series.
-/
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.Hadic.FormalSeries

/-!
# Semilinear maps in the `h`-adic topology

Let `σ : k₀⟦X⟧ → k⟦X⟧` be a ring homomorphism that carries the variable to a multiple of the
variable, such as a homomorphism of the rings of coefficients followed by a substitution
`X ↦ a X`.  A map `Ψ` from a `k₀⟦X⟧`-module to a `k⟦X⟧`-module is semilinear over `σ` when
`Ψ (r • v) = σ r • Ψ v`.  Such a map is continuous for the `h`-adic topologies, so it carries
sums to sums, and in particular exponentials to exponentials.  When `σ X` is a unit multiple
of `X`, a semilinear ring homomorphism into a complete algebra extends uniquely to the
completion of its source, and two semilinear ring homomorphisms induce one between the
completed tensor products.

## Main statements

* `Hadic.isAdicComplete_compHom`: a complete algebra stays complete when the scalars act
  through `σ`.
* `Hadic.HasSum.map_of_semilinear`: semilinear maps carry sums to sums.
* `Hadic.map_exp_of_semilinear`, `Hadic.map_qExp_of_semilinear`: semilinear ring homomorphisms
  commute with the exponential and the `q`-exponential of a multiple of `h`.
* `Hadic.exists_ringHom_completion_of_semilinear`,
  `Hadic.completion_ringHom_ext_of_semilinear`: extension to the completion, and its
  uniqueness.
* `Hadic.FormalSeries.ringHom_ext_of_semilinear`: a semilinear ring homomorphism out of an
  algebra `S[[h]]` of formal series into a separated algebra is determined by its values on
  the constant series.
* `Hadic.exists_ringHom_completedTensor_of_semilinear`,
  `Hadic.completedTensor_ringHom_ext_of_semilinear`: the map `Θ ⊗̂ Θ'` of two semilinear ring
  homomorphisms, and the fact that a semilinear ring homomorphism out of a completed tensor
  product is determined by its values on the elements `a ⊗̂ b`.
-/

open PowerSeries TensorProduct

namespace Hadic

/-! ### Restriction of scalars along a homomorphism -/

section CompHom

variable {R₀ R : Type*} [CommRing R₀] [CommRing R] (σ : R₀ →+* R) (h₀ : R₀) (h : R)
  {B : Type*} [Ring B] [Algebra R B]

/-- If `σ` carries `h₀` to a unit multiple of `h`, an `R`-algebra that is complete for the
ideal `(h)` is complete for the ideal `(h₀)` when `R₀` acts on it through `σ`. -/
theorem isAdicComplete_compHom (u : Rˣ) (hσ : σ h₀ = u * h) [IsAdicComplete (Ideal.span {h}) B] :
    @IsAdicComplete R₀ _ (Ideal.span {h₀}) B _ (Algebra.compHom B σ).toModule := by
  let : Algebra R₀ B := Algebra.compHom B σ
  have hpow : ∀ (n : ℕ) (y : B), h₀ ^ n • y = h ^ n • ((u : R) ^ n • y) := by
    intro n y
    change σ (h₀ ^ n) • y = _
    rw [map_pow, hσ, mul_pow, mul_comm, mul_smul]
  have h1 : IsHausdorff (Ideal.span {h₀}) B :=
    (isHausdorff_span_iff h₀).2 fun x hx =>
      (isHausdorff_span_iff h).1 inferInstance x fun n => by
        obtain ⟨y, hy⟩ := hx n
        exact ⟨(u : R) ^ n • y, by rw [hy, hpow]⟩
  have h2 : IsPrecomplete (Ideal.span {h₀}) B :=
    (isPrecomplete_span_iff h₀).2 fun b => by
      obtain ⟨L, hL⟩ := (isPrecomplete_span_iff h).1 inferInstance fun i => (u : R) ^ i • b i
      refine ⟨L, fun n => ?_⟩
      obtain ⟨y, hy⟩ := hL n
      refine ⟨((u⁻¹ : Rˣ) : R) ^ n • y, ?_⟩
      have e : h₀ ^ n • (((u⁻¹ : Rˣ) : R) ^ n • y) = h ^ n • y := by
        rw [hpow, smul_smul ((u : R) ^ n), ← mul_pow, Units.mul_inv, one_pow, one_smul]
      rw [e, ← hy]
      congr 1
      exact Finset.sum_congr rfl fun i _ => hpow i (b i)
  exact { h1, h2 with }

end CompHom

variable {k₀ k : Type*} [CommRing k₀] [CommRing k] (σ : k₀⟦X⟧ →+* k⟦X⟧)

/-! ### Sums and exponentials -/

section Sums

variable {c : k⟦X⟧} (hσ : σ X = c * X)
  {V₀ V : Type*} [AddCommGroup V₀] [Module k₀⟦X⟧ V₀] [AddCommGroup V] [Module k⟦X⟧ V]
  {ι : Type*}

include hσ in
/-- A semilinear map carries a sum of a family to a sum of the images. -/
theorem HasSum.map_of_semilinear (Ψ : V₀ →+ V)
    (hΨ : ∀ (r : k₀⟦X⟧) (v : V₀), Ψ (r • v) = σ r • Ψ v) {x : ι → V₀} {s : V₀}
    (hx : HasSum k₀ x s) : HasSum k (fun i => Ψ (x i)) (Ψ s) := by
  intro n
  obtain ⟨F, hF⟩ := hx n
  refine ⟨F, fun G hG => ?_⟩
  obtain ⟨y, hy⟩ := hF G hG
  refine ⟨c ^ n • Ψ y, ?_⟩
  rw [← map_sum, ← map_sub, hy, hΨ, map_pow, hσ, mul_pow, mul_comm, mul_smul]

variable {A₀ A : Type*} [Ring A₀] [Algebra k₀⟦X⟧ A₀] [Ring A] [Algebra k⟦X⟧ A]

include hσ in
/-- A semilinear ring homomorphism from a complete algebra to a separated one commutes with
the sums of power series in a multiple of `h`; it acts on the coefficients through `σ`. -/
theorem map_tsum_smul_pow_of_semilinear [IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) A₀]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) A] (Ψ : A₀ →+* A)
    (hΨ : ∀ (r : k₀⟦X⟧) (x : A₀), Ψ (r • x) = σ r • Ψ x) (b : ℕ → k₀⟦X⟧) {x : A₀}
    (hx : ∃ y : A₀, x = (X : k₀⟦X⟧) • y) :
    Ψ (tsum k₀ fun m : ℕ => b m • x ^ m) = tsum k fun m : ℕ => σ (b m) • Ψ x ^ m := by
  have h := (hasSum_tsum_smul_pow k₀ b hx).map_of_semilinear σ hσ Ψ.toAddMonoidHom hΨ
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, hΨ, map_pow] at h
  exact (tsum_eq_of_hasSum k h).symm

include hσ in
/-- A semilinear ring homomorphism from a complete algebra to a separated one commutes with
the exponential of a multiple of `h`. -/
theorem map_exp_of_semilinear [Algebra ℚ k₀] [Algebra ℚ k]
    [IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) A₀] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) A]
    (Ψ : A₀ →+* A) (hΨ : ∀ (r : k₀⟦X⟧) (x : A₀), Ψ (r • x) = σ r • Ψ x) {x : A₀}
    (hx : ∃ y : A₀, x = (X : k₀⟦X⟧) • y) : Ψ (exp k₀ x) = exp k (Ψ x) := by
  rw [exp, exp, map_tsum_smul_pow_of_semilinear σ hσ Ψ hΨ _ hx]
  congr 1
  funext m
  have h1 : σ (C (algebraMap ℚ k₀ (m.factorial : ℚ)⁻¹)) =
      C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) :=
    ((σ.comp C).map_rat_algebraMap _).trans ((C : k →+* k⟦X⟧).map_rat_algebraMap _).symm
  rw [h1]

include hσ in
/-- A semilinear ring homomorphism from a complete algebra to a separated one commutes with
the `q`-exponential of a multiple of `h`, at a base whose `q`-factorials are units; the base
is carried by `σ`. -/
theorem map_qExp_of_semilinear [IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) A₀]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) A] (Ψ : A₀ →+* A)
    (hΨ : ∀ (r : k₀⟦X⟧) (x : A₀), Ψ (r • x) = σ r • Ψ x) (p : k₀⟦X⟧)
    (hp : ∀ m : ℕ, IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) {x : A₀}
    (hx : ∃ y : A₀, x = (X : k₀⟦X⟧) • y) : Ψ (qExp k₀ p x) = qExp k (σ p) (Ψ x) := by
  have hσp : ∀ m : ℕ, ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), σ p ^ l =
      σ (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l) := fun m => by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [map_sum]; simp only [map_pow]
  rw [qExp_eq_tsum_smul k₀ p hp, qExp_eq_tsum_smul k (σ p) fun m => by
    rw [hσp]
    exact (hp m).map σ, map_tsum_smul_pow_of_semilinear σ hσ Ψ hΨ _ hx]
  congr 1
  funext m
  obtain ⟨v, hv⟩ := hp m
  have h1 : ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), σ p ^ l =
      ((Units.map (σ : k₀⟦X⟧ →* k⟦X⟧) v : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [Units.coe_map, hv, MonoidHom.coe_coe, hσp]
  rw [h1, ← hv, Ring.inverse_unit, Ring.inverse_unit, ← map_inv]
  rfl

end Sums

/-! ### Completions -/

section Completion

variable {S₀ : Type*} [Ring S₀] [Algebra k₀⟦X⟧ S₀] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

/-- Two semilinear ring homomorphisms from a completion to a separated algebra are equal when
they agree on the image of the algebra that is completed. -/
theorem completion_ringHom_ext_of_semilinear {c : k⟦X⟧} (hσ : σ X = c * X)
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] {Φ₁ Φ₂ : completion k₀ S₀ →+* B}
    (h₁ : ∀ (r : k₀⟦X⟧) (x : completion k₀ S₀), Φ₁ (r • x) = σ r • Φ₁ x)
    (h₂ : ∀ (r : k₀⟦X⟧) (x : completion k₀ S₀), Φ₂ (r • x) = σ r • Φ₂ x)
    (h : ∀ s : S₀, Φ₁ (toCompletion k₀ S₀ s) = Φ₂ (toCompletion k₀ S₀ s)) : Φ₁ = Φ₂ := by
  refine RingHom.ext fun x => ?_
  rw [← sub_eq_zero]
  refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
  obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k₀ S₀ x n
  refine ⟨c ^ n • (Φ₁ y - Φ₂ y), ?_⟩
  rw [map_add, map_add, h s, h₁, h₂, map_pow, hσ, mul_pow, add_sub_add_left_eq_sub, ← smul_sub,
    mul_comm, mul_smul]

/-- A semilinear ring homomorphism into a complete algebra extends to the completion of its
source, as a semilinear ring homomorphism. -/
theorem exists_ringHom_completion_of_semilinear (u : k⟦X⟧ˣ) (hσ : σ X = (u : k⟦X⟧) * X)
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (φ : S₀ →+* B)
    (hφ : ∀ (r : k₀⟦X⟧) (s : S₀), φ (r • s) = σ r • φ s) :
    ∃ Φ : completion k₀ S₀ →+* B,
      (∀ (r : k₀⟦X⟧) (x : completion k₀ S₀), Φ (r • x) = σ r • Φ x) ∧
        ∀ s : S₀, Φ (toCompletion k₀ S₀ s) = φ s := by
  let : Algebra k₀⟦X⟧ B := Algebra.compHom B σ
  have : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B := isAdicComplete_compHom σ X X u hσ
  let φ' : S₀ →ₐ[k₀⟦X⟧] B :=
    { φ with
      commutes' := fun r => by
        have h := hφ r 1
        rw [map_one] at h
        change φ (algebraMap k₀⟦X⟧ S₀ r) = algebraMap k₀⟦X⟧ B r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact h }
  exact ⟨(completionLift k₀ φ').toRingHom, fun r x => map_smul (completionLift k₀ φ') r x,
    fun s => completionLift_toCompletion k₀ φ' s⟩

end Completion

/-! ### Formal series -/

section FormalSeries

variable {S₀ : Type*} [Ring S₀] [Algebra k₀ S₀] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

/-- The variable of `S[[h]]` is the multiple `X • 1` of the unit. -/
theorem FormalSeries.toPowerSeries_symm_X :
    FormalSeries.toPowerSeries.symm (X : PowerSeries S₀) = (X : k₀⟦X⟧) • (1 : FormalSeries S₀) := by
  apply FormalSeries.toPowerSeries.injective
  rw [RingEquiv.apply_symm_apply, FormalSeries.toPowerSeries_smul, map_X, map_one, mul_one]

/-- The constant series of a scalar of `k` is the image of the constant power series. -/
theorem FormalSeries.toPowerSeries_symm_C_algebraMap (r : k₀) :
    FormalSeries.toPowerSeries.symm (C (algebraMap k₀ S₀ r)) =
      algebraMap k₀⟦X⟧ (FormalSeries S₀) (C r) := by
  apply FormalSeries.toPowerSeries.injective
  rw [RingEquiv.apply_symm_apply, FormalSeries.algebraMap_apply, map_C]

/-- Two semilinear ring homomorphisms from an algebra `S[[h]]` of formal series to a separated
algebra are equal when they agree on the constant series. -/
theorem FormalSeries.ringHom_ext_of_semilinear {c : k⟦X⟧} (hσ : σ X = c * X)
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] {Φ₁ Φ₂ : FormalSeries S₀ →+* B}
    (h₁ : ∀ (r : k₀⟦X⟧) (x : FormalSeries S₀), Φ₁ (r • x) = σ r • Φ₁ x)
    (h₂ : ∀ (r : k₀⟦X⟧) (x : FormalSeries S₀), Φ₂ (r • x) = σ r • Φ₂ x)
    (h : ∀ s : S₀, Φ₁ (FormalSeries.toPowerSeries.symm (C s)) =
      Φ₂ (FormalSeries.toPowerSeries.symm (C s))) : Φ₁ = Φ₂ := by
  have hHaus : IsHausdorff (Ideal.span {(c * X : k⟦X⟧)}) B :=
    (isHausdorff_span_iff (c * X : k⟦X⟧)).2 fun x hx =>
      (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance x fun n => by
        obtain ⟨y, hy⟩ := hx n
        exact ⟨c ^ n • y, by rw [hy, mul_pow, mul_comm, mul_smul]⟩
  have hX : ∀ Φ : FormalSeries S₀ →+* B,
      (∀ (r : k₀⟦X⟧) (x : FormalSeries S₀), Φ (r • x) = σ r • Φ x) →
      (Φ.comp (FormalSeries.toPowerSeries (S := S₀)).symm.toRingHom) X =
        (c * X : k⟦X⟧) • (1 : B) := by
    intro Φ hΦ
    change Φ (FormalSeries.toPowerSeries.symm (X : PowerSeries S₀)) = _
    rw [FormalSeries.toPowerSeries_symm_X (k₀ := k₀), hΦ, map_one, hσ]
  have key := ringHom_ext_of_C_of_isHausdorff (c * X : k⟦X⟧)
    (Φ₁.comp (FormalSeries.toPowerSeries (S := S₀)).symm.toRingHom)
    (Φ₂.comp (FormalSeries.toPowerSeries (S := S₀)).symm.toRingHom) (hX Φ₁ h₁) (hX Φ₂ h₂) h
  refine RingHom.ext fun x => ?_
  have := DFunLike.congr_fun key (FormalSeries.toPowerSeries x)
  simpa using this

end FormalSeries

/-! ### Completed tensor products -/

section Tensor

variable {A₀ A₀' : Type*} [Ring A₀] [Algebra k₀⟦X⟧ A₀] [Ring A₀'] [Algebra k₀⟦X⟧ A₀']
  {A A' : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring A'] [Algebra k⟦X⟧ A']
  {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

/-- Two semilinear ring homomorphisms from a completed tensor product to a separated algebra
are equal when they agree on the elements `a ⊗̂ b`. -/
theorem completedTensor_ringHom_ext_of_semilinear {c : k⟦X⟧} (hσ : σ X = c * X)
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] {Φ₁ Φ₂ : completedTensor k₀ A₀ A₀' →+* B}
    (h₁ : ∀ (r : k₀⟦X⟧) (x : completedTensor k₀ A₀ A₀'), Φ₁ (r • x) = σ r • Φ₁ x)
    (h₂ : ∀ (r : k₀⟦X⟧) (x : completedTensor k₀ A₀ A₀'), Φ₂ (r • x) = σ r • Φ₂ x)
    (h : ∀ (a : A₀) (b : A₀'), Φ₁ (tmul k₀ a b) = Φ₂ (tmul k₀ a b)) : Φ₁ = Φ₂ := by
  refine completion_ringHom_ext_of_semilinear σ hσ h₁ h₂ fun s => ?_
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a b => exact h a b
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The completed tensor product `Θ ⊗̂ Θ'` of two semilinear ring homomorphisms: a semilinear
ring homomorphism between the completed tensor products that sends `a ⊗̂ b` to
`Θ a ⊗̂ Θ' b`. -/
theorem exists_ringHom_completedTensor_of_semilinear (u : k⟦X⟧ˣ) (hσ : σ X = (u : k⟦X⟧) * X)
    (Θ : A₀ →+* A) (hΘ : ∀ (r : k₀⟦X⟧) (x : A₀), Θ (r • x) = σ r • Θ x)
    (Θ' : A₀' →+* A') (hΘ' : ∀ (r : k₀⟦X⟧) (x : A₀'), Θ' (r • x) = σ r • Θ' x) :
    ∃ Θ₂ : completedTensor k₀ A₀ A₀' →+* completedTensor k A A',
      (∀ (r : k₀⟦X⟧) (x : completedTensor k₀ A₀ A₀'), Θ₂ (r • x) = σ r • Θ₂ x) ∧
        ∀ (a : A₀) (b : A₀'), Θ₂ (tmul k₀ a b) = tmul k (Θ a) (Θ' b) := by
  let : Algebra k₀⟦X⟧ (completedTensor k A A') := Algebra.compHom _ σ
  let f₁ : A₀ →ₐ[k₀⟦X⟧] completedTensor k A A' :=
    { (inl k A A').toRingHom.comp Θ with
      commutes' := fun r => by
        have h := hΘ r 1
        rw [map_one] at h
        change inl k A A' (Θ (algebraMap k₀⟦X⟧ A₀ r)) =
          algebraMap k⟦X⟧ (completedTensor k A A') (σ r)
        rw [Algebra.algebraMap_eq_smul_one, h, map_smul, map_one,
          Algebra.algebraMap_eq_smul_one] }
  let f₂ : A₀' →ₐ[k₀⟦X⟧] completedTensor k A A' :=
    { (inr k A A').toRingHom.comp Θ' with
      commutes' := fun r => by
        have h := hΘ' r 1
        rw [map_one] at h
        change inr k A A' (Θ' (algebraMap k₀⟦X⟧ A₀' r)) =
          algebraMap k⟦X⟧ (completedTensor k A A') (σ r)
        rw [Algebra.algebraMap_eq_smul_one, h, map_smul, map_one,
          Algebra.algebraMap_eq_smul_one] }
  have hcomm : ∀ (a : A₀) (b : A₀'), Commute (f₁ a) (f₂ b) := fun a b => by
    change inl k A A' (Θ a) * inr k A A' (Θ' b) = inr k A A' (Θ' b) * inl k A A' (Θ a)
    rw [inl_mul_inr, inr_mul_inl]
  obtain ⟨Θ₂, h1, h2⟩ := exists_ringHom_completion_of_semilinear σ u hσ
    (Algebra.TensorProduct.lift f₁ f₂ hcomm).toRingHom
    fun r s => map_smul (Algebra.TensorProduct.lift f₁ f₂ hcomm) r s
  refine ⟨Θ₂, h1, fun a b => ?_⟩
  rw [tmul, h2]
  change Algebra.TensorProduct.lift f₁ f₂ hcomm (a ⊗ₜ[k₀⟦X⟧] b) = _
  rw [Algebra.TensorProduct.lift_tmul]
  exact inl_mul_inr k (Θ a) (Θ' b)

end Tensor

end Hadic
