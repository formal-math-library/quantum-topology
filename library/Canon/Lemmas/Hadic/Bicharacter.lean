/-
Exponentials that intertwine, bicharacters of a topological coproduct, and the factorisation
of a universal R-matrix into a twisted bicharacter and a bicharacter.
-/
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.Exp

/-!
# Bicharacters of a topological coproduct

Let `A` be an algebra over `k⟦X⟧`, `h = X`, with a coproduct `Δ : A → A ⊗̂ A`.  An element `D` of
`A ⊗̂ A` is a *bicharacter* when it satisfies the two hexagon identities of a universal
R-matrix, `(Δ ⊗̂ id) D = D₁₃ D₂₃` and `(id ⊗̂ Δ) D = D₁₃ D₁₂`.  The universal R-matrix of a
quantum group is a product `Θ D` of a bicharacter `D`, the exponential of a combination of
tensors of primitive elements, and a factor `Θ` that satisfies the hexagon identities twisted
by `D`.  This file proves the parts of this factorisation that do not depend on the algebra.

* `Hadic.exp_mul_of_mul_eq`: if `x a = a x'` then `exp x * a = a * exp x'`.
* `Hadic.map_exp_mul_smul`, `Hadic.exp_mul_smul_add`, `Hadic.completedTensorMap_exp_mul_smul`,
  `Hadic.completedTensor_exp_mul_smul_add`: the exponentials `exp (s h y)` under algebra maps
  and sums of commuting elements.
* `Hadic.IsBicharacter`, `Hadic.IsTwistedBicharacter`: the two pairs of hexagon identities.
* `Hadic.isBicharacter_exp_mul_smul`: the exponential of `s h κ` is a bicharacter when `κ` is a
  combination of tensors `a ⊗̂ b` of commuting primitive elements.
* `Hadic.IsBicharacter.mul`: a twisted bicharacter times its bicharacter is a bicharacter.
* `Hadic.isUniversalRMatrix_of_isBicharacter`: an invertible bicharacter that intertwines the
  coproduct with its opposite is a universal R-matrix.

The identities in the triple completed tensor products are kept inside the two predicates:
the types of these products are large terms, and statements that spell them out are slow to
process.
-/

open PowerSeries TensorProduct

namespace Hadic

section Span

variable {R S D : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [Semiring D] [Algebra R D]

/-- Two algebra maps whose values on a set commute pairwise have commuting values on its
linear span. -/
theorem commute_map_of_mem_span (Φ₁ Φ₂ : S →ₐ[R] D) {G : Set S}
    (h : ∀ z ∈ G, ∀ z' ∈ G, Commute (Φ₁ z) (Φ₂ z')) {x x' : S}
    (hx : x ∈ Submodule.span R G) (hx' : x' ∈ Submodule.span R G) :
    Commute (Φ₁ x) (Φ₂ x') := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    induction hx' using Submodule.span_induction with
    | mem z' hz' => exact h z hz z' hz'
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add a b _ _ ha hb => rw [map_add]; exact ha.add_right hb
    | smul r a _ ha => rw [map_smul]; exact ha.smul_right r
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add a b _ _ ha hb => rw [map_add]; exact ha.add_left hb
  | smul r a _ ha => rw [map_smul]; exact ha.smul_left r

end Span

variable (k : Type*) [CommRing k]

section Tensor

variable {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- `(x ⊗̂ 1) ⊗̂ y` and `(1 ⊗̂ x') ⊗̂ y'` commute when `y` and `y'` do. -/
theorem commute_tmul_tmul_one_tmul_one_tmul (x x' : A) {y y' : B} (h : Commute y y') :
    Commute (tmul k (tmul k x (1 : A)) y) (tmul k (tmul k (1 : A) x') y') :=
  (tmul_mul_tmul k _ _ _ _).trans
    ((congrArg₂ (tmul k) ((inl_mul_inr k x x').trans (inr_mul_inl k x x').symm) h.eq).trans
      (tmul_mul_tmul k _ _ _ _).symm)

/-- `x ⊗̂ (1 ⊗̂ y)` and `x' ⊗̂ (y' ⊗̂ 1)` commute when `x` and `x'` do. -/
theorem commute_tmul_one_tmul_tmul_tmul_one {x x' : A} (h : Commute x x') (y y' : B) :
    Commute (tmul k x (tmul k (1 : B) y)) (tmul k x' (tmul k y' (1 : B))) :=
  (tmul_mul_tmul k _ _ _ _).trans
    ((congrArg₂ (tmul k) h.eq ((inr_mul_inl k y' y).trans (inl_mul_inr k y' y).symm)).trans
      (tmul_mul_tmul k _ _ _ _).symm)

end Tensor

section Exp

variable [Algebra ℚ k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- If `x a = a x'` for two multiples `x`, `x'` of `h` in a separated and complete algebra, then
`exp x * a = a * exp x'`. -/
theorem exp_mul_of_mul_eq [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {x x' a : A}
    (hx : ∃ y : A, x = (X : k⟦X⟧) • y) (hx' : ∃ y : A, x' = (X : k⟦X⟧) • y)
    (h : x * a = a * x') : exp k x * a = a * exp k x' := by
  have hpow : ∀ m : ℕ, x ^ m * a = a * x' ^ m := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
    | succ m ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  have h1 := (hasSum_tsum_smul_pow k
    (fun m : ℕ => (C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧)) hx).map k
      (LinearMap.mulRight k⟦X⟧ a)
  have h2 := (hasSum_tsum_smul_pow k
    (fun m : ℕ => (C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧)) hx').map k
      (LinearMap.mulLeft k⟦X⟧ a)
  simp only [LinearMap.mulRight_apply, LinearMap.mulLeft_apply, smul_mul_assoc, hpow,
    mul_smul_comm] at h1 h2
  exact h1.unique k h2

/-- An algebra map from a complete algebra to a separated one sends `exp (s h y)` to
`exp (s h φ(y))`. -/
theorem map_exp_mul_smul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] (φ : A →ₐ[k⟦X⟧] B) (s : k⟦X⟧) (y : A) :
    φ (exp k ((X * s : k⟦X⟧) • y)) = exp k ((X * s : k⟦X⟧) • φ y) :=
  (map_exp k φ ⟨s • y, mul_smul _ _ _⟩).trans (congrArg (exp k) (map_smul φ _ y))

/-- `exp (s h (y + z)) = exp (s h y) * exp (s h z)` for commuting `y` and `z` in a separated and
complete algebra. -/
theorem exp_mul_smul_add [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (s : k⟦X⟧) {y z : A}
    (hyz : Commute y z) :
    exp k ((X * s : k⟦X⟧) • (y + z)) =
      exp k ((X * s : k⟦X⟧) • y) * exp k ((X * s : k⟦X⟧) • z) :=
  (congrArg (exp k) (smul_add _ y z)).trans
    (exp_add k ⟨s • y, mul_smul _ _ _⟩ ⟨s • z, mul_smul _ _ _⟩
      ((hyz.smul_left _).smul_right _))

variable {A' B' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B']

/-- The completed tensor product `f ⊗̂ g` of two algebra maps sends `exp (s h y)` to
`exp (s h (f ⊗̂ g)(y))`. -/
theorem completedTensorMap_exp_mul_smul (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B') (s : k⟦X⟧)
    (y : completedTensor k A B) :
    completedTensorMap k f g (exp k ((X * s : k⟦X⟧) • y)) =
      exp k ((X * s : k⟦X⟧) • completedTensorMap k f g y) :=
  map_exp_mul_smul k (completedTensorMap k f g) s y

/-- `exp (s h (y + z)) = exp (s h y) * exp (s h z)` for commuting elements of a completed
tensor product. -/
theorem completedTensor_exp_mul_smul_add (s : k⟦X⟧) {y z : completedTensor k A B}
    (hyz : Commute y z) :
    exp k ((X * s : k⟦X⟧) • (y + z)) =
      exp k ((X * s : k⟦X⟧) • y) * exp k ((X * s : k⟦X⟧) • z) :=
  exp_mul_smul_add k s hyz

end Exp

section Bicharacter

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- An element `D` of `A ⊗̂ A` is a bicharacter for the coproduct `Δ : A → A ⊗̂ A` when it
satisfies the two hexagon identities of a universal R-matrix: `(Δ ⊗̂ id) D = D₁₃ D₂₃` in
`(A ⊗̂ A) ⊗̂ A` and `(id ⊗̂ Δ) D = D₁₃ D₁₂` in `A ⊗̂ (A ⊗̂ A)`, with the legs of
`Hadic.IsUniversalRMatrix`. -/
def IsBicharacter (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (D : completedTensor k A A) : Prop :=
  completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) D =
      completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) D *
        completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) D ∧
    completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ D =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) D *
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) D

/-- An element `Θ` of `A ⊗̂ A` satisfies the hexagon identities twisted by `D` when
`(Δ ⊗̂ id) Θ · D₁₃ = Θ₁₃ D₁₃ Θ₂₃` in `(A ⊗̂ A) ⊗̂ A` and `(id ⊗̂ Δ) Θ · D₁₃ = Θ₁₃ D₁₃ Θ₁₂` in
`A ⊗̂ (A ⊗̂ A)`, with the legs of `Hadic.IsUniversalRMatrix`.  For an invertible `D` these say
`(Δ ⊗̂ id) Θ = Θ₁₃ (D₁₃ Θ₂₃ D₁₃⁻¹)` and `(id ⊗̂ Δ) Θ = Θ₁₃ (D₁₃ Θ₁₂ D₁₃⁻¹)`: the identities of the
quasi-R-matrix of a quantum group, for its Cartan factor `D`. -/
def IsTwistedBicharacter (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (D Θ : completedTensor k A A) : Prop :=
  completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) Θ *
        completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) D =
      completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) Θ *
          completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) D *
        completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) Θ ∧
    completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ Θ *
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) D =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) Θ *
          completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) D *
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) Θ

variable {k}

/-- An invertible bicharacter `R` with `R Δ(x) = Δᵒᵖ(x) R` for all `x` is a universal
R-matrix. -/
theorem isUniversalRMatrix_of_isBicharacter {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {R : completedTensor k A A} (hu : IsUnit R)
    (hmul : ∀ x : A, R * Δ x = completedTensorComm k A A (Δ x) * R)
    (hb : IsBicharacter k Δ R) : IsUniversalRMatrix k Δ R :=
  ⟨hu, hmul, hb.1, hb.2⟩

/-- In a monoid, `x = p q` and `y p = u p v` give `y x = (u p) (v q)`. -/
theorem mul_eq_mul_mul_of_mul_eq {M : Type*} [Monoid M] {x y p q u v : M} (hx : x = p * q)
    (hy : y * p = u * p * v) : y * x = u * p * (v * q) := by
  rw [hx, ← mul_assoc, hy, mul_assoc]

/-- If `D` is a bicharacter and `Θ` satisfies the hexagon identities twisted by `D`, then
`Θ D` is a bicharacter. -/
theorem IsBicharacter.mul {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {D Θ : completedTensor k A A} (hD : IsBicharacter k Δ D)
    (hΘ : IsTwistedBicharacter k Δ D Θ) : IsBicharacter k Δ (Θ * D) :=
  ⟨(map_mul (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)) Θ D).trans
      ((mul_eq_mul_mul_of_mul_eq hD.1 hΘ.1).trans
        (congrArg₂ (· * ·)
          (map_mul (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A)) Θ D).symm
          (map_mul (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A)) Θ D).symm)),
    (map_mul (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ) Θ D).trans
      ((mul_eq_mul_mul_of_mul_eq hD.2 hΘ.2).trans
        (congrArg₂ (· * ·)
          (map_mul (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A)) Θ D).symm
          (map_mul (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A)) Θ D).symm))⟩

variable (k) [Algebra ℚ k]

/-- The exponential of `s h κ` is a bicharacter when `κ` is a combination of tensors `a ⊗̂ b` of
elements of a set `P` of pairwise commuting primitive elements, `Δ a = a ⊗̂ 1 + 1 ⊗̂ a`: the
Cartan factor of the universal R-matrix of a quantum group is of this form. -/
theorem isBicharacter_exp_mul_smul {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {P : Set A}
    (hP : ∀ a ∈ P, Δ a = tmul k a 1 + tmul k 1 a) (hc : ∀ a ∈ P, ∀ b ∈ P, Commute a b)
    {κ : completedTensor k A A}
    (hκ : κ ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b}) (s : k⟦X⟧) :
    IsBicharacter k Δ (exp k ((X * s : k⟦X⟧) • κ)) := by
  have h₁ : completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) κ =
      completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) κ +
        completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) κ :=
    LinearMap.eqOn_span
      (f := (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)).toLinearMap)
      (g := (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A)).toLinearMap +
        (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A)).toLinearMap)
      (by
        rintro _ ⟨a, ha, b, -, rfl⟩
        exact (congrArg (fun z => tmul k z b) (hP a ha)).trans (add_tmul k _ _ _)) hκ
  have c₁ : Commute (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) κ)
      (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) κ) :=
    commute_map_of_mem_span _ _
      (by
        rintro _ ⟨a, -, b, hb, rfl⟩ _ ⟨a', -, b', hb', rfl⟩
        exact commute_tmul_tmul_one_tmul_one_tmul k a a' (hc b hb b' hb')) hκ hκ
  have h₂ : completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ κ =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) κ +
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) κ :=
    LinearMap.eqOn_span
      (f := (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ).toLinearMap)
      (g := (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A)).toLinearMap +
        (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A)).toLinearMap)
      (by
        rintro _ ⟨a, -, b, hb, rfl⟩
        exact (congrArg (fun z => tmul k a z) (hP b hb)).trans
          ((tmul_add k _ _ _).trans (add_comm _ _))) hκ
  have c₂ : Commute (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) κ)
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) κ) :=
    commute_map_of_mem_span _ _
      (by
        rintro _ ⟨a, ha, b, -, rfl⟩ _ ⟨a', ha', b', -, rfl⟩
        exact commute_tmul_one_tmul_tmul_tmul_one k (hc a ha a' ha') b b') hκ hκ
  exact ⟨(completedTensorMap_exp_mul_smul k Δ (AlgHom.id k⟦X⟧ A) s κ).trans
      ((congrArg (fun z => exp k ((X * s : k⟦X⟧) • z)) h₁).trans
        ((completedTensor_exp_mul_smul_add k s c₁).trans
          (congrArg₂ (· * ·)
            (completedTensorMap_exp_mul_smul k (inl k A A) (AlgHom.id k⟦X⟧ A) s κ).symm
            (completedTensorMap_exp_mul_smul k (inr k A A) (AlgHom.id k⟦X⟧ A) s κ).symm))),
    (completedTensorMap_exp_mul_smul k (AlgHom.id k⟦X⟧ A) Δ s κ).trans
      ((congrArg (fun z => exp k ((X * s : k⟦X⟧) • z)) h₂).trans
        ((completedTensor_exp_mul_smul_add k s c₂).trans
          (congrArg₂ (· * ·)
            (completedTensorMap_exp_mul_smul k (AlgHom.id k⟦X⟧ A) (inr k A A) s κ).symm
            (completedTensorMap_exp_mul_smul k (AlgHom.id k⟦X⟧ A) (inl k A A) s κ).symm)))⟩

end Bicharacter

end Hadic
