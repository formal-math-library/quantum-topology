/-
Characters of the series `U(𝔤)[[h]]` over the enveloping algebra of an abelian Lie algebra.
-/
import Canon.Lemmas.Hadic.AbelianEnveloping
import Canon.Lemmas.Hadic.ScalarRMatrix

/-!
# Characters of `U(𝔤)[[h]]` for an abelian Lie algebra

A character of an algebra `A` over `k⟦X⟧` is a map of algebras `A → k⟦X⟧`.  Two characters
`χ₁`, `χ₂` give the map of algebras `χ₁ ⊗̂ χ₂ : A ⊗̂ A → k⟦X⟧`, and three characters turn the
identity `R₁₂ (Δ ⊗̂ id)(R) = R₂₃ (id ⊗̂ Δ)(R)` of a coboundary structure into an identity of
power series.

For an abelian Lie algebra `𝔤`, every linear form `f` on `𝔤` extends to a character of
`U(𝔤)[[h]]`.  These characters show that `exp (h (x ⊗̂ y - y ⊗̂ x))` is not `1` when `x` and `y`
are linearly independent, and that `exp (h (x ⊗̂ 1 - 1 ⊗̂ x))` fails
`R₁₂ (Δ ⊗̂ id)(R) = R₂₃ (id ⊗̂ Δ)(R)` when `x ≠ 0`.
-/

open PowerSeries
open scoped TensorProduct

universe u

namespace Hadic

section Generic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The value of `χ₁ ⊗̂ χ₂` on `a ⊗̂ b - b ⊗̂ a`. -/
theorem completedTensorLift_wedge (χ₁ χ₂ : A →ₐ[k⟦X⟧] k⟦X⟧) (a b : A) :
    completedTensorLift k χ₁ χ₂ (fun _ _ => Commute.all _ _) (wedge k a b) =
      χ₁ a * χ₂ b - χ₁ b * χ₂ a := by
  rw [wedge, map_sub, completedTensorLift_tmul, completedTensorLift_tmul]

/-- The value of `χ₁ ⊗̂ χ₂` on `exp (h (a ⊗̂ b - b ⊗̂ a))`. -/
theorem completedTensorLift_expWedge [Algebra ℚ k] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (χ₁ χ₂ : A →ₐ[k⟦X⟧] k⟦X⟧) (a b : A) :
    completedTensorLift k χ₁ χ₂ (fun _ _ => Commute.all _ _) (expWedge k a b) =
      exp k ((X : k⟦X⟧) • (χ₁ a * χ₂ b - χ₁ b * χ₂ a)) := by
  rw [expWedge, map_exp_smul, completedTensorLift_wedge]

/-- Three characters applied to the identity `R₁₂ (Δ ⊗̂ id)(R) = R₂₃ (id ⊗̂ Δ)(R)`: with
`χ * χ' = (χ ⊗̂ χ') ∘ Δ` the convolution of characters,
`(χ₁ ⊗̂ χ₂)(R) ((χ₁ * χ₂) ⊗̂ χ₃)(R) = (χ₂ ⊗̂ χ₃)(R) (χ₁ ⊗̂ (χ₂ * χ₃))(R)`. -/
theorem completedTensorLift_mul_of_assoc_eq (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (χ₁ χ₂ χ₃ : A →ₐ[k⟦X⟧] k⟦X⟧) (R : completedTensor k A A)
    (h : completedTensorAssoc k A
        (inl k (completedTensor k A A) A R * completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) R) =
      inr k A (completedTensor k A A) R * completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ R) :
    completedTensorLift k χ₁ χ₂ (fun _ _ => Commute.all _ _) R *
        completedTensorLift k
          ((completedTensorLift k χ₁ χ₂ (fun _ _ => Commute.all _ _)).comp Δ) χ₃
          (fun _ _ => Commute.all _ _) R =
      completedTensorLift k χ₂ χ₃ (fun _ _ => Commute.all _ _) R *
        completedTensorLift k χ₁
          ((completedTensorLift k χ₂ χ₃ (fun _ _ => Commute.all _ _)).comp Δ)
          (fun _ _ => Commute.all _ _) R := by
  -- the maps `L₁₂ = χ₁ ⊗̂ χ₂`, `L₂₃ = χ₂ ⊗̂ χ₃` and `Φ = χ₁ ⊗̂ (χ₂ ⊗̂ χ₃)`
  have L₁₂_tmul : ∀ a b : A, completedTensorLift k χ₁ χ₂ (fun _ _ => Commute.all _ _)
      (tmul k a b) = χ₁ a * χ₂ b := fun a b => completedTensorLift_tmul k χ₁ χ₂ _ a b
  have L₂₃_tmul : ∀ a b : A, completedTensorLift k χ₂ χ₃ (fun _ _ => Commute.all _ _)
      (tmul k a b) = χ₂ a * χ₃ b := fun a b => completedTensorLift_tmul k χ₂ χ₃ _ a b
  generalize completedTensorLift k χ₁ χ₂ (fun _ _ => Commute.all _ _) = L₁₂ at L₁₂_tmul ⊢
  generalize completedTensorLift k χ₂ χ₃ (fun _ _ => Commute.all _ _) = L₂₃ at L₂₃_tmul ⊢
  obtain ⟨Φ, Φ_tmul⟩ : ∃ Φ : completedTensor k A (completedTensor k A A) →ₐ[k⟦X⟧] k⟦X⟧,
      ∀ (a : A) (z : completedTensor k A A), Φ (tmul k a z) = χ₁ a * L₂₃ z :=
    ⟨completedTensorLift k χ₁ L₂₃ (fun _ _ => Commute.all _ _),
      fun a z => completedTensorLift_tmul k χ₁ L₂₃ _ a z⟩
  -- the values of `id ⊗̂ inl`, `Δ ⊗̂ id` and `id ⊗̂ Δ` on `a ⊗̂ 1` and `1 ⊗̂ b`
  have m1 : ∀ a : A, completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) (inl k A A a) =
      tmul k a (1 : completedTensor k A A) := fun a =>
    (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A)) (inl_apply k a)).trans
      ((completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) (inl k A A) a 1).trans
        (congrArg (fun w => tmul k a w) (map_one (inl k A A))))
  have m2 : ∀ b : A, completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) (inr k A A b) =
      tmul k (1 : A) (tmul k b (1 : A)) := fun b =>
    (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A)) (inr_apply k b)).trans
      ((completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) (inl k A A) 1 b).trans
        (congrArg (fun w => tmul k (1 : A) w) (inl_apply k b)))
  have m3 : ∀ a : A, completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (inl k A A a) =
      inl k (completedTensor k A A) A (Δ a) := fun a =>
    (congrArg (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)) (inl_apply k a)).trans
      ((completedTensorMap_tmul k Δ (AlgHom.id k⟦X⟧ A) a 1).trans (inl_apply k (Δ a)).symm)
  have m4 : ∀ b : A, completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (inr k A A b) =
      tmul k (tmul k (1 : A) (1 : A)) b := fun b =>
    (congrArg (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)) (inr_apply k b)).trans
      ((completedTensorMap_tmul k Δ (AlgHom.id k⟦X⟧ A) 1 b).trans
        (congrArg (fun w => tmul k w b)
          ((map_one Δ).trans (tmul_one_one k (A := A) (B := A)).symm)))
  have m5 : ∀ a : A, completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (inl k A A a) =
      tmul k a (1 : completedTensor k A A) := fun a =>
    (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ) (inl_apply k a)).trans
      ((completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) Δ a 1).trans
        (congrArg (fun w => tmul k a w) (map_one Δ)))
  have m6 : ∀ b : A, completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (inr k A A b) =
      tmul k (1 : A) (Δ b) := fun b =>
    (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ) (inr_apply k b)).trans
      (completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) Δ 1 b)
  -- `Φ (z₁₂) = L₁₂ z`
  have hi : ∀ z : completedTensor k A A,
      Φ (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) z) = L₁₂ z := fun z =>
    AlgHom.congr_fun (completedTensor_algHom_ext k
      (g₁ := Φ.comp (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A))) (g₂ := L₁₂)
      (fun a => ((congrArg Φ (m1 a)).trans ((Φ_tmul a 1).trans
        (by rw [map_one, mul_one]))).trans
        ((congrArg L₁₂ (inl_apply k a)).trans ((L₁₂_tmul a 1).trans
          (by rw [map_one, mul_one]))).symm)
      (fun b => ((congrArg Φ (m2 b)).trans ((Φ_tmul 1 (tmul k b 1)).trans
        (by rw [map_one, one_mul, L₂₃_tmul, map_one, mul_one]))).trans
        ((congrArg L₁₂ (inr_apply k b)).trans ((L₁₂_tmul 1 b).trans
          (by rw [map_one, one_mul]))).symm)) z
  -- `Φ (α ((Δ ⊗̂ id) z)) = ((χ₁ * χ₂) ⊗̂ χ₃)(z)`
  have hii : ∀ z : completedTensor k A A,
      Φ (completedTensorAssoc k A (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) z)) =
        completedTensorLift k (L₁₂.comp Δ) χ₃ (fun _ _ => Commute.all _ _) z := fun z =>
    AlgHom.congr_fun (completedTensorLift_unique k (L₁₂.comp Δ) χ₃
      (fun _ _ => Commute.all _ _)
      ((Φ.comp (completedTensorAssoc k A)).comp (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)))
      (fun a => (congrArg (fun w => Φ (completedTensorAssoc k A w)) (m3 a)).trans
        ((congrArg Φ (completedTensorAssoc_inl k (Δ a))).trans (hi (Δ a))))
      (fun b => (congrArg (fun w => Φ (completedTensorAssoc k A w)) (m4 b)).trans
        ((congrArg Φ (completedTensorAssoc_tmul k A 1 1 b)).trans
          ((Φ_tmul 1 (tmul k 1 b)).trans
            (by rw [map_one, one_mul, L₂₃_tmul, map_one, one_mul]))))) z
  -- `Φ (1 ⊗̂ z) = L₂₃ z`
  have hiii : ∀ z : completedTensor k A A, Φ (inr k A (completedTensor k A A) z) = L₂₃ z :=
    fun z => (congrArg Φ (inr_apply k z)).trans
      ((Φ_tmul 1 z).trans (by rw [map_one, one_mul]))
  -- `Φ ((id ⊗̂ Δ) z) = (χ₁ ⊗̂ (χ₂ * χ₃))(z)`
  have hiv : ∀ z : completedTensor k A A,
      Φ (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ z) =
        completedTensorLift k χ₁ (L₂₃.comp Δ) (fun _ _ => Commute.all _ _) z := fun z =>
    AlgHom.congr_fun (completedTensorLift_unique k χ₁ (L₂₃.comp Δ)
      (fun _ _ => Commute.all _ _) (Φ.comp (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ))
      (fun a => (congrArg Φ (m5 a)).trans ((Φ_tmul a 1).trans (by rw [map_one, mul_one])))
      (fun b => (congrArg Φ (m6 b)).trans ((Φ_tmul 1 (Δ b)).trans
        (by rw [map_one, one_mul, AlgHom.comp_apply])))) z
  exact (congrArg₂ (· * ·)
      ((congrArg Φ (completedTensorAssoc_inl k R)).trans (hi R)).symm (hii R).symm).trans
    (((map_mul Φ _ _).symm.trans
      ((congrArg Φ (map_mul (completedTensorAssoc k A) _ _).symm).trans (congrArg Φ h))).trans
      ((map_mul Φ _ _).trans (congrArg₂ (· * ·) (hiii R) (hiv R))))

end Generic

namespace EnvelopingSeries

attribute [local instance] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- For an abelian Lie algebra `𝔤`, a linear form on `𝔤` as a homomorphism of Lie algebras to
the ground ring. -/
def formLieHom (hg : ∀ x y : g, ⁅x, y⁆ = 0) (f : g →ₗ[k] k) : g →ₗ⁅k⁆ k where
  toLinearMap := f
  map_lie' := fun {x y} => by
    change f ⁅x, y⁆ = ⁅f x, f y⁆
    rw [hg, map_zero, LieRing.of_associative_ring_bracket, mul_comm, sub_self]

/-- For an abelian Lie algebra `𝔤`, the character of `U(𝔤)[[h]]` that extends a linear form `f`
on `𝔤`: the map of algebras `U(𝔤)[[h]] → k⟦X⟧` over `k⟦X⟧` with `x ↦ f x` for `x` in `𝔤`. -/
noncomputable def character (hg : ∀ x y : g, ⁅x, y⁆ = 0) (f : g →ₗ[k] k) :
    EnvelopingSeries k g →ₐ[k⟦X⟧] k⟦X⟧ :=
  FormalSeries.liftHom ((C : k →+* k⟦X⟧).comp
    (UniversalEnvelopingAlgebra.lift k (formLieHom hg f)).toRingHom) fun c => by
      change C (UniversalEnvelopingAlgebra.lift k (formLieHom hg f) (algebraMap k _ c)) = _
      rw [AlgHom.commutes]
      rfl

/-- The character of a linear form `f` has the value `f x` at `x` in `𝔤`. -/
theorem character_gen (hg : ∀ x y : g, ⁅x, y⁆ = 0) (f : g →ₗ[k] k) (x : g) :
    character hg f (gen k g x) = C (f x) := by
  rw [character, gen, FormalSeries.liftHom_const]
  change C (UniversalEnvelopingAlgebra.lift k (formLieHom hg f)
    (UniversalEnvelopingAlgebra.ι k x)) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The convolution of the characters of two linear forms is the character of their sum. -/
theorem completedTensorLift_character_comp_comul (hg : ∀ x y : g, ⁅x, y⁆ = 0)
    (f f' : g →ₗ[k] k) :
    (completedTensorLift k (character hg f) (character hg f')
      (fun _ _ => Commute.all _ _)).comp (comul k g) = character hg (f + f') :=
  algHom_ext_gen fun x => by
    rw [AlgHom.comp_apply, comul_gen, map_add, completedTensorLift_tmul,
      completedTensorLift_tmul, map_one, map_one, mul_one, one_mul, character_gen,
      character_gen, character_gen, LinearMap.add_apply, map_add]

variable [Algebra ℚ k]

/-- For an abelian Lie algebra `𝔤` and `x`, `y` in `𝔤` with `f₁ x f₂ y ≠ f₁ y f₂ x` for two
linear forms `f₁`, `f₂`, the element `exp (h (x ⊗̂ y - y ⊗̂ x))` is not `1`. -/
theorem expWedge_gen_ne_one (hg : ∀ x y : g, ⁅x, y⁆ = 0) (x y : g) (f₁ f₂ : g →ₗ[k] k)
    (h : f₁ x * f₂ y - f₁ y * f₂ x ≠ 0) : expWedge k (gen k g x) (gen k g y) ≠ 1 := by
  intro h1
  have h2 := congrArg (completedTensorLift k (character hg f₁) (character hg f₂)
    (fun _ _ => Commute.all _ _)) h1
  rw [completedTensorLift_expWedge, character_gen, character_gen, character_gen,
    character_gen, ← map_mul, ← map_mul, ← map_sub, map_one] at h2
  have h3 := congrArg (coeff 1) h2
  rw [coeff_one_exp_X_smul_C, coeff_one, if_neg one_ne_zero] at h3
  exact h h3

/-- For an abelian Lie algebra `𝔤` and `x` in `𝔤` on which the linear form `f` does not vanish,
the element `R = exp (h (x ⊗̂ 1 - 1 ⊗̂ x))` fails the identity of power series that the
characters `χ₁`, `χ₂ = χ₃` of the linear forms `f`, `0` derive from
`R₁₂ (Δ ⊗̂ id)(R) = R₂₃ (id ⊗̂ Δ)(R)` (`Hadic.completedTensorLift_mul_of_assoc_eq`): its two
sides are `exp (2 h f(x))` and `exp (h f(x))`. -/
theorem completedTensorLift_character_expWedge_gen_one_ne (hg : ∀ x y : g, ⁅x, y⁆ = 0) (x : g)
    (f : g →ₗ[k] k) (hf : f x ≠ 0) :
    completedTensorLift k (character hg f) (character hg 0) (fun _ _ => Commute.all _ _)
          (expWedge k (gen k g x) 1) *
        completedTensorLift k
          ((completedTensorLift k (character hg f) (character hg 0)
            (fun _ _ => Commute.all _ _)).comp (comul k g)) (character hg 0)
          (fun _ _ => Commute.all _ _) (expWedge k (gen k g x) 1) ≠
      completedTensorLift k (character hg 0) (character hg 0) (fun _ _ => Commute.all _ _)
          (expWedge k (gen k g x) 1) *
        completedTensorLift k (character hg f)
          ((completedTensorLift k (character hg 0) (character hg 0)
            (fun _ _ => Commute.all _ _)).comp (comul k g))
          (fun _ _ => Commute.all _ _) (expWedge k (gen k g x) 1) := by
  intro h1
  rw [completedTensorLift_character_comp_comul, completedTensorLift_character_comp_comul,
    completedTensorLift_expWedge, completedTensorLift_expWedge, completedTensorLift_expWedge,
    completedTensorLift_expWedge] at h1
  simp only [character_gen, map_one, LinearMap.zero_apply, map_zero, mul_one, one_mul,
    add_zero, sub_zero, sub_self, smul_zero, exp_zero] at h1
  rw [← exp_smul_add k (Commute.all _ _), ← map_add] at h1
  exact hf (by simpa using exp_X_smul_C_injective k h1)

/-- An abelian Lie algebra of dimension two with a basis and its dual basis: the plane `k × k`
with the zero bracket, the vectors `x = (1, 0)`, `y = (0, 1)` and the two coordinates. -/
theorem exists_abelian_dual_pair (k : Type u) [CommRing k] :
    ∃ (g : Type u) (_ : LieRing g) (_ : LieAlgebra k g) (_ : ∀ x y : g, ⁅x, y⁆ = 0) (x y : g)
      (f₁ f₂ : g →ₗ[k] k), f₁ x = 1 ∧ f₁ y = 0 ∧ f₂ x = 0 ∧ f₂ y = 1 :=
  ⟨k × k, LieRing.ofAssociativeRing, LieAlgebra.ofAssociativeAlgebra,
    fun x y => by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self],
    (1, 0), (0, 1), LinearMap.fst k k k, LinearMap.snd k k k, rfl, rfl, rfl, rfl⟩

end EnvelopingSeries

end Hadic
