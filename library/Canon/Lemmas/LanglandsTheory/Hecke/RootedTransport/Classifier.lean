import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.SemilinearLines
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootHom
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Algebras for maps of lines with given squares, and for vanishing elements of lines

Over a ring, the maps between two invertible modules whose tensor squares are a given map are the
points of a finite algebra, and the vanishing of elements of invertible modules is a closed
condition.

## Main results

* `LanglandsTheory.Hecke.exists_finite_tensorSquareMaps`
* `LanglandsTheory.Hecke.exists_ideal_killing`
-/

universe u

open CategoryTheory TensorProduct LanglandsSpectral MvPolynomial

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

/-- An element of the square of a line with coordinates is the combination of the squares. -/
theorem sum_mul_smul_tmul_eq {R : Type u} [CommRing R] {N : Type u} [AddCommGroup N] [Module R N]
    {m : ℕ} {f : Fin m → N} {c : Fin m → Module.Dual R N} (hf : ∀ y, ∑ b, c b y • f b = y)
    (z : N ⊗[R] N) :
    ∑ b, ∑ q, LinearMap.mul' R R (TensorProduct.map (c b) (c q) z) • (f b ⊗ₜ[R] f q) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp [map_add, add_smul, Finset.sum_add_distrib, hy, hz]
  | tmul x y =>
    simp only [map_tmul, LinearMap.mul'_apply]
    conv_rhs => rw [← hf x, ← hf y, sum_tmul]
    simp only [tmul_sum, smul_tmul_smul]

/-- **Maps of lines with given squares form a finite algebra.** -/
theorem exists_finite_tensorSquareMaps {I : Type*} {J : Type} [Finite J]
    (M : J → ModuleCat.{u} A) (N : I → ModuleCat.{u} A) (t : J → I)
    [∀ j, Module.Invertible A (M j)] [∀ i, Module.Invertible A (N i)]
    (θ : ∀ j, M j ⊗[A] M j →ₗ[A] N (t j) ⊗[A] N (t j)) :
    ∃ (B : CommAlgCat.{u} k) (σ : A ⟶ B) (N' : I → ModuleCat.{u} B)
      (_ : ∀ i, Module.Invertible B (N' i)) (ι : ∀ i, N i →ₛₗ[σ.hom.toRingHom] N' i)
      (φ : ∀ j, M j →ₛₗ[σ.hom.toRingHom] N' (t j)),
      σ.hom.toRingHom.Finite ∧ (∀ i, Submodule.span B (Set.range (ι i)) = ⊤) ∧
      (∀ j x y, φ j x ⊗ₜ φ j y = TensorProduct.map (ι (t j)) (ι (t j)) (θ j (x ⊗ₜ y))) ∧
      ∀ (S : CommAlgCat.{u} k) (τ : A ⟶ S) (N'' : I → ModuleCat.{u} S)
        [∀ i, Module.Invertible S (N'' i)] (ι'' : ∀ i, N i →ₛₗ[τ.hom.toRingHom] N'' i)
        (φ'' : ∀ j, M j →ₛₗ[τ.hom.toRingHom] N'' (t j)),
        (∀ i, Submodule.span S (Set.range (ι'' i)) = ⊤) →
        (∀ j x y, φ'' j x ⊗ₜ φ'' j y =
          TensorProduct.map (ι'' (t j)) (ι'' (t j)) (θ j (x ⊗ₜ y))) →
        ∃! π : B ⟶ S, σ ≫ π = τ ∧ ∀ j (r : N' (t j) →ₛₗ[π.hom.toRingHom] N'' (t j)),
          (∀ x, r (ι (t j) x) = ι'' (t j) x) → ∀ x, r (φ j x) = φ'' j x := by
  classical
  have := Fintype.ofFinite J
  choose n e ψ hψ using fun j => exists_invertible_coordinates (R := A) (M := M j)
  choose m f c hc using fun j => exists_invertible_coordinates (R := A) (M := N (t j))
  let V := Σ j, Fin (n j) × Fin (m j)
  let K : ∀ j, Fin (n j) → Fin (m j) → Fin (n j) → Fin (m j) → A := fun j a b p q =>
    LinearMap.mul' A A (TensorProduct.map (c j b) (c j q) (θ j (e j a ⊗ₜ e j p)))
  let x : ∀ j, Fin (n j) → Fin (m j) → MvPolynomial V A := fun j a b =>
    MvPolynomial.X ⟨j, a, b⟩
  let T : Set (MvPolynomial V A) :=
    Set.range (fun v : V => x v.1 v.2.1 v.2.2 - ∑ p, C (c v.1 v.2.2 (f v.1 p)) * x v.1 v.2.1 p) ∪
    Set.range (fun v : V => x v.1 v.2.1 v.2.2 - ∑ p, C (ψ v.1 p (e v.1 v.2.1)) * x v.1 p v.2.2) ∪
    Set.range (fun v : Σ j, (Fin (n j) × Fin (m j)) × Fin (n j) × Fin (m j) =>
      x v.1 v.2.1.1 v.2.1.2 * x v.1 v.2.2.1 v.2.2.2 -
        C (K v.1 v.2.1.1 v.2.1.2 v.2.2.1 v.2.2.2))
  let B := MvPolynomial V A ⧸ Ideal.span T
  let β : ∀ j, Fin (n j) → Fin (m j) → B := fun j a b => Ideal.Quotient.mk _ (x j a b)
  have hT : ∀ p ∈ T, Ideal.Quotient.mk (Ideal.span T) p = 0 := fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hp)
  have e₁ : ∀ j a b, β j a b = ∑ p, algebraMap A B (c j b (f j p)) * β j a p := fun j a b => by
    have h := hT _ (Or.inl (Or.inl ⟨⟨j, a, b⟩, rfl⟩))
    rw [map_sub, sub_eq_zero, map_sum] at h
    simp only [map_mul] at h
    exact h
  have e₂ : ∀ j a b, β j a b = ∑ p, algebraMap A B (ψ j p (e j a)) * β j p b := fun j a b => by
    have h := hT _ (Or.inl (Or.inr ⟨⟨j, a, b⟩, rfl⟩))
    rw [map_sub, sub_eq_zero, map_sum] at h
    simp only [map_mul] at h
    exact h
  have e₃ : ∀ j a b p q, β j a b * β j p q = algebraMap A B (K j a b p q) :=
    fun j a b p q => by
    have h := hT _ (Or.inr ⟨⟨j, (a, b), p, q⟩, rfl⟩)
    rw [map_sub, sub_eq_zero, map_mul] at h
    exact h
  have : Module.Finite A B := by
    refine ⟨?_⟩
    have hgen : Algebra.adjoin A (Set.range fun v : V => β v.1 v.2.1 v.2.2) = ⊤ := by
      refine top_unique fun y _ => ?_
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      induction p using MvPolynomial.induction_on with
      | C a => exact Subalgebra.algebraMap_mem _ a
      | add p q hp hq => rw [map_add]; exact add_mem (hp trivial) (hq trivial)
      | mul_X p q hp =>
        rw [map_mul]
        exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨q, rfl⟩)
    rw [← Algebra.top_toSubmodule, ← hgen]
    refine fg_adjoin_of_finite (Set.finite_range _) ?_
    rintro _ ⟨⟨j, a, b⟩, rfl⟩
    refine IsIntegral.of_pow two_pos ?_
    rw [pow_two, e₃]
    exact isIntegral_algebraMap
  let B' := CommAlgCat.of k B
  let σ : A ⟶ B' := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)
  choose N' ι hN' hι using fun i => exists_baseChange_line σ.hom.toRingHom (N i)
  let φ : ∀ j, M j →ₛₗ[σ.hom.toRingHom] N' (t j) := fun j =>
    { toFun := fun y => ∑ a, σ.hom (ψ j a y) • ∑ b, β j a b • ι (t j) (f j b)
      map_add' := fun y z => by simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        simp only [map_smul, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
        rfl }
  have hφe : ∀ j a, φ j (e j a) = ∑ b, β j a b • ι (t j) (f j b) := fun j a => by
    change ∑ p, algebraMap A B (ψ j p (e j a)) • ∑ b, β j p b • ι (t j) (f j b) = _
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← e₂]
  have hsq : ∀ j a p, φ j (e j a) ⊗ₜ φ j (e j p) =
      TensorProduct.map (ι (t j)) (ι (t j)) (θ j (e j a ⊗ₜ e j p)) := fun j a p => by
    conv_rhs => rw [← sum_mul_smul_tmul_eq (sum_apply_smul_eq (hc j)) (θ j (e j a ⊗ₜ e j p))]
    simp only [map_sum, LinearMap.map_smulₛₗ, map_tmul, hφe, sum_tmul, tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← smul_tmul', tmul_smul]
    exact (smul_smul (β j a b : B') (β j p q : B') _).trans
      (congrArg (fun r : B' => r • _) (e₃ j a b p q))
  refine ⟨B', σ, N', hN', ι, φ, RingHom.finite_algebraMap.2 ‹_›, hι, fun j y z => ?_,
    fun S τ N'' _ ι'' φ'' hι'' hφ'' => ?_⟩
  · conv_lhs => rw [← sum_apply_smul_eq (hψ j) y, ← sum_apply_smul_eq (hψ j) z]
    conv_rhs => rw [← sum_apply_smul_eq (hψ j) y, ← sum_apply_smul_eq (hψ j) z]
    simp only [map_sum, LinearMap.map_smulₛₗ, sum_tmul, tmul_sum, tmul_smul, ← smul_tmul', hsq,
      map_smul]
  choose Ξ hΞ _ hΞ' using fun j => exists_coordinates_extension (σ := τ.hom.toRingHom)
    (ι'' (t j)).toAddMonoidHom (ι'' (t j)).map_smulₛₗ (hι'' (t j)) (hc j)
  let t' : ∀ j, Fin (n j) → Fin (m j) → S := fun j a b => Ξ j b (φ'' j (e j a))
  have hΞ₂ : ∀ j b q (z : N (t j) ⊗[A] N (t j)),
      LinearMap.mul' S S (TensorProduct.map (Ξ j b) (Ξ j q)
      (TensorProduct.map (ι'' (t j)) (ι'' (t j)) z)) =
        τ.hom (LinearMap.mul' A A (TensorProduct.map (c j b) (c j q) z)) := fun j b q z => by
    induction z using TensorProduct.induction_on with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero, map_zero, map_zero,
        map_zero]
    | add y z hy hz => rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hy, hz,
        map_add, map_add, map_add]
    | tmul y z =>
      rw [map_tmul, map_tmul, LinearMap.mul'_apply, map_tmul, LinearMap.mul'_apply, map_mul]
      exact congrArg₂ (· * ·) (hΞ j b y) (hΞ j q z)
  let val : V → S := fun v => t' v.1 v.2.1 v.2.2
  have hX : ∀ j a b, eval₂Hom τ.hom.toRingHom val (x j a b) = t' j a b := fun j a b =>
    eval₂_X _ _ _
  have hC : ∀ a, eval₂Hom τ.hom.toRingHom val (C a) = τ.hom a := fun a => eval₂_C _ _ a
  have hker : Ideal.span T ≤ RingHom.ker (eval₂Hom τ.hom.toRingHom val) := by
    rw [Ideal.span_le]
    rintro p ((⟨⟨j, a, b⟩, rfl⟩ | ⟨⟨j, a, b⟩, rfl⟩) | ⟨⟨j, ⟨a, b⟩, p, q⟩, rfl⟩) <;>
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_sum, map_mul, hX, hC, sub_eq_zero]
    · conv_lhs => rw [show t' j a b = Ξ j b (φ'' j (e j a)) from rfl, ← hΞ' j (φ'' j (e j a)),
        map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      exact congrArg (· * _) (hΞ j b (f j p))
    · conv_lhs => rw [show t' j a b = Ξ j b (φ'' j (e j a)) from rfl,
        ← sum_apply_smul_eq (hψ j) (e j a), map_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [LinearMap.map_smulₛₗ, map_smul]; rfl
    · calc t' j a b * t' j p q
          = LinearMap.mul' S S (TensorProduct.map (Ξ j b) (Ξ j q)
              (φ'' j (e j a) ⊗ₜ φ'' j (e j p))) := by simp [t']
        _ = τ.hom (K j a b p q) := by rw [hφ'', hΞ₂]
  let _ : Algebra A S := τ.hom.toRingHom.toAlgebra
  have : IsScalarTower k A S := .of_algebraMap_eq fun a => (τ.hom.commutes a).symm
  let π₀ : B →ₐ[A] S :=
    { Ideal.Quotient.lift _ (eval₂Hom τ.hom.toRingHom val) fun p hp => hker hp with
      commutes' := fun a => eval₂_C _ _ a }
  let π : B' ⟶ S := CommAlgCat.ofHom (π₀.restrictScalars k)
  have hπβ : ∀ j a b, π.hom (β j a b) = t' j a b := hX
  refine ⟨π, ⟨?_, fun j r hr y => ?_⟩, fun π' ⟨hπ', hπ''⟩ => ?_⟩
  · ext a
    exact π₀.commutes a
  · conv_lhs => rw [← sum_apply_smul_eq (hψ j) y]
    conv_rhs => rw [← sum_apply_smul_eq (hψ j) y]
    simp only [map_sum, LinearMap.map_smulₛₗ, hφe, hr]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    · exact π₀.commutes _
    · exact (Finset.sum_congr rfl fun b _ => congrArg (· • _) (hπβ j a b)).trans
        (hΞ' j (φ'' j (e j a)))
  · have hσ' : ∀ a, τ.hom a = π'.hom (σ.hom a) := fun a => by rw [← hπ']; rfl
    have key : ∀ j a b, π'.hom (β j a b) = t' j a b := fun j a b => by
      obtain ⟨r, hr, -⟩ := existsUnique_semilinear_extension (τ := π'.hom.toRingHom) (hι (t j)) hσ'
        (ι'' (t j))
      have h := congrArg (Ξ j b) (hπ'' j r hr (e j a))
      simp only [hφe, map_sum, LinearMap.map_smulₛₗ, hr, map_smul, smul_eq_mul] at h
      refine Eq.trans ?_ h
      conv_lhs => rw [e₁, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, mul_comm]
      exact congrArg (_ * ·) ((hσ' _).symm.trans (hΞ j b (f j p)).symm)
    refine CommAlgCat.hom_ext (AlgHom.ext fun y => ?_)
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using MvPolynomial.induction_on with
    | C a => exact (hσ' a).symm.trans (π₀.commutes a).symm
    | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p v hp =>
      simp only [map_mul] at hp ⊢
      rw [hp]
      exact congrArg (_ * ·) ((key v.1 v.2.1 v.2.2).trans (hπβ v.1 v.2.1 v.2.2).symm)

/-- **Elements of lines vanish on a closed subscheme.** -/
theorem exists_ideal_killing {B : CommAlgCat.{u} k} {I : Type*} (N : I → ModuleCat.{u} B)
    [∀ i, Module.Invertible B (N i)] (d : ∀ i, N i) :
    ∃ Z : Ideal B, ∀ (S : CommAlgCat.{u} k) (π : B ⟶ S) (N'' : I → ModuleCat.{u} S)
      [∀ i, Module.Invertible S (N'' i)] (r : ∀ i, N i →ₛₗ[π.hom.toRingHom] N'' i),
      (∀ i, Submodule.span S (Set.range (r i)) = ⊤) →
        (Z ≤ RingHom.ker π.hom.toRingHom ↔ ∀ i, r i (d i) = 0) := by
  refine ⟨Ideal.span {b | ∃ (i : I) (ψ : Module.Dual B (N i)), ψ (d i) = b},
    fun S π N'' _ r hr => ⟨fun hZ i => ?_, fun h => Ideal.span_le.2 ?_⟩⟩
  · obtain ⟨m, f, c, hc⟩ := exists_invertible_coordinates (R := B) (M := N i)
    rw [← sum_apply_smul_eq hc (d i), map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hb : π.hom.toRingHom (c b (d i)) = 0 := hZ (Ideal.subset_span ⟨i, c b, rfl⟩)
    rw [LinearMap.map_smulₛₗ, hb, zero_smul]
  · rintro _ ⟨i, ψ, rfl⟩
    obtain ⟨Ψ, hΨ⟩ := exists_dual_extension (σ := π.hom.toRingHom) (r i).toAddMonoidHom
      (r i).map_smulₛₗ (hr i) ψ
    rw [SetLike.mem_coe, RingHom.mem_ker, ← hΨ (d i)]
    change Ψ (r i (d i)) = 0
    rw [h i, map_zero]

end LanglandsTheory.Hecke
