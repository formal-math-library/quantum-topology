/-
Graded duals of modules over the Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.Prefundamental.Duality
import Canon.Lemmas.FurtherNotions.DualCategoryO.FiniteForms
import Canon.FurtherNotions.DualCategoryO

/-!
# The pairing with the graded dual

The weight space of weight `ω⁻¹` of the graded dual consists of the forms that vanish on the other
weight spaces, and the antipode is adjoint to the action.  So the graded dual of a module of `O*`
lies in category `O`, and conversely.

## Main statements

* `FurtherNotions.GradedDual.exists_pairing`.
* `FurtherNotions.GradedDual.isCategoryO_iff`, `FurtherNotions.GradedDual.isCategoryODual_iff`.
-/

open Module MulOpposite QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Borel
open scoped ModuleCat

namespace FurtherNotions.GradedDual

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {V D : ModuleCat.{0} (borel C q)}

/-- A relation between elements of the Borel algebra that is compatible with reversed products and
holds for `k_i^s` and `k_i^{-s}` holds for `k_0^s` and `k_0^{-s}`. -/
theorem kZero_induction {P : borel C q → borel C q → Prop} (h1 : P 1 1)
    (hk : ∀ s i, P (QuantumAffine.Borel.k C q s i) (QuantumAffine.Borel.k C q (-s) i))
    (hmul : ∀ {x y x' y'}, P x y → P x' y' → P (x * x') (y' * y)) (s : ℤˣ) :
    P (QuantumAffine.Borel.kZero C q s) (QuantumAffine.Borel.kZero C q (-s)) := by
  let K (μ : I →₀ ℤ) : borel C q := ⟨_, toLoop_kMonomial_mem_borel C q μ⟩
  have hadd : ∀ μ ν, K (μ + ν) = K μ * K ν := fun μ ν => Subtype.ext (by
    rw [Subalgebra.coe_mul, ← map_mul, ← Units.val_mul, ← kMonomial_add])
  have h0 : K 0 = 1 := Subtype.ext (by simp [K])
  have hunit : ∀ (s : ℤˣ) (i : I), K (Finsupp.single i (s : ℤ)) = QuantumAffine.Borel.k C q s i :=
    fun s i => Subtype.ext (by
      change toLoop C q (kMonomial C q _ : (QuantumAffine C q)ˣ) = _
      rw [kMonomial_single]
      obtain rfl | rfl := Int.units_eq_one_or s
      · rw [Units.val_one, zpow_one]; rfl
      · rw [Units.val_neg, Units.val_one, zpow_neg_one]; rfl)
  have hs : ∀ (s : ℤˣ) (i : I),
      P (K (Finsupp.single i (s : ℤ))) (K (-Finsupp.single i (s : ℤ))) := fun s i => by
    rw [← Finsupp.single_neg, ← Units.val_neg, hunit, hunit]
    exact hk s i
  have hm : ∀ {μ ν}, P (K μ) (K (-μ)) → P (K ν) (K (-ν)) → P (K (μ + ν)) (K (-(μ + ν))) :=
    fun h h' => by rw [hadd, neg_add_rev, hadd]; exact hmul h h'
  have key : ∀ μ, P (K μ) (K (-μ)) := fun μ => by
    induction μ using Finsupp.induction_linear with
    | zero => rwa [neg_zero, h0]
    | add μ ν hμ hν => exact hm hμ hν
    | single i n =>
      induction n using Int.induction_on with
      | zero => rwa [Finsupp.single_zero, neg_zero, h0]
      | succ n ih => rw [Finsupp.single_add]; exact hm ih (hs 1 i)
      | pred n ih => rw [sub_eq_add_neg, Finsupp.single_add]; exact hm ih (hs (-1) i)
  have h := key (Finsupp.equivFunOnFinite.symm fun i => -(s : ℤ) * C.highestRoot i)
  rwa [show -(Finsupp.equivFunOnFinite.symm fun i => -(s : ℤ) * C.highestRoot i) =
    Finsupp.equivFunOnFinite.symm fun i => -((-s : ℤˣ) : ℤ) * C.highestRoot i from
      Finsupp.ext fun i => by simp] at h

section pairing

variable {φ : D →ₗ[ℂ] Dual ℂ V}
  (hk : ∀ u v s i, φ (QuantumAffine.Borel.k C q s i • u) v =
    φ u (QuantumAffine.Borel.k C q (-s) i • v))
include hk

/-- The weight spaces of the graded dual. -/
theorem mem_weightSpace_inv_iff
    (htop : (⨆ ω : I → ℂˣ, QuantumAffine.Borel.weightSpace C q V ω) = ⊤)
    (hφ : Function.Injective φ) (ω : I → ℂˣ) (u : D) :
    u ∈ QuantumAffine.Borel.weightSpace C q D ω⁻¹ ↔
      ∀ ω' ≠ ω, ∀ v ∈ QuantumAffine.Borel.weightSpace C q V ω', φ u v = 0 := by
  have hinv : ∀ {ω' : I → ℂˣ} {v : V}, v ∈ QuantumAffine.Borel.weightSpace C q V ω' → ∀ i,
      QuantumAffine.Borel.k C q (-1) i • v = ((ω' i)⁻¹ : ℂˣ).1 • v := fun {ω' v} hv i => by
    have h := congrArg (fun x => ((ω' i)⁻¹ : ℂˣ).1 • QuantumAffine.Borel.k C q (-1) i • x)
      (mem_weightSpace_iff.1 hv i)
    simp only [← mul_smul, show QuantumAffine.Borel.k C q (-1) i *
      QuantumAffine.Borel.k C q 1 i = 1 by simpa using borel_k_mul_k_neg (C := C) (q := q) (-1) i,
      one_smul] at h
    rw [h, smul_comm _ (ω' i : ℂ), smul_smul, Units.inv_mul, one_smul]
  constructor
  · intro hu ω' hne v hv
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have h := hk u v 1 i
    rw [mem_weightSpace_iff.1 hu i, hinv hv i, map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, Pi.inv_apply] at h
    by_contra h0
    exact hi (inv_injective (Units.ext (mul_right_cancel₀ h0 h.symm)))
  · intro h
    refine mem_weightSpace_iff.2 fun i => hφ (FiniteForms.ext_of_iSup htop fun ω' v hv => ?_)
    rw [hk, hinv hv i, map_smul, map_smul, LinearMap.smul_apply, Pi.inv_apply]
    obtain rfl | hne := eq_or_ne ω' ω
    · rfl
    · rw [h ω' hne v hv, smul_zero, smul_zero]

end pairing

variable {S : borel C q ≃ₐ[ℂ] (borel C q)ᵐᵒᵖ}
  (hSk : ∀ s i, S (QuantumAffine.Borel.k C q s i) = op (QuantumAffine.Borel.k C q (-s) i))
  (hSe : ∀ i, S (QuantumAffine.Borel.e C q i) =
    op (-(QuantumAffine.Borel.k C q (-1) i * QuantumAffine.Borel.e C q i)))
  (hS0 : ∀ p, S (eNought C q p) =
    op (-(QuantumAffine.Borel.kZero C q (-1) * eNought C q p)))

/-- The pairing of a module with its graded dual: the weight space of weight `ω⁻¹` consists of the
forms that vanish on the other weight spaces, and the antipode is adjoint to the action. -/
theorem exists_pairing (h : IsGradedDual C q V D) :
    ∃ φ : D →ₗ[ℂ] Dual ℂ V, Function.Injective φ ∧
      (∀ l : Dual ℂ V, l ∈ LinearMap.range φ ↔
        {ω : I → ℂˣ | ∃ v ∈ QuantumAffine.Borel.weightSpace C q V ω, l v ≠ 0}.Finite) ∧
      (∀ (ω : I → ℂˣ) (u : D), u ∈ QuantumAffine.Borel.weightSpace C q D ω⁻¹ ↔
        ∀ ω' ≠ ω, ∀ v ∈ QuantumAffine.Borel.weightSpace C q V ω', φ u v = 0) ∧
      ∀ (S : borel C q ≃ₐ[ℂ] (borel C q)ᵐᵒᵖ),
        (∀ s i, S (QuantumAffine.Borel.k C q s i) = op (QuantumAffine.Borel.k C q (-s) i)) →
        (∀ i, S (QuantumAffine.Borel.e C q i) =
          op (-(QuantumAffine.Borel.k C q (-1) i * QuantumAffine.Borel.e C q i))) →
        (∀ p, S (eNought C q p) =
          op (-(QuantumAffine.Borel.kZero C q (-1) * eNought C q p))) →
        ∀ x u v, φ (unop (S x) • u) v = φ u (x • v) := by
  obtain ⟨htop, φ, hφ, hrange, hact⟩ := h
  have hk : ∀ u v s i, φ (QuantumAffine.Borel.k C q s i • u) v =
    φ u (QuantumAffine.Borel.k C q (-s) i • v) := fun u v s i => (hact u v).1 s i
  refine ⟨φ, hφ, hrange, mem_weightSpace_inv_iff hk htop hφ, fun S hSk hSe hS0 x => ?_⟩
  obtain ⟨x, rfl⟩ := generatorHom_surjective C q x
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    intro u v
    simp [Algebra.algebraMap_eq_smul_one]
  | add x y hx hy =>
    intro u v
    simp only [map_add, unop_add, add_smul, LinearMap.add_apply, hx, hy]
  | mul x y hx hy =>
    intro u v
    simp only [map_mul, unop_mul, mul_smul, hx, hy]
  | grade1 y =>
    intro u v
    rw [generatorHom, FreeAlgebra.lift_ι_apply]
    rcases y with ⟨s, i⟩ | i | p
    · rw [generatorMap, hSk, unop_op, hk, neg_neg]
    · rw [generatorMap, hSe, unop_op, neg_smul, map_neg, LinearMap.neg_apply, mul_smul, hk,
        (hact u _).2.1, neg_neg, neg_neg, ← mul_smul, ← mul_smul, mul_assoc,
        show QuantumAffine.Borel.k C q (-1) i * QuantumAffine.Borel.k C q 1 i = 1 by
          simpa using borel_k_mul_k_neg (C := C) (q := q) (-1) i, mul_one]
    · have hadj : ∀ u v, φ (QuantumAffine.Borel.kZero C q (-1) • u) v =
          φ u (QuantumAffine.Borel.kZero C q 1 • v) := by
        simpa using kZero_induction (P := fun x y => ∀ u v, φ (x • u) v = φ u (y • v)) (by simp)
          (fun s i u v => hk u v s i) (fun h h' u v => by rw [mul_smul, mul_smul, h, h']) (-1)
      have hkk : QuantumAffine.Borel.kZero C q (-1) * QuantumAffine.Borel.kZero C q 1 = 1 := by
        simpa using kZero_induction (P := fun x y => x * y = 1) (one_mul 1) borel_k_mul_k_neg
          (fun {x y x' y'} h h' => by rw [mul_assoc, ← mul_assoc x', h', one_mul, h]) (-1)
      rw [generatorMap, hS0, unop_op, neg_smul, map_neg, LinearMap.neg_apply, mul_smul, hadj]
      refine (congrArg Neg.neg ((hact u (QuantumAffine.Borel.kZero C q 1 • v)).2.2 p.1.1 p.1.2
        p.2)).trans ?_
      rw [neg_neg, ← mul_smul (QuantumAffine.Borel.kZero C q (-1)), hkk, one_smul]
      rfl

/-- A weight space of the graded dual is the dual of one of the module. -/
theorem nonempty_weightSpace_equiv (h : IsGradedDual C q V D) (ω : I → ℂˣ) :
    Nonempty (QuantumAffine.Borel.weightSpace C q D ω⁻¹ ≃ₗ[ℂ]
      Dual ℂ (QuantumAffine.Borel.weightSpace C q V ω)) := by
  obtain ⟨φ, hφ, hrange, hr, -⟩ := exists_pairing h
  exact ⟨LinearEquiv.ofBijective ((LinearMap.domRestrict' _).comp (φ.domRestrict _))
    (FiniteForms.restrict_bijective (r := fun ω => QuantumAffine.Borel.weightSpace C q D ω⁻¹)
      (iSupIndep_weightSpace C q V) h.1 hφ hrange hr ω)⟩

/-- The graded dual is the sum of its weight spaces. -/
theorem iSup_weightSpace_eq_top (h : IsGradedDual C q V D) :
    (⨆ ω : I → ℂˣ, QuantumAffine.Borel.weightSpace C q D ω) = ⊤ := by
  obtain ⟨φ, hφ, hrange, hr, -⟩ := exists_pairing h
  rw [← (Equiv.inv (I → ℂˣ)).iSup_comp]
  exact FiniteForms.iSup_eq_top (r := fun ω => QuantumAffine.Borel.weightSpace C q D ω⁻¹)
    (iSupIndep_weightSpace C q V) h.1 hφ hrange hr

/-- **The graded dual of `V` lies in category `O`** if and only if the weight spaces of `V` are
finite-dimensional and its weights lie in finitely many cones `λ + ∑_i ℕ α_i`. -/
theorem isCategoryO_iff (h : IsGradedDual C q V D) :
    QuantumAffine.Borel.IsCategoryO C q D ↔
      (∀ ω : I → ℂˣ, Module.Finite ℂ (QuantumAffine.Borel.weightSpace C q V ω)) ∧
        ∃ S : Finset (I → ℂˣ), ∀ ω : I → ℂˣ, QuantumAffine.Borel.weightSpace C q V ω ≠ ⊥ →
          ∃ bot ∈ S, ∃ n : I → ℕ, ω = bot *
            ∏ i, QuantumAffine.Borel.weightCharacter C q (fun j => C.cartan j i) ^ n i := by
  have hfin : ∀ ω, Module.Finite ℂ (QuantumAffine.Borel.weightSpace C q D ω⁻¹) ↔
      Module.Finite ℂ (QuantumAffine.Borel.weightSpace C q V ω) := fun ω => by
    obtain ⟨e⟩ := nonempty_weightSpace_equiv h ω
    rw [Module.Finite.equiv_iff e, Module.finite_dual_iff]
  have hbot : ∀ ω, QuantumAffine.Borel.weightSpace C q D ω⁻¹ = ⊥ ↔
      QuantumAffine.Borel.weightSpace C q V ω = ⊥ := fun ω => by
    obtain ⟨e⟩ := nonempty_weightSpace_equiv h ω
    rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
      e.toEquiv.subsingleton_congr, Module.subsingleton_dual_iff]
  refine ⟨fun ⟨_, h2, T, hT⟩ => ⟨fun ω => (hfin ω).1 (h2 _), T.image (·⁻¹), fun ω hω => ?_⟩,
    fun ⟨h2, T, hT⟩ => ⟨iSup_weightSpace_eq_top h, fun ω => ?_, T.image (·⁻¹), fun ω hω => ?_⟩⟩
  · obtain ⟨t, ht, n, hn⟩ := hT ω⁻¹ fun h0 => hω ((hbot ω).1 h0)
    exact ⟨t⁻¹, Finset.mem_image_of_mem _ ht, n, by
      rw [← inv_inv ω, hn, mul_inv, Finset.prod_inv_distrib, inv_inv]⟩
  · have hω := (hfin ω⁻¹).2 (h2 _)
    rwa [inv_inv] at hω
  · obtain ⟨t, ht, n, hn⟩ := hT ω⁻¹ fun h0 => hω (by simpa using (hbot ω⁻¹).2 h0)
    exact ⟨t⁻¹, Finset.mem_image_of_mem _ ht, n, by
      rw [← inv_inv ω, hn, mul_inv, Finset.prod_inv_distrib]⟩

/-- A module lies in `O*` if and only if a graded dual of it lies in category `O`. -/
theorem isCategoryODual_iff (h : IsGradedDual C q V D) :
    IsCategoryODual C q V ↔ QuantumAffine.Borel.IsCategoryO C q D :=
  ⟨fun ⟨_, h', hO⟩ => (isCategoryO_iff h).2 ((isCategoryO_iff h').1 hO), fun hO => ⟨D, h, hO⟩⟩

end FurtherNotions.GradedDual
