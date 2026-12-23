/-
The kernel of the specialisation at `q = 1`, maps that pass to it, and its Cartan part.
-/
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius
import Canon.Lemmas.FurtherTheory.ClassicalLimit.ClassicalTriangular
import Canon.Lemmas.FurtherTheory.ClassicalLimit.SpecialisationIso
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The specialisation at `q = 1` for every Cartan datum

## Main results

* `FurtherTheory.QuantumGroup.specialise_eq_zero_iff`: the class of `x` vanishes exactly when
  `x` is `q - 1` times an element of the form.
* `FurtherTheory.QuantumGroup.existsUnique_induced`: a linear map that keeps the form induces
  exactly one map of the specialisations.
* `FurtherTheory.QuantumGroup.exists_surjective_enveloping`: `U(𝔤)` maps onto the specialisation.
* `FurtherTheory.QuantumGroup.exists_torusFunctional`: the functionals given by integral weights
  on the Cartan part of the specialisation.
* `FurtherTheory.QuantumGroup.cartan_algebraicIndependent`: the classes over the `h_i` are
  algebraically independent in every type.
-/

noncomputable section

open scoped TensorProduct

open Finsupp

open QuantumGroup QuantumGroup.Uq

open QuantumGroup.RootDatum (rootLattice)

namespace FurtherTheory.QuantumGroup

open FurtherTheory.ClassicalLimit FurtherTheory.ClassicalLimit.Uq

variable {I : Type*} {C : CartanDatum I}

/-- The variable minus one, in the local ring at `1`. -/
theorem exists_X_sub_one :
    ∃ a : classicalRing, (a : RatFunc ℂ) = RatFunc.X - 1 ∧ classicalEval a = 0 := by
  obtain ⟨a, ha, ha1⟩ := X_mem_classicalRing_one
  exact ⟨a - 1, by simp [ha], by rw [map_sub, ha1, map_one, sub_self]⟩

/-- A regular function with value zero is a multiple of `q - 1` in the local ring. -/
theorem exists_mul_eq_of_eval_eq_zero {a c : classicalRing}
    (hc : (c : RatFunc ℂ) = RatFunc.X - 1) (ha : classicalEval a = 0) :
    ∃ b, a = c * b := by
  obtain ⟨b, hb⟩ := exists_eq_sub_one_mul ha
  exact ⟨b, Subtype.ext (by rw [MulMemClass.coe_mul, hc, hb])⟩

/-- For a module over the local ring at `1`, only the multiples of `q - 1` become zero at
`q = 1`. -/
theorem exists_eq_smul_of_one_tmul_eq_zero {M : Type*} [AddCommGroup M]
    [Module classicalRing M] {c : classicalRing}
    (hc : (c : RatFunc ℂ) = RatFunc.X - 1) {x : M}
    (hx : (1 : ℂ) ⊗ₜ[classicalRing] x = 0) : ∃ y, x = c • y := by
  let P : Submodule classicalRing M :=
    LinearMap.range (LinearMap.lsmul classicalRing M c)
  let ι₁ : ℂ →+* classicalRing := algebraMap ℂ classicalRing
  let f : ℂ →+ M →+ M ⧸ P :=
    AddMonoidHom.mk'
      (fun z => P.mkQ.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom M (ι₁ z)))
      fun z w => AddMonoidHom.ext fun y =>
        (congrArg P.mkQ ((congrArg (· • y) (map_add ι₁ z w)).trans (add_smul _ _ _))).trans
          (map_add P.mkQ _ _)
  have hf : ∀ (a : classicalRing) (z : ℂ) (y : M), f (a • z) y = f z (a • y) := by
    intro a z y
    have h0 : classicalEval (ι₁ (a • z) - ι₁ z * a) = 0 := by
      rw [map_sub, map_mul, AlgHom.commutes, AlgHom.commutes, evalOne_smul]
      simp [mul_comm]
    obtain ⟨b, hb⟩ := exists_mul_eq_of_eval_eq_zero hc h0
    show P.mkQ (ι₁ (a • z) • y) = P.mkQ (ι₁ z • a • y)
    refine (Submodule.Quotient.eq _).2 ⟨b • y, ?_⟩
    rw [smul_smul, ← sub_smul, hb, LinearMap.lsmul_apply, smul_smul]
  have h := congrArg (TensorProduct.liftAddHom f hf) hx
  rw [map_zero, TensorProduct.liftAddHom_tmul] at h
  have h1 : P.mkQ (ι₁ 1 • x) = 0 := h
  rw [map_one, one_smul] at h1
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero P).1 h1
  exact ⟨y, hy.symm⟩

/-- **The kernel of `x ↦ x̄`.** The class vanishes exactly on the multiples of `q - 1`. -/
theorem specialise_eq_zero_iff {x : classicalForm C} :
    specialise C x = 0 ↔ ∃ y : classicalForm C,
      (x : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)) =
        ((RatFunc.X : RatFunc ℂ) - 1) •
          (y : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)) := by
  refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => map_X_sub_one_smul specialise_algebraMap hy⟩
  obtain ⟨c, hc, -⟩ := exists_X_sub_one
  obtain ⟨y, hy⟩ := exists_eq_smul_of_one_tmul_eq_zero hc hx
  exact ⟨y, (congrArg Subtype.val hy).trans (congrArg (fun r : RatFunc ℂ =>
    r • (y : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C))) hc)⟩

/-- A linear map that keeps the form induces exactly one linear map of the specialisations. -/
theorem existsUnique_induced
    (φ : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C) →ₗ[RatFunc ℂ]
      Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C))
    (hφ : ∀ x ∈ classicalForm C, φ x ∈ classicalForm C) :
    ∃! ψ : ClassicalSpecialisation C →ₗ[ℂ] ClassicalSpecialisation C,
      ∀ x : classicalForm C, ψ (specialise C x) = specialise C ⟨φ x, hφ _ x.2⟩ := by
  let φA : classicalForm C →ₗ[classicalRing] classicalForm C :=
    { toFun := fun x => ⟨φ x, hφ _ x.2⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun a x => Subtype.ext (map_smul φ (a : RatFunc ℂ) _) }
  refine ⟨TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ φA, fun x => ?_, fun ψ hψ => ?_⟩
  · exact TensorProduct.AlgebraTensorModule.lTensor_tmul ..
  · refine LinearMap.ext fun t => ?_
    obtain ⟨x, rfl⟩ := exists_one_tmul_eq C t
    refine (hψ x).trans ?_
    exact (TensorProduct.AlgebraTensorModule.lTensor_tmul (R := classicalRing) (A := ℂ)
      φA (1 : ℂ) x).symm

/-- The classes of the `K_μ` are `1`. -/
theorem specialise_K (μ : I →₀ ℤ) : specialise C ⟨_, K_mem_classicalForm μ⟩ = 1 :=
  map_K_eq_one specialise_algebraMap μ

/-- The Chevalley involution of `U_q(𝔤)` keeps the form. -/
theorem chevalleyHom_mem_classicalForm
    {x : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)} (hx : x ∈ classicalForm C) :
    chevalleyHom (RatFunc ℂ) (genericParameter ℂ) (rootLattice C) x ∈ classicalForm C := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl | rfl | rfl | rfl | rfl⟩
    · rw [chevalleyHom_E]; exact F_mem_classicalForm i
    · rw [chevalleyHom_F]; exact E_mem_classicalForm i
    · rw [chevalleyHom_K]; exact K_mem_classicalForm _
    · rw [chevalleyHom_K]; exact K_mem_classicalForm _
    · rw [map_smul, map_sub, map_one, chevalleyHom_K]
      have h : ((RatFunc.X : RatFunc ℂ) ^ C.d i - 1)⁻¹ •
          (K _ (genericParameter ℂ) (rootLattice C) (-single i 1) - 1) =
          -(K _ (genericParameter ℂ) (rootLattice C) (-single i 1) *
            (((RatFunc.X : RatFunc ℂ) ^ C.d i - 1)⁻¹ •
              (K _ (genericParameter ℂ) (rootLattice C) (single i 1) - 1))) := by
        rw [mul_smul_comm, mul_sub, K_mul_K, neg_add_cancel, K_zero, mul_one, ← smul_neg, neg_sub]
      rw [h]
      exact neg_mem (mul_mem (K_mem_classicalForm _) (smul_K_single_sub_one_mem_classicalForm i))
  | algebraMap a =>
    rw [IsScalarTower.algebraMap_apply classicalRing (RatFunc ℂ), AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- `U(𝔤)` maps onto the specialisation, in every type, each generator going to the class of the
element of the form over it. -/
theorem exists_surjective_enveloping [DecidableEq I] :
    ∃ φ : C.Enveloping →ₐ[ℂ] ClassicalSpecialisation C,
      (∀ x, φ (CartanDatum.Enveloping.ofGenerator C x) = specialise C (classicalGenerator C x)) ∧
      Function.Surjective φ := by
  obtain ⟨φ, hE, hF, hH⟩ := exists_algHom_of_classicalForm (m := specialise C)
    specialise_algebraMap specialise_K
  refine ⟨φ, fun
    | .E i => hE i
    | .F i => hF i
    | .H i => (hH i).trans (specialise_classicalGenerator_H i).symm, fun t => ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := exists_one_tmul_eq C t
  change ∃ u, φ u = specialise C ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl | rfl | rfl | rfl | rfl⟩
    exacts [⟨_, hE i⟩, ⟨_, hF i⟩, ⟨1, (map_one φ).trans (specialise_K _).symm⟩,
      ⟨1, (map_one φ).trans (specialise_K _).symm⟩, ⟨_, hH i⟩]
  | algebraMap a =>
    exact ⟨algebraMap ℂ _ (classicalEval a), (φ.commutes _).trans (specialise_algebraMap a).symm⟩
  | add a b ha hb iha ihb =>
    obtain ⟨u, hu⟩ := iha
    obtain ⟨v, hv⟩ := ihb
    exact ⟨u + v, by rw [map_add, hu, hv]; exact ((specialise C).map_add _ _).symm⟩
  | mul a b ha hb iha ihb =>
    obtain ⟨u, hu⟩ := iha
    obtain ⟨v, hv⟩ := ihb
    exact ⟨u * v, by rw [map_mul, hu, hv]; exact ((specialise C).map_mul _ _).symm⟩

/-- An integral weight `ν` gives a linear functional on `U_1` that takes a product of classes
over the `h_i` to the product of the `ν_i`. -/
theorem exists_torusFunctional (ν : I → ℤ) :
    ∃ ψ : ClassicalSpecialisation C →ₗ[ℂ] ℂ,
      ∀ L : List I,
        ψ (L.map fun i => specialise C (classicalGenerator C (.H i))).prod =
          (L.map fun i => ((ν i : ℤ) : ℂ)).prod := by
  classical
  obtain ⟨T, b, hT, hb, hw⟩ :=
    exists_wordBasis (k := RatFunc ℂ) (q := genericParameter ℂ) (C := C)
  have hnil : ([] : List I) ∈ T := hT C.isSerreFree_nil
  let N : (I →₀ ℤ) →+ ℤ :=
    Finsupp.liftAddHom fun i => AddMonoidHom.mk' (fun n => n * (C.d i * ν i)) fun m n => by ring
  obtain ⟨χ, hχ⟩ : ∃ χ : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C) →ₗ[RatFunc ℂ]
      RatFunc ℂ, χ = b.constr ℕ fun p => if (p.1 : List I) = [] ∧ (p.2.2 : List I) = [] then
        (RatFunc.X : RatFunc ℂ) ^ N p.2.1 else 0 := ⟨_, rfl⟩
  have hχK : ∀ μ, χ (K _ (genericParameter ℂ) (rootLattice C) μ) =
      (RatFunc.X : RatFunc ℂ) ^ N μ := by
    intro μ
    have e : b (⟨[], hnil⟩, μ, ⟨[], hnil⟩) = K _ (genericParameter ℂ) (rootLattice C) μ := by
      rw [hb]; simp [negWord]
    rw [← e, hχ, Module.Basis.constr_basis, if_pos ⟨rfl, rfl⟩]
  have hχ0 : ∀ (L J : List I) μ, L ≠ [] ∨ J ≠ [] →
      χ ((L.map (E _ (genericParameter ℂ) (rootLattice C))).prod *
        K _ (genericParameter ℂ) (rootLattice C) μ * negWord _ (genericParameter ℂ) C J) = 0 := by
    intro L J μ h
    have hmem := posWord_mul_K_mul_negWord_mem_span hb hw L J μ
    refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker χ) hmem
    rintro _ ⟨p, ⟨-, h1, h2⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hχ, Module.Basis.constr_basis, if_neg]
    rintro ⟨hp, hp'⟩
    rw [hp, wordRootSum_nil] at h1
    rw [hp', wordRootSum_nil] at h2
    exact h.elim (fun h => h (eq_nil_of_wordRootSum_eq_zero h1.symm))
      (fun h => h (eq_nil_of_wordRootSum_eq_zero h2.symm))
  have hspan : ∀ u ∈ classicalTorus C, u ∈ Submodule.span (RatFunc ℂ)
      (Set.range (K _ (genericParameter ℂ) (rootLattice C))) := by
    intro u hu
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨i, rfl | rfl | rfl⟩ := hu
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
          (Submodule.subset_span ⟨0, K_zero⟩))
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ (r : RatFunc ℂ) (Submodule.subset_span ⟨0, K_zero⟩)
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | mul u v _ _ hu hv =>
      refine (Submodule.span_le.2 ?_ : _ ≤ Submodule.span (RatFunc ℂ)
        (Set.range (K _ (genericParameter ℂ) (rootLattice C)))) ((Submodule.span_mul_span _ _ _).le
          (Submodule.mul_mem_mul hu hv))
      rintro _ ⟨_, ⟨μ, rfl⟩, _, ⟨μ', rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨μ + μ', (K_mul_K μ μ').symm⟩
  have hmul : ∀ u ∈ classicalTorus C, ∀ v ∈ classicalTorus C, χ (u * v) = χ u * χ v := by
    intro u hu v hv
    have h1 := hspan u hu
    clear hu
    induction h1 using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨μ, rfl⟩ := hu
      have h2 := hspan v hv
      clear hv
      induction h2 using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨μ', rfl⟩ := hv
        rw [K_mul_K, hχK, hχK, hχK, map_add, zpow_add₀ RatFunc.X_ne_zero]
      | zero => simp
      | add v w _ _ hv hw => rw [mul_add, map_add, map_add, hv, hw, mul_add]
      | smul r v _ hv => rw [mul_smul_comm, map_smul, map_smul, hv, smul_eq_mul, smul_eq_mul,
          mul_left_comm]
    | zero => simp
    | add u w _ _ hu hw => rw [add_mul, map_add, map_add, hu, hw, add_mul]
    | smul r u _ hu => rw [smul_mul_assoc, map_smul, map_smul, hu, smul_eq_mul, smul_eq_mul,
        mul_assoc]
  have hone : χ 1 = 1 := by rw [← K_zero, hχK, map_zero, zpow_zero]
  have hgen : ∀ i, ∃ a : classicalRing,
      (a : RatFunc ℂ) = χ (classicalGenerator C (.H i)) ∧
        classicalEval a = ((ν i : ℤ) : ℂ) := by
    intro i
    have hd : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
    obtain ⟨a, ha, ha1⟩ := exists_geom_classicalRing (C.d i * ν i)
    refine ⟨algebraMap ℂ classicalRing (C.d i : ℂ)⁻¹ * a, ?_, ?_⟩
    · show algebraMap ℂ (RatFunc ℂ) (C.d i : ℂ)⁻¹ * (a : RatFunc ℂ) =
        χ (((C.d i : RatFunc ℂ) * (RatFunc.X - 1))⁻¹ •
          (K _ (genericParameter ℂ) (rootLattice C) (single i 1) - 1))
      rw [map_smul, map_sub, hone, hχK, smul_eq_mul,
        show N (single i 1) = C.d i * ν i by simp [N], ← ha, mul_inv, mul_assoc,
        inv_mul_cancel_left₀ X_sub_one_ne_zero, map_inv₀, map_natCast]
    · rw [map_mul, AlgHom.commutes, ha1, Int.cast_mul, Int.cast_natCast]
      exact inv_mul_cancel_left₀ hd _
  have htorus : ∀ u ∈ classicalTorus C, χ u ∈ classicalRing := by
    intro u hu
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨i, rfl | rfl | rfl⟩ := hu
      · obtain ⟨z, hz, -⟩ := exists_zpow_classicalRing (N (single i 1))
        rw [hχK, ← hz]; exact z.2
      · obtain ⟨z, hz, -⟩ := exists_zpow_classicalRing (N (single i (-1)))
        rw [hχK, ← hz]; exact z.2
      · obtain ⟨a, ha, -⟩ := exists_zpow_sub_one_div (C.d i * ν i) (C.d_pos i).ne'
        rw [map_smul, map_sub, hone, hχK, smul_eq_mul,
          show N (single i 1) = C.d i * ν i by simp [N], ← div_eq_inv_mul, ← ha]
        exact a.2
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, show r • (1 : Uq (RatFunc ℂ) (genericParameter ℂ)
        (rootLattice C)) = (r : RatFunc ℂ) • 1 from rfl, map_smul, hone, smul_eq_mul, mul_one]
      exact r.2
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | mul u v hu hv hu' hv' => rw [hmul u hu v hv]; exact mul_mem hu' hv'
  have hA : ∀ x ∈ classicalForm C, χ x ∈ classicalRing := by
    intro x hx
    have h := classicalForm_le_span (C := C) hx
    clear hx
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨L, u, hu, J, rfl⟩ := hx
      by_cases h : L = [] ∧ J = []
      · obtain ⟨rfl, rfl⟩ := h
        simpa [negWord] using htorus u hu
      · have h0 : χ ((L.map (E _ (genericParameter ℂ) (rootLattice C))).prod * u *
            negWord _ (genericParameter ℂ) C J) = 0 := by
          have h1 := hspan u hu
          clear hu
          induction h1 using Submodule.span_induction with
          | mem u hu =>
            obtain ⟨μ, rfl⟩ := hu
            exact hχ0 L J μ (not_and_or.1 h)
          | zero => simp
          | add u v _ _ hu hv => rw [mul_add, add_mul, map_add, hu, hv, add_zero]
          | smul r u _ hu => rw [mul_smul_comm, smul_mul_assoc, map_smul, hu, smul_zero]
        rw [h0]; exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [show r • x = (r : RatFunc ℂ) • x from rfl, map_smul, smul_eq_mul]
      exact mul_mem r.2 hx
  let χA : classicalForm C →ₗ[classicalRing] ℂ :=
    { toFun := fun x => classicalEval ⟨χ x, hA _ x.2⟩
      map_add' := fun x y => by rw [← map_add]; congr 1; exact Subtype.ext (map_add χ _ _)
      map_smul' := fun a x => by
        rw [RingHom.id_apply, evalOne_smul, ← map_mul]
        congr 1
        exact Subtype.ext (map_smul χ (a : RatFunc ℂ) _) }
  refine ⟨TensorProduct.AlgebraTensorModule.lift ((LinearMap.id (R := ℂ)).smulRight χA),
      fun L => ?_⟩
  have hprod : ∀ L : List I,
      ((L.map fun i => classicalGenerator C (.H i)).prod : classicalForm C).1 ∈ classicalTorus C ∧
      χA (L.map fun i => classicalGenerator C (.H i)).prod =
        (L.map fun i => ((ν i : ℤ) : ℂ)).prod := by
    intro L
    induction L with
    | nil =>
      refine ⟨one_mem _, ?_⟩
      show classicalEval ⟨χ 1, _⟩ = 1
      exact (congrArg classicalEval (Subtype.ext hone : _ = (1 : classicalRing))).trans
        (map_one _)
    | cons i L ih =>
      obtain ⟨hmem, hval⟩ := ih
      have hi : (classicalGenerator C (.H i)).1 ∈ classicalTorus C := by
        obtain ⟨g, -, e⟩ := classicalGenerator_H_eq (C := C) i
        rw [e]
        have hs : ((RatFunc.X : RatFunc ℂ) ^ C.d i - 1)⁻¹ •
            (K _ (genericParameter ℂ) (rootLattice C) (single i 1) - 1) ∈ classicalTorus C :=
          Algebra.subset_adjoin ⟨i, .inr (.inr rfl)⟩
        exact Subalgebra.smul_mem _ hs g
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      refine ⟨mul_mem hi hmem, ?_⟩
      obtain ⟨a, ha, ha1⟩ := hgen i
      rw [← hval, ← ha1]
      show classicalEval ⟨χ _, _⟩ = classicalEval a * classicalEval ⟨χ _, _⟩
      rw [← map_mul]
      congr 1
      exact Subtype.ext ((hmul _ hi _ hmem).trans (congrArg (· * _) ha.symm))
  have hm : (L.map fun i => specialise C (classicalGenerator C (.H i))).prod =
      specialise C (L.map fun i => classicalGenerator C (.H i)).prod := by
    rw [map_list_prod, List.map_map]; rfl
  rw [hm]
  show TensorProduct.AlgebraTensorModule.lift ((LinearMap.id (R := ℂ)).smulRight χA)
    ((1 : ℂ) ⊗ₜ[classicalRing] _) = _
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]
  simp [(hprod L).2]

/-- In every type the classes over the `h_i` commute and are algebraically independent: a
combination of their ordered monomials vanishes only when all its coefficients do. -/
theorem cartan_algebraicIndependent (n : ℕ) (v : Fin n → I) (hv : Function.Injective v)
    (c : (Fin n →₀ ℕ) →₀ ℂ)
    (h : (c.sum fun m r => r •
      (List.ofFn fun j => specialise C (classicalGenerator C (.H (v j))) ^ m j).prod) = 0) :
    c = 0 := by
  classical
  have key : ∀ x : Fin n → ℂ, x ∈ Set.pi Set.univ (fun j : Fin n =>
      Set.range fun z : ℤ => (z : ℂ)) →
      MvPolynomial.eval x (c.sum fun m r => MvPolynomial.monomial m r) =
        MvPolynomial.eval x 0 := by
    intro x hx
    choose z hz using fun j => hx j (Set.mem_univ j)
    obtain ⟨ψ, hψ⟩ := exists_torusFunctional (C := C) (Function.extend v z 0)
    have hmon : ∀ m : Fin n →₀ ℕ,
        ψ (List.ofFn fun j => specialise C (classicalGenerator C (.H (v j))) ^ m j).prod =
          ∏ j, x j ^ m j := by
      intro m
      have e : (List.ofFn fun j => specialise C (classicalGenerator C (.H (v j))) ^ m j).prod =
          (((List.ofFn fun j => List.replicate (m j) (v j)).flatten).map fun i =>
            specialise C (classicalGenerator C (.H i))).prod := by
        refine (Eq.trans (List.prod_flatten (l := List.ofFn fun j =>
          List.replicate (m j) (specialise C (classicalGenerator C (.H (v j))))))
          ?_).symm.trans ?_
        · rw [List.map_ofFn]
          exact congrArg List.prod (congrArg List.ofFn (funext fun j => List.prod_replicate _ _))
        · rw [List.map_flatten, List.map_ofFn]
          exact congrArg (fun l => (List.flatten l).prod) (congrArg List.ofFn (funext fun j =>
            (List.map_replicate (f := fun i => specialise C (classicalGenerator C (.H i)))
              (n := m j) (a := v j)).symm))
      rw [e, hψ, List.map_flatten, List.prod_flatten, List.map_map, List.map_ofFn,
        ← List.prod_ofFn]
      exact congrArg List.prod (congrArg List.ofFn (funext fun j => by
        simp [hv.extend_apply, hz]))
    have h' := congrArg ψ h
    rw [map_finsuppSum, map_zero] at h'
    rw [map_finsuppSum, map_zero, ← h']
    refine Finsupp.sum_congr fun m _ => ?_
    rw [map_smul, hmon, MvPolynomial.eval_monomial, smul_eq_mul,
      Finsupp.prod_fintype _ _ fun j => pow_zero _]
  have hinf : ∀ j : Fin n, (Set.range fun z : ℤ => (z : ℂ)).Infinite := fun _ =>
    Set.infinite_range_of_injective Int.cast_injective
  have h0 := MvPolynomial.funext_set _ hinf key
  ext m
  have hm := congrArg (MvPolynomial.coeff m) h0
  simpa [Finsupp.sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] using hm

end FurtherTheory.QuantumGroup

end
