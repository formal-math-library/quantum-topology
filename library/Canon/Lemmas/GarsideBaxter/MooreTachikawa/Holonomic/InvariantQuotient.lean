/-
Holonomic Poisson algebras and invariant quotients.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Extension
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.OrbitTangent
import Canon.Lemmas.InvariantTheory.Comodule.Finiteness
import Canon.Lemmas.InvariantTheory.Comodule.InvariantQuotient
import Canon.Lemmas.InvariantTheory.Comodule.Reduction
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Reduction keeps Poisson algebras holonomic

For a point `φ` of the quotient with values in an algebraically closed field, the points over it
in the zero locus of the moment map contain a minimal nonempty stable closed set, cut out by a
maximal stable ideal.  A covector at `φ` that the quotient's Hamiltonian vectors kill gives an
invariant vector tangent to this set, by averaging, so it is tangent to the orbit: its covector
agrees at the point with that of comoments, which vanish on the zero locus.

## Main results

* `GarsideBaxter.MooreTachikawa.IsHolonomic.invariantQuotient`: reduction by one action.
-/

noncomputable section

open TensorProduct RightComodule HopfAlgebra

namespace GarsideBaxter.MooreTachikawa

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B} {G : ComplexAlgebraicGroup}
  [Algebra.Smooth ℂ G.functions]

/-- The quotient of the invariants by a stable ideal holding the comoments is holonomic when the
algebra is. -/
theorem IsHolonomic.invariantQuotient {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    [Algebra.FiniteType ℂ A] (hP : IsHolonomic P) (d : HamiltonianAction P G)
    {S : Subalgebra ℂ A} (hS : ∀ x, x ∈ S ↔ ∀ g, d.act g x = x) {I : Ideal A}
    (hIst : ∀ g, ∀ x ∈ I, d.act g x ∈ I) (hIμ : ∀ ξ, d.comoment ξ ∈ I) {π : S →ₐ[ℂ] B}
    (hπ : IsInvariantQuotient S I π)
    (hbr : ∀ x y : S, ∃ r : S, (r : A) = P.bracket x.1 y.1 ∧ π r = Q.bracket (π x) (π y)) :
    IsHolonomic Q := by
  classical
  have hinv : ∀ {x : A}, x ∈ S ↔ x ∈ d.coaction.invariants := fun {x} ↦
    ⟨fun h ↦ d.mem_invariants ((hS x).mp h), fun h ↦ (hS x).mpr fun g ↦ by
      rw [d.act_eq_reynolds, reynolds_point_of_mem_invariants _ g h]⟩
  have : Algebra.FiniteType ℂ S := by
    rw [show S = d.isAlgebraCoaction.invariantSubalgebra from SetLike.ext fun x ↦
      hinv.trans d.isAlgebraCoaction.mem_invariantSubalgebra.symm]
    exact (Subalgebra.fg_iff_finiteType _).mp (fg_invariantSubalgebra d.isAlgebraCoaction hμ)
  have : Algebra.FiniteType ℂ B := Algebra.FiniteType.of_surjective π hπ.1
  refine isHolonomic_of_sum_mul fun K _ _ _ φ δ hδ hker s c hc ↦ ?_
  choose x hx using fun i : s ↦ hπ.1 i.1
  -- the averaged values at the point
  let R : A →ₗ[ℂ] A := d.coaction.reynolds μ
  let RS : A →ₗ[ℂ] S := R.codRestrict (Subalgebra.toSubmodule S) fun a ↦
    hinv.mpr (d.coaction.reynolds_mem_invariants hμ a)
  have hRmul : ∀ (a : S) b, RS ((a : A) * b) = a * RS b := fun a b ↦
    Subtype.ext (d.isAlgebraCoaction.reynolds_mul μ (hinv.mp a.2) b)
  have hR1 : RS 1 = 1 := Subtype.ext <| by
    show R 1 = 1
    rw [show R 1 = TensorProduct.rid ℂ A (μ.lTensor A (d.coaction.coact 1)) from rfl, d.coact_one,
      Algebra.TensorProduct.one_def]
    simp [hμ.map_one]
  let l : A →ₗ[ℂ] K := φ.toLinearMap ∘ₗ π.toLinearMap ∘ₗ RS
  let Λ : (K ⊗[ℂ] A) →ₗ[K] K := l.liftBaseChange K
  have hΛ : ∀ k a, Λ (k ⊗ₜ a) = k * φ (π (RS a)) := fun k a ↦
    show l.liftBaseChange K (k ⊗ₜ a) = _ by rw [LinearMap.liftBaseChange_tmul, smul_eq_mul]; rfl
  let N : Ideal (K ⊗[ℂ] A) :=
    { carrier := {y | ∀ z, Λ (z * y) = 0}
      add_mem' := fun {y y'} hy hy' z ↦ by simp [mul_add, hy z, hy' z]
      zero_mem' := fun z ↦ by simp
      smul_mem' := fun w y hy z ↦ by rw [smul_eq_mul, ← mul_assoc]; exact hy _ }
  have hN : ∀ y, (∀ k a, Λ ((k ⊗ₜ a) * y) = 0) → y ∈ N := fun y hy z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp [add_mul, hu, hw]
    | tmul k a => exact hy k a
  -- the functions of the zero locus over the point, and their stable ideals
  let gT : G.Point → (K ⊗[ℂ] A) →ₐ[K] (K ⊗[ℂ] A) := fun g ↦
    Algebra.TensorProduct.map (AlgHom.id K K) (d.act g)
  have hgTt : ∀ g k a, gT g (k ⊗ₜ a) = k ⊗ₜ d.act g a := fun g k a ↦
    Algebra.TensorProduct.map_tmul (AlgHom.id K K) (d.act g) k a
  let s₀ : Set (K ⊗[ℂ] A) := (fun i ↦ (1 : K) ⊗ₜ i) '' (I : Set A) ∪
    Set.range fun a : S ↦ (1 : K) ⊗ₜ (a : A) - φ (π a) ⊗ₜ 1
  let J₀ : Ideal (K ⊗[ℂ] A) := Ideal.span s₀
  have hJ₀N : J₀ ≤ N := Ideal.span_le.mpr <| by
    rintro _ (⟨i, hi, rfl⟩ | ⟨a, rfl⟩) <;> refine hN _ fun k b ↦ ?_
    · rw [Algebra.TensorProduct.tmul_mul_tmul, hΛ, (hπ.2 _).mpr, map_zero, mul_zero]
      exact IsStable.reynolds_mem (W := I.restrictScalars ℂ) (isStable_of_forall_point fun g y hy ↦
        d.act_eq_reynolds g y ▸ hIst g y hy) μ (I.mul_mem_left b hi)
    · simp only [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, map_sub, hΛ, mul_one,
        mul_comm b (a : A), hRmul, map_mul]
      ring
  let 𝒥 : Set (Ideal (K ⊗[ℂ] A)) := {J | J₀ ≤ J ∧ J ≠ ⊤ ∧ ∀ g, J ≤ J.comap (gT g)}
  have hne : ∀ {J : Ideal (K ⊗[ℂ] A)}, J ≤ N → J ≠ ⊤ := fun hJ h ↦ one_ne_zero (α := K) <| by
    have := hJ (h ▸ Submodule.mem_top (x := 1)) 1
    rwa [one_mul, Algebra.TensorProduct.one_def, hΛ, hR1, map_one, map_one, one_mul] at this
  have h₀ : J₀ ∈ 𝒥 := ⟨le_rfl, hne hJ₀N, fun g ↦ Ideal.span_le.mpr <| by
    rintro _ (⟨i, hi, rfl⟩ | ⟨a, rfl⟩) <;> refine Ideal.subset_span ?_
    · exact Or.inl ⟨_, hIst g i hi, (hgTt g 1 i).symm⟩
    · exact Or.inr ⟨a, by rw [map_sub, hgTt, hgTt, (hS a).mp a.2 g, map_one]⟩⟩
  have : IsNoetherianRing (K ⊗[ℂ] A) := Algebra.FiniteType.isNoetherianRing K (K ⊗[ℂ] A)
  obtain ⟨J, ⟨hJ₀, hJtop, hJst⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr ‹IsNoetherianRing (K ⊗[ℂ] A)› 𝒥 ⟨J₀, h₀⟩
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJtop
  let := Ideal.Quotient.field m
  have : Module.Finite K ((K ⊗[ℂ] A) ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing K ((K ⊗[ℂ] A) ⧸ m)
  let χ : (K ⊗[ℂ] A) →ₐ[K] K := (AlgEquiv.ofBijective (Algebra.ofId K ((K ⊗[ℂ] A) ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m)
  have hχJ : ∀ y ∈ J, χ y = 0 := fun y hy ↦ by
    simp [χ, Ideal.Quotient.eq_zero_iff_mem.mpr (hJm hy)]
  let ψ : A →ₐ[ℂ] K := (χ.restrictScalars ℂ).comp Algebra.TensorProduct.includeRight
  have hχ : ∀ k a, χ (k ⊗ₜ a) = k * ψ a := fun k a ↦ by
    rw [show k ⊗ₜ[ℂ] a = k • ((1 : K) ⊗ₜ[ℂ] a) by simp [smul_tmul'], map_smul, smul_eq_mul]
    rfl
  have hψI : ∀ i ∈ I, ψ i = 0 := fun i hi ↦
    hχJ _ (hJ₀ (Ideal.subset_span (Or.inl ⟨i, hi, rfl⟩)))
  have hψS : ∀ a : S, ψ a = φ (π a) := fun a ↦ by
    have h := hχJ _ (hJ₀ (Ideal.subset_span (Or.inr ⟨a, rfl⟩)))
    simpa [hχ, sub_eq_zero] using h
  -- the ideal of the orbit of the point is the maximal one
  let O : Ideal (K ⊗[ℂ] A) := ⨅ g, (RingHom.ker χ).comap (gT g)
  have hO : ∀ {y}, y ∈ O ↔ ∀ g, χ (gT g y) = 0 := fun {y} ↦ by
    simp [O]
  have hgT : ∀ g g' y,
      gT g (gT g' y) = gT (WithConv.toConv g * WithConv.toConv g').ofConv y := fun g g' y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | tmul k a => simp only [hgTt, d.act_act]
  have hJO : J = O := by
    refine (lt_or_eq_of_le fun y hy ↦ hO.mpr fun g ↦ hχJ _ (hJst g hy)).resolve_left
      fun h ↦ hmax O ⟨hJ₀.trans h.le, ?_, fun g y hy ↦ hO.mpr fun g' ↦ ?_⟩ h
    · exact (Ideal.ne_top_iff_one _).mpr fun h1 ↦ by
        simpa using hO.mp h1 ComplexAlgebraicGroup.unitPoint
    · rw [hgT]
      exact hO.mp hy _
  have hJΛ : ∀ y ∈ J, Λ y = 0 := fun y hy ↦ by
    let q : (K ⊗[ℂ] A) →ₗ[K] K ⊗[ℂ] G.functions :=
      (ψ.toLinearMap.rTensor G.functions ∘ₗ d.coaction.coact).liftBaseChange K
    have hq : ∀ (θ : G.functions →ₗ[ℂ] ℂ) k a,
        TensorProduct.rid ℂ K (θ.lTensor K (q (k ⊗ₜ a))) =
          k * ψ (d.coaction.reynolds θ a) := fun θ k a ↦ by
      simp only [q, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, reynolds_apply]
      induction d.coaction.coact a using TensorProduct.induction_on with
      | zero => simp
      | add u w hu hw => simp only [map_add, smul_add, mul_add, hu, hw]
      | tmul u w => simp [mul_left_comm, Algebra.smul_def]
    have hqy : q y = 0 := tensor_ext_of_forall_point fun g ↦ by
      rw [map_zero, map_zero, ← hO.mp (hJO ▸ hy) g]
      clear hy
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add u w hu hw => simp only [map_add, hu, hw]
      | tmul k a => rw [hq, hgTt, hχ, d.act_eq_reynolds]
    have : Λ y = TensorProduct.rid ℂ K (μ.lTensor K (q y)) := by
      clear hqy hy
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add u w hu hw => simp only [map_add, hu, hw]
      | tmul k a => rw [hq, hΛ, ← hψS]; rfl
    rw [this, hqy, map_zero, map_zero]
  -- the covector as a derivation
  let D : (K ⊗[ℂ] A) →ₗ[K] (K ⊗[ℂ] A) := ∑ i, c i • (P.bracket (x i).1).baseChange K
  have hD : ∀ k a, D (k ⊗ₜ a) = ∑ i, c i • (k ⊗ₜ P.bracket (x i).1 a) := fun k a ↦ by simp [D]
  have hDmul : ∀ z y, D (z * y) = z * D y + y * D z := fun z y ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [add_mul, map_add, mul_add, hu, hw]; ring
    | tmul k a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add u w hu hw => simp only [mul_add, map_add, add_mul, hu, hw]; ring
      | tmul k' a' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, hD, Finset.mul_sum, mul_smul_comm,
          P.leibniz, tmul_add, smul_add, Finset.sum_add_distrib, mul_comm k', mul_comm a']
        rw [add_comm]
  have hDg : ∀ g y, gT g (D y) = D (gT g y) := fun g y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | tmul k a => simp [hgTt, hD, map_sum, d.act_bracket_apply, (hS _).mp (x _).2 g]
  have hΛD : ∀ y, Λ (D y) = 0 := fun y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw, add_zero]
    | tmul k a =>
      simp only [hD, map_sum, map_smul, hΛ, smul_eq_mul]
      have : ∀ i, π (RS (P.bracket (x i).1 a)) = Q.bracket i.1 (π (RS a)) := fun i ↦ by
        obtain ⟨r, hr, hr'⟩ := hbr (x i) (RS a)
        rw [← hx i, ← hr']
        congr 1
        refine Subtype.ext (Eq.trans ?_ hr.symm)
        exact ((isEquivariant_of_forall_point (P := d.coaction) (Q := d.coaction)
          (f := P.bracket (x i).1) fun g b ↦ by
            simp only [← d.act_eq_reynolds, d.act_bracket_apply,
              (hS _).mp (x i).2 g]).reynolds_apply
              μ a).symm
      simp only [this, mul_left_comm (c _) k, ← Finset.mul_sum, Q.bracket_swap _ (π (RS a)),
        map_neg, mul_neg, Finset.sum_neg_distrib, hc, mul_zero, neg_zero]
  have hDJ : ∀ y ∈ J, D y ∈ J := fun y hy ↦ by
    let M : Ideal (K ⊗[ℂ] A) := J ⊔ Ideal.span (D '' (J : Set (K ⊗[ℂ] A)))
    have hJN : J ≤ N := fun z hz w ↦ hJΛ _ (Ideal.mul_mem_left J w hz)
    have hMN : M ≤ N := sup_le hJN <| Ideal.span_le.mpr <| by
      rintro _ ⟨w, hw, rfl⟩ z
      rw [show z * D w = D (z * w) - w * D z from eq_sub_of_add_eq (hDmul z w).symm, map_sub,
        hΛD, zero_sub, neg_eq_zero]
      exact hJΛ _ (Ideal.mul_mem_right _ J hw)
    have hMst : ∀ g, M ≤ M.comap (gT g) := fun g ↦ sup_le
      ((hJst g).trans (Ideal.comap_mono le_sup_left)) <| Ideal.span_le.mpr <| by
        rintro _ ⟨w, hw, rfl⟩
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨_, hJst g hw, (hDg g w).symm⟩)
    have : J = M := (lt_or_eq_of_le le_sup_left).resolve_left
      fun h ↦ hmax M ⟨hJ₀.trans h.le, hne hMN, hMst⟩ h
    rw [this]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨y, hy, rfl⟩)
  let v : A →ₗ[ℂ] K := (χ.restrictScalars ℂ).toLinearMap ∘ₗ D.restrictScalars ℂ ∘ₗ
    (Algebra.TensorProduct.includeRight (R := ℂ) (A := K) (B := A)).toLinearMap
  have hv : ∀ a, v a = ∑ i, c i * ψ (P.bracket (x i).1 a) := fun a ↦ by
    simp [v, hD, map_sum, hχ]
  obtain ⟨e, he⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (exists_orbit_combination d ψ v (fun a b ↦ by
      simp only [hv, P.leibniz, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        Finset.sum_mul]
      rw [add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring)
    fun n c' a ha ↦ by
      have hy : ∑ j, c' j ⊗ₜ[ℂ] a j ∈ J := hJO ▸ hO.mpr fun g ↦ by
        simpa [map_sum, hgTt, hχ] using ha g
      have h := hχJ _ (hDJ _ hy)
      simpa [map_sum, hD, hχ, hv, Finset.mul_sum, mul_left_comm (c' _)] using h)
  -- holonomy upstairs
  obtain ⟨δ', hδ', hker', hext⟩ := IsTangentAt.exists_extension S.val ψ (φ := φ.comp π)
    (AlgHom.ext hψS) (δ := δ ∘ₗ π.toLinearMap) (fun a b ↦ by simpa using hδ (π a) (π b))
    fun a ha ↦ hker _ ha
  have h := hP.sum_mul_eq_zero hδ' hker' (ι := s ⊕ e.support)
    (c := Sum.elim c fun ξ ↦ -e ξ) (x := Sum.elim (fun i ↦ (x i).1) fun ξ ↦ d.comoment ξ) fun a ↦ by
      rw [Fintype.sum_sum_type]
      have h := LinearMap.congr_fun he a
      rw [hv] at h
      simp only [Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul] at h
      simp only [Sum.elim_inl, Sum.elim_inr, P.bracket_swap a, map_neg, mul_neg, neg_mul, neg_neg,
        Finset.sum_neg_distrib]
      rw [← h, Finset.sum_coe_sort e.support fun ξ ↦ e ξ * ψ (P.bracket (d.comoment ξ) a),
        neg_add_cancel]
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, hker' _ (hψI _ (hIμ _)), mul_zero,
    Finset.sum_const_zero, add_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
  rw [show δ' (x i).1 = δ (π (x i)) from hext (x i), hx]

end GarsideBaxter.MooreTachikawa
