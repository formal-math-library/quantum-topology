import Canon.Lemmas.Hecke.CocentreSpan
import Canon.Lemmas.Homfly.MeridianIndependence
import Canon.Lemmas.Homfly.SkeinOfHecke
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# A module of closures of braids as a polynomial algebra

Let a module `C` carry an associative commutative product `μ` with unit `e`, and let `τ n` be
linear maps on the skein algebras of braids, constant on products in either order, that multiply
by `a j` when a positive cycle of `j + 1` strands is added beside a braid.

* `Homfly.exists_polynomialMap`: the multiplicative map `X j ↦ a j` exists.
* `Homfly.map_weightedHomogeneousSubmodule_eq_range`: it carries the polynomials of weighted
  degree `n`, `X j` of weight `j + 1`, onto the values of `τ n`.
* `Homfly.polynomialMap_injective`: it is injective if functionals into a field give the values
  with parallel strands around a closed braid, for generic parameters.
* `Homfly.range_eq_iSup_map`, `Homfly.iSupIndep_range_of_injective`: the range is spanned by the
  values of the `τ n`, and then the values of different `τ n` are independent.
* `Homfly.exists_subfield_transcendental`: algebraically independent parameters are generic.
-/

namespace Homfly

open MvPolynomial

variable {R : Type*} [CommRing R] {C : Type*} [AddCommGroup C] [Module R C]

/-- The degree of `X j` is `j + 1`. -/
abbrev cycleWeight : ℕ → ℕ := fun j => j + 1

/-- For a bilinear product that is associative and commutative with unit `e` there is a linear map
from polynomials that is multiplicative, sends `1` to `e` and `X j` to `a j`. -/
theorem exists_polynomialMap (μ : C →ₗ[R] C →ₗ[R] C) (e : C) (a : ℕ → C)
    (hassoc : ∀ p q r, μ (μ p q) r = μ p (μ q r)) (hone : ∀ p, μ e p = p)
    (hcomm : ∀ p q, μ p q = μ q p) :
    ∃ f : MvPolynomial ℕ R →ₗ[R] C,
      (∀ p q, f (p * q) = μ (f p) (f q)) ∧ f 1 = e ∧ ∀ j, f (X j) = a j := by
  let _ : CommRing C :=
    { ‹AddCommGroup C› with
      mul := fun p q => μ p q
      one := e
      mul_assoc := hassoc
      mul_comm := hcomm
      one_mul := hone
      mul_one := fun p => (hcomm p e).trans (hone p)
      left_distrib := fun p q r => map_add (μ p) q r
      right_distrib := fun p q r => LinearMap.map_add₂ μ p q r
      zero_mul := fun p => LinearMap.map_zero₂ μ p
      mul_zero := fun p => map_zero (μ p) }
  let _ : Algebra R C := Algebra.ofModule (fun r p q => LinearMap.map_smul₂ μ r p q)
    (fun r p q => map_smul (μ p) r q)
  exact ⟨(aeval a).toLinearMap, fun p q => map_mul (aeval a) p q, map_one (aeval a),
    fun j => aeval_X a j⟩

variable {μ : C →ₗ[R] C →ₗ[R] C} {e : C} {a : ℕ → C} {f : MvPolynomial ℕ R →ₗ[R] C}

/-- A monomial without coefficient is the product of its variables. -/
theorem monomial_one_eq_prod (d : ℕ →₀ ℕ) :
    monomial d (1 : R) = (d.toMultiset.map fun j => X j).prod := by
  rw [monomial_eq, C_1, one_mul, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index]
  · intros; rw [pow_zero]
  · intros; rw [pow_add]

/-- The weight of an exponent is the sum over its variables. -/
theorem weight_eq_sum (d : ℕ →₀ ℕ) :
    Finsupp.weight cycleWeight d = (d.toMultiset.map cycleWeight).sum := by
  rw [Finsupp.weight_apply, Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
    Finsupp.sum_mapDomain_index]
  · intros; simp
  · intros; simp [add_mul]

section Image

variable {x : Rˣ} {z : R} (τ : ∀ n, SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z n →ₗ[R] C)
  (hτ0 : τ 0 1 = e) (htr : ∀ (n : ℕ) (α β : Braid.BraidGroup n),
    τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
  (hblock : ∀ (p m : ℕ) (hp : p ≤ m) (β : Braid.BraidGroup p),
    τ (m + 1) (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
      SkeinAlgebra.cycleBraid m p)) = μ (τ p (SkeinAlgebra.ofBraid _ _ β)) (a (m - p)))
  (hmul : ∀ p q, f (p * q) = μ (f p) (f q)) (hf1 : f 1 = e) (hX : ∀ j, f (X j) = a j)

include htr in
/-- The trace property holds on the whole algebra. -/
theorem apply_mul_comm (n : ℕ) (u w : SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z n) :
    τ n (u * w) = τ n (w * u) := by
  have h : ∀ β, (τ n).comp (LinearMap.mulRight R (SkeinAlgebra.ofBraid _ _ β)) =
      (τ n).comp (LinearMap.mulLeft R (SkeinAlgebra.ofBraid _ _ β)) := fun β =>
    SkeinAlgebra.linearMap_ext x z fun α => by
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        ← map_mul]
      exact htr n α β
  exact LinearMap.congr_fun (SkeinAlgebra.linearMap_ext x z
    (f := (τ n).comp (LinearMap.mulLeft R u)) (g := (τ n).comp (LinearMap.mulRight R u))
    fun β => LinearMap.congr_fun (h β) u) w

include hblock in
/-- The block rule on the Hecke algebra. -/
theorem apply_block (p m : ℕ) (hp : p ≤ m)
    (h : HeckeAlgebraB R ((x : R) * z) ((x : R) ^ 2) p) :
    τ (m + 1) (SkeinAlgebra.ofHecke x z (m + 1)
        (HeckeAlgebraB.incl _ _ (hp.trans (Nat.le_succ m)) h * HeckeAlgebraB.Induced.cw m p)) =
      μ (τ p (SkeinAlgebra.ofHecke x z p h)) (a (m - p)) := by
  rw [map_mul, SkeinAlgebra.ofHecke_incl, SkeinAlgebra.ofHecke_cw]
  refine LinearMap.congr_fun (SkeinAlgebra.linearMap_ext x z
    (f := (τ (m + 1)).comp ((LinearMap.mulRight R
      (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.cycleBraid m p))).comp
        (SkeinAlgebra.castHom x z (hp.trans (Nat.le_succ m))).toLinearMap))
    (g := (μ.flip (a (m - p))).comp (τ p)) fun β => ?_) _
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, SkeinAlgebra.castHom_ofBraid,
    LinearMap.mulRight_apply, ← map_mul, LinearMap.flip_apply]
  exact hblock p m hp β

include hτ0 hblock hmul hf1 hX in
/-- A product of variables goes to a value of `τ` at its weight. -/
theorem prod_X_mem_range (s : Multiset ℕ) :
    f (s.map fun j => X j).prod ∈ LinearMap.range (τ (s.map cycleWeight).sum) := by
  induction s using Multiset.induction_on with
  | empty =>
    exact ⟨1, hτ0.trans (by simp [hf1])⟩
  | cons j s ih =>
    rw [Multiset.map_cons cycleWeight, Multiset.sum_cons]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [mul_comm, hmul, hX]
    generalize (s.map cycleWeight).sum = p at ih
    obtain ⟨u, hu⟩ := ih
    obtain ⟨h, rfl⟩ := SkeinAlgebra.ofHecke_surjective x z p u
    rw [show cycleWeight j + p = p + j + 1 by simp only [cycleWeight]; omega]
    refine ⟨_, (apply_block τ hblock p (p + j) (Nat.le_add_right p j) h).trans ?_⟩
    rw [Nat.add_sub_cancel_left, hu]

include hτ0 htr hblock hmul hf1 hX in
/-- **The values of `τ n` are the images of the polynomials of weighted degree `n`.** -/
theorem map_weightedHomogeneousSubmodule_eq_range (n : ℕ) :
    (weightedHomogeneousSubmodule R cycleWeight n).map f = LinearMap.range (τ n) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    intro P hP
    rw [Submodule.mem_comap, P.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hw : (d.toMultiset.map cycleWeight).sum = n := by
      rw [← weight_eq_sum]
      exact hP (mem_support_iff.1 hd)
    rw [← mul_one (coeff d P), ← smul_eq_mul, ← smul_monomial, map_smul, monomial_one_eq_prod,
      ← hw]
    exact Submodule.smul_mem _ _ (prod_X_mem_range τ hτ0 hblock hmul hf1 hX _)
  · rintro _ ⟨u, rfl⟩
    obtain ⟨h, rfl⟩ := SkeinAlgebra.ofHecke_surjective x z n u
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero =>
        obtain ⟨r, rfl⟩ := HeckeAlgebraB.Induced.eq_algebraMap_of_zero_strands h
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, hτ0, ← hf1]
        exact Submodule.smul_mem _ r (Submodule.mem_map_of_mem (isWeightedHomogeneous_one R _))
      | succ m =>
        refine HeckeAlgebraB.Induced.traceMap_mem_of_cw
          ((τ (m + 1)).comp (SkeinAlgebra.ofHecke x z (m + 1)).toLinearMap) (fun u w => ?_) _
          (fun p hp y => ?_) h
        · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
          exact apply_mul_comm τ htr _ _ _
        · obtain ⟨P, hP, hPe⟩ := ih p (by omega) y
          rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, apply_block τ hblock p m hp y,
            ← hPe, ← hX, ← hmul]
          refine Submodule.mem_map_of_mem ?_
          have hw := IsWeightedHomogeneous.mul hP (isWeightedHomogeneous_X R cycleWeight (m - p))
          rwa [show p + cycleWeight (m - p) = m + 1 by simp only [cycleWeight]; omega] at hw

end Image

/-- A braid on zero strands is trivial. -/
theorem braid_zero_eq_one (β : Braid.BraidGroup 0) : β = 1 := by
  have h : MonoidHom.id (Braid.BraidGroup 0) = 1 := Braid.BraidGroup.hom_ext fun i => i.elim0
  exact DFunLike.congr_fun h β

/-- The partition that belongs to an exponent: a part `j + 1` for each variable `X j`. -/
noncomputable def exponentPartition (d : ℕ →₀ ℕ) : Σ n, Nat.Partition n :=
  ⟨(d.toMultiset.map cycleWeight).sum, d.toMultiset.map cycleWeight,
    fun {i} hi => by
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hi
      exact Nat.succ_pos j, rfl⟩

/-- Different exponents have different partitions. -/
theorem exponentPartition_injective : Function.Injective exponentPartition := by
  intro d d' h
  refine (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp) (Multiset.map_injective (f := cycleWeight)
    (fun i j hij => by simpa [cycleWeight] using hij) ?_)
  exact congrArg (fun q : Σ n, Nat.Partition n => q.2.parts) h

section Generic

variable {x : Rˣ} {z : R} (τ : ∀ n, SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z n →ₗ[R] C)
  (hτ0 : τ 0 1 = e) (htr : ∀ (n : ℕ) (α β : Braid.BraidGroup n),
    τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
  (hblock : ∀ (p m : ℕ) (hp : p ≤ m) (β : Braid.BraidGroup p),
    τ (m + 1) (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
      SkeinAlgebra.cycleBraid m p)) = μ (τ p (SkeinAlgebra.ofBraid _ _ β)) (a (m - p)))
  (hmul : ∀ p q, f (p * q) = μ (f p) (f q)) (hf1 : f 1 = e) (hX : ∀ j, f (X j) = a j)
  {K : Type*} [Field K] {σ : R →+* K} (hσ : Function.Injective σ) {x' v' s' : Kˣ}
  {k : Subfield K} (hv : Transcendental k (v' : K)) (hs : Transcendental ℤ (s' : K))
  (hxk : (x' : K) ∈ k) (hsk : (s' : K) ∈ k) (g : ℕ → C →ₛₗ[σ] K)
  (hg0 : ∀ j, g j e = circleValue v' s' ^ j)
  (hg : ∀ (m j : ℕ) (β : Braid.BraidGroup (m + 1)), g j (τ (m + 1) (SkeinAlgebra.ofBraid _ _ β)) =
    skeinTrace x' v' s' (m + j + 1) (SkeinAlgebra.ofBraid _ _
      (SkeinAlgebra.castBraid (Nat.succ_le_succ (Nat.le_add_right m j)) β * linkingBraid m j)))

/-- The values with parallel strands around the closure of an element of the skein algebra over
the field; around the empty closure they are parallel circles. -/
noncomputable def linkingValues (x v s : Kˣ) :
    ∀ n, SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n →ₗ[K] (ℕ → K)
  | 0 => LinearMap.pi fun j => circleValue v s ^ j • skeinTrace x v s 0
  | m + 1 => LinearMap.pi fun j => (skeinTrace x v s (m + j + 1)).comp
      ((LinearMap.mulRight K (SkeinAlgebra.ofBraid _ _ (linkingBraid m j))).comp
        (SkeinAlgebra.incl _ _ (Nat.succ_le_succ (Nat.le_add_right m j))).toLinearMap)

include hτ0 hg0 hg in
/-- On braids the values over the field are the functionals. -/
theorem linkingValues_ofBraid (n : ℕ) (β : Braid.BraidGroup n) (j : ℕ) :
    linkingValues x' v' s' n (SkeinAlgebra.ofBraid _ _ β) j =
      g j (τ n (SkeinAlgebra.ofBraid _ _ β)) := by
  cases n with
  | zero =>
    rw [braid_zero_eq_one β, map_one (SkeinAlgebra.ofBraid _ _),
      map_one (SkeinAlgebra.ofBraid _ _), hτ0, hg0]
    simp [linkingValues, skeinTrace_apply, HeckeAlgebraB.Induced.family_one]
  | succ m =>
    rw [hg, map_mul]
    simp only [linkingValues, LinearMap.pi_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulRight_apply]
    rw [SkeinAlgebra.incl, SkeinAlgebra.lift_ofBraid]
    rfl

include hτ0 htr hblock hmul hf1 hX hσ hv hs hxk hsk hg0 hg in
/-- **The polynomial map is injective.** -/
theorem polynomialMap_injective : Function.Injective f := by
  classical
  set A : ∀ n, Nat.Partition n → ℕ → K :=
    fun n q j => g j (f (q.parts.map fun i => (X (i - 1) : MvPolynomial ℕ R)).prod) with hAdef
  have hAd : ∀ d : ℕ →₀ ℕ, A _ (exponentPartition d).2 = fun j => g j (f (monomial d 1)) := by
    intro d
    rw [monomial_one_eq_prod]
    simp only [hAdef, exponentPartition, Multiset.map_map, Function.comp_def, cycleWeight,
      Nat.add_sub_cancel]
  have hA : ∀ n u, linkingValues x' v' s' n u ∈ Submodule.span K (Set.range (A n)) := by
    intro n u
    obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective K
      (skeinRel K (x' : K)⁻¹ ((s' : K) - (s' : K)⁻¹) n) u
    induction w using MonoidAlgebra.induction_on with
    | of β =>
      obtain ⟨P, hP, hPe⟩ : τ n (SkeinAlgebra.ofBraid _ _ β) ∈
          (weightedHomogeneousSubmodule R cycleWeight n).map f := by
        rw [map_weightedHomogeneousSubmodule_eq_range τ hτ0 htr hblock hmul hf1 hX]
        exact LinearMap.mem_range_self _ _
      have e1 : linkingValues x' v' s' n (SkeinAlgebra.ofBraid _ _ β) =
          ∑ d ∈ P.support, σ (coeff d P) • fun j => g j (f (monomial d 1)) := by
        funext j
        rw [linkingValues_ofBraid τ hτ0 g hg0 hg, ← hPe]
        conv_lhs => rw [P.as_sum, map_sum, map_sum]
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Pi.smul_apply, ← LinearMap.map_smulₛₗ, ← map_smul, smul_monomial, smul_eq_mul,
          mul_one]
      refine e1 ▸ Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
      rw [← hAd]
      obtain rfl : (d.toMultiset.map cycleWeight).sum = n := by
        rw [← weight_eq_sum]
        exact hP (mem_support_iff.1 hd)
      exact Submodule.subset_span ⟨_, rfl⟩
    | add u w hu hw =>
      rw [map_add]
      exact ((linkingValues x' v' s' n).map_add _ _).symm ▸ Submodule.add_mem _ hu hw
    | smul c u hu =>
      rw [map_smul]
      exact ((linkingValues x' v' s' n).map_smul _ _).symm ▸ Submodule.smul_mem _ c hu
  have hind := (linearIndependent_of_linking_factor hv hs hxk hsk (linkingValues x' v' s')
    (fun j => LinearMap.proj j)
    (fun j => by
      rw [LinearMap.proj_apply, ← map_one (SkeinAlgebra.ofBraid (x' : K)⁻¹ _),
        linkingValues_ofBraid τ hτ0 g hg0 hg, map_one, hτ0, hg0])
    (fun m j u => rfl) A hA).comp _ exponentPartition_injective
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h : ∑ d ∈ P.support, σ (coeff d P) • A _ (exponentPartition d).2 = 0 := by
    simp only [hAd]
    funext j
    rw [Finset.sum_apply, Pi.zero_apply, ← map_zero (g j), ← hP]
    conv_rhs => rw [P.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Pi.smul_apply, ← LinearMap.map_smulₛₗ, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [coeff_zero]
  by_contra hd
  exact hd (hσ ((linearIndependent_iff'.1 hind _ _ h d (mem_support_iff.2 hd)).trans
    (map_zero σ).symm))

end Generic

/-- An injective polynomial map separates the degrees. -/
theorem iSupIndep_range_of_injective {ι : Type*} [AddCommMonoid ι] {w : ℕ → ι}
    (hf : Function.Injective f) :
    iSupIndep fun n => (weightedHomogeneousSubmodule R w n).map f := by
  classical
  let _ := weightedDecomposition R w
  have h : iSupIndep (weightedHomogeneousSubmodule R w) :=
    (DirectSum.Decomposition.isInternal (weightedHomogeneousSubmodule R w)).submodule_iSupIndep
  intro n
  simp only [← Submodule.map_iSup]
  rw [disjoint_iff, ← Submodule.map_inf f hf, (h n).eq_bot, Submodule.map_bot]

/-- The range of a linear map on polynomials is made up of the images of the degrees. -/
theorem range_eq_iSup_map {ι : Type*} [AddCommMonoid ι] {w : ℕ → ι} :
    LinearMap.range f = ⨆ n, (weightedHomogeneousSubmodule R w n).map f := by
  classical
  let _ := weightedDecomposition R w
  rw [← Submodule.map_iSup,
    (DirectSum.Decomposition.isInternal (weightedHomogeneousSubmodule R w)).submodule_iSup_eq_top,
    Submodule.map_top]

/-- For algebraically independent `x`, `v`, `s` the element `v` is transcendental over a subfield
that contains `x` and `s`. -/
theorem exists_subfield_transcendental {K : Type*} [Field K] {p : Fin 3 → K}
    (hp : AlgebraicIndependent ℤ p) :
    ∃ k : Subfield K, p 0 ∈ k ∧ p 2 ∈ k ∧ Transcendental k (p 1) ∧ Transcendental ℤ (p 2) := by
  refine ⟨Subfield.closure (p '' {0, 2}), Subfield.subset_closure ⟨0, by simp, rfl⟩,
    Subfield.subset_closure ⟨2, by simp, rfl⟩, fun halg => ?_, hp.transcendental 2⟩
  set A := Algebra.adjoin ℤ (p '' {0, 2})
  set k := Subfield.closure (p '' {0, 2})
  have hle : A ≤ subalgebraOfSubring k.toSubring :=
    Algebra.adjoin_le fun y hy => Subfield.subset_closure hy
  let _ : Algebra A k := (Subring.inclusion (S := A.toSubring) (T := k.toSubring) hle).toAlgebra
  have : IsScalarTower A k K := .of_algebraMap_eq fun y => rfl
  have : Algebra.IsAlgebraic A k := ⟨fun y => by
    have hy : ∀ z : K, ∀ hz : z ∈ Subring.closure (p '' {0, 2}), IsAlgebraic A z := fun z hz =>
      isAlgebraic_algebraMap (⟨z, (Subring.closure_le (t := A.toSubring)).2
        (fun w hw => Algebra.subset_adjoin hw) hz⟩ : A)
    obtain ⟨b, hb, c, hc, hbc⟩ := Subfield.mem_closure_iff.1 y.2
    refine (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom A k K) Subtype.val_injective).1 ?_
    show IsAlgebraic A (y : K)
    rw [← hbc, div_eq_mul_inv]
    exact (hy b hb).mul (hy c hc).inv⟩
  exact hp.transcendental_adjoin (s := {0, 2}) (i := 1) (by decide)
    (IsAlgebraic.restrictScalars A halg)

end Homfly
