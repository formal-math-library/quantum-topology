/-
Tsen: forms over the function field of a curve have zeros, so norms are surjective.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch
import Canon.Lemmas.InvariantTheory.Restriction.Dimension
import Mathlib.RingTheory.Norm.Basic

/-!
# Norms over the function field of a curve

Let `K` be the function field of a curve over an algebraically closed field `k`. A form over `K` in
more variables than its degree has a zero: for coordinates with poles of bounded order at one place
there are, by Riemann and Roch, more unknown constants than conditions. Applied to `N(x) - c y ^ n`
it shows that norms of finite extensions are surjective.

## Main results

* `CurveTorsor.exists_ne_zero_eval_eq_zero`: zeros of forms.
* `CurveTorsor.norm_surjective`: norms are surjective.
-/

open Module MvPolynomial

namespace CurveTorsor

/-- A form whose coefficients lie in a space of dimension less than the number of variables has a
zero with constant coordinates. -/
theorem exists_eval_algebraMap_eq_zero {k K A : Type*} [Field k] [IsAlgClosed k] [CommRing K]
    [Algebra k K] [Fintype A] {M : Submodule k K} [FiniteDimensional k M] {F : MvPolynomial A K}
    {n : ℕ} (hn : 0 < n) (hF : F.IsHomogeneous n) (hM : F ∈ coeffsIn A M)
    (hcard : finrank k M < Fintype.card A) :
    ∃ u : A → k, u ≠ 0 ∧ eval (fun a => algebraMap k K (u a)) F = 0 := by
  classical
  by_contra! hne
  let b := finBasis k M
  let c : (A →₀ ℕ) → M := fun e => ⟨F.coeff e, hM e⟩
  have hc : ∀ e, F.coeff e = ∑ j, b.repr (c e) j • (b j : K) := fun e => by
    have h := congrArg M.subtype (b.sum_repr (c e))
    rw [map_sum] at h
    exact h.symm
  let g : Fin (finrank k M) → MvPolynomial A k := fun j =>
    ∑ e ∈ F.support, monomial e (b.repr (c e) j)
  have hg : ∀ j, (g j).IsHomogeneous n := fun j =>
    IsHomogeneous.sum _ _ _ fun e he => isHomogeneous_monomial _
      (by_contra fun h => mem_support_iff.1 he (hF.coeff_eq_zero h))
  have heval : ∀ u : A → k, eval (fun a => algebraMap k K (u a)) F =
      ∑ j, eval u (g j) • (b j : K) := fun u => by
    simp only [g, map_sum, eval_monomial, Finset.sum_smul]
    rw [Finset.sum_comm, eval_eq]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hc e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.prod, mul_comm (b.repr (c e) j), mul_smul, Algebra.smul_def (∏ _ ∈ _, _), map_prod,
      mul_comm]
    simp
  let e := Fintype.equivFin A
  let g' : A → MvPolynomial A k := fun a => if h : (e a : ℕ) < finrank k M then g ⟨e a, h⟩ else 0
  have hind := algebraicIndependent_of_isHomogeneous g' (fun _ => n) (fun _ => hn) (fun a => by
    simp only [g']
    split_ifs
    exacts [hg _, isHomogeneous_zero _ _ _]) (fun v hv => by_contra fun hv0 => hne v hv0 <| by
      rw [heval]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := hv (e.symm ⟨j, j.2.trans hcard⟩)
      simp only [g', Equiv.apply_symm_apply, j.2, dif_pos] at this
      rw [this, zero_smul]) rfl
  refine hind.ne_zero (e.symm ⟨finrank k M, hcard⟩) ?_
  simp [g']

section Sections

open CurveField AlgebraicSet

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The first cohomology of a larger family is a quotient. -/
theorem finrank_H1_le {L L' : Place k K → Submodule k K} (hle : ∀ x, L x ≤ L' x)
    (hfin : {x | L x ≠ L' x}.Finite) [FiniteDimensional k (H1 L)] :
    finrank k (H1 L') ≤ finrank k (H1 L) := by
  let f : adeles L →ₗ[k] H1 L' :=
    Submodule.mkQ _ ∘ₗ (LinearEquiv.ofEq _ _ (adeles_congr hfin)).toLinearMap
  have hf : Function.Surjective f :=
    (Submodule.mkQ_surjective _).comp (LinearEquiv.ofEq _ _ (adeles_congr hfin)).surjective
  have hker : (principalPart L).comap (adeles L).subtype ≤ LinearMap.ker f := fun a ha => by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have hP : principalPart L ≤ principalPart L' :=
      sup_le_sup_right (fun b hb => mem_boundedAdeles.2 fun x =>
        hle x (mem_boundedAdeles.1 hb x)) _
    exact hP ha
  refine LinearMap.finrank_le_finrank_of_surjective (f := Submodule.liftQ _ f hker) fun z => ?_
  obtain ⟨a, rfl⟩ := hf z
  exact ⟨Submodule.Quotient.mk a, rfl⟩

/-- Sections multiply. -/
theorem H0_mul_le (D E : Place k K →₀ ℤ) :
    H0 (divisorLattice D) * H0 (divisorLattice E) ≤ H0 (divisorLattice (D + E)) :=
  Submodule.mul_le.2 fun f hf g hg => mem_H0.2 fun x => by
    have := mul_mem_ordGE (mem_H0.1 hf x) (mem_H0.1 hg x)
    rwa [← neg_add] at this

variable [IsAlgClosed k] [IsCurveField k K]

/-- The dimension of the sections of a divisor from below. -/
theorem le_finrank_H0 (D : Place k K →₀ ℤ) :
    degree D + 1 - genus k K ≤ finrank k (H0 (divisorLattice D)) := by
  rw [← chi_divisorLattice, chi]
  omega

/-- The dimension of the sections of an effective divisor from above. -/
theorem finrank_H0_le {D : Place k K →₀ ℤ} (hD : 0 ≤ D) :
    (finrank k (H0 (divisorLattice D)) : ℤ) ≤ degree D + 1 := by
  have h0 : divisorLattice (0 : Place k K →₀ ℤ) = regular := funext fun x => by
    rw [divisorLattice, Finsupp.coe_zero, Pi.zero_apply, neg_zero, ordGE_zero]
  have hH := (isFiniteFamily_regular (k := k) (K := K)).2
  have h1 := finrank_H1_le (L := regular) (L' := divisorLattice D) (fun x f hf => by
    rw [← ordGE_zero] at hf
    have := hD x
    exact hf.imp_right fun h => (neg_nonpos.2 this).trans h)
    (D.hasFiniteSupport.subset fun x hx hDx => hx (by
      rw [divisorLattice, show D x = 0 from hDx, neg_zero, ordGE_zero]))
  have := chi_divisorLattice D
  rw [chi] at this
  rw [genus] at this
  omega

/-- Finitely many functions are sections of one effective divisor. -/
theorem exists_forall_mem_H0 (s : Finset K) :
    ∃ D : Place k K →₀ ℤ, 0 ≤ D ∧ ∀ f ∈ s, f ∈ H0 (divisorLattice D) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | insert f s _ ih =>
    obtain ⟨D, hD, hs⟩ := ih
    refine ⟨D + (principal (k := k) f).mapRange (fun n => max (-n) 0) (by simp), ?_, ?_⟩
    · intro x
      have := hD x
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.mapRange_apply,
        principal_apply] at this ⊢
      omega
    · intro g hg
      refine mem_H0.2 fun x => mem_ordGE.2 ?_
      have := hD x
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.mapRange_apply,
        principal_apply] at this ⊢
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact Or.inr (by omega)
      · exact (mem_ordGE.1 (mem_H0.1 (hs g hg) x)).imp_right fun h => by omega

/-- **Tsen**: over the function field of a curve a form in more variables than its degree has a
zero. -/
theorem exists_ne_zero_eval_eq_zero (k : Type*) {K σ : Type*} [Field k] [IsAlgClosed k] [Field K]
    [Algebra k K] [IsCurveField k K] [Fintype σ] {F : MvPolynomial σ K} {n : ℕ} (hn : 0 < n)
    (hF : F.IsHomogeneous n) (hcard : n < Fintype.card σ) : ∃ x : σ → K, x ≠ 0 ∧ eval x F = 0 := by
  classical
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨P, -⟩ := exists_notMem_ring (k := k) ht
  obtain ⟨D, hD, hDF⟩ := exists_forall_mem_H0 (k := k) (F.support.image F.coeff)
  have hD0 : 0 ≤ degree D := Finset.sum_nonneg fun x _ => hD x
  -- coordinates with a pole of order at most `m` at `P`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = degree D + 1 + Fintype.card σ * genus k K :=
    ⟨_, Int.toNat_of_nonneg (by positivity)⟩
  let E : Place k K →₀ ℤ := Finsupp.single P (m : ℤ)
  have hE : degree E = m := by simp [E, degree]
  have := (isLatticeFamily_divisorLattice E).isFiniteFamily.1
  let b := finBasis k (H0 (divisorLattice E))
  let g : σ → MvPolynomial (σ × Fin (finrank k (H0 (divisorLattice E)))) K := fun s =>
    ∑ j, C (b j : K) * X (s, j)
  have hg1 : ∀ s, (g s).IsHomogeneous 1 := fun s =>
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  have hg : ∀ s, g s ∈ coeffsIn _ (H0 (divisorLattice E)) := fun s =>
    Submodule.sum_mem _ fun j _ => mul_X_mem_coeffsIn.2 (C_mem_coeffsIn.2 (b j).2)
  have hpow : ∀ l : ℕ, H0 (divisorLattice E) ^ l ≤ H0 (divisorLattice (l • E)) := fun l => by
    induction l with
    | zero =>
      refine Submodule.one_le.2 (mem_H0.2 fun x => mem_ordGE.2 (Or.inr ?_))
      simp
    | succ l ih =>
      rw [pow_succ, succ_nsmul]
      exact (mul_le_mul_left ih _).trans (H0_mul_le _ _)
  have hprod : ∀ (e : σ →₀ ℕ) (s : Finset σ),
      ∏ i ∈ s, g i ^ e i ∈ coeffsIn _ (H0 (divisorLattice E)) ^ ∑ i ∈ s, e i := fun e s => by
    induction s using Finset.induction_on with
    | empty => exact Submodule.one_le.1 le_rfl
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
      exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (hg i) _) ih
  have hG : bind₁ g F ∈ coeffsIn _ (H0 (divisorLattice (D + n • E))) := by
    rw [bind₁, aeval_def, eval₂_eq']
    refine Submodule.sum_mem _ fun e he => ?_
    have hdeg : ∑ i, e i = n := by
      rw [← Finsupp.degree_eq_sum]
      exact by_contra fun h => mem_support_iff.1 he (hF.coeff_eq_zero h)
    have h1 := hprod e Finset.univ
    rw [hdeg] at h1
    have h2 := Submodule.mul_mem_mul (C_mem_coeffsIn.2 (hDF _ (Finset.mem_image_of_mem _ he)))
      (le_coeffsIn_pow h1)
    rw [← coeffsIn_mul] at h2
    exact fun i => H0_mul_le _ _ (mul_le_mul_right (hpow n) _ (h2 i))
  have := (isLatticeFamily_divisorLattice (D + n • E)).isFiniteFamily.1
  obtain ⟨u, hu, hGu⟩ := exists_eval_algebraMap_eq_zero hn (by
    have := hF.aeval g hg1
    rwa [one_mul] at this : (bind₁ g F).IsHomogeneous n) hG (by
      have h1 := finrank_H0_le (k := k) (D := D + n • E) (add_nonneg hD (nsmul_nonneg (fun x => by
        simp only [E, Finsupp.single_apply]
        split_ifs <;> simp) n))
      have h2 := le_finrank_H0 E
      have h3 : degree (D + n • E) = degree D + n * m := by
        change Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ) (D + n • E) = _
        rw [map_add, map_nsmul, nsmul_eq_mul]
        exact congrArg (fun a : ℤ => degree D + n * a) hE
      rw [hE] at h2
      rw [Fintype.card_prod, Fintype.card_fin]
      zify at hcard ⊢
      nlinarith)
  refine ⟨fun s => ∑ j, u (s, j) • (b j : K), fun hx => hu (funext fun ⟨s, j⟩ => ?_), ?_⟩
  · exact Fintype.linearIndependent_iff.1 b.linearIndependent _
      (Subtype.ext (by simpa using congrFun hx s)) j
  · have hx : (fun s => ∑ j, u (s, j) • (b j : K)) =
        fun s => aeval (fun a => algebraMap k K (u a)) (g s) := funext fun s => by
      simp [g, Algebra.smul_def, mul_comm]
    rw [hx]
    exact (aeval_bind₁ _ _ F).symm.trans hGu

end Sections

/-- The norm is a form in the coordinates, of degree the dimension. -/
theorem exists_isHomogeneous_norm {K E ι : Type*} [Field K] [Field E] [Algebra K E] [Fintype ι]
    (b : Basis ι K E) : ∃ N : MvPolynomial ι K, N.IsHomogeneous (Fintype.card ι) ∧
      ∀ x, eval x N = Algebra.norm K (∑ i, x i • b i) := by
  classical
  let A : Matrix ι ι (MvPolynomial ι K) :=
    ∑ i, (X i : MvPolynomial ι K) • (Algebra.leftMulMatrix b (b i)).map C
  have hA : ∀ i j, (A i j).IsHomogeneous 1 := fun i j => by
    simp only [A, Matrix.sum_apply]
    refine IsHomogeneous.sum _ _ _ fun l _ => ?_
    rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]
    exact isHomogeneous_C_mul_X _ _
  refine ⟨A.det, ?_, fun x => ?_⟩
  · rw [Matrix.det_apply]
    refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : K →+* MvPolynomial ι K)]
    refine IsHomogeneous.C_mul ?_ _
    simpa using IsHomogeneous.prod Finset.univ (fun i => A (σ i) i) (fun _ => 1) fun i _ => hA _ _
  · rw [Algebra.norm_eq_matrix_det b, RingHom.map_det, map_sum]
    congr 1
    ext i j
    simp [Matrix.sum_apply]

/-- **Norms of finite extensions of the function field of a curve are surjective.** -/
theorem norm_surjective (k : Type*) {K E : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [CurveField.IsCurveField k K] [Field E] [Algebra K E] [FiniteDimensional K E] :
    Function.Surjective (Algebra.norm K : E → K) := fun c => by
  let b := finBasis K E
  obtain ⟨N, hN, hNx⟩ := exists_isHomogeneous_norm b
  rw [Fintype.card_fin] at hN
  have hn : 0 < finrank K E := finrank_pos
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_eval_eq_zero k
    (F := rename some N - C c * X none ^ finrank K E) hn
    ((hN.rename_isHomogeneous).sub (isHomogeneous_C_mul_X_pow _ _ _)) (by simp)
  rw [map_sub, eval_rename, hNx, map_mul, eval_C, map_pow, eval_X, sub_eq_zero] at hx0
  set z := ∑ i, (x ∘ some) i • b i
  have hx1 : x none ≠ 0 := fun h => hx <| funext fun i => by
    rw [h, zero_pow hn.ne', mul_zero, Algebra.norm_eq_zero_iff] at hx0
    rcases i with _ | i
    exacts [h, Fintype.linearIndependent_iff.1 b.linearIndependent _ hx0 i]
  refine ⟨algebraMap K E (x none)⁻¹ * z, ?_⟩
  rw [map_mul, hx0, Algebra.norm_algebraMap, inv_pow, mul_comm, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hx1), mul_one]

end CurveTorsor
