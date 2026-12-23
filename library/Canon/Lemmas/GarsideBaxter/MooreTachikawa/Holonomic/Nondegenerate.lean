/-
Holonomic Poisson algebras are symplectic at their smooth points.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Variety
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Basic
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.OrbitTangent
import Canon.Lemmas.Unicity.Density
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization

/-!
# Holonomic algebras are symplectic at smooth points

At a smooth point choose parameters `t₁, …, t_d`; their differentials span the cotangent spaces
nearby.  On a closed subvariety through the point of dimension at least `k` there are `k`
independent tangent vectors at the generic point, all Hamiltonian, so the matrix `({tᵢ, tⱼ})` has
kernel of dimension at most `d - k` there.  As it is alternating its determinant can vanish on
no divisor through the point.

## Main results

* `GarsideBaxter.MooreTachikawa.IsHolonomic.isHolomorphicSymplecticVariety`: a reduced holonomic
  algebra of finite type is a holomorphic symplectic variety.
-/

noncomputable section

open Matrix

namespace GarsideBaxter.MooreTachikawa

/-- An alternating matrix of odd size is singular. -/
theorem det_eq_zero_of_transpose_eq_neg {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι K) (hM : Mᵀ = -M) (hn : Odd (Fintype.card ι)) : M.det = 0 := by
  have h := M.det_transpose
  rw [hM, det_neg, hn.neg_one_pow, neg_one_mul] at h
  linear_combination (-1 / 2 : K) * h

/-- A singular alternating matrix of even size has two independent vectors in its kernel. -/
theorem exists_kernel_pair {K : Type*} [Field K] [CharZero K] {d : ℕ} (hd : Even d)
    (M : Matrix (Fin d) (Fin d) K) (hM : Mᵀ = -M) (h : M.det = 0) :
    ∃ u : Fin 2 → Fin d → K, LinearIndependent K u ∧ ∀ a, u a ᵥ* M = 0 := by
  classical
  obtain ⟨c, hc, hcM⟩ := exists_vecMul_eq_zero_iff.mpr h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  rw [Pi.zero_apply] at hi
  obtain ⟨e, he⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := i.2; omega⟩
  subst he
  let M' := M.submatrix i.succAbove i.succAbove
  have hodd : Odd (Fintype.card (Fin e)) := by
    rw [Fintype.card_fin]
    exact Nat.even_add_one.mp hd |> Nat.not_even_iff_odd.mp
  obtain ⟨w, hw, hwM⟩ := exists_vecMul_eq_zero_iff.mpr
    (det_eq_zero_of_transpose_eq_neg M' (by rw [transpose_submatrix, hM]; rfl) hodd)
  let u : Fin (e + 1) → K := i.insertNth 0 w
  have hu : ∀ j, (u ᵥ* M) j = ∑ k, w k * M (i.succAbove k) j := fun j ↦ by
    simp [u, vecMul, dotProduct, Fin.sum_univ_succAbove _ i]
  have hrow : ∀ k, (u ᵥ* M) (i.succAbove k) = 0 := fun k ↦
    (hu _).trans (congrFun hwM k)
  have huM : u ᵥ* M = 0 := by
    have hMc : M *ᵥ c = 0 := by
      rw [← vecMul_transpose, hM, vecMul_neg, hcM, neg_zero]
    have : (u ᵥ* M) ⬝ᵥ c = 0 := by rw [← dotProduct_mulVec, hMc, dotProduct_zero]
    simp [dotProduct, Fin.sum_univ_succAbove _ i, hrow] at this
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · exact this.resolve_right hi
    · exact hrow k
  refine ⟨![c, u], ?_, fun a ↦ by fin_cases a <;> simpa⟩
  refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
  have hs : s = 0 := by simpa [u, hi] using congrFun hst i
  subst hs
  refine ⟨rfl, ?_⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
  rw [Pi.zero_apply] at hk
  simpa [u, hk] using congrFun hst (i.succAbove k)

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- Near a point at which `t` generates the maximal ideal, a tangent vector is determined by its
values at `t`. -/
theorem exists_forall_tangent_eq_zero [Algebra.FiniteType ℂ A] {d : ℕ} (t : Fin d → A)
    (χ : A →ₐ[ℂ] ℂ)
    (ht : ∀ a, χ a = 0 → ∃ s, χ s ≠ 0 ∧ s * a ∈ Ideal.span (Set.range t)) (htm : ∀ j, χ (t j) = 0) :
    ∃ r, χ r ≠ 0 ∧ ∀ (K : Type) [Field K] [Algebra ℂ K] (φ : A →ₐ[ℂ] K) (δ : A →ₗ[ℂ] K),
      IsTangentAt φ δ → φ r ≠ 0 → (∀ j, δ (t j) = 0) → δ = 0 := by
  let D := KaehlerDifferential.D ℂ A
  let N := Submodule.span A (Set.range fun j ↦ D (t j))
  let Q := Ω[A⁄ℂ] ⧸ N
  have htop : (⊤ : Submodule A Q) ≤ RingHom.ker χ • ⊤ := by
    have hgen : Submodule.span A (Set.range fun a ↦ N.mkQ (D a)) = ⊤ := by
      rw [show (fun a ↦ N.mkQ (D a)) = N.mkQ ∘ D from rfl, Set.range_comp, ← Submodule.map_span,
        KaehlerDifferential.span_range_derivation, Submodule.map_top, Submodule.range_mkQ]
    rw [← hgen, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [hgen, SetLike.mem_coe]
    let b := a - algebraMap ℂ A (χ a)
    have hb : χ b = 0 := by simp [b]
    have hDb : D a = D b := by simp [b]
    show N.mkQ (D a) ∈ _
    obtain ⟨s, hs, hsb⟩ := ht b hb
    have hI : ∀ (x : A) (y : Q), χ x = 0 → x • y ∈ RingHom.ker χ • (⊤ : Submodule A Q) :=
      fun x y hx ↦ Submodule.smul_mem_smul hx trivial
    have hspan : N.mkQ (D (s * b)) ∈ RingHom.ker χ • (⊤ : Submodule A Q) := by
      obtain ⟨g, hg⟩ := Submodule.mem_span_range_iff_exists_fun A |>.mp hsb
      rw [← hg, map_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [smul_eq_mul, D.leibniz, map_add, map_smul, map_smul]
      refine add_mem ?_ (hI _ _ (htm j))
      have : N.mkQ (D (t j)) = 0 :=
        (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.subset_span ⟨j, rfl⟩)
      rw [this, smul_zero]
      exact zero_mem _
    rw [D.leibniz, map_add, map_smul, map_smul] at hspan
    have h1 : s • N.mkQ (D b) ∈ RingHom.ker χ • (⊤ : Submodule A Q) :=
      (add_mem_cancel_right (hI _ _ hb)).mp hspan
    have h2 : (algebraMap ℂ A (χ s)) • N.mkQ (D b) ∈ RingHom.ker χ • (⊤ : Submodule A Q) := by
      rw [show algebraMap ℂ A (χ s) = s - (s - algebraMap ℂ A (χ s)) by ring, sub_smul]
      exact sub_mem h1 (hI _ _ (by simp))
    have h3 := Submodule.smul_mem _ (algebraMap ℂ A (χ s)⁻¹) h2
    rwa [smul_smul, ← map_mul, inv_mul_cancel₀ hs, map_one, one_smul, ← hDb] at h3
  obtain ⟨r, hr, hrQ⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ ⊤
    Module.Finite.fg_top htop
  refine ⟨r, fun h0 ↦ ?_, fun K _ _ φ δ hδ hφr hδt ↦ LinearMap.ext fun a ↦ ?_⟩
  · rw [RingHom.mem_ker, map_sub, map_one, h0] at hr
    exact one_ne_zero (by linear_combination -hr)
  let _ : Algebra A K := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ A K := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  let δ' : Derivation ℂ A K := Derivation.mk' δ fun x y ↦ by
    simp only [Algebra.smul_def]
    rw [hδ x y]
    show _ = φ x * δ y + φ y * δ x
    ring
  have hN : N ≤ LinearMap.ker δ'.liftKaehlerDifferential := Submodule.span_le.mpr <| by
    rintro _ ⟨j, rfl⟩
    exact (δ'.liftKaehlerDifferential_comp_D _).trans (hδt j)
  have hra : r • D a ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero N, Submodule.Quotient.mk_smul]
    exact hrQ _ trivial
  have h := hN hra
  rw [LinearMap.mem_ker, map_smul, Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def]
    at h
  exact (mul_eq_zero.mp h).resolve_left hφr

/-- At the generic point of a closed subvariety with a chain of `k` steps of primes below there
are `k` independent tangent vectors. -/
theorem exists_independent_tangents [Algebra.FiniteType ℂ A] (c : LTSeries (PrimeSpectrum A)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (_ : IsAlgClosed K) (φ : A →ₐ[ℂ] K)
      (δ : Fin c.length → A →ₗ[ℂ] K), RingHom.ker φ = c.head.asIdeal ∧
        (∀ l, IsTangentAt φ (δ l) ∧ ∀ a, φ a = 0 → δ l a = 0) ∧ LinearIndependent K δ := by
  classical
  let Q := c.head.asIdeal
  let B := A ⧸ Q
  have : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ Q) Ideal.Quotient.mk_surjective
  obtain ⟨s, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg ℂ B
  -- the chain gives `c.length ≤ s`
  have hQ : ∀ i, Q ≤ (c i).asIdeal := fun i ↦ c.monotone (Fin.zero_le i)
  have hs : c.length ≤ s := by
    algebraize [g.toRingHom]
    let f : Fin (c.length + 1) → PrimeSpectrum (MvPolynomial (Fin s) ℂ) := fun i ↦
      ⟨((c i).asIdeal.map (Ideal.Quotient.mk Q)).comap (algebraMap (MvPolynomial (Fin s) ℂ) B),
        have := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk Q)
          Ideal.Quotient.mk_surjective (I := (c i).asIdeal) (by simpa using hQ i)
        inferInstance⟩
    have hf : StrictMono f := fun i j hij ↦ by
      have := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk Q)
        Ideal.Quotient.mk_surjective (I := (c i).asIdeal) (by simpa using hQ i)
      refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (Ideal.IsIntegral.comap_lt_comap
        (lt_of_le_not_ge (Ideal.map_mono (c.monotone hij.le)) fun hle ↦ ?_))
      have := Ideal.comap_mono (f := Ideal.Quotient.mk Q) hle
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at this
      simp only [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr (hQ _)] at this
      exact (c.strictMono hij).not_ge this
    have := Order.LTSeries.length_le_krullDim (LTSeries.mk c.length f hf)
    rw [← ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, Nat.card_fin, zero_add] at this
    exact_mod_cast this
  let E := FractionRing B
  let K := AlgebraicClosure E
  let P := MvPolynomial (Fin s) ℂ
  let ι : P →ₐ[ℂ] E := (IsScalarTower.toAlgHom ℂ B E).comp g
  let _ : Algebra P E := ι.toRingHom.toAlgebra
  have : IsScalarTower ℂ P E := IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  have hι : Function.Injective (algebraMap P E) :=
    (IsFractionRing.injective B E).comp hg
  let P₀ := FractionRing P
  have : FaithfulSMul P E := (faithfulSMul_iff_algebraMap_injective P E).mpr hι
  let _ : Algebra P₀ E := FractionRing.liftAlgebra P E
  have : IsScalarTower P P₀ E := FractionRing.isScalarTower_liftAlgebra P E
  have : IsScalarTower ℂ P₀ E := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply ℂ P P₀, ← IsScalarTower.algebraMap_apply P P₀ E,
      ← IsScalarTower.algebraMap_apply ℂ P E]
  have : CharZero P₀ := charZero_of_injective_algebraMap (algebraMap ℂ P₀).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  have : Algebra.EssFiniteType B E := Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors B)
  have : Algebra.EssFiniteType ℂ E := Algebra.EssFiniteType.comp ℂ B E
  have : Algebra.EssFiniteType P₀ E := Algebra.EssFiniteType.of_comp ℂ P₀ E
  have : Algebra.FormallySmooth P P₀ := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallySmooth P E := Algebra.FormallySmooth.comp P P₀ E
  have : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  have hD : ∀ l : Fin s, ∃ D : Derivation ℂ K K,
      ∀ p, D (algebraMap E K (algebraMap P E p)) =
        algebraMap E K (algebraMap P E (MvPolynomial.pderiv l p)) := fun l ↦ by
    obtain ⟨D₁, hD₁⟩ := exists_derivation_extend
      ((Algebra.linearMap P E).compDer (MvPolynomial.pderiv l))
    obtain ⟨D₂, hD₂⟩ := exists_derivation_extend ((Algebra.linearMap E K).compDer D₁)
    exact ⟨D₂, fun p ↦ (hD₂ _).trans (congrArg (algebraMap E K) (hD₁ p))⟩
  choose D hD using hD
  let φ : A →ₐ[ℂ] K :=
    ((IsScalarTower.toAlgHom ℂ E K).comp (IsScalarTower.toAlgHom ℂ B E)).comp
      (Ideal.Quotient.mkₐ ℂ Q)
  refine ⟨K, inferInstance, inferInstance, inferInstance, φ,
    fun l ↦ (D (l.castLE hs)).toLinearMap ∘ₗ φ.toLinearMap, ?_, fun l ↦ ⟨fun a b ↦ ?_, ?_⟩, ?_⟩
  · ext a
    simp [φ, RingHom.mem_ker, Q]
    exact Ideal.Quotient.eq_zero_iff_mem
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, Derivation.coeFn_coe,
      Derivation.leibniz, smul_eq_mul]
    ring
  · intro a ha
    simp [ha]
  · refine linearIndependent_iff'.mpr fun S w hw l hl ↦ ?_
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g (MvPolynomial.X (l.castLE hs)))
    have hφa : φ a = algebraMap E K (algebraMap P E (MvPolynomial.X (l.castLE hs))) := by
      simp [φ, RingHom.algebraMap_toAlgebra, ι]
      exact ha
    have h := LinearMap.congr_fun hw a
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, Derivation.coeFn_coe, hφa, hD, smul_eq_mul] at h
    rw [Finset.sum_eq_single_of_mem l hl fun j _ hj ↦ by
      rw [MvPolynomial.pderiv_X_of_ne fun e ↦ hj (Fin.castLE_injective hs e.symm)]; simp] at h
    simpa using h

variable {P : PoissonAlgebra ℂ A}

/-- At a point where `t` determines the tangent vectors the kernel of `({tᵢ, tⱼ})` is no larger
than the codimension of the span of independent tangent vectors killing the functions that
vanish at the point. -/
theorem IsHolonomic.add_card_kernel_le (hP : IsHolonomic P) {K : Type} [Field K] [Algebra ℂ K]
    [IsAlgClosed K] {φ : A →ₐ[ℂ] K} {d k p : ℕ} (t : Fin d → A)
    (hdet : ∀ δ, IsTangentAt φ δ → (∀ j, δ (t j) = 0) → δ = 0) (δ : Fin k → A →ₗ[ℂ] K)
    (hδ : ∀ l, IsTangentAt φ (δ l) ∧ ∀ a, φ a = 0 → δ l a = 0) (hind : LinearIndependent K δ)
    (u : Fin p → Fin d → K) (hu : LinearIndependent K u)
    (huM : ∀ a, u a ᵥ* Matrix.of (fun i j ↦ φ (P.bracket (t i) (t j))) = 0) : k + p ≤ d := by
  let W : Matrix (Fin k) (Fin d) K := Matrix.of fun l j ↦ δ l (t j)
  have hW : LinearIndependent K W.row := Fintype.linearIndependent_iff.mpr fun w hw ↦ by
    refine Fintype.linearIndependent_iff.mp hind w (hdet _ ?_ fun j ↦ ?_)
    · intro a b
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [(hδ l).1 a b]; ring
    · simpa [W] using congrFun hw j
  have hker : Submodule.span K (Set.range u) ≤ LinearMap.ker W.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    have hz : ∀ h, ∑ i, u a i * φ (P.bracket h (t i)) = 0 := by
      let v : A →ₗ[ℂ] K := ∑ i, u a i • (φ.toLinearMap ∘ₗ P.bracket (t i))
      have hv : v = 0 := hdet v (fun x y ↦ by
        simp only [v, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          AlgHom.toLinearMap_apply, P.leibniz, map_add, map_mul, smul_eq_mul, Finset.mul_sum,
          Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring) fun j ↦ by
          simpa [v, vecMul, dotProduct] using congrFun (huM a) j
      intro h
      have := LinearMap.congr_fun hv h
      simp only [v, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, smul_eq_mul, LinearMap.zero_apply] at this
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) this
      rw [P.bracket_swap (t i) h, map_neg, mul_neg]
    refine LinearMap.mem_ker.mpr (funext fun l ↦ ?_)
    refine Eq.trans ?_ (hP.sum_mul_eq_zero (hδ l).1 (hδ l).2 hz)
    simp [W, mulVec, dotProduct, mul_comm]
  have h1 := Submodule.finrank_mono hker
  rw [finrank_span_eq_card hu, Fintype.card_fin] at h1
  have h2 := W.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Matrix.rank,
    hW.rank_matrix, Fintype.card_fin] at h2
  omega

/-- A reduced holonomic algebra of finite type is a holomorphic symplectic variety. -/
theorem IsHolonomic.isHolomorphicSymplecticVariety [Algebra.FiniteType ℂ A] [IsReduced A]
    (hP : IsHolonomic P) : P.IsHolomorphicSymplecticVariety := by
  classical
  refine ⟨inferInstance, inferInstance, fun m hm hreg ↦ ?_⟩
  let R := Localization.AtPrime m
  obtain ⟨χ, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  -- parameters
  obtain ⟨gen, hcard, hgen⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (p := IsLocalRing.maximalIdeal R) (IsNoetherian.noetherian _)
  set d := (IsLocalRing.maximalIdeal R).spanFinrank
  let e := gen.equivFinOfCardEq hcard
  choose t₀ ht₀ using fun j : Fin d ↦
    IsLocalization.surj (RingHom.ker χ).primeCompl ((e.symm j : R))
  let t : Fin d → A := fun j ↦ (t₀ j).1
  have hmem : ∀ a, algebraMap A R a ∈ IsLocalRing.maximalIdeal R ↔ χ a = 0 := fun a ↦ by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff R (RingHom.ker χ) a, RingHom.mem_ker]
  have htm : ∀ j, χ (t j) = 0 := fun j ↦ by
    rw [← hmem, ← ht₀ j]
    exact Ideal.mul_mem_right _ _ (hgen ▸ Submodule.subset_span (e.symm j).2)
  have ht : ∀ a, χ a = 0 → ∃ s, χ s ≠ 0 ∧ s * a ∈ Ideal.span (Set.range t) := fun a ha ↦ by
    have hle : IsLocalRing.maximalIdeal R ≤ (Ideal.span (Set.range t)).map (algebraMap A R) := by
      rw [← hgen, Submodule.span_le]
      intro x hx
      have hu := IsLocalization.map_units R (t₀ (e ⟨x, hx⟩)).2
      refine (Ideal.unit_mul_mem_iff_mem _ hu).mp ?_
      have key := ht₀ (e ⟨x, hx⟩)
      rw [Equiv.symm_apply_apply] at key
      rw [mul_comm, key]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)
    obtain ⟨s, hs, hsa⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (RingHom.ker χ).primeCompl R _ a).mp (hle ((hmem a).mpr ha))
    exact ⟨s, hs, hsa⟩
  obtain ⟨r, hr, hdetermine⟩ := exists_forall_tangent_eq_zero t χ ht htm
  have hskew : ∀ (K : Type) [Field K] [Algebra ℂ K] (φ : A →ₐ[ℂ] K),
      (Matrix.of fun i j ↦ φ (P.bracket (t i) (t j)))ᵀ =
        -Matrix.of fun i j ↦ φ (P.bracket (t i) (t j)) := fun K _ _ φ ↦ by
    ext i j
    simp only [transpose_apply, of_apply, Matrix.neg_apply, P.bracket_swap (t j) (t i), map_neg]
  -- a chain of length `k` below `χ` bounds the kernel at its bottom
  have bound : ∀ (c : LTSeries (PrimeSpectrum A)), (∀ i, (c i).asIdeal ≤ RingHom.ker χ) →
      ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (φ : A →ₐ[ℂ] K),
        RingHom.ker φ = c.head.asIdeal ∧ ∀ (p : ℕ) (u : Fin p → Fin d → K),
          LinearIndependent K u →
            (∀ a, u a ᵥ* Matrix.of (fun i j ↦ φ (P.bracket (t i) (t j))) = 0) →
              c.length + p ≤ d := fun c hc ↦ by
    obtain ⟨K, _, _, _, φ, δ, hφ, hδ, hind⟩ := exists_independent_tangents c
    refine ⟨K, inferInstance, inferInstance, φ, hφ, fun p u hu huM ↦ ?_⟩
    exact hP.add_card_kernel_le t (fun v hv ↦ hdetermine K φ v hv fun h ↦
      hr (hc 0 (hφ.le h))) δ hδ hind u hu huM
  let M : Matrix (Fin d) (Fin d) A := Matrix.of fun i j ↦ P.bracket (t i) (t j)
  have hdetMap : ∀ (K : Type) [Field K] [Algebra ℂ K] (φ : A →ₐ[ℂ] K),
      φ M.det = (Matrix.of fun i j ↦ φ (P.bracket (t i) (t j))).det := fun K _ _ φ ↦
    φ.toRingHom.map_det M
  have hdim : ringKrullDim R = d := IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  have hunit : χ M.det ≠ 0 := by
    intro h0
    have hlift : ∀ {S : Type} [CommRing S] (f : R →+* S), Function.Surjective f →
        ∀ l : LTSeries (PrimeSpectrum S), ∃ c : LTSeries (PrimeSpectrum A),
          c.length = l.length ∧ (∀ i, (c i).asIdeal ≤ RingHom.ker χ) ∧
            (RingHom.ker f).comap (algebraMap A R) ≤ c.head.asIdeal := by
      intro S _ f hf l
      let F : PrimeSpectrum S → PrimeSpectrum A := fun x ↦
        PrimeSpectrum.comap (algebraMap A R) (PrimeSpectrum.comap f x)
      have hF : StrictMono F := Monotone.strictMono_of_injective
        (fun x y hxy ↦ Ideal.comap_mono (Ideal.comap_mono hxy))
        ((PrimeSpectrum.localization_comap_injective R (RingHom.ker χ).primeCompl).comp
          (PrimeSpectrum.comap_injective_of_surjective f hf))
      refine ⟨l.map F hF, rfl, fun i a ha ↦ ?_, Ideal.comap_mono (Ideal.comap_mono bot_le)⟩
      exact (hmem a).mp (IsLocalRing.le_maximalIdeal
        (PrimeSpectrum.comap f (l i)).isPrime.ne_top ha)
    -- on a component
    obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp hdim.ge
    obtain ⟨c, hcl, hc, -⟩ := hlift (RingHom.id R) Function.surjective_id l
    obtain ⟨K, _, _, φ, -, hb⟩ := bound c hc
    have hne : (Matrix.of fun i j ↦ φ (P.bracket (t i) (t j))).det ≠ 0 := fun h ↦ by
      obtain ⟨v, hv, hvM⟩ := exists_vecMul_eq_zero_iff.mpr h
      have := hb 1 (fun _ ↦ v) (linearIndependent_unique_iff.mpr hv) fun _ ↦ hvM
      omega
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
    have heven : Even d := by
      by_contra h
      exact hne (det_eq_zero_of_transpose_eq_neg _ (hskew K φ)
        (by rw [Fintype.card_fin]; exact Nat.not_even_iff_odd.mp h))
    -- on the divisor of the determinant
    let x := algebraMap A R M.det
    have hdim' : (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by
      rw [← hdim]
      have := ringKrullDim_le_ringKrullDim_quotient_add_card ({x} : Finset R)
        (by simpa [IsLocalRing.ringJacobson_eq_maximalIdeal, x] using (hmem _).mpr h0)
      rw [Finset.coe_singleton, Finset.card_singleton, Nat.cast_one] at this
      exact this
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have : IsEmpty (Fin d) := hd0 ▸ Fin.isEmpty'
      simp [Matrix.det_isEmpty] at h0
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hdim'' : (d' : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {x}) := by
      rw [hd'] at hdim'
      generalize ringKrullDim (R ⧸ Ideal.span {x}) = q at hdim' ⊢
      induction q with
      | bot => simp at hdim'
      | coe q =>
        induction q using WithTop.recTopCoe with
        | top => exact WithBot.coe_le_coe.mpr le_top
        | coe n =>
          have h : ((d' + 1 : ℕ) : WithBot ℕ∞) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
            rw [Nat.cast_add n, Nat.cast_one]
            exact hdim'
          exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr
            (Nat.le_of_succ_le_succ (Nat.cast_le.mp h)))
    obtain ⟨l', hl'⟩ := Order.le_krullDim_iff.mp hdim''
    obtain ⟨c', hcl', hc', hhead⟩ := hlift _ Ideal.Quotient.mk_surjective l'
    obtain ⟨K', _, _, φ', hφ', hb'⟩ := bound c' hc'
    have : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℂ K').injective
    have hdet0 : φ' M.det = 0 := hφ'.ge (hhead (by
      simp [Ideal.mk_ker, x]))
    obtain ⟨u, hu, huM⟩ :=
      exists_kernel_pair heven _ (hskew K' φ') ((hdetMap K' φ').symm.trans hdet0)
    have := hb' 2 u hu huM
    omega
  -- linear algebra at the point
  intro a ha hab
  obtain ⟨s, hs, hsa⟩ := ht a ha
  obtain ⟨g, hg⟩ := Submodule.mem_span_range_iff_exists_fun A |>.mp hsa
  have hprod : ∀ u v, χ u = 0 → χ v = 0 → u * v ∈ RingHom.ker χ ^ 2 := fun u v hu hv ↦ by
    rw [pow_two]
    exact Ideal.mul_mem_mul hu hv
  have hdiff : ∀ u, χ (u - algebraMap ℂ A (χ u)) = 0 := fun u ↦ by simp
  have hlin : (algebraMap ℂ A (χ s)) * a - ∑ j, algebraMap ℂ A (χ (g j)) * t j ∈
      RingHom.ker χ ^ 2 := by
    have : (algebraMap ℂ A (χ s)) * a - ∑ j, algebraMap ℂ A (χ (g j)) * t j =
        ∑ j, (g j - algebraMap ℂ A (χ (g j))) * t j - (s - algebraMap ℂ A (χ s)) * a := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [show ∑ j, g j * t j = s * a from hg]
      ring
    rw [this]
    exact sub_mem (Ideal.sum_mem _ fun j _ ↦ hprod _ _ (hdiff _) (htm j))
      (hprod _ _ (hdiff _) ha)
  have hsq : ∀ z ∈ RingHom.ker χ ^ 2, ∀ b, χ (P.bracket b z) = 0 := fun z hz b ↦ by
    rw [pow_two] at hz
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      rw [RingHom.mem_ker] at hu hv
      simp [P.leibniz, hu, hv]
    | add u _ v _ hu hv => simp [hu, hv]
  have hzero : (fun j ↦ χ (g j)) = 0 := by
    refine (exists_vecMul_eq_zero_iff.not.mpr (hdetMap ℂ χ ▸ hunit)) |> fun h ↦ ?_
    push Not at h
    by_contra hne
    refine h _ hne (funext fun i ↦ ?_)
    have hb : χ (P.bracket (t i) a) = 0 := by
      rw [P.bracket_swap, map_neg, RingHom.mem_ker.mp (hab (t i)), neg_zero]
    have := hsq _ hlin (t i)
    simp only [map_sub, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul, hb, mul_zero,
      zero_sub, neg_eq_zero] at this
    simp only [vecMul, dotProduct, of_apply, Pi.zero_apply]
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) this
    rw [P.bracket_swap (t i) (t j), map_neg, mul_neg]
  have hsa' : algebraMap ℂ A (χ s) * a ∈ RingHom.ker χ ^ 2 := by
    simpa [congrFun hzero] using hlin
  have := Ideal.mul_mem_left _ (algebraMap ℂ A (χ s)⁻¹) hsa'
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul] at this

end GarsideBaxter.MooreTachikawa
