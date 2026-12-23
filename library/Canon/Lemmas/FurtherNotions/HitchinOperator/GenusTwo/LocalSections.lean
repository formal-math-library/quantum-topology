/-
Operators on the local holomorphic sections over the moduli space of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.Operator.CoordinateOperator
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Global
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Order
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Operator
import Canon.Lemmas.FurtherNotions.HitchinOperator.AffineChart

/-!
# Operators on local holomorphic sections in genus two

On the moduli space for `(2, 2, 0)` every local holomorphic section of a power of the prequantum
line bundle agrees at a point with a global one up to second order.  So an operator with symbol zero
in degree two that kills the global holomorphic sections kills the local ones.

## Main results

* `FurtherNotions.HitchinOperator.exists_verlindeFibre_add_sum_sq`: the sections.
* `FurtherNotions.HitchinOperator.solves_locally_moduliOperator`: the operators of Hitchin's formula.
-/

open FurtherTheory.Faithful FlatConnection Filter QuantumRep.SUn Disproofs Topology
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

section Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {J : M → E → E}
  {m : M} [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- A function that is holomorphic near a point is an affine function of holomorphic coordinates
there, up to squares of functions that vanish at the point. -/
theorem exists_eq_affine_add_sum_sq {r : ℕ} {z : OpenPartialHomeomorph M (Fin r → ℂ)}
    (hz : IsHolomorphicChart I J z) (hm : m ∈ z.source) {f : M → ℂ}
    (hf : ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J f x) :
    ∃ (a : Fin r → ℂ) (b : ℂ) (g h : Fin r → M → ℂ), (∀ i, g i ∈ vanishingFunctions I J m) ∧
      (∀ i, h i ∈ vanishingFunctions I J m) ∧
        ∀ᶠ x in 𝓝 m, f x = b + ∑ i, a i * z x i + ∑ i, (g i x ^ 2 - h i x ^ 2) := by
  obtain ⟨G, hG, -, hev⟩ := exists_eq_add_apply_sub (hz.analyticAt hm hf)
  let e : Fin r → Fin r → ℂ := fun i j => if i = j then 1 else 0
  choose g hg hgz using fun i => exists_mem_vanishingFunctions (f := fun x => z x i - z m i)
    ((hz.eventually hm i).mono fun x hx => hx.sub (.const _)) (sub_self _)
  choose h hh hhz using fun i => exists_mem_vanishingFunctions
    (f := fun x => G (z x) (e i) - G (z m) (e i))
    ((hz.eventually_comp hm (F := fun c => G c (e i))
      (((ContinuousLinearMap.apply ℂ ℂ (e i)).analyticAt _).comp hG)).mono
        fun x hx => hx.sub (.const _)) (sub_self _)
  refine ⟨fun i => G (z m) (e i), f m - ∑ i, G (z m) (e i) * z m i,
    fun i => (1 / 2 : ℂ) • (g i + h i), fun i => (1 / 2 : ℂ) • (g i - h i),
    fun i => Submodule.smul_mem _ _ (add_mem (hg i) (hh i)),
    fun i => Submodule.smul_mem _ _ (sub_mem (hg i) (hh i)), ?_⟩
  filter_upwards [(z.continuousAt hm).eventually hev, z.open_source.mem_nhds hm,
    eventually_all.2 hgz, eventually_all.2 hhz] with x h1 h2 h3 h4
  have h5 := LinearMap.pi_apply_eq_sum_univ (G (z x)).toLinearMap (z x - z m)
  have h6 : ∀ i, ((1 / 2 : ℂ) • (g i + h i)) x ^ 2 - ((1 / 2 : ℂ) • (g i - h i)) x ^ 2 =
      g i x * h i x := fun i => by
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [z.left_inv h2, z.left_inv hm] at h1
  rw [h1]
  refine (congrArg (f m + ·) h5).trans ?_
  simp only [h6, h3, h4, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_comm (G (z m) _)]
  change _ + (∑ i, _ * G (z x) (e i) - ∑ i, _ * G (z x) (e i)) = _
  ring

end Function

variable {Q : QuantumModuli 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {k : ℕ+} {s : IrrTotal Q → ℂ} {p : IrrTotal Q}

/-- **Local holomorphic sections** agree with global ones up to sections that vanish to second
order. -/
theorem exists_verlindeFibre_add_sum_sq (hs : s ∈ Q.smoothSections k)
    (hsp : ∀ᶠ q in 𝓝 p, Q.IsHolomorphicAt h hh k s q) : letI := Q.charted
    ∃ t ∈ Q.verlindeFibre k h hh, ∃ e ∈ Q.smoothSections k, ∃ f f' : Fin 3 →
      irreducibleModuli 2 2 0 → ℂ, (∀ i, ContMDiff (𝓡 (moduliDim 2 2)) 𝓘(ℝ, ℂ) ∞ (f i) ∧
        f i (Q.projIrr p) = 0 ∧ ContMDiff (𝓡 (moduliDim 2 2)) 𝓘(ℝ, ℂ) ∞ (f' i) ∧
          f' i (Q.projIrr p) = 0) ∧ ∀ᶠ q in 𝓝 p,
            s q = t q + ∑ i, (f i (Q.projIrr q) ^ 2 - f' i (Q.projIrr q) ^ 2) * e q := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli 2 2 0) := t2Space_moduli
  have hπ : ContMDiff (𝓡 (moduliDim 2 2 + 1)) (𝓡 (moduliDim 2 2)) ∞ Q.projIrr := Q.contMDiff_proj
  obtain ⟨F⟩ := (hasProjectiveFrames_genusTwo Q).nonempty h hh
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (F.ne_zero p.1)
  obtain ⟨c, hc⟩ := exists_isAffineChart F j
  have hpc := (hc.mem_source_iff p).2 hj
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero k.ne_zero
  set e := F.evalHom (MvPolynomial.X j ^ (k : ℕ)) with he'
  have hek : e ∈ Q.verlindeFibre k h hh :=
    F.evalHom_mem_verlindeFibre (MvPolynomial.isHomogeneous_X_pow j (k : ℕ))
  have he : ∀ q, e q = F.toFun q.1 j ^ (k : ℕ) := fun q => by
    rw [he', F.evalHom_apply, map_pow, MvPolynomial.eval_X]
    rfl
  have hcx : ∀ᶠ x in 𝓝 (Q.projIrr p), x ∈ c.source := c.open_source.mem_nhds hpc
  have hne : ∀ᶠ q in (𝓝 (Q.projIrr p)).comap Q.projIrr, e q ≠ 0 :=
    (eventually_comap.2 (hcx.mono fun x hx q hq => hq ▸ hx)).mono fun q hq => by
      rw [he]
      exact pow_ne_zero _ ((hc.mem_source_iff q).1 hq)
  obtain ⟨φ, hφ, hφs⟩ := exists_coefficient hπ Q.surjective_mfderiv_proj (surjective_projIrr Q)
    hs.1 hek.1.1 (fun p q hpq => by
      obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 q.1).1 (congrArg Subtype.val hpq)
      rw [← hs.2 c p q hc, ← hek.1.2 c p q hc]
      ring) hne
  have hφh : ∀ᶠ x in 𝓝 (Q.projIrr p), IsHolomorphicFunctionAt (𝓡 (moduliDim 2 2))
      (Q.complexStructure h hh) φ x := by
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hsp
    filter_upwards [exists_projIrr_eq_mem_nhds Q hUo hpU, (eventually_comap.1 hφs).eventually_nhds,
      eventually_comap.1 hne] with x ⟨q, hq, hqx⟩ h1 h2
    subst hqx
    have h4 : s =ᶠ[𝓝 q] fun q => φ (Q.projIrr q) * e q :=
      (hπ.continuous.continuousAt.eventually h1).mono fun q hq => hq q rfl
    exact (isHolomorphicSectionAt_mul_iff Q.θ k ((hπ q).mdifferentiableAt (by simp))
      (Q.surjective_mfderiv_proj q) (hφ _) ((hek.1.1 q).mdifferentiableAt (by simp)) (h2 q rfl)
        (hek.2.1 q)).1 ((isHolomorphicSectionAt_congr h4).1 (hU q hq))
  obtain ⟨a, b, f, f', hf, hf', hev⟩ := exists_eq_affine_add_sum_sq hc.isHolomorphicChart hpc hφh
  refine ⟨F.evalHom (MvPolynomial.C b * MvPolynomial.X j ^ (k : ℕ) + ∑ i, MvPolynomial.C (a i) *
    (MvPolynomial.X (j.succAbove i) * MvPolynomial.X j ^ l)), F.evalHom_mem_verlindeFibre ?_, e,
    hek.1, f, f', fun i => ⟨(hf i).1, (hf i).2.2, (hf' i).1, (hf' i).2.2⟩, ?_⟩
  · refine ((MvPolynomial.isHomogeneous_X_pow j (k : ℕ)).C_mul b).add
      (.sum _ _ _ fun i _ => .C_mul ?_ (a i))
    rw [show (k : ℕ) = 1 + l by omega]
    exact (MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X_pow j l)
  · filter_upwards [hπ.continuous.continuousAt.eventually hev, hπ.continuous.continuousAt.eventually
      (eventually_comap.1 hφs), hπ.continuous.continuousAt.eventually hcx] with q h1 h2 h3
    have h4 := (hc.mem_source_iff q).1 h3
    have h5 : F.restrict q = F.toFun q.1 := rfl
    have h6 : ∀ i, c (Q.projIrr q) i * F.toFun q.1 j = F.toFun q.1 (j.succAbove i) := fun i => by
      rw [hc.apply_projIrr, div_mul_cancel₀ _ h4]
    rw [h2 q rfl, h1, F.evalHom_apply, h5, he, ← Finset.sum_mul, add_mul]
    simp only [map_add, map_mul, map_sum, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, ← h6,
      hl, Nat.succ_eq_add_one, pow_succ', add_mul, Finset.sum_mul]
    ring_nf

/-- **An operator with symbol zero in degree two** that kills the holomorphic sections at a point
kills there the sections that are holomorphic near the point. -/
theorem apply_eq_zero_of_eventually_isHolomorphicAt {D : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
    (hloc : IsLocalOperator (Q.smoothSections k) D)
    (hD : ∀ s ∈ Q.smoothSections k, ∀ f : irreducibleModuli 2 2 0 → ℝ, Q.IsSmoothFunction f →
      ∀ X : EuclideanSpace ℝ (Fin (moduliDim 2 2)), f (Q.projIrr p) = 0 →
        (∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) →
          D (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p = 0)
    (h0 : ∀ s ∈ Q.verlindeFibre k h hh, D s p = 0) (hs : s ∈ Q.smoothSections k)
    (hsp : ∀ᶠ q in 𝓝 p, Q.IsHolomorphicAt h hh k s q) : D s p = 0 := by
  obtain ⟨t, ht, e, he, f, f', hf, hev⟩ := exists_verlindeFibre_add_sum_sq hs hsp
  have hsq : ∀ {f : irreducibleModuli 2 2 0 → ℂ},
      (letI := Q.charted; ContMDiff (𝓡 (moduliDim 2 2)) 𝓘(ℝ, ℂ) ∞ f) →
        (fun q => f (Q.projIrr q) ^ 2 * e q) ∈ Q.smoothSections k := fun {f} hf => by
    have h1 := complex_mul_mem_smoothSections Q hf (complex_mul_mem_smoothSections Q hf he)
    simpa only [pow_two, mul_assoc] using h1
  have h1 : D (s - (t + ∑ i, ((fun q => f i (Q.projIrr q) ^ 2 * e q) -
      fun q => f' i (Q.projIrr q) ^ 2 * e q))) p = 0 := by
    refine hloc _ (sub_mem hs (add_mem ht.1 (sum_mem fun i _ => sub_mem (hsq (hf i).1)
      (hsq (hf i).2.2.1)))) p (hev.mono fun q hq => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, hq, sub_mul, sub_self]
  rw [map_sub, map_add, map_sum, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, h0 t ht, zero_add,
    sub_eq_zero] at h1
  rw [h1]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sub, Pi.sub_apply, apply_sq_mul_eq_zero hh (hD e he) (hf i).1 (hf i).2.1,
    apply_sq_mul_eq_zero hh (hD e he) (hf i).2.2.1 (hf i).2.2.2, sub_zero]

section Operator

variable {N : ℕ} {C : TeichmullerCoordinates 2 N} {ι : Type*} [Fintype ι]
  {H : ι → irreducibleModuli 2 2 0 → ℝ}
  {X Y : ι → irreducibleModuli 2 2 0 → EuclideanSpace ℝ (Fin (moduliDim 2 2))}
  {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim 2 2 + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
  (hJ : letI := Q.charted; ∀ i j,
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim 2 2))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli 2 2 0 => Q.dFunction (H j) q.2
        (Q.complexStructure (C.lift q.1) (C.isTeichmullerPoint_lift q.1) q.2 (Y i q.2)))
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli 2 2 0 → ℝ}
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli 2 2 0 → ℂ}
  {y : EuclideanSpace ℝ (Fin N)} {i : Fin N} {U : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
  (hU : IsCoordinateOperator Q C k y i U) {a : ℂ}
  (ha : ∀ s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y), ∀ p,
    moduliOperator Q C X Y W φ ψ k y i s p = U s p + a * s p)
include hF hJ hU ha

/-- **Hitchin's operator on local holomorphic sections.** Where it is on the global holomorphic
sections an operator with the properties of Hitchin's operator up to a number, it is so on the
local ones. -/
theorem moduliOperator_eq_of_eventually_isHolomorphicAt (hs : s ∈ Q.smoothSections k)
    (hsp : ∀ᶠ q in 𝓝 p, Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) k s q) :
    moduliOperator Q C X Y W φ ψ k y i s p = U s p + a * s p := by
  let := Q.charted
  let := Q.isManifold
  have hπ : ContMDiff (𝓡 (moduliDim 2 2 + 1)) (𝓡 (moduliDim 2 2)) ∞ Q.projIrr := Q.contMDiff_proj
  have hsym := hF.hasSecondOrderSymbol hπ (fun m v w => by
      show 2 * Real.pi * Q.form m v w = -(2 * Real.pi * Q.form m w v)
      rw [form_swap, mul_neg])
    (fun m => isLinearMap_complexStructure (Q := Q) (C.isTeichmullerPoint_lift y) m)
    (isLinearMap_coordVariation (differentiable_complexStructure hF hJ) y i)
    (contMDiff_moduliCoeff hF hJ y i) (S := Q.smoothSections k) (fun s hs => hs.1) (φ y) (ψ y i) k
    (Nat.gcd 2 (0 : ZMod 2).val)
  obtain ⟨D, hD⟩ : ∃ D : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ), ∀ s ∈ Q.smoothSections k, ∀ q,
      D s q = moduliOperator Q C X Y W φ ψ k y i s q - U s q - a * s q := by
    have hc := contMDiff_moduliCoeff hF hJ y i
    let f : Q.smoothSections k →ₗ[ℂ] (IrrTotal Q → ℂ) :=
      { toFun := fun s => moduliOperator Q C X Y W φ ψ k y i s.1
        map_add' := fun s s' => hF.hitchinOperator_add hc s.2.1 s'.2.1
        map_smul' := fun b s => hF.hitchinOperator_smul hc b s.2.1 }
    obtain ⟨L', hL'⟩ := f.exists_extend
    obtain ⟨L, hL⟩ := hU.exists_linearMap
    refine ⟨L' - L - a • LinearMap.id, fun s hs q => ?_⟩
    have h1 : L' s = moduliOperator Q C X Y W φ ψ k y i s := LinearMap.congr_fun hL' ⟨s, hs⟩
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply, h1,
      hL s hs, Pi.smul_apply, smul_eq_mul]
  have h1 := apply_eq_zero_of_eventually_isHolomorphicAt (D := D) (k := k)
    (fun s hs q hq => ?_) (fun s hs f hf Z h0 hZ => ?_) (fun s hs => ?_) hs hsp
  · rw [hD s hs] at h1
    linear_combination h1
  · rw [hD s hs, isLocalOperator_of_hasOrderAtMostTwo hU.symbol.1 s hs q hq, hq.self_of_nhds,
      mul_zero, sub_zero, sub_zero]
    exact isLocalOperator_of_hasOrderAtMostTwo hsym.1 s hs q hq
  · have h2 : (fun q => ((f (Q.projIrr q) ^ 2 : ℝ) : ℂ) * s q) ∈ Q.smoothSections k := by
      simpa only [pow_two] using ofReal_mul_mem_smoothSections (isSmoothFunction_mul hf hf) hs
    rw [hD _ h2, hU.symbol.2 s hs f hf p Z h0 hZ, h0]
    exact (congrArg₂ (· - ·) (sub_eq_zero.2 (hsym.2 s hs f hf p Z h0 hZ)) (by simp)).trans
      (sub_zero 0)
  · rw [hD s hs.1, ha s hs]
    ring

/-- Hitchin's operator solves the equation of the connection when it is so on the global holomorphic
sections. -/
theorem solves_locally_moduliOperator : HoldsWhereLocally (Q.smoothSections k)
    (Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) k) fun s p =>
      SatisfiesDeformationEquation (Q.dproj p)
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
        (coordVariation Q C y i (Q.projIrr p)) (Q.cov k s p)
        (Q.cov k (moduliOperator Q C X Y W φ ψ k y i s) p) := by
  intro s hs O hO hol p hp w w' w'' hw' hw''
  have h1 : moduliOperator Q C X Y W φ ψ k y i s =ᶠ[𝓝 p] U s + a • s := by
    filter_upwards [hO.mem_nhds hp] with q hq
    exact moduliOperator_eq_of_eventually_isHolomorphicAt hF hJ hU ha hs
      (eventually_of_mem (hO.mem_nhds hq) hol)
  have h2 : ∀ v, Q.cov k (moduliOperator Q C X Y W φ ψ k y i s) p v =
      Q.cov k (U s) p v + a * Q.cov k s p v := fun v => by
    rw [← Q.cov_smul k hs.1, ← Q.cov_add k (hU.mem_smoothSections s hs).1
      (Submodule.smul_mem _ a hs).1]
    exact covDeriv_congr Q.θ h1 k v
  have h3 := hU.solves_locally s hs O hO hol p hp w w' w'' hw' hw''
  have h4 : Q.cov k s p w' = Complex.I * Q.cov k s p w := hol p hp w w' hw'
  rw [h2, h2, h4]
  linear_combination h3

end Operator

end FurtherNotions.HitchinOperator

end
