import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Sections of a line bundle near a given one

A line bundle is given on a compact space by an algebra of functions, which need not separate
points, and by functions that change by a common factor of modulus one between points which the
algebra does not separate.  A section with simple zeros is approximated by sections of a given kind
that have the same zeros and the same derivatives there.

## Main results

* `FurtherProofs.MonopoleKnot.exists_section_near`
-/

open scoped ContDiff Topology
open Set

namespace FurtherProofs.MonopoleKnot

/-- **Stone-Weierstrass for algebras that do not separate points.**  A function is near functions of
an algebra if it is constant where all of them are. -/
theorem mem_closure_of_forall {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (A : Subalgebra ℝ C(X, ℝ)) {g : C(X, ℝ)} (hg : ∀ x y, (∀ f ∈ A, f x = f y) → g x = g y) :
    g ∈ closure (A : Set C(X, ℝ)) := by
  let F : C(X, A → ℝ) := ⟨fun x f => f.1 x, by fun_prop⟩
  let Φ : C(X, range F) := ⟨rangeFactorization F, F.continuous.rangeFactorization⟩
  have hΦ : Topology.IsQuotientMap Φ :=
    Φ.continuous.isClosedMap.isQuotientMap Φ.continuous rangeFactorization_surjective
  have : CompactSpace (range F) := isCompact_iff_compactSpace.1 (isCompact_range F.continuous)
  let g' : C(range F, ℝ) := hΦ.lift g fun x y h =>
    hg x y fun f hf => congrFun (congrArg Subtype.val h) ⟨f, hf⟩
  let B : Subalgebra ℝ C(range F, ℝ) := A.comap (ContinuousMap.compRightAlgHom ℝ ℝ Φ)
  have hB : B.SeparatesPoints := fun x y hxy => by
    obtain ⟨f, hf⟩ := Function.ne_iff.1 (Subtype.coe_injective.ne hxy)
    exact ⟨_, ⟨⟨fun x => x.1 f, (continuous_apply f).comp continuous_subtype_val⟩, f.2, rfl⟩, hf⟩
  have h1 := map_mem_closure (ContinuousMap.compRightAlgHom_continuous (R := ℝ) (A := ℝ) Φ)
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints B hB g') (t := A)
    fun _ h => h
  exact (hΦ.lift_comp g _) ▸ h1

section Sections

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {A : Subalgebra ℝ C(X, ℝ)}
  {N : Submodule ℂ C(X, ℂ)}

/-- The sections are near those of a submodule without common zeros. -/
theorem mem_closure_of_section
    (hNA : ∀ n ∈ N, ∀ f ∈ A, (⟨fun x => f x * n x, by fun_prop⟩ : C(X, ℂ)) ∈ N)
    (hN' : ∀ x, ∃ n ∈ N, n x ≠ 0) {t : C(X, ℂ)} (ht : ∀ x y, (∀ f ∈ A, f x = f y) →
      ∃ z : ℂ, ‖z‖ = 1 ∧ t y = z * t x ∧ ∀ n ∈ N, n y = z * n x) :
    t ∈ closure (N : Set C(X, ℂ)) := by
  -- multiples by functions on the base
  have h1 : ∀ n ∈ N, ∀ g : C(X, ℝ), (∀ x y, (∀ f ∈ A, f x = f y) → g x = g y) →
      (⟨fun x => g x * n x, by fun_prop⟩ : C(X, ℂ)) ∈ N.topologicalClosure := fun n hn g hg => by
    have h2 : g ∈ closure (A : Set C(X, ℝ)) := mem_closure_of_forall A hg
    have h3 : Continuous fun g : C(X, ℝ) => (⟨fun x => g x * n x, by fun_prop⟩ : C(X, ℂ)) :=
      (Complex.ofRealCLM.compLeftContinuous ℝ X).continuous.mul (continuous_const (y := n))
    exact map_mem_closure h3 h2 fun f hf => hNA n hn f hf
  have h2 : ∀ n ∈ N, ∀ g : C(X, ℂ), (∀ x y, (∀ f ∈ A, f x = f y) → g x = g y) →
      g * n ∈ N.topologicalClosure := fun n hn g hg => by
    have h3 := add_mem
      (h1 n hn ⟨fun x => (g x).re, by fun_prop⟩ fun x y h => congrArg Complex.re (hg x y h))
      (N.topologicalClosure.smul_mem Complex.I
        (h1 n hn ⟨fun x => (g x).im, by fun_prop⟩ fun x y h => congrArg Complex.im (hg x y h)))
    convert h3 using 1
    ext x
    change g x * n x = (g x).re * n x + Complex.I * ((g x).im * n x)
    nth_rewrite 1 [← Complex.re_add_im (g x)]
    ring
  choose n hn hn0 using hN'
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover (fun x => {y | n x y ≠ 0}) fun x =>
    (n x).continuous.continuousAt.eventually_ne (hn0 x)
  let P : C(X, ℂ) := ∑ x ∈ T, star (n x) * n x
  have hP : ∀ y, P y ≠ 0 := fun y h => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hT.ge (mem_univ y))
    have h3 : P y = ((∑ x ∈ T, Complex.normSq (n x y) : ℝ) : ℂ) := by
      simp [P, Complex.normSq_eq_conj_mul_self]
    rw [h3, Complex.ofReal_eq_zero] at h
    exact hy (Complex.normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).1 h x hx))
  let c : X → C(X, ℂ) := fun x =>
    ⟨fun y => t y * star (n x) y / P y, (t * star (n x)).continuous.div P.continuous hP⟩
  have hP' : ∀ y, P y = ∑ x ∈ T, star (n x y) * n x y := fun y => by simp [P]
  have h4 : t = ∑ x ∈ T, c x * n x := by
    ext y
    have h5 : ∀ x, (c x * n x) y = t y / P y * (star (n x y) * n x y) := fun x => by
      change t y * star (n x y) / P y * n x y = _
      ring
    rw [ContinuousMap.sum_apply, Finset.sum_congr rfl fun x _ => h5 x, ← Finset.mul_sum, ← hP',
      div_mul_cancel₀ _ (hP y)]
  rw [h4]
  refine N.topologicalClosure.sum_mem fun x _ => h2 _ (hn x) _ fun y y' h => ?_
  obtain ⟨z, hz, hzt, hzn⟩ := ht y y' h
  have hz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have h5 : ∀ a b : ℂ, star (z * a) * (z * b) = star a * b := fun a b => by
    rw [star_mul']
    linear_combination star a * b * hz
  have h6 : P y' = P y := by
    rw [hP', hP']
    exact Finset.sum_congr rfl fun x _ => by rw [hzn _ (hn x), h5]
  change t y * star (n x y) / P y = t y' * star (n x y') / P y'
  rw [h6, hzt, hzn _ (hn x), mul_comm (z * t y), h5, mul_comm]

end Sections

section Jets

variable {Z : Type*} {A : Subalgebra ℝ (Z → ℝ)} {ι : Type*} {D : ι → (Fin 2 → ℝ) → Z}
  (hAs : ∀ i, ∀ f ∈ A, ContDiff ℝ 2 fun v => f (D i v))
  (hAd : ∀ i, ∀ v ≠ 0, ∃ f ∈ A, fderiv ℝ (fun v => f (D i v)) 0 v ≠ 0)
include hAs hAd

/-- The differentials of the functions of the algebra are all linear forms. -/
private theorem exists_fderiv_eq (i : ι) (l : (Fin 2 → ℝ) →L[ℝ] ℝ) :
    ∃ f ∈ A, fderiv ℝ (fun v => f (D i v)) 0 = l := by
  have hd : ∀ f : A, DifferentiableAt ℝ (fun v => f.1 (D i v)) 0 := fun f =>
    ((hAs i f.1 f.2).differentiable (by simp)) 0
  let T : A →ₗ[ℝ] Module.Dual ℝ (Fin 2 → ℝ) :=
    { toFun := fun f => (fderiv ℝ (fun v => f.1 (D i v)) 0).toLinearMap
      map_add' := fun f g => congrArg _ (fderiv_fun_add (hd f) (hd g))
      map_smul' := fun a f => congrArg _ (fderiv_fun_const_smul (hd f) a) }
  have hT : LinearMap.range T = ⊤ := by
    have h1 : (LinearMap.range T).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
      by_contra h0
      obtain ⟨f, hf, hfv⟩ := hAd i v h0
      exact hfv ((Submodule.mem_dualCoannihilator v).1 hv _ ⟨⟨f, hf⟩, rfl⟩)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range T), h1,
      Submodule.dualAnnihilator_bot]
  obtain ⟨f, hf⟩ := LinearMap.range_eq_top.1 hT l.toLinearMap
  exact ⟨f.1, f.2, ContinuousLinearMap.coe_injective hf⟩

/-- Functions with values and differentials zero at all points but for one differential. -/
private theorem exists_function_jet [Finite ι]
    (hD : ∀ i j, i ≠ j → ∃ f ∈ A, f (D i 0) ≠ f (D j 0)) (i : ι) (l : (Fin 2 → ℝ) →L[ℝ] ℝ) :
    ∃ a ∈ A, (∀ j, a (D j 0) = 0) ∧ fderiv ℝ (fun v => a (D i v)) 0 = l ∧
      ∀ j ≠ i, fderiv ℝ (fun v => a (D j v)) 0 = 0 := by
  classical
  have := Fintype.ofFinite ι
  have hd : ∀ f ∈ A, ∀ j, DifferentiableAt ℝ (fun v => f (D j v)) 0 := fun f hf j =>
    ((hAs j f hf).differentiable (by simp)) 0
  choose! u hu hu' using hD i
  let g : Z → ℝ := ∏ j ∈ Finset.univ.erase i, (u j - algebraMap ℝ _ (u j (D j 0)))
  have hg : g ∈ A := A.prod_mem fun j hj =>
    A.sub_mem (hu j (Finset.ne_of_mem_erase hj).symm) (A.algebraMap_mem _)
  have hg' : ∀ x, g x = ∏ j ∈ Finset.univ.erase i, (u j x - u j (D j 0)) := fun x => by
    simp [g, Finset.prod_apply]
  have hg0 : ∀ j ≠ i, g (D j 0) = 0 := fun j hj => by
    rw [hg']
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) (sub_self _)
  have hg1 : g (D i 0) ≠ 0 := by
    rw [hg']
    exact Finset.prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 (hu' j (Finset.ne_of_mem_erase hj).symm)
  obtain ⟨f, hf, hfl⟩ := exists_fderiv_eq hAs hAd i ((g (D i 0) ^ 2)⁻¹ • l)
  let a : Z → ℝ := g ^ 2 * (f - algebraMap ℝ _ (f (D i 0)))
  have h1 : ∀ x, a x = g x ^ 2 * (f x - f (D i 0)) := fun x => by simp [a]
  have h2 : ∀ j, HasFDerivAt (fun v => a (D j v)) (g (D j 0) ^ 2 • fderiv ℝ (fun v => f (D j v)) 0 +
      (f (D j 0) - f (D i 0)) • (2 * g (D j 0)) • fderiv ℝ (fun v => g (D j v)) 0) 0 := fun j => by
    simp only [h1]
    have h3 := ((hd g hg j).hasFDerivAt.pow 2).mul ((hd f hf j).hasFDerivAt.sub_const (f (D i 0)))
    exact h3.congr_fderiv (by simp)
  refine ⟨a, A.mul_mem (A.pow_mem hg 2) (A.sub_mem hf (A.algebraMap_mem _)), fun j => ?_, ?_,
    fun j hj => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [h1, sub_self, mul_zero]
    · rw [h1, hg0 j hj, zero_pow two_ne_zero, zero_mul]
  · rw [(h2 i).fderiv, hfl, sub_self, zero_smul, add_zero, smul_inv_smul₀ (pow_ne_zero 2 hg1)]
  · rw [(h2 j).fderiv, hg0 j hj]
    simp

/-- Sections with given zeros and derivatives. -/
private theorem exists_section_jet [Finite ι] (hD : ∀ i j, i ≠ j → ∃ f ∈ A, f (D i 0) ≠ f (D j 0))
    {N : Submodule ℂ (Z → ℂ)} (hNA : ∀ n ∈ N, ∀ f ∈ A, (fun x => f x * n x) ∈ N)
    (hN' : ∀ i, ∃ n ∈ N, n (D i 0) ≠ 0) (hNs : ∀ i, ∀ n ∈ N, ContDiff ℝ 2 fun v => n (D i v))
    (L : ι → (Fin 2 → ℝ) →L[ℝ] ℂ) :
    ∃ n ∈ N, ∀ i, n (D i 0) = 0 ∧ HasFDerivAt (fun v => n (D i v)) (L i) 0 := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ i, ∃ n ∈ N, ∀ j, n (D j 0) = 0 ∧
      HasFDerivAt (fun v => n (D j v)) (if j = i then L i else 0) 0 := fun i => by
    obtain ⟨n, hn, hn0⟩ := hN' i
    obtain ⟨a, ha, ha0, hai, haj⟩ := exists_function_jet hAs hAd hD i
      (Complex.reCLM.comp ((n (D i 0))⁻¹ • L i))
    obtain ⟨b, hb, hb0, hbi, hbj⟩ := exists_function_jet hAs hAd hD i
      (Complex.imCLM.comp ((n (D i 0))⁻¹ • L i))
    have hd : ∀ c ∈ A, (∀ j, c (D j 0) = 0) → ∀ j, HasFDerivAt (fun v => c (D j v) • n (D j v))
        ((fderiv ℝ (fun v => c (D j v)) 0).smulRight (n (D j 0))) 0 := fun c hc hc0 j => by
      have h1 := (((hAs j c hc).differentiable (by simp)) 0).hasFDerivAt.smul
        (((hNs j n hn).differentiable (by simp)) 0).hasFDerivAt
      exact h1.congr_fderiv (by rw [hc0, zero_smul, zero_add])
    refine ⟨_, N.add_mem (hNA n hn a ha) (N.smul_mem Complex.I (hNA n hn b hb)), fun j => ⟨?_, ?_⟩⟩
    · change (a (D j 0) : ℂ) * n (D j 0) + Complex.I * ((b (D j 0) : ℂ) * n (D j 0)) = 0
      rw [ha0, hb0]
      simp
    · have h1 := (hd a ha ha0 j).add ((hd b hb hb0 j).const_smul Complex.I)
      refine h1.congr_fderiv ?_
      split_ifs with h
      · subst h
        rw [hai, hbi]
        refine ContinuousLinearMap.ext fun v => ?_
        change ((n (D j 0))⁻¹ * L j v).re • n (D j 0) +
          Complex.I • (((n (D j 0))⁻¹ * L j v).im • n (D j 0)) = L j v
        rw [Complex.real_smul, Complex.real_smul, smul_eq_mul]
        linear_combination n (D j 0) * Complex.re_add_im ((n (D j 0))⁻¹ * L j v) +
          L j v * mul_inv_cancel₀ hn0
      · rw [haj j h, hbj j h]
        simp
  choose n hn hn' using key
  refine ⟨∑ i, n i, N.sum_mem fun i _ => hn i, fun j => ⟨?_, ?_⟩⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (hn' i j).1
  · simp only [Finset.sum_apply]
    refine (HasFDerivAt.fun_sum fun i _ => (hn' i j).2).congr_fderiv ?_
    simp

end Jets

section Zeros

variable {Z X : Type*} [TopologicalSpace X] [CompactSpace X] {p : X → Z} {A : Subalgebra ℝ (Z → ℝ)}
  {s : Z → ℂ} (hsc : Continuous (s ∘ p)) (hs : ∀ x y, (∀ f ∈ A, f x = f y) → ‖s x‖ = ‖s y‖)
  {ι : Type*} {D : ι → (Fin 2 → ℝ) → Z} (hD : ∀ i, s (D i 0) = 0)
  (hnhds : ∀ x, s (p x) = 0 → ∃ i, ∀ U ∈ 𝓝 (0 : Fin 2 → ℝ),
    {y | ∃ v ∈ U, ∀ f ∈ A, f (p y) = f (D i v)} ∈ 𝓝 x)
  (hss : ∀ i, DifferentiableAt ℝ (fun v => s (D i v)) 0)
  (hsd : ∀ i, Function.Injective (fderiv ℝ (fun v => s (D i v)) 0))
include hsc hs hD hnhds hss hsd

/-- Functions with values and derivatives zero at the zeros of a section are small near them,
compared with the section. -/
private theorem exists_norm_le_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Z → F} (hg : ∀ x y, (∀ f ∈ A, f x = f y) → ‖g x‖ = ‖g y‖)
    (hg0 : ∀ i, g (D i 0) = 0 ∧ HasFDerivAt (fun v => g (D i v)) (0 : (Fin 2 → ℝ) →L[ℝ] F) 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x, ‖s (p x)‖ < δ → ‖g (p x)‖ ≤ ε * ‖s (p x)‖ := by
  let S : Set X := {x | ‖g (p x)‖ ≤ ε * ‖s (p x)‖}
  have h2 : ∀ x, s (p x) = 0 → S ∈ 𝓝 x := fun x hx => by
    obtain ⟨i, hi⟩ := hnhds x hx
    obtain ⟨K, hK, h2⟩ := (LinearMap.injective_iff_antilipschitz
      (fderiv ℝ (fun v => s (D i v)) 0).toLinearMap).1 (hsd i)
    have hK' : (0 : ℝ) < K := hK
    have h2 : ∀ᶠ v in 𝓝 (0 : Fin 2 → ℝ), ‖g (D i v)‖ ≤ ε * ‖s (D i v)‖ := by
      filter_upwards [(hss i).hasFDerivAt.isLittleO.bound (c := 1 / (2 * K)) (by positivity),
        (hg0 i).2.isLittleO.bound (c := ε / (2 * K)) (by positivity)] with v h3 h4
      have h5 : ‖v‖ ≤ K * ‖fderiv ℝ (fun v => s (D i v)) 0 v‖ := h2.le_mul_norm (map_zero _) v
      rw [hD, sub_zero, sub_zero] at h3
      rw [(hg0 i).1, sub_zero, sub_zero, zero_apply, sub_zero] at h4
      have h6 := norm_le_norm_add_norm_sub (s (D i v)) (fderiv ℝ (fun v => s (D i v)) 0 v)
      have h7 : ‖v‖ ≤ 2 * K * ‖s (D i v)‖ := by
        have h7 := h5.trans (mul_le_mul_of_nonneg_left (h6.trans (add_le_add_right h3 _)) hK'.le)
        have h8 : (K : ℝ) * (‖s (D i v)‖ + 1 / (2 * K) * ‖v‖) = K * ‖s (D i v)‖ + ‖v‖ / 2 := by
          field_simp
        linarith
      calc ‖g (D i v)‖ ≤ ε / (2 * K) * ‖v‖ := h4
        _ ≤ ε / (2 * K) * (2 * K * ‖s (D i v)‖) := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = ε * ‖s (D i v)‖ := by field_simp
    filter_upwards [hi _ h2] with y ⟨v, hv, hy⟩
    exact (hg _ _ hy).trans_le (hv.trans_eq (congrArg (ε * ·) (hs _ _ hy).symm))
  have h3 : IsCompact (interior S)ᶜ := isOpen_interior.isClosed_compl.isCompact
  rcases (interior S)ᶜ.eq_empty_or_nonempty with h4 | h4
  · exact ⟨1, one_pos, fun x _ => interior_subset (s := S) (compl_empty_iff.1 h4 ▸ mem_univ x)⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := h3.exists_isMinOn h4 hsc.norm.continuousOn
    refine ⟨‖s (p x₀)‖, norm_pos_iff.2 fun h => hx₀ (mem_interior_iff_mem_nhds.2 (h2 _ h)),
      fun x hx => interior_subset (s := S) (by_contra fun h => hx.not_ge (hmin h))⟩

end Zeros

/-- Sections near a given one, for finitely many discs that meet all zeros. -/
private theorem exists_section_near_aux {Z X : Type*} [TopologicalSpace X] [CompactSpace X]
    {p : X → Z} {A : Subalgebra ℝ (Z → ℝ)} {N : Submodule ℂ (Z → ℂ)} {s : Z → ℂ}
    (hAc : ∀ f ∈ A, Continuous (f ∘ p)) (hNc : ∀ n ∈ N, Continuous (n ∘ p))
    (hsc : Continuous (s ∘ p)) (hs : ∀ x y, (∀ f ∈ A, f x = f y) →
      ∃ z : ℂ, ‖z‖ = 1 ∧ s y = z * s x ∧ ∀ n ∈ N, n y = z * n x)
    (hNA : ∀ n ∈ N, ∀ f ∈ A, (fun x => f x * n x) ∈ N) (hN' : ∀ x, ∃ n ∈ N, n x ≠ 0)
    {h : Z → ℝ} (hh : h ∈ A) (hh0 : ∀ x, 0 ≤ h x) (hhs : ∀ x, h (p x) = 0 → s (p x) = 0)
    {ι : Type*} [Finite ι] {D : ι → (Fin 2 → ℝ) → Z} (hhD : ∀ i, h (D i 0) = 0)
    (hs0 : ∀ i, s (D i 0) = 0) (hDi : ∀ i j, i ≠ j → ∃ f ∈ A, f (D i 0) ≠ f (D j 0))
    (hnhds : ∀ x, s (p x) = 0 → ∃ i, ∀ U ∈ 𝓝 (0 : Fin 2 → ℝ),
      {y | ∃ v ∈ U, ∀ f ∈ A, f (p y) = f (D i v)} ∈ 𝓝 x)
    (hAs : ∀ i, ∀ f ∈ A, ContDiff ℝ 2 fun v => f (D i v))
    (hNs : ∀ i, ∀ n ∈ N, ContDiff ℝ 2 fun v => n (D i v))
    (hds : ∀ i, DifferentiableAt ℝ (fun v => s (D i v)) 0)
    (hsd : ∀ i, Function.Injective (fderiv ℝ (fun v => s (D i v)) 0))
    (hAd : ∀ i, ∀ v ≠ 0, ∃ f ∈ A, fderiv ℝ (fun v => f (D i v)) 0 v ≠ 0) :
    (∃ M > 0, ∀ x, h (p x) ≤ M * ‖s (p x)‖) ∧
      ∃ n ∈ N, (∀ x, ‖n (p x) - s (p x)‖ ≤ ‖s (p x)‖ / 2) ∧
        ∀ i, fderiv ℝ (fun v => n (D i v)) 0 = fderiv ℝ (fun v => s (D i v)) 0 := by
  have hsn : ∀ x y, (∀ f ∈ A, f x = f y) → ‖s x‖ = ‖s y‖ := fun x y hxy => by
    obtain ⟨z, hz, hzs, -⟩ := hs x y hxy
    rw [hzs, norm_mul, hz, one_mul]
  -- a section with the right zeros and derivatives
  obtain ⟨σ, hσ, hσ'⟩ := exists_section_jet hAs hAd hDi hNA (fun i => hN' _) hNs
    fun i => fderiv ℝ (fun v => s (D i v)) 0
  obtain ⟨δ, hδ, h1⟩ := exists_norm_le_of_hasFDerivAt hsc hsn hs0 hnhds hds hsd
    (g := fun x => σ x - s x) (fun x y hxy => by
      obtain ⟨z, hz, hzs, hzn⟩ := hs x y hxy
      rw [hzs, hzn σ hσ, ← mul_sub, norm_mul, hz, one_mul])
    (fun i => ⟨by rw [(hσ' i).1, hs0, sub_self],
      ((hσ' i).2.sub (hds i).hasFDerivAt).congr_fderiv (sub_self _)⟩) (ε := 1 / 4) (by norm_num)
  -- the function that is zero at the zeros only
  have hhc := hAc h hh
  obtain ⟨c, hc, hhδ⟩ : ∃ c > 0, ∀ x, δ / 2 ≤ ‖s (p x)‖ → c ≤ h (p x) := by
    have h2 : IsCompact {x | δ / 2 ≤ ‖s (p x)‖} := (isClosed_le continuous_const hsc.norm).isCompact
    rcases {x | δ / 2 ≤ ‖s (p x)‖}.eq_empty_or_nonempty with h3 | h3
    · exact ⟨1, one_pos, fun x hx => absurd (h3 ▸ hx : x ∈ (∅ : Set X)) (notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := h2.exists_isMinOn h3 hhc.continuousOn
      refine ⟨h (p x₀), (hh0 _).lt_of_ne fun h4 => ?_, fun x hx => hmin hx⟩
      exact (half_pos hδ).not_ge (hx₀.trans_eq (by rw [hhs x₀ h4.symm, norm_zero]))
  have hhd : ∀ i, HasFDerivAt (fun v => h (D i v)) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := fun i => by
    have h2 := (((hAs i h hh).differentiable (by simp)) 0).hasFDerivAt
    have h3 : IsLocalMin (fun v => h (D i v)) 0 := .of_forall fun v => by
      change h (D i 0) ≤ h (D i v)
      rw [hhD]
      exact hh0 _
    exact h2.congr_fderiv (h3.hasFDerivAt_eq_zero h2)
  obtain ⟨δ', hδ', h2⟩ := exists_norm_le_of_hasFDerivAt hsc hsn hs0 hnhds hds hsd (g := h)
    (fun x y hxy => by rw [hxy h hh]) (fun i => ⟨hhD i, hhd i⟩) one_pos
  obtain ⟨M, hM, h3⟩ : ∃ M > 0, ∀ x, h (p x) ≤ M * ‖s (p x)‖ := by
    let h' : C(X, ℝ) := ⟨_, hhc⟩
    refine ⟨1 + ‖h'‖ / δ', by positivity, fun x => ?_⟩
    have h3 : 0 ≤ ‖h'‖ / δ' := by positivity
    rcases lt_or_ge ‖s (p x)‖ δ' with hx | hx
    · exact (le_abs_self _).trans ((h2 x hx).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right h3) (norm_nonneg _)))
    · calc h (p x) ≤ ‖h'‖ := (le_abs_self _).trans (h'.norm_coe_le_norm x)
        _ = ‖h'‖ / δ' * δ' := by field_simp
        _ ≤ (1 + ‖h'‖ / δ') * ‖s (p x)‖ := by
          refine mul_le_mul ?_ hx hδ'.le (by positivity)
          exact le_add_of_nonneg_left zero_le_one
  refine ⟨⟨M, hM, h3⟩, ?_⟩
  -- a cut-off function
  let χ : X → ℝ := fun x => min 1 (max 0 (2 * ‖s (p x)‖ / δ - 1))
  have hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hχ1 : ∀ x, δ ≤ ‖s (p x)‖ → χ x = 1 := fun x hx => by
    refine min_eq_left (le_max_of_le_right ?_)
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    linarith
  have hχc : Continuous χ := continuous_const.min
    (continuous_const.max (((continuous_const.mul hsc.norm).div_const δ).sub continuous_const))
  have hc' : ∀ x, max (h (p x)) c ≠ 0 := fun x => (hc.trans_le (le_max_right _ _)).ne'
  have hχh : ∀ x, h (p x) * (χ x / max (h (p x)) c) = χ x := fun x => by
    rcases lt_or_ge ‖s (p x)‖ (δ / 2) with hx | hx
    · have h4 : χ x = 0 := by
        have h4 : 2 * ‖s (p x)‖ / δ - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_one hδ]
          linarith
        simp only [χ, max_eq_left h4, min_eq_right zero_le_one]
      rw [h4, zero_div, mul_zero]
    · have h4 := hhδ x hx
      rw [max_eq_left h4, mul_div_cancel₀ _ (hc.trans_le h4).ne']
  let η : C(X, ℂ) := ⟨fun x => (χ x / max (h (p x)) c : ℝ) * (s (p x) - σ (p x)),
    (Complex.continuous_ofReal.comp (hχc.div (hhc.max continuous_const) hc')).mul
      (hsc.sub (hNc σ hσ))⟩
  -- the functions and sections on the compact space
  let A' : Subalgebra ℝ C(X, ℝ) :=
    { carrier := {a | ∃ f ∈ A, ∀ x, a x = f (p x)}
      mul_mem' := fun ⟨f, hf, h⟩ ⟨f', hf', h'⟩ =>
        ⟨f * f', A.mul_mem hf hf', fun x => congrArg₂ (· * ·) (h x) (h' x)⟩
      add_mem' := fun ⟨f, hf, h⟩ ⟨f', hf', h'⟩ =>
        ⟨f + f', A.add_mem hf hf', fun x => congrArg₂ (· + ·) (h x) (h' x)⟩
      algebraMap_mem' := fun r => ⟨_, A.algebraMap_mem r, fun _ => rfl⟩ }
  let N' : Submodule ℂ C(X, ℂ) :=
    (N.map (LinearMap.funLeft ℂ ℂ p)).comap (ContinuousMap.coeFnLinearMap ℂ)
  have hA' : ∀ x y, (∀ f ∈ A', f x = f y) → ∀ f ∈ A, f (p x) = f (p y) := fun x y hxy f hf =>
    hxy ⟨_, hAc f hf⟩ ⟨f, hf, fun _ => rfl⟩
  have hη : η ∈ closure (N' : Set C(X, ℂ)) := by
    refine mem_closure_of_section (A := A') ?_ (fun x => ?_) fun x y hxy => ?_
    · rintro n ⟨n', hn', hn⟩ f ⟨f', hf', hf⟩
      refine ⟨_, hNA n' hn' f' hf', funext fun x => ?_⟩
      exact congrArg₂ (fun (a : ℝ) (b : ℂ) => a * b) (hf x).symm (congrFun hn x)
    · obtain ⟨n, hn, hn0⟩ := hN' (p x)
      exact ⟨⟨_, hNc n hn⟩, ⟨n, hn, rfl⟩, hn0⟩
    · obtain ⟨z, hz, hzs, hzn⟩ := hs (p x) (p y) (hA' x y hxy)
      refine ⟨z, hz, ?_, ?_⟩
      · change ((min 1 (max 0 (2 * ‖s (p y)‖ / δ - 1)) / max (h (p y)) c : ℝ) : ℂ) *
          (s (p y) - σ (p y)) = z * (((min 1 (max 0 (2 * ‖s (p x)‖ / δ - 1)) /
            max (h (p x)) c : ℝ) : ℂ) * (s (p x) - σ (p x)))
        rw [← hsn _ _ (hA' x y hxy), ← hA' x y hxy h hh, hzs, hzn σ hσ, ← mul_sub, mul_left_comm]
      · rintro n ⟨n', hn', hn⟩
        exact (congrFun hn y).symm.trans ((hzn n' hn').trans (congrArg (z * ·) (congrFun hn x)))
  obtain ⟨τ', ⟨τ, hτ, hττ⟩, hτη⟩ := Metric.mem_closure_iff.1 hη (1 / (4 * M)) (by positivity)
  refine ⟨_, N.add_mem hσ (hNA τ hτ h hh), fun x => ?_, fun i => HasFDerivAt.fderiv ?_⟩
  · change ‖σ (p x) + h (p x) * τ (p x) - s (p x)‖ ≤ _
    have h4 : σ (p x) + h (p x) * τ (p x) - s (p x) =
        (1 - χ x : ℝ) * (σ (p x) - s (p x)) + h (p x) * (τ (p x) - η x) := by
      change _ = _ + h (p x) * (τ (p x) - (χ x / max (h (p x)) c : ℝ) * (s (p x) - σ (p x)))
      have h4 := congrArg (fun r : ℝ => (r : ℂ)) (hχh x)
      push_cast at h4 ⊢
      linear_combination (s (p x) - σ (p x)) * h4
    have h5 : ‖(1 - χ x : ℝ) * (σ (p x) - s (p x))‖ ≤ 1 / 4 * ‖s (p x)‖ := by
      rcases lt_or_ge ‖s (p x)‖ δ with hx | hx
      · refine (norm_mul_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hχ x).2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ x).1)).trans (h1 x hx)
      · rw [hχ1 x hx, sub_self, Complex.ofReal_zero, zero_mul, norm_zero]
        positivity
    have h6 : ‖h (p x) * (τ (p x) - η x)‖ ≤ 1 / 4 * ‖s (p x)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hh0 _)]
      have h7 : ‖τ (p x) - η x‖ ≤ 1 / (4 * M) := by
        rw [show τ (p x) = τ' x from congrFun hττ x, ← dist_eq_norm, dist_comm]
        exact (ContinuousMap.dist_apply_le_dist x).trans hτη.le
      calc h (p x) * ‖τ (p x) - η x‖ ≤ M * ‖s (p x)‖ * (1 / (4 * M)) :=
          mul_le_mul (h3 x) h7 (norm_nonneg _) (by positivity)
        _ = 1 / 4 * ‖s (p x)‖ := by field_simp
    rw [h4]
    linarith [norm_add_le ((1 - χ x : ℝ) * (σ (p x) - s (p x))) (h (p x) * (τ (p x) - η x))]
  · have h4 := (hσ' i).2.add ((hhd i).smul (((hNs i τ hτ).differentiable (by simp)) 0).hasFDerivAt)
    refine h4.congr_fderiv ?_
    rw [hhD]
    simp

/-- **Sections of a line bundle near a given one, with the same zeros.**  The functions in the
algebra `A` and the sections in `N` and `s` are continuous on a compact space `X`, and near each
zero of `s` the spectrum of the algebra on `X` is a disc, on which the zero is simple.  The function
`h` vanishes at the zeros only. -/
theorem exists_section_near {Z X : Type*} [TopologicalSpace X] [CompactSpace X] {p : X → Z}
    {A : Subalgebra ℝ (Z → ℝ)} {N : Submodule ℂ (Z → ℂ)} {s : Z → ℂ}
    (hAc : ∀ f ∈ A, Continuous (f ∘ p)) (hNc : ∀ n ∈ N, Continuous (n ∘ p))
    (hsc : Continuous (s ∘ p)) (hs : ∀ x y, (∀ f ∈ A, f x = f y) →
      ∃ z : ℂ, ‖z‖ = 1 ∧ s y = z * s x ∧ ∀ n ∈ N, n y = z * n x)
    (hNA : ∀ n ∈ N, ∀ f ∈ A, (fun x => f x * n x) ∈ N) (hN' : ∀ x, ∃ n ∈ N, n x ≠ 0)
    (hA : ∀ R : Finset Z, ∃ h ∈ A, ∀ x, 0 ≤ h x ∧ (h x = 0 ↔ ∃ r ∈ R, ∀ f ∈ A, f x = f r))
    {D : X → (Fin 2 → ℝ) → Z} (hD : ∀ x, s (p x) = 0 → D x 0 = p x)
    (hnhds : ∀ x, s (p x) = 0 → ∀ y, (∀ f ∈ A, f (p y) = f (p x)) → ∀ U ∈ 𝓝 (0 : Fin 2 → ℝ),
      {y | ∃ v ∈ U, ∀ f ∈ A, f (p y) = f (D x v)} ∈ 𝓝 y)
    (hAs : ∀ x, s (p x) = 0 → ∀ f ∈ A, ContDiff ℝ 2 fun v => f (D x v))
    (hNs : ∀ x, s (p x) = 0 → ∀ n ∈ N, ContDiff ℝ 2 fun v => n (D x v))
    (hds : ∀ x, s (p x) = 0 → DifferentiableAt ℝ (fun v => s (D x v)) 0)
    (hsd : ∀ x, s (p x) = 0 → Function.Injective (fderiv ℝ (fun v => s (D x v)) 0))
    (hAd : ∀ x, s (p x) = 0 → ∀ v ≠ 0, ∃ f ∈ A, fderiv ℝ (fun v => f (D x v)) 0 v ≠ 0) :
    ∃ h ∈ A, ∃ n ∈ N, (∀ x, 0 ≤ h x) ∧ (∃ M > 0, ∀ x, h (p x) ≤ M * ‖s (p x)‖) ∧
      (∀ x, ‖n (p x) - s (p x)‖ ≤ ‖s (p x)‖ / 2) ∧ ∃ R : Set X, R.Finite ∧
        (∀ x ∈ R, s (p x) = 0 ∧
          fderiv ℝ (fun v => n (D x v)) 0 = fderiv ℝ (fun v => s (D x v)) 0) ∧
            ∀ z, h z = 0 → ∃ x ∈ R, ∀ f ∈ A, f z = f (p x) := by
  classical
  have hsn : ∀ x y, (∀ f ∈ A, f x = f y) → (s x = 0 ↔ s y = 0) := fun x y hxy => by
    obtain ⟨z, hz, hzs, -⟩ := hs x y hxy
    rw [hzs, mul_eq_zero, or_iff_right (norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero))]
  -- finitely many zeros
  have h1 : ∀ x, {y | s (p y) = 0 → ∀ f ∈ A, f (p y) = f (p x)} ∈ 𝓝 x := fun x => by
    by_cases hx : s (p x) = 0
    · obtain ⟨K, hK, h2⟩ := (LinearMap.injective_iff_antilipschitz
        (fderiv ℝ (fun v => s (D x v)) 0).toLinearMap).1 (hsd x hx)
      have h3 := eventually_nhdsWithin_iff.1 ((hds x hx).hasFDerivAt.eventually_ne ⟨K, h2⟩ (c := 0))
      filter_upwards [hnhds x hx x (fun _ _ => rfl) _ h3] with y ⟨v, hv, hy⟩ hy0 f hf
      obtain rfl : v = 0 := by_contra fun h => hv h ((hsn _ _ hy).1 hy0)
      rw [hy f hf, hD x hx]
    · filter_upwards [hsc.continuousAt.eventually_ne hx] with y hy hy0
      exact absurd hy0 hy
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover _ h1
  obtain ⟨R, hR, hRT⟩ := Set.exists_subset_bijOn {x | x ∈ T ∧ s (p x) = 0}
    fun x (f : A) => f.1 (p x)
  have hRf : R.Finite := (T.finite_toSet.subset fun x hx => hx.1).subset hR
  have h2 : ∀ x, s (p x) = 0 → ∃ y ∈ R, ∀ f ∈ A, f (p x) = f (p y) := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hT.ge (mem_univ x))
    obtain ⟨y', hy', h2⟩ := hRT.surjOn (mem_image_of_mem _ ⟨hy, (hsn _ _ (hxy hx)).1 hx⟩)
    exact ⟨y', hy', fun f hf => (hxy hx f hf).trans (congrFun h2 ⟨f, hf⟩).symm⟩
  have := hRf.to_subtype
  obtain ⟨h, hh, h3⟩ := hA (hRf.toFinset.image p)
  have h4 : ∀ z, h z = 0 ↔ ∃ x ∈ R, ∀ f ∈ A, f z = f (p x) := fun z => by simp [(h3 z).2]
  have hR0 : ∀ x : R, s (p x) = 0 := fun x => (hR x.2).2
  have h5 := exists_section_near_aux (D := fun x : R => D x) hAc hNc hsc hs hNA hN' hh
    (fun x => (h3 x).1) (fun x hx => ?_) (fun x => ?_) (fun x => ?_) (fun x y hxy => ?_)
    (fun x hx => ?_) (fun x => hAs x (hR0 x)) (fun x => hNs x (hR0 x)) (fun x => hds x (hR0 x))
    (fun x => hsd x (hR0 x)) fun x => hAd x (hR0 x)
  · obtain ⟨h5, n, hn, h6, h7⟩ := h5
    exact ⟨h, hh, n, hn, fun x => (h3 x).1, h5, h6, R, hRf,
      fun x hx => ⟨(hR hx).2, h7 ⟨x, hx⟩⟩, fun z => (h4 z).1⟩
  · obtain ⟨y, hy, h5⟩ := (h4 _).1 hx
    exact (hsn _ _ h5).2 (hR hy).2
  · exact (h4 _).2 ⟨x, x.2, fun f _ => by rw [hD x (hR0 x)]⟩
  · rw [hD x (hR0 x), hR0]
  · by_contra! h5
    refine hxy (Subtype.ext (hRT.injOn x.2 y.2 (funext fun f => ?_)))
    have h6 := h5 f f.2
    rwa [hD x (hR0 x), hD y (hR0 y)] at h6
  · obtain ⟨y, hy, h5⟩ := h2 x hx
    exact ⟨⟨y, hy⟩, hnhds y (hR hy).2 x h5⟩

end FurtherProofs.MonopoleKnot
