/-
The general member of a family of hypersurfaces without common points, near one point.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.Grassmannian.NonsingularPair
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Bertini's theorem near a point

Let `G = 0` be a smooth complex submanifold and `q i` finitely many holomorphic functions without
common zeros. For almost all `c` the function `∑ i, c i * q i` has no critical zero on it.

## Main results

* `FurtherNotions.WeightFiltration.exists_parametrization`: a submanifold has a local parametrisation.
* `FurtherNotions.WeightFiltration.exists_nhds_ae_exists_fderiv_ne_zero`: the local Bertini theorem.
-/

open Set Filter Topology MeasureTheory Function
open scoped ContDiff

namespace FurtherNotions.WeightFiltration

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Near a point where the derivative of `G` is surjective, the zeros of `G` are parametrised by an
open set of a subspace. -/
theorem exists_parametrization {G : E → F} {p : E} (hG : ContDiffAt ℂ 1 G p)
    (hs : Surjective (fderiv ℂ G p)) (hp : G p = 0) {V : Set E} (hV : V ∈ 𝓝 p) :
    ∃ (K : Submodule ℂ E) (φ : K → E) (B : Set K), IsOpen B ∧ DifferentiableOn ℂ φ B ∧
      (∀ k ∈ B, G (φ k) = 0 ∧ φ k ∈ V) ∧ ∀ᶠ x in 𝓝 p, G x = 0 → x ∈ φ '' B := by
  obtain ⟨K, P, e, he⟩ := Module.Grassmannian.exists_equiv_prod_ker (fderiv ℂ G p) hs
  let Φ : E → F × K := fun x => (G x, P x)
  have hΦ : ContDiffAt ℂ 1 Φ p := hG.prodMk P.contDiff.contDiffAt
  have hΦ' : HasFDerivAt Φ (e : E →L[ℂ] F × K) p := by
    rw [he]
    exact ((hG.differentiableAt one_ne_zero).hasFDerivAt).prodMk P.hasFDerivAt
  let T := hΦ.toOpenPartialHomeomorph Φ hΦ' one_ne_zero
  have hsrc : p ∈ T.source := hΦ.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero
  have hsymm : ∀ᶠ y in 𝓝 (Φ p), ContDiffAt ℂ 1 T.symm y :=
    (hΦ.to_localInverse hΦ' one_ne_zero).eventually (by simp)
  have hTV : ∀ᶠ y in 𝓝 (Φ p), y ∈ T.target ∧ T.symm y ∈ V := by
    refine Filter.inter_mem (T.open_target.mem_nhds (T.map_source hsrc)) ?_
    exact (T.continuousAt_symm (T.map_source hsrc)).preimage_mem_nhds (by rwa [T.left_inv hsrc])
  have hins : Continuous fun k : K => ((0 : F), k) := by fun_prop
  have h0 : ((0 : F), P p) = Φ p := by rw [← hp]
  have hev : ∀ᶠ k in 𝓝 (P p), ContDiffAt ℂ 1 T.symm (0, k) ∧ (0, k) ∈ T.target ∧
      T.symm (0, k) ∈ V :=
    (hins.tendsto' (P p) (Φ p) h0).eventually (hsymm.and hTV)
  obtain ⟨B, hBsub, hBo, hpB⟩ := mem_nhds_iff.1 hev
  refine ⟨K, fun k => T.symm (0, k), B, hBo, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · exact (((hBsub hk).1.differentiableAt one_ne_zero).comp k
      ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt
  · exact ⟨congrArg Prod.fst (T.right_inv (hBsub hk).2.1), (hBsub hk).2.2⟩
  · filter_upwards [T.open_source.mem_nhds hsrc,
      (hBo.preimage P.continuous).mem_nhds (mem_preimage.2 hpB)] with x hxT hxB hx
    refine ⟨P x, hxB, ?_⟩
    have : ((0 : F), P x) = T x := by
      rw [← hx]; rfl
    show T.symm (0, P x) = x
    rw [this, T.left_inv hxT]

/-- **Bertini's theorem** near a point `p` of the submanifold `G = 0`, for the linear combinations
of functions which do not all vanish at `p`. -/
theorem exists_nhds_ae_exists_fderiv_ne_zero {ι : Type} [Fintype ι] {G : E → F} {p : E}
    (hG : ContDiffAt ℂ 1 G p) (hs : Surjective (fderiv ℂ G p)) (hp : G p = 0) {q : ι → E → ℂ}
    (hq : ∀ i, ContDiffAt ℂ 1 (q i) p) {j : ι} (hj : q j p ≠ 0) :
    ∃ U ∈ 𝓝 p, ∀ᵐ c : ι → ℂ, ∀ x ∈ U, G x = 0 → ∑ i, c i * q i x = 0 →
      ∃ w, fderiv ℂ G x w = 0 ∧ fderiv ℂ (fun x => ∑ i, c i * q i x) x w ≠ 0 := by
  classical
  have hV : ∀ᶠ x in 𝓝 p, (∀ i, DifferentiableAt ℂ (q i) x) ∧ q j x ≠ 0 ∧
      DifferentiableAt ℂ G x := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · exact Filter.eventually_all.2 fun i =>
        ((hq i).eventually (by simp)).mono fun x hx => hx.differentiableAt one_ne_zero
    · exact (hq j).continuousAt.eventually_ne hj
    · exact (hG.eventually (by simp)).mono fun x hx => hx.differentiableAt one_ne_zero
  obtain ⟨K, φ, B, hB, hφ, hφB, hU⟩ := exists_parametrization hG hs hp hV
  refine ⟨_, hU, ?_⟩
  -- the regular values of this map are the good coefficients
  let N : K × (ι → ℂ) → ℂ := fun z => ∑ i, z.2 i * q i (φ z.1)
  let f : K × (ι → ℂ) → ι → ℂ := fun z =>
    z.2 - (N z * (q j (φ z.1))⁻¹) • Pi.single j (1 : ℂ)
  have hφ' : ∀ k ∈ B, DifferentiableAt ℂ φ k := fun k hk => hφ.differentiableAt (hB.mem_nhds hk)
  have hqφ : ∀ i, ∀ z : K × (ι → ℂ), z.1 ∈ B →
      DifferentiableAt ℂ (fun z : K × (ι → ℂ) => q i (φ z.1)) z := fun i z hz =>
    ((hφB _ hz).2.1 i).comp (f := fun z : K × (ι → ℂ) => φ z.1) z
      ((hφ' _ hz).comp z differentiableAt_fst)
  have hN : ∀ z : K × (ι → ℂ), z.1 ∈ B → DifferentiableAt ℂ N z := fun z hz =>
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.mul (by fun_prop) (hqφ i z hz)
  have hdiff : ∀ z : K × (ι → ℂ), z.1 ∈ B → DifferentiableAt ℂ f z := fun z hz =>
    differentiableAt_snd.sub
      (((hN z hz).mul ((hqφ j z hz).inv (hφB _ hz).2.2.1)).smul_const _)
  have hopen : IsOpen (B ×ˢ (univ : Set (ι → ℂ))) := hB.prod isOpen_univ
  have hsmooth : ContDiffOn ℝ (Module.finrank ℝ (K × (ι → ℂ)) + 1 : ℕ) f (B ×ˢ univ) :=
    ((StableMappingClass.Moduli.contDiffOn_omega_of_differentiableOn hopen
      fun z hz => (hdiff z hz.1).differentiableWithinAt).restrict_scalars ℝ).of_le le_top
  have hnull := FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero
    (volume : Measure (ι → ℂ)) (by omega) (by omega) hopen hsmooth
  refine (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun c hc x hx hGx hcx => ?_
  obtain ⟨k, hk, rfl⟩ := hx hGx
  have hNk : N (k, c) = 0 := hcx
  have hfk : f (k, c) = c := by simp [f, hNk]
  have hsurj : Surjective (fderiv ℝ f (k, c)) := by
    by_contra hns
    exact hc ⟨(k, c), ⟨⟨hk, mem_univ _⟩, hns⟩, hfk⟩
  obtain ⟨⟨u, e⟩, hue⟩ := hsurj (Pi.single j 1)
  have hx := hφB k hk
  have hdφ := (hφ' k hk).hasFDerivAt
  have hdq : ∀ i, HasFDerivAt (fun z : K × (ι → ℂ) => q i (φ z.1))
      ((fderiv ℂ (q i) (φ k)).comp ((fderiv ℂ φ k).comp (.fst ℂ K (ι → ℂ)))) (k, c) := fun i =>
    (hx.2.1 i).hasFDerivAt.comp (f := fun z : K × (ι → ℂ) => φ z.1) (k, c)
      (hdφ.comp (f := Prod.fst) (k, c) hasFDerivAt_fst)
  have hdN : HasFDerivAt N (∑ i, (c i • (fderiv ℂ (q i) (φ k)).comp
      ((fderiv ℂ φ k).comp (.fst ℂ K (ι → ℂ))) + q i (φ k) •
        (ContinuousLinearMap.proj i).comp (.snd ℂ K (ι → ℂ)))) (k, c) :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.mul
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).comp
        (.snd ℂ K (ι → ℂ))).hasFDerivAt (hdq i)
  have hdf : fderiv ℝ f (k, c) = _ := ((hasFDerivAt_snd.sub
    ((hdN.mul ((hqφ j (k, c) hk).inv hx.2.2.1).hasFDerivAt).smul_const
      (Pi.single j (1 : ℂ) : ι → ℂ))).restrictScalars ℝ).fderiv
  rw [hdf, hNk] at hue
  have hv : ∀ i, e i - (q j (φ k))⁻¹ * (∑ i, (c i * fderiv ℂ (q i) (φ k) (fderiv ℂ φ k u) +
      q i (φ k) * e i)) * (Pi.single j 1 : ι → ℂ) i = (Pi.single j 1 : ι → ℂ) i := fun i => by
    simpa using congrFun hue i
  have he : ∑ i, q i (φ k) * e i = q j (φ k) * e j :=
    Finset.sum_eq_single j (fun i _ hi => by simpa [hi] using Or.inr (hv i)) (by simp)
  have hvj := hv j
  rw [Finset.sum_add_distrib, he, Pi.single_eq_same, mul_one, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hx.2.2.1, one_mul] at hvj
  refine ⟨fderiv ℂ φ k u, ?_, ?_⟩
  · have h1 : HasFDerivAt (fun k => G (φ k)) _ k := hx.2.2.2.hasFDerivAt.comp k hdφ
    have h2 : (fun k => G (φ k)) =ᶠ[𝓝 k] fun _ => 0 :=
      Filter.eventually_of_mem (hB.mem_nhds hk) fun k hk => (hφB k hk).1
    exact congrArg (fun L : K →L[ℂ] F => L u)
      (h1.unique ((hasFDerivAt_const (0 : F) k).congr_of_eventuallyEq h2))
  · have h1 : HasFDerivAt (fun x => ∑ i, c i * q i x) (∑ i, c i • fderiv ℂ (q i) (φ k)) (φ k) :=
      HasFDerivAt.fun_sum fun i _ => (hx.2.1 i).hasFDerivAt.const_mul (c i)
    intro h
    rw [h1.fderiv] at h
    simp only [sum_apply, smul_apply, smul_eq_mul] at h
    simp [h] at hvj

end FurtherNotions.WeightFiltration
