/-
Defining functions and orbifold metrics exist for every link with an arc in the 3-sphere.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.GaugeAnalysis.RegularZeroSet
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.InstantonFloer.TangentField
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Defining functions and orbifold metrics

Each component of a link of the 3-sphere is the regular zero set of a smooth complex function.
The product of these functions is a defining function of the link, and its cone metric is an
orbifold metric with cone angle `π` along the link.

## Main results

* `GaugeAnalysis.exists_isDefiningFunction`: defining functions exist.
* `GaugeAnalysis.isOrbifoldMetric_coneMetric`: cone metrics are orbifold metrics.
* `GaugeAnalysis.exists_isOrbifoldMetric`: orbifold metrics exist.
-/

open scoped Manifold Quaternion ContDiff ComplexConjugate
open Metric SingularInstanton Filter

noncomputable section

namespace GaugeAnalysis

attribute [local instance] fact_finrank_four

variable {n : ℕ}

/-- A smooth function on the 3-sphere, read as a function of a non-zero quaternion constant along
rays, is smooth. -/
theorem smoothOn_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → F} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ f)
    {ζ : ℍ[ℝ] → F} (hζ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ζ (toQuaternion x) = f x) :
    SmoothOn ζ (sphere 0 1) := by
  let U : TopologicalSpace.Opens ℍ[ℝ] := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hU : ∀ y : U, (y : ℍ[ℝ]) ≠ 0 := fun y => y.2
  have h1 : ContMDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y : U => ‖(y : ℍ[ℝ])‖⁻¹ • (y : ℍ[ℝ]) :=
    fun y => contMDiffAt_subtype_iff.2
      (((contDiffAt_norm ℝ (hU y)).inv (norm_ne_zero_iff.2 (hU y))).smul contDiffAt_id).contMDiffAt
  have hg : ∀ y : U, Quaternion.linearIsometryEquivTuple (‖(y : ℍ[ℝ])‖⁻¹ • (y : ℍ[ℝ])) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y =>
    mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans (norm_smul_inv_norm (hU y)))
  have h2 : ContMDiff 𝓘(ℝ, ℍ[ℝ]) (𝓡 3) ∞ (Set.codRestrict _ _ hg) :=
    ((Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.contMDiff).comp
      h1).codRestrict_sphere hg
  have h4 : ContMDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, F) ∞
      fun y : U => ζ (‖(y : ℍ[ℝ])‖⁻¹ • (y : ℍ[ℝ])) := by
    refine (hf.comp h2).congr fun y => ?_
    have e := hζ (Set.codRestrict _ _ hg y)
    simp only [Set.val_codRestrict_apply] at e
    rw [toQuaternion_eq_symm, LinearIsometryEquiv.symm_apply_apply] at e
    exact e
  intro y hy
  have hy' : y ≠ 0 := by
    rintro rfl
    simp at hy
  exact ((contMDiffAt_subtype_iff (x := (⟨y, hy'⟩ : U))).1 (h4 _)).contDiffAt.contDiffWithinAt

/-- A function that is smooth on the sphere is differentiable, as a function constant along
rays, at each point of the sphere. -/
theorem differentiableAt_radial_of_smoothOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ζ : ℍ[ℝ] → F} (h : SmoothOn ζ (sphere 0 1)) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    DifferentiableAt ℝ (fun y => ζ (‖y‖⁻¹ • y)) x := by
  refine (h.contDiffAt ?_).differentiableAt (by simp)
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  refine Filter.mem_of_superset (isOpen_ne.mem_nhds hx0) fun y (hy : y ≠ 0) => ?_
  simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
  exact norm_smul_inv_norm hy

/-- Each component of a link of the 3-sphere has a complex function that is smooth on the sphere,
is zero exactly on the component and has two independent derivatives along the frame there. -/
theorem exists_componentFunction
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n) :
    ∃ ζ : ℍ[ℝ] → ℂ, SmoothOn ζ (sphere 0 1) ∧
      (∀ x : ℍ[ℝ], ‖x‖ = 1 → (ζ x = 0 ↔ ∃ t, x = toQuaternion (K i t))) ∧
      ∀ t, ∃ a b, (frameDeriv a ζ (toQuaternion (K i t)) *
        conj (frameDeriv b ζ (toQuaternion (K i t)))).im ≠ 0 := by
  classical
  obtain ⟨f, hf, hf0, hfd⟩ := exists_regular_zeroSet_knot (K.component i)
  let L := Quaternion.linearIsometryEquivTuple
  let ζ : ℍ[ℝ] → ℂ := fun q => if h : ‖q‖ = 1 then
    f ⟨L q, mem_sphere_zero_iff_norm.2 ((L.norm_map q).trans h)⟩ else 0
  have hn : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖toQuaternion (x : EuclideanSpace ℝ (Fin 4))‖ = 1 := fun x =>
    (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 x.2)
  have hζ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ζ (toQuaternion x) = f x := fun x => by
    simp only [ζ, dif_pos (hn x)]
    exact congrArg f (Subtype.ext (L.apply_symm_apply x))
  have hmem : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x ∈ (K.component i).carrier ↔ ∃ t, K i t = x := fun x => by
    rw [Knot.Link.mem_carrier]
    exact ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  have hs : SmoothOn ζ (sphere 0 1) := smoothOn_sphere hf hζ
  refine ⟨ζ, hs, fun q hq => ?_, fun t => ?_⟩
  · have hv : L q ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      mem_sphere_zero_iff_norm.2 ((L.norm_map q).trans hq)
    have hq' : toQuaternion (L q) = q := L.symm_apply_apply q
    have h1 : ζ q = f ⟨L q, hv⟩ := dif_pos hq
    rw [h1, hf0, hmem]
    refine exists_congr fun t => ⟨fun h => ?_, fun h => Subtype.ext ?_⟩
    · rw [h]
      exact hq'.symm
    · subst h
      exact (L.apply_symm_apply _).symm
  · set x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := K i t
    set q : ℍ[ℝ] := toQuaternion (x : EuclideanSpace ℝ (Fin 4))
    set ψ : ℍ[ℝ] → ℂ := fun y => ζ (‖y‖⁻¹ • y)
    set Φ := fderiv ℝ ψ q
    have hd : HasFDerivAt ψ Φ q := (differentiableAt_radial_of_smoothOn hs (hn x)).hasFDerivAt
    have hframe : ∀ a, Φ (q * imUnit a) = frameDeriv a ζ q := fun a => by
      rw [← frameDeriv_eq_of_hasFDerivAt a hd]
      simp only [ψ, frameDeriv, norm_frameCurve, hn x, q, inv_one, one_smul]
    -- the differential is onto
    have honto : Function.Surjective Φ := by
      intro z
      obtain ⟨w, hw⟩ := hfd x ((hf0 x).2 ((hmem x).2 ⟨t, rfl⟩)) z
      let ι : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ] := fun y => toQuaternion y
      have hι : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ι :=
        L.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere
      have he : ψ ∘ ι = f := funext fun y => by
        simp only [ψ, ι, Function.comp_apply, hn y, inv_one, one_smul, hζ]
      have hc := mfderiv_comp x hd.differentiableAt.mdifferentiableAt
        (hι.mdifferentiableAt (by simp))
      rw [he, mfderiv_eq_fderiv] at hc
      refine ⟨mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ι x w, ?_⟩
      exact (congrArg (fun A : TangentSpace (𝓡 3) x →L[ℝ] ℂ => A w) hc).symm.trans hw
    -- it vanishes on the ray
    have hray : Φ q = 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s • q) q 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const q
      have h2 := (show HasFDerivAt ψ Φ ((1 : ℝ) • q) by rwa [one_smul]).comp_hasDerivAt (1 : ℝ) h1
      have h3 : (ψ ∘ fun s : ℝ => s • q) =ᶠ[nhds 1] fun _ => ψ q := by
        filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs0
        simp only [ψ, Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs0,
          hn x, q, mul_one, smul_smul, inv_mul_cancel₀ hs0.ne', inv_one, one_smul]
      exact (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_const 1 (ψ q))
    have hcomb : ∀ z, ∃ c : Fin 3 → ℝ, z = ∑ a, (c a : ℂ) * frameDeriv a ζ q := fun z => by
      obtain ⟨y, rfl⟩ := honto z
      let r : ℝ := inner ℝ q y
      refine ⟨fun a => inner ℝ (y - r • q) (q * imUnit a), ?_⟩
      have hor : inner ℝ q (y - r • q) = (0 : ℝ) := by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn x]
        simp [r]
      conv_lhs => rw [show y = (y - r • q) + r • q by abel, map_add, map_smul, hray, smul_zero,
        add_zero, ← sum_inner_smul_mul_imUnit (hn x) hor, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, hframe, Complex.real_smul]
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := hcomb 1
    obtain ⟨d, hd'⟩ := hcomb Complex.I
    have h : ((1 : ℂ) * conj Complex.I).im = 0 := by
      rw [hc, hd', map_sum, Finset.sum_mul, Complex.im_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.mul_sum, Complex.im_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
        Complex.im_ofReal_mul, hcon a b, mul_zero]
    simp at h

/-- **Defining functions exist** for every link with an arc in the 3-sphere. -/
theorem exists_isDefiningFunction
    (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ ζ, IsDefiningFunction Γ ζ := by
  classical
  choose ζ hs h0 hd using exists_componentFunction Γ.link
  refine ⟨fun x => ∏ i, ζ i x, contDiffOn_prod fun i _ => hs i,
    fun x hx => ?_, fun i t => ?_⟩
  · rw [Finset.prod_eq_zero_iff]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, (h0 i x hx).1 h⟩,
      fun ⟨i, h⟩ => ⟨i, Finset.mem_univ i, (h0 i x hx).2 h⟩⟩
  · set q : ℍ[ℝ] := toQuaternion (Γ.link i t : EuclideanSpace ℝ (Fin 4))
    have hq : ‖q‖ = 1 := (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 (Γ.link i t).2)
    set R : ℂ := ∏ j ∈ Finset.univ.erase i, ζ j q
    have hR : R ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj e => by
      obtain ⟨s, hs'⟩ := (h0 j q hq).1 e
      exact (Finset.mem_erase.1 hj).1 (Γ.link.injective (Subtype.ext
        (Quaternion.linearIsometryEquivTuple.symm.injective hs'))).1.symm
    have hder : ∀ a, frameDeriv a (fun x => ∏ j, ζ j x) q = R * frameDeriv a (ζ i) q := by
      intro a
      set c : ℝ → ℍ[ℝ] := fun s => q * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)
      have hc0 : c 0 = q := frameCurve_zero q (imUnit a)
      have hj : ∀ j, HasDerivAt (fun s => ζ j (c s)) (frameDeriv a (ζ j) q) 0 := fun j => by
        have h1 := (differentiableAt_radial_of_smoothOn (hs j) hq).hasFDerivAt
        rw [← hc0] at h1
        have h2 := h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_frameCurve q (imUnit a))
        have h3 : ((fun y => ζ j (‖y‖⁻¹ • y)) ∘ c) = fun s => ζ j (c s) := funext fun s => by
          simp only [Function.comp_apply, c, norm_frameCurve, hq, inv_one, one_smul]
        rw [show (fun s => ζ j (c s)) = _ from h3.symm]
        have h4 : frameDeriv a (ζ j) q = deriv (fun s => ζ j (c s)) 0 := rfl
        rw [h4, ← h3, h2.deriv]
        exact h2
      have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) fun j _ => hj j
      refine hp.deriv.trans ((Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)).trans ?_)
      · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji.symm, Finset.mem_univ i⟩)
          (by rw [hc0]; exact (h0 i q hq).2 ⟨t, rfl⟩), zero_smul]
      · simp only [hc0, smul_eq_mul, R]
    obtain ⟨a, b, hab⟩ := hd i t
    refine ⟨a, b, ?_⟩
    rw [hder, hder, map_mul, mul_mul_mul_comm, Complex.mul_conj, Complex.im_ofReal_mul]
    exact mul_ne_zero (Complex.normSq_pos.2 hR).ne' hab

/-- The cone metric of a defining function is an orbifold metric. -/
theorem isOrbifoldMetric_coneMetric {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {ζ : ℍ[ℝ] → ℂ} (hζ : IsDefiningFunction Γ ζ) : IsOrbifoldMetric Γ (coneMetric ζ) := by
  refine ⟨ζ, hζ, fun x _ _ => ?_, fun p => ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2, ?_, fun p ξ r => ?_,
    fun x w hx hw _ c => ?_, fun x w hx _ c z _ hcz => ?_⟩
  · refine Matrix.IsSymm.ext fun a b => ?_
    simp only [coneMetric, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, eq_comm,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · exact ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)).add
      ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd))
  · simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  · have h4 : ‖w‖ ^ 2 = ‖ζ x‖ := by rw [← norm_pow, hw]
    show _ = ‖∑ a, c a • (x * imUnit a)‖ ^ 2 + ‖(∑ a, c a • frameDeriv a ζ x) / (2 * w)‖ ^ 2
    rw [norm_sq_sum_smul_mul_imUnit hx, norm_div, div_pow, norm_mul, mul_pow, h4,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [coneMetric, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, dotProduct,
      Fin.sum_univ_three, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    norm_num [Fin.ext_iff, Fin.reduceEq]
    ring
  · show 0 < ‖∑ a, c a • (x * imUnit a)‖ ^ 2 + ‖z‖ ^ 2
    rw [norm_sq_sum_smul_mul_imUnit hx]
    have h1 : 0 ≤ c ⬝ᵥ c := by simpa using dotProduct_star_self_nonneg c
    rcases hcz with hc | hz
    · have : 0 < c ⬝ᵥ c := by simpa using Matrix.dotProduct_star_self_pos_iff.2 hc
      positivity
    · have : 0 < ‖z‖ ^ 2 := by positivity
      linarith

/-- **Orbifold metrics exist** for every link with an arc in the 3-sphere: the cone metric of a
defining function. -/
theorem exists_isOrbifoldMetric
    (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ G, IsOrbifoldMetric Γ G :=
  (exists_isDefiningFunction Γ).imp' coneMetric fun _ => isOrbifoldMetric_coneMetric

end GaugeAnalysis
