/-
The zero set of a transverse polynomial on the sphere is an oriented link.
-/
import Canon.Lemmas.CassonGordon.Bordism.ZeroTube
import Canon.Lemmas.Knot.TransverseCLink.Coordinates
import Canon.Lemmas.Manifold.CircleExp
import Canon.Manifold.Orientation.Sphere

/-!
# The zero set on the sphere as an oriented link

The zeros on `S³` of a transverse polynomial in two variables are the regular zeros of a complex
function on a closed 3-manifold, hence finitely many circles; run so that the hermitian product
of point and velocity has positive imaginary part they form the transverse ℂ-link of the
polynomial (`Knot.exists_isTransverseCLinkOf`).
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric MvPolynomial Set Knot.TransverseCLink BordismB

noncomputable section

namespace Knot

/-- The dimension of `ℝ⁴`, for the charts of its unit sphere. -/
local instance factFinrankFour : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A polynomial is a smooth function of the real coordinates. -/
theorem contDiff_eval_toC2 (f : MvPolynomial (Fin 2) ℂ) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => eval (toC2 x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using! hp.add hq
  | mul_X p j hp =>
    simpa using! hp.mul (contDiff_pi.1 coordsEquiv.contDiff j)

/-- The derivative of a polynomial in the real coordinates is the differential. -/
theorem fderiv_eval_toC2 (f : MvPolynomial (Fin 2) ℂ) (x v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (fun y => eval (toC2 y) f) x v = differential f (toC2 x) (toC2 v) := by
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have h1 := (((contDiff_eval_toC2 f).differentiable (by simp)) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hl (by simp)
  have h2 := RootLink.hasDerivAt_eval f (coordsEquiv.hasFDerivAt.comp_hasDerivAt 0 hl)
  simpa using h1.unique h2

/-- At a zero of a transverse polynomial its restriction to the sphere has onto differential. -/
theorem surjective_mfderiv_eval_toC2 {f : MvPolynomial (Fin 2) ℂ} (hf : IsTransverseToSphere f)
    (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hx : eval (toC2 x) f = 0) :
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ)
        (fun y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => eval (toC2 y) f) x) := by
  intro (c : ℂ)
  obtain ⟨⟨w, hw⟩, v, hv, hr⟩ := hf x hx
  set w' : Fin 2 → ℂ := (c / differential f (toC2 x) w) • w with hw'
  set u : Fin 2 → ℂ := w' + ((-radial (toC2 x) w' / radial (toC2 x) v : ℝ) : ℂ) • v with hu
  have hd : differential f (toC2 x) u = c := by
    rw [hu, differential_add, differential_smul _ _ v, hv, mul_zero, add_zero, hw',
      differential_smul, div_mul_cancel₀ _ hw]
  have hrad : radial (toC2 x) u = 0 := by
    rw [hu, radial_eq_re, show hermitian (toC2 x) (w' +
        ((-radial (toC2 x) w' / radial (toC2 x) v : ℝ) : ℂ) • v) = hermitian (toC2 x) w' +
        ((-radial (toC2 x) w' / radial (toC2 x) v : ℝ) : ℂ) * hermitian (toC2 x) v by
      rw [← hermitian_smul]
      simp only [hermitian, Pi.add_apply, mul_add, Finset.sum_add_distrib], Complex.add_re,
      Complex.re_ofReal_mul, ← radial_eq_re, ← radial_eq_re, div_mul_cancel₀ _ hr, add_neg_cancel]
  have hperp : coordsEquiv.symm u ∈ (ℝ ∙ (x : EuclideanSpace ℝ (Fin 4)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hinner : ∀ p q : EuclideanSpace ℝ (Fin 4), inner ℝ p q = radial (toC2 p) (toC2 q) := fun p
        q => by
      simp [radial, toC2, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_two]
      ring
    rw [hinner, toC2_coordsEquiv_symm, hrad]
  rw [← range_mvfderiv_subtypeVal (n := 3) x] at hperp
  obtain ⟨ξ, hξ⟩ := hperp
  refine ⟨ξ, ?_⟩
  have hF : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℂ) (fun y : EuclideanSpace ℝ
      (Fin 4) => eval (toC2 y) f) (x : EuclideanSpace ℝ (Fin 4)) :=
    (((contDiff_eval_toC2 f).differentiable (by simp)) _).mdifferentiableAt
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (Subtype.val : sphere
      (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x :=
    (contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp x hF hι
  rw [show (fun y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => eval (toC2 y) f) =
      (fun y : EuclideanSpace ℝ (Fin 4) => eval (toC2 y) f) ∘ Subtype.val from rfl, hcomp,
          mfderiv_eq_fderiv]
  refine (congrArg (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) => eval (toC2 y) f) (x :
      EuclideanSpace ℝ (Fin 4))) hξ).trans ?_
  rw [fderiv_eval_toC2, toC2_coordsEquiv_symm, hd]

/-- **The zero set on the sphere of a transverse polynomial is its transverse ℂ-link.** -/
theorem exists_isTransverseCLinkOf (f : MvPolynomial (Fin 2) ℂ) (hf : ∀ c : ℂ, f ≠ C c)
    (htrans : IsTransverseToSphere f)
    (hmeet : ∃ z w : ℂ, ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 ∧ eval ![z, w] f = 0) :
    ∃ (m : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m), 0 < m ∧
        IsTransverseCLinkOf f L := by
  let N : ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := Manifold.sphereOrientation
        3 }
  let M₀ : TopologicalSpace.Opens N.carrier := ⊤
  let G : N.carrier → ℂ := fun y => eval (toC2 (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1) f
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G :=
    (contDiff_eval_toC2 f).contMDiff.comp (contMDiff_coe_sphere (n := 3) (m := ∞))
  have hval := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) M₀
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x : M₀ => G x := hG.comp contMDiff_subtype_val
  have hK : ∀ r : ℝ, IsCompact {x : M₀ | ‖G x‖ ≤ r} := fun r => by
    have hc : IsCompact {y : N.carrier | ‖G y‖ ≤ r} :=
      (isClosed_le hG.continuous.norm continuous_const).isCompact
    exact (Homeomorph.Set.univ N.carrier).isCompact_preimage.2 hc
  have hreg : ∀ x : M₀, G x = 0 →
      Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x : M₀ => G x) x) := fun x hx => by
    have h1 := mfderiv_comp x ((hG (x : N.carrier)).mdifferentiableAt (by simp))
      ((hval x).mdifferentiableAt (by simp))
    rw [show (fun x : M₀ => G x) = G ∘ Subtype.val from rfl, h1]
    exact (surjective_mfderiv_eval_toC2 htrans (x : N.carrier) hx).comp
      ((hval x).mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain ⟨n, τ, hinj, hdiff, -, hzero⟩ := CassonGordon.exists_circleTubes N M₀ (fun x => G x) hg hK
    hreg (Manifold.Orientation.euclidean 2)
  let γ : Fin n → ℝ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun k t => τ k (0, Circle.exp t)
  have hcirc : ∀ (k : Fin n) t, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (τ k)
      (0, Circle.exp t) := fun k t => hdiff k _
  have hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ k) := fun k t =>
    ((hcirc k t).contMDiffAt).comp t
      (f := fun t => ((0 : EuclideanSpace ℝ (Fin 2)), Circle.exp t))
      (contMDiffAt_const.prodMk ((Manifold.isLocalDiffeomorph_circleExp (n := ∞)) t).contMDiffAt)
  let K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
    { toFun := γ
      contMDiff' := hsm
      periodic' := fun k t => by
        show τ k (0, Circle.exp (t + 2 * Real.pi)) = τ k (0, Circle.exp t)
        rw [Circle.periodic_exp t]
      mfderiv_ne_zero' := fun k t => by
        intro h0
        have he := (Manifold.isLocalDiffeomorph_circleExp (n := ∞)) t
        have hpm : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 1))
            (fun t => ((0 : EuclideanSpace ℝ (Fin 2)), Circle.exp t)) t :=
          mdifferentiableAt_const.prodMk (he.mdifferentiableAt (by simp))
        have h1 := mfderiv_comp t ((hcirc k t).mdifferentiableAt (by simp)) hpm
        have h2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ k) t) (1 : ℝ) = 0 := by rw [h0]; rfl
        rw [show γ k = τ k ∘ fun t => ((0 : EuclideanSpace ℝ (Fin 2)), Circle.exp t) from rfl,
          h1] at h2
        have h3 := ((hcirc k t).mfderivToContinuousLinearEquiv (by simp)).injective
          (h2.trans (map_zero _).symm)
        rw [mfderiv_prodMk mdifferentiableAt_const (he.mdifferentiableAt (by simp))] at h3
        have h4 := (he.mfderivToContinuousLinearEquiv (by simp)).injective
          ((congrArg Prod.snd h3).trans (map_zero _).symm)
        exact (one_ne_zero : (1 : ℝ) ≠ 0) h4
      injective' := fun i j s t h => by
        obtain ⟨rfl, hq⟩ := hinj i j _ _ h
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Prod.mk.inj hq).2
        exact ⟨rfl, k, by rw [hk]; ring⟩ }
  have hcarrier : K.carrier = {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) | eval (toC2 x) f = 0}
      := by
    ext x
    have h1 := hzero ⟨x, trivial⟩
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨k, t, rfl⟩ := Link.mem_carrier.1 hx
      exact h1.2 ⟨k, _, rfl⟩
    · obtain ⟨k, θ, hθ⟩ := h1.1 hx
      obtain ⟨t, rfl⟩ := Circle.exp_surjective θ
      exact Link.mem_carrier.2 ⟨k, t, hθ⟩
  have hzeros : ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n), L.carrier = {x :
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) | eval (toC2 x) f = 0} →
      ∀ i t, eval (toC2 (L i t)) f = 0 := fun L hL i t => by
    have h1 : L i t ∈ L.carrier := L.apply_mem_carrier i t
    rwa [hL] at h1
  -- the sense of each component
  let W : Fin n → ℝ → ℝ := fun i t => (hermitian (toC2 (K i t)) (velocity K i t)).im
  have hW : ∀ i t, W i t ≠ 0 := fun i t h0 => by
    obtain ⟨v, hv, hr⟩ := exists_outward htrans (K i t) (hzeros K hcarrier i t)
    obtain ⟨c, hc⟩ := exists_eq_smul_of_differential_eq_zero
      (htrans (K i t) (hzeros K hcarrier i t)).1
      (differential_velocity K (hzeros K hcarrier i) t) hv (by
        rintro rfl
        simp [radial] at hr)
    have hre := radial_velocity K i t
    rw [radial_eq_re] at hre hr
    have hP : hermitian (toC2 (K i t)) (velocity K i t) = 0 := Complex.ext hre h0
    rw [hc, hermitian_smul, mul_eq_zero] at hP
    rcases hP with hc0 | hP0
    · exact velocity_ne_zero K i t (by rw [hc, hc0, zero_smul])
    · rw [hP0, Complex.zero_re] at hr
      exact lt_irrefl _ hr
  have hWc : ∀ i, Continuous (W i) := fun i => by
    have h1 := contDiff_toC2_link K i
    have h2 : Continuous fun t => velocity K i t := h1.continuous_deriv (by simp)
    exact Complex.continuous_im.comp (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_conj.comp ((continuous_apply j).comp h1.continuous)).mul
        ((continuous_apply j).comp h2))
  let ε : Fin n → Bool := fun i => decide (W i 0 < 0)
  let L := K.reorient ε
  have hLc : L.carrier = {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) | eval (toC2 x) f = 0} := by
    rw [← hcarrier]
    ext x
    simp only [Link.mem_carrier]
    exact ⟨fun ⟨i, t, h⟩ => ⟨i, _, h⟩, fun ⟨i, t, h⟩ => ⟨i, Link.flip (ε i) t, by
      show K i (Link.flip (ε i) (Link.flip (ε i) t)) = x
      rw [Link.flip_flip]
      exact h⟩⟩
  refine ⟨n, L, ?_, hf, htrans, hLc, fun i t v hv hr => ?_⟩
  · obtain ⟨z, w, hzw, h0⟩ := hmeet
    have hmem : coordsEquiv.symm ![z, w] ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        mem_sphere_iff.2 (by simpa using hzw)
    have h1 : (⟨_, hmem⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ L.carrier := by
      rw [hLc]
      show eval (toC2 (coordsEquiv.symm ![z, w])) f = 0
      rwa [toC2_coordsEquiv_symm]
    obtain ⟨i, -, -⟩ := Link.mem_carrier.1 h1
    exact i.pos
  refine (orientation_iff_im_pos L htrans (hzeros L hLc i) t).2 ?_ v hv hr
  have hconst : ∀ s, 0 < W i 0 → 0 < W i s := fun s h => by
    by_contra hs
    obtain ⟨r, hr'⟩ := intermediate_value_univ s 0 (hWc i) ⟨not_lt.1 hs, h.le⟩
    exact hW i r hr'
  have hconst' : ∀ s, W i 0 < 0 → W i s < 0 := fun s h => by
    by_contra hs
    obtain ⟨r, hr'⟩ := intermediate_value_univ 0 s (hWc i) ⟨h.le, not_lt.1 hs⟩
    exact hW i r hr'
  by_cases h : W i 0 < 0
  · have hfl : ∀ s, L i s = K i (-s) := fun s => by
      show K i (Link.flip (ε i) s) = _
      simp [ε, h, Link.flip]
    have hvel : velocity L i t = -velocity K i (-t) := by
      rw [velocity, velocity]
      simp only [hfl]
      exact deriv_comp_neg (fun s => toC2 (K i s)) t
    rw [hvel, hfl, show -velocity K i (-t) = (-1 : ℂ) • velocity K i (-t) by simp,
      hermitian_smul, neg_one_mul, Complex.neg_im, neg_pos]
    exact hconst' (-t) h
  · have hfl : ∀ s, L i s = K i s := fun s => by
      show K i (Link.flip (ε i) s) = _
      simp [ε, h, Link.flip]
    have hvel : velocity L i t = velocity K i t := by
      rw [velocity, velocity]
      simp only [hfl]
    rw [hvel, hfl]
    exact hconst t (lt_of_le_of_ne (not_lt.1 h) (hW i 0).symm)

end Knot

end
