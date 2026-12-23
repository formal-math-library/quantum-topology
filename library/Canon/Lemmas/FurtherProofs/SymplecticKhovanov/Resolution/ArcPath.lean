/-
Paths of bundles of spheres over families of arcs.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Primitive
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.SpherePath
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.CrossMatrix
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.SplitForm

/-!
# Bundles of spheres over families of arcs

The form of the potential on a sphere over an arc is a multiple of the differential of the height.
So a smooth family of arcs gives a path of submanifolds that are exact for the potentials.

## Main definitions

* `SymplecticKhovanov.arcForm`: this multiple.
* `SymplecticKhovanov.arcSphere`: the matrices, for numbers that depend on the time and the height.

## Main results

* `SymplecticKhovanov.potentialForm_of_eqOn`: the form of the potential.
* `SymplecticKhovanov.exists_isPotentialPath_arcSphere`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Matrix Metric SeidelSmith Set
open FurtherProofs.SeidelSmith
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

section Form

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] {F₀ : Set V}
  {P : V → Matrix (Fin 2) (Fin 2) ℂ} {a e q : ℝ → ℂ}

/-- The form of the potential on a sphere over an arc, as a multiple of the differential of the
height. -/
def arcForm (a e q : ℝ → ℂ) (u : ℝ) : ℝ :=
  2 * (conj (a u) * deriv a u).im + 2 * (conj (e u) * deriv e u).im +
    4 * (1 - u ^ 2) * (conj (q u) * deriv q u).im

/-- The contribution of the mixed blocks. -/
theorem im_mixed_div_norm {u : ℝ} (hu : |u| ≤ 1) (hq : DifferentiableAt ℝ q u) (hq0 : q u ≠ 0) :
    2 * (conj (q u ^ 2 * (1 - u ^ 2)) * deriv (fun u : ℝ => q u ^ 2 * (1 - u ^ 2)) u).im /
      ‖q u ^ 2 * (1 - u ^ 2)‖ = 4 * (1 - u ^ 2) * (conj (q u) * deriv q u).im := by
  have hu' : 0 ≤ 1 - u ^ 2 := by nlinarith [abs_le.1 hu]
  rcases hu'.eq_or_lt with h | h
  · have h1 : (1 - u ^ 2 : ℂ) = 0 := by exact_mod_cast h.symm
    simp [h1, ← h]
  have h1 : HasDerivAt (fun u : ℝ => q u ^ 2 * (1 - u ^ 2))
      (2 * q u * deriv q u * (1 - u ^ 2) + q u ^ 2 * -(2 * u)) u := by
    have h1 : HasDerivAt (fun u : ℝ => (1 - u ^ 2 : ℂ)) (-(2 * u)) u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.pow 2).const_sub 1
    exact ((hq.hasDerivAt.pow 2).mul h1).congr_deriv (by simp)
  have h2 : ‖q u ^ 2 * (1 - u ^ 2)‖ = ‖q u‖ ^ 2 * (1 - u ^ 2) := by
    rw [norm_mul, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg h.le]
  have h3 : conj (q u ^ 2 * (1 - u ^ 2)) *
      (2 * q u * deriv q u * (1 - u ^ 2) + q u ^ 2 * -(2 * u)) =
        ((‖q u‖ ^ 2 * (2 * (1 - u ^ 2) ^ 2) : ℝ) : ℂ) * (conj (q u) * deriv q u) -
          ((‖q u‖ ^ 4 * (2 * u * (1 - u ^ 2)) : ℝ) : ℂ) := by
    have h3 : ((‖q u‖ ^ 2 : ℝ) : ℂ) = conj (q u) * q u := by
      rw [Complex.conj_mul']
      push_cast
      rfl
    have h4 : ((‖q u‖ ^ 4 : ℝ) : ℂ) = (conj (q u) * q u) ^ 2 := by
      rw [← h3]
      push_cast
      ring
    rw [Complex.ofReal_mul, Complex.ofReal_mul (‖q u‖ ^ 4), h3, h4]
    simp only [map_mul, map_pow, map_sub, map_one, Complex.conj_ofReal]
    push_cast
    ring
  rw [h1.deriv, h3, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul, h2]
  have h4 := norm_pos_iff.2 hq0
  field_simp
  ring

/-- **The form of the potential along spheres over an arc.** -/
theorem potentialForm_of_eqOn (hP : ContDiff ℂ ω P)
    (hF : ∀ Q ∈ F₀, (P Q).trace = 1 ∧ (P Q).det = 0) {L : Set X}
    {g : X → V × Matrix (Fin 2) (Fin 2) ℂ} (hgF : ∀ x ∈ L, (g x).1 ∈ F₀) {u : X → ℝ}
    (hu1 : ∀ x ∈ L, |u x| ≤ 1) (ha : Differentiable ℝ a) (he : Differentiable ℝ e)
    (hq : Differentiable ℝ q)
    (hga : ∀ x ∈ L, ((1 - P (g x).1) * (g x).2).trace = a (u x))
    (hge : ∀ x ∈ L, (P (g x).1 * (g x).2).trace = e (u x))
    (hgq : ∀ x ∈ L, (P (g x).1 * (g x).2 * (1 - P (g x).1) * (g x).2).trace =
      q (u x) ^ 2 * (1 - u x ^ 2)) {x : X} (hx : x ∈ L) (hg : DifferentiableAt ℝ g x)
    (hu : DifferentiableAt ℝ u x) (hq0 : q (u x) ≠ 0) {ζ : Circle}
    (hζ : (1 - P (g x).1) * (g x).2 * P (g x).1 =
      (ζ : ℂ) • blockAdjoint (P (g x).1) (P (g x).1 * (g x).2 * (1 - P (g x).1)))
    {v : X} (hv : v ∈ tangent L x) :
    potentialForm (matrixPotential fun z => splitMetric 1 (P z.1)) (g x) (fderiv ℝ g x v) =
      liouvilleForm (g x).1 (fderiv ℝ g x v).1 + arcForm a e q (u x) * fderiv ℝ u x v := by
  have hP' : Differentiable ℂ P := hP.differentiable (by simp)
  have hw : (fderiv ℝ g x v).1 ∈ tangent F₀ (g x).1 := by
    have h1 := fderiv_mem_tangent (f := fun x => (g x).1) hg.fst hgF hv
    rwa [fderiv.fst hg] at h1
  -- holomorphic functions of the matrices that depend on the height
  have key : ∀ {f : V × Matrix (Fin 2) (Fin 2) ℂ → ℂ} {f₀ : ℝ → ℂ}, Differentiable ℂ f →
      Differentiable ℝ f₀ → (∀ x ∈ L, f (g x) = f₀ (u x)) →
      fderiv ℂ f (g x) (fderiv ℝ g x v) = deriv f₀ (u x) * fderiv ℝ u x v := by
    intro f f₀ hf hf₀ h
    have h1 := ((hf (g x)).hasFDerivAt.restrictScalars ℝ).comp x hg.hasFDerivAt
    have h2 := (hf₀ (u x)).hasDerivAt.hasFDerivAt.comp x hu.hasFDerivAt
    have h3 := fderiv_apply_eq_of_eqOn h1.differentiableAt h2.differentiableAt h hx hv
    rw [h1.fderiv, h2.fderiv] at h3
    refine h3.trans ?_
    simp [mul_comm]
  have hP1 : Differentiable ℂ fun x : V × Matrix (Fin 2) (Fin 2) ℂ => P x.1 :=
    hP'.comp differentiable_fst
  have ht : Differentiable ℂ fun m : Matrix (Fin 2) (Fin 2) ℂ => m.trace :=
    (Matrix.traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap.differentiable
  have h1 := key (f := fun x => ((1 - P x.1) * x.2).trace)
    (ht.comp (((differentiable_const 1).sub hP1).mul differentiable_snd)) ha hga
  have h2 := key (f := fun x => (P x.1 * x.2).trace) (ht.comp (hP1.mul differentiable_snd)) he hge
  have h3 := key (f := fun x => (P x.1 * x.2 * (1 - P x.1) * x.2).trace)
    (f₀ := fun u : ℝ => q u ^ 2 * (1 - u ^ 2)) (ht.comp (((hP1.mul differentiable_snd).mul
      ((differentiable_const 1).sub hP1)).mul differentiable_snd))
    ((hq.pow 2).mul ((differentiable_const 1).sub (Complex.ofRealCLM.differentiable.pow 2))) hgq
  have him : ∀ (z w : ℂ) (r : ℝ), (z * (w * r)).im = (z * w).im * r := fun z w r => by
    rw [← mul_assoc, Complex.im_mul_ofReal]
  refine (potentialForm_splitMetric hP hF (hgF x hx) hζ hw rfl rfl rfl).trans ?_
  simp only [Prod.mk.eta, h1, h2, h3, hga x hx, hge x hx, hgq x hx, him]
  rw [arcForm, ← im_mixed_div_norm (hu1 x hx) (hq _) hq0]
  ring

end Form

section Family

variable {a e q : ℝ × ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (he : ContDiff ℝ ∞ e) (hq : ContDiff ℝ ∞ q)

/-- The derivative in the second variable. -/
theorem deriv_snd {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (x : ℝ × ℝ) :
    deriv (fun u => f (x.1, u)) x.2 = fderiv ℝ f x (0, 1) :=
  ((hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))).deriv

include ha he hq in
/-- The forms on the spheres are exact. -/
theorem exists_primitive_arcForm : ∃ B : ℝ × ℝ → ℝ, ContDiff ℝ ∞ B ∧ ∀ s u,
    HasDerivAt (fun u => B (s, u))
      (arcForm (fun u => a (s, u)) (fun u => e (s, u)) (fun u => q (s, u)) u) u := by
  have h1 : ∀ {f : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      (conj (f x) * deriv (fun u => f (x.1, u)) x.2).im := fun {f} hf => by
    simp only [deriv_snd hf]
    exact Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hf).mul
      ((hf.fderiv_right (by simp)).clm_apply contDiff_const))
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      arcForm (fun u => a (x.1, u)) (fun u => e (x.1, u)) (fun u => q (x.1, u)) x.2 :=
    ((contDiff_const.mul (h1 ha)).add (contDiff_const.mul (h1 he))).add
      ((contDiff_const.mul (contDiff_const.sub (contDiff_snd.pow 2))).mul (h1 hq))
  refine ⟨fun x => ∫ t in (0 : ℝ)..x.2,
    arcForm (fun u => a (x.1, u)) (fun u => e (x.1, u)) (fun u => q (x.1, u)) t,
    Transport.contDiff_integral_ends (P := ℝ × ℝ) (h2.comp (f := fun p : (ℝ × ℝ) × ℝ =>
      (p.1.1, p.2)) (by fun_prop)) contDiff_const contDiff_snd, fun s u => ?_⟩
  exact ((h2.continuous.comp (Continuous.prodMk_right s)).integral_hasStrictDerivAt 0 u).hasDerivAt

end Family

/-- The matrices of spheres over a family of arcs. -/
def arcSphere {V : Type*} (P : V → Matrix (Fin 2) (Fin 2) ℂ) (a e q : ℝ × ℝ → ℂ) (s : ℝ)
    (z : V × EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  crossMatrix (P z.1) (splitPauli (P z.1) z.2) (a (s, splitEntry (P z.1) z.2))
    (e (s, splitEntry (P z.1) z.2)) (q (s, splitEntry (P z.1) z.2))

section Path

variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ} {F₀ A : Set V}
  {P : V → Matrix (Fin 2) (Fin 2) ℂ} {a e q : ℝ × ℝ → ℂ}

omit [FiniteDimensional ℂ V] in
theorem contDiff_arcSphere (hP : ContDiff ℝ ∞ P) (ha : ContDiff ℝ ∞ a) (he : ContDiff ℝ ∞ e)
    (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (uncurry (arcSphere P a e q)) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × (V × EuclideanSpace ℝ (Fin 3)) => P x.2.1 :=
    hP.comp contDiff_snd.fst
  have h2 : ContDiff ℝ ∞ fun x : ℝ × (V × EuclideanSpace ℝ (Fin 3)) =>
      (x.1, splitEntry (P x.2.1) x.2.2) := by
    have h2 := contDiff_splitEntry.comp (h1.prodMk contDiff_snd.snd)
    exact contDiff_fst.prodMk h2
  exact contDiff_crossMatrix.comp (h1.prodMk (contDiff_snd.snd.prodMk ((ha.comp h2).prodMk
    ((he.comp h2).prodMk (hq.comp h2)))))

omit [FiniteDimensional ℂ V] in
/-- The matrices determine the points of the sphere. -/
theorem exists_leftInverse_arcSphere (hP : ContDiff ℝ ∞ P)
    (hF : ∀ Q ∈ F₀, (P Q).trace = 1 ∧ (P Q).det = 0) (hq : ContDiff ℝ ∞ q) {s : ℝ}
    (hq0 : ∀ u, |u| ≤ 1 → q (s, u) ≠ 0) {l : ℂ → ℝ} (hl : ContDiff ℝ ∞ l)
    (hla : ∀ u, |u| ≤ 1 → l (a (s, u)) = u) :
    ∃ R : V × Matrix (Fin 2) (Fin 2) ℂ → EuclideanSpace ℝ (Fin 3), ∀ z ∈ F₀ ×ˢ sphere 0 1,
      DifferentiableAt ℝ R (z.1, arcSphere P a e q s z) ∧ R (z.1, arcSphere P a e q s z) = z.2 := by
  let U : V × Matrix (Fin 2) (Fin 2) ℂ → ℝ := fun y => l ((1 - P y.1) * y.2).trace
  have hP1 : ContDiff ℝ ∞ fun y : V × Matrix (Fin 2) (Fin 2) ℂ => P y.1 := hP.comp contDiff_fst
  have hU : ContDiff ℝ ∞ U :=
    hl.comp ((Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.contDiff.comp
      ((contDiff_const.sub hP1).mul contDiff_snd))
  refine ⟨fun y => crossVector (P y.1) y.2 (U y) (q (s, U y)), fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hF z.1 hz.1
  have hu := (splitEntry_spec h1 h2 (mem_sphere_zero_iff_norm.1 hz.2)).2
  have h3 : U (z.1, arcSphere P a e q s z) = splitEntry (P z.1) z.2 := by
    simp only [U, arcSphere]
    rw [(trace_mul_crossMatrix h1 h2).1, hla _ hu]
  have h4 := hq0 _ hu
  rw [← h3] at h4
  constructor
  · have h5 := (contDiffAt_crossVector h4).comp (z.1, arcSphere P a e q s z)
      (hP1.prodMk (contDiff_snd.prodMk (hU.prodMk
        (hq.comp (contDiff_const.prodMk hU))))).contDiffAt
    exact h5.differentiableAt (by simp)
  · beta_reduce
    rw [h3] at h4 ⊢
    exact crossVector_crossMatrix h1 h2 h4 z.2

/-- The product of the mixed blocks. -/
private theorem trace_mixed_crossMatrix {P : Matrix (Fin 2) (Fin 2) ℂ} (htr : P.trace = 1)
    (hdet : P.det = 0) {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (a e q : ℂ) :
    (P * crossMatrix P (splitPauli P v) a e q * (1 - P) *
      crossMatrix P (splitPauli P v) a e q).trace = q ^ 2 * (1 - splitEntry P v ^ 2) := by
  have hP := mul_self_of_trace_eq_one htr hdet
  obtain ⟨hN, hN', -⟩ := splitPauli_spec P hv
  obtain ⟨h1, h2⟩ := crossMatrix_blocks (N := splitPauli P v) (a := a) (e := e) (q := q) hP
  generalize crossMatrix P (splitPauli P v) a e q = m at h1 h2
  have h3 : (P * m * (1 - P) * m).trace = ((1 - P) * m * P * (P * m * (1 - P))).trace := by
    rw [Matrix.trace_mul_comm]
    have h3 : m * (P * m * (1 - P)) = m * P * (P * m * (1 - P)) := by
      simp only [← Matrix.mul_assoc, Matrix.mul_assoc m P P, hP]
    have h4 : (1 - P) * m * P * (P * m * (1 - P)) = (1 - P) * (m * P * (P * m * (1 - P))) := by
      simp only [Matrix.mul_assoc]
    rw [h4, Matrix.trace_mul_comm (1 - P), h3]
    simp only [Matrix.mul_assoc, one_sub_mul_one_sub hP]
  rw [h3, h1, h2, Matrix.smul_mul, Matrix.mul_smul, mixed_mul_mixed htr hdet hN, hN',
    (splitEntry_spec htr hdet hv).1, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_one, htr]
  simp
  ring

/-- **Spheres over a family of arcs** form paths of submanifolds that are exact for potentials. -/
theorem exists_isPotentialPath_arcSphere (hA : IsExactPath d (fun _ => F₀) A fun _ => id)
    (hP : ContDiff ℂ ω P) (hF : ∀ Q ∈ F₀, (P Q).trace = 1 ∧ (P Q).det = 0) (ha : ContDiff ℝ ∞ a)
    (he : ContDiff ℝ ∞ e) (hq : ContDiff ℝ ∞ q)
    (hq0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, |u| ≤ 1 → q (s, u) ≠ 0)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∃ l : ℂ → ℝ, ContDiff ℝ ∞ l ∧ ∀ u, |u| ≤ 1 → l (a (s, u)) = u)
    {Ψ : V × Matrix (Fin 2) (Fin 2) ℂ → E} (hΨ : ContDiff ℂ ω Ψ)
    {T : Set (V × Matrix (Fin 2) (Fin 2) ℂ)} (hi : InjOn Ψ T)
    (hd : ∀ z ∈ T, Injective (fderiv ℂ Ψ z)) {Φ : ℝ → E → ℝ} {F : ℝ → Set E}
    (hΦ : ∃ N : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ T, Ψ z ∈ F s → ∀ w,
      potentialForm (Φ s) (Ψ z) (fderiv ℂ Ψ z w) =
        N * potentialForm (matrixPotential fun z => splitMetric 1 (P z.1)) z w)
    (hmT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ A ×ˢ sphere 0 1,
      (z.1, arcSphere P a e q s z) ∈ T ∧ Ψ (z.1, arcSphere P a e q s z) ∈ F s) :
    ∃ f, IsPotentialPath (d + 2) F Φ ((fun z => Ψ (z.1, arcSphere P a e q 0 z)) '' A ×ˢ sphere 0 1)
        f ∧ ∀ s, ∀ z ∈ A ×ˢ sphere 0 1,
          f s (Ψ (z.1, arcSphere P a e q 0 z)) = Ψ (z.1, arcSphere P a e q s z) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hAF : A ⊆ F₀ := hA.mapsTo 0 h01
  have hP' : ContDiff ℝ ∞ P := (hP.of_le le_top).restrict_scalars ℝ
  have hμ := contDiff_arcSphere hP' ha he hq
  let L := hermitianProd A realSphere
  let G : ℝ → WithLp 2 (V × EuclideanSpace ℂ (Fin 3)) → V × Matrix (Fin 2) (Fin 2) ℂ := fun s x =>
    (x.fst, arcSphere P a e q s (x.fst, realPart x.snd))
  have hG : ContDiff ℝ ∞ (uncurry G) :=
    (contDiff_withLp_fst.comp contDiff_snd).prodMk (hμ.comp (contDiff_fst.prodMk
      ((contDiff_withLp_fst.comp contDiff_snd).prodMk
        (realPart.contDiff.comp (contDiff_withLp_snd.comp contDiff_snd)))))
  have hΨ' : ContDiff ℝ ∞ Ψ := (hΨ.of_le le_top).restrict_scalars ℝ
  have hΨd : Differentiable ℂ Ψ := hΨ.differentiable (by simp)
  have hΞ : ContDiff ℝ ∞ (uncurry fun s x => Ψ (G s x)) := hΨ'.comp hG
  have hL : ∀ x ∈ L, (x.fst, realPart x.snd) ∈ A ×ˢ sphere 0 1 := fun x hx => ⟨hx.1, hx.2.1⟩
  have hGd := differentiable_of_uncurry hG
  have hd' : ∀ s x v, fderiv ℝ (fun x => Ψ (G s x)) x v =
      fderiv ℂ Ψ (G s x) (fderiv ℝ (G s) x v) := fun s x v =>
    DFunLike.congr_fun (HasFDerivAt.comp x ((hΨd (G s x)).hasFDerivAt.restrictScalars ℝ)
      (hGd s x).hasFDerivAt).fderiv v
  have hG1 : ∀ s x v, (fderiv ℝ (G s) x v).1 = v.fst := fun s x v => by
    have h1 : HasFDerivAt (fun x => (G s x).1) _ x :=
      hasFDerivAt_fst.comp x (hGd s x).hasFDerivAt
    exact DFunLike.congr_fun
      (h1.unique (WithLp.fstL 2 ℝ V (EuclideanSpace ℂ (Fin 3))).hasFDerivAt) v
  have hR : ∀ s ∈ Icc (0 : ℝ) 1, ∃ R : V × Matrix (Fin 2) (Fin 2) ℂ → EuclideanSpace ℝ (Fin 3),
      ∀ x ∈ L, DifferentiableAt ℝ R (G s x) ∧ R (G s x) = realPart x.snd := fun s hs => by
    obtain ⟨l, hl, hla⟩ := hl s hs
    obtain ⟨R, hR⟩ := exists_leftInverse_arcSphere (e := e) hP' hF hq (hq0 s hs) hl hla
    exact ⟨R, fun x hx => hR (x.fst, realPart x.snd) ⟨hAF hx.1, hx.2.1⟩⟩
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => Ψ (G s x)) L := fun s hs x hx y hy hxy => by
    have h1 : G s x = G s y := hi (hmT s hs _ (hL x hx)).1 (hmT s hs _ (hL y hy)).1 hxy
    obtain ⟨R, hR⟩ := hR s hs
    have h2 : realPart x.snd = realPart y.snd :=
      (hR x hx).2.symm.trans ((congrArg R h1).trans (hR y hy).2)
    have h3 : (G s x).1 = (G s y).1 := congrArg Prod.fst h1
    rw [← ofRealCoord_realCoord hx, ← ofRealCoord_realCoord hy, realCoord, realCoord, h2,
      show x.fst = y.fst from h3]
  have himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, ∀ v ∈ tangent L x,
      fderiv ℝ (fun x => Ψ (G s x)) x v = 0 → v = 0 := fun s hs x hx v hv h0 => by
    rw [hd'] at h0
    have h1 : fderiv ℝ (G s) x v = 0 := hd _ (hmT s hs _ (hL x hx)).1 (h0.trans (map_zero _).symm)
    obtain ⟨R, hR⟩ := hR s hs
    have h2 : HasFDerivAt (fun x => R (G s x)) _ x :=
      (hR x hx).1.hasFDerivAt.comp x (hGd s x).hasFDerivAt
    have h3 : HasFDerivAt (fun x : WithLp 2 (V × EuclideanSpace ℂ (Fin 3)) => realPart x.snd) _ x :=
      realPart.hasFDerivAt.comp x (WithLp.sndL 2 ℝ V (EuclideanSpace ℂ (Fin 3))).hasFDerivAt
    have h4 := fderiv_apply_eq_of_eqOn h2.differentiableAt h3.differentiableAt
      (fun x hx => (hR x hx).2) hx hv
    exact eq_zero_of_realCoord hx hv ⟨(hG1 s x v).symm.trans (congrArg Prod.fst h1),
      (DFunLike.congr_fun h3.fderiv v).symm.trans (h4.symm.trans ((DFunLike.congr_fun h2.fderiv
        v).trans ((congrArg (fderiv ℝ R (G s x)) h1).trans (map_zero _))))⟩
  -- the forms
  let u : WithLp 2 (V × EuclideanSpace ℂ (Fin 3)) → ℝ := fun x =>
    splitEntry (P x.fst) (realPart x.snd)
  have hu : ContDiff ℝ ∞ u := by
    have h1 := contDiff_splitEntry.comp ((hP'.comp contDiff_withLp_fst).prodMk
      (realPart.contDiff.comp (contDiff_withLp_snd (E := V) (V := EuclideanSpace ℂ (Fin 3)))))
    exact h1
  obtain ⟨k, hk, hk'⟩ := hA.exact
  obtain ⟨B, hB, hB'⟩ := exists_primitive_arcForm ha he hq
  obtain ⟨N, hN⟩ := hΦ
  have hexact : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, ∀ v ∈ tangent L x,
      potentialForm (Φ s) (Ψ (G s x)) (fderiv ℝ (fun x => Ψ (G s x)) x v) =
        fderiv ℝ (fun x : WithLp 2 (V × EuclideanSpace ℂ (Fin 3)) => N * (k s x.fst + B (s, u x))) x
          v := fun s hs x hx v hv => by
    have hs' : ∀ {f : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ f → Differentiable ℝ fun u => f (s, u) := fun hf =>
      (hf.comp (contDiff_prodMk_right s)).differentiable (by simp)
    have hspec : ∀ x ∈ L, (P x.fst).trace = 1 ∧ (P x.fst).det = 0 ∧ ‖realPart x.snd‖ = 1 :=
      fun x hx => ⟨(hF _ (hAF hx.1)).1, (hF _ (hAF hx.1)).2, mem_sphere_zero_iff_norm.1 hx.2.1⟩
    obtain ⟨h1, h2, h3⟩ := hspec x hx
    have hq1 := hq0 s hs _ (splitEntry_spec h1 h2 h3).2
    obtain ⟨ζ, -, hζ⟩ := exists_circle_crossMatrix (a := a (s, u x)) (e := e (s, u x)) h1 h2
      (realPart x.snd) hq1
    have h4 := potentialForm_of_eqOn (g := G s) (L := L) hP hF (fun x hx => hAF hx.1) (u := u)
      (fun x hx => (splitEntry_spec (hspec x hx).1 (hspec x hx).2.1 (hspec x hx).2.2).2) (hs' ha)
      (hs' he) (hs' hq) (fun x hx => (trace_mul_crossMatrix (hspec x hx).1 (hspec x hx).2.1).1)
      (fun x hx => (trace_mul_crossMatrix (hspec x hx).1 (hspec x hx).2.1).2) (fun x hx =>
        trace_mixed_crossMatrix (hspec x hx).1 (hspec x hx).2.1 (hspec x hx).2.2 _ _ _)
      hx (hGd s x) (hu.differentiable (by simp) x) hq1 hζ hv
    have h5 := (((differentiable_of_uncurry hk s x.fst).hasFDerivAt.comp x
      (WithLp.fstL 2 ℝ V (EuclideanSpace ℂ (Fin 3))).hasFDerivAt).add
        ((hB' s (u x)).comp_hasFDerivAt x (hu.differentiable (by simp) x).hasFDerivAt)).const_mul N
    have h6 := hk' s hs x.fst hx.1 v.fst (tangent_hermitianProd hv).1
    rw [fderiv_id] at h6
    obtain ⟨h7, h8⟩ := hmT s hs _ (hL x hx)
    rw [hd', hN s hs _ h7 h8, h4, hG1]
    refine Eq.trans ?_ (DFunLike.congr_fun h5.fderiv v).symm
    exact congrArg (fun r => N * (r + _)) h6
  obtain ⟨f, hf, hf'⟩ := exists_isPotentialPath (F := F) (Φ := Φ)
    (isCompact_hermitianProd hA.isCompact isCompact_realSphere)
    (isSubmanifold_hermitianProd hA.isSubmanifold isSubmanifold_realSphere) hΞ
    (fun s hs x hx => (hmT s hs _ (hL x hx)).2) hinj himm
    (contDiff_const.mul ((hk.comp (contDiff_fst.prodMk (contDiff_withLp_fst.comp contDiff_snd))).add
      (hB.comp (contDiff_fst.prodMk (hu.comp contDiff_snd))))) hexact
  have h0 : ∀ z ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ofRealCoord z ∈ L ∧
      ∀ s, Ψ (G s (ofRealCoord z)) = Ψ (z.1, arcSphere P a e q s z) := fun z hz =>
    ⟨⟨hz.1, complexify_mem_realSphere hz.2⟩, fun s => by
      change Ψ (z.1, arcSphere P a e q s (z.1, realPart (complexify z.2))) = _
      rw [realPart_complexify]⟩
  have h1 : (fun z => Ψ (z.1, arcSphere P a e q 0 z)) '' A ×ˢ sphere 0 1 =
      (fun x => Ψ (G 0 x)) '' L := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, (h0 z hz).1, (h0 z hz).2 0⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hL x hx, rfl⟩
  rw [h1]
  refine ⟨f, hf, fun s z hz => ?_⟩
  rw [← (h0 z hz).2, ← (h0 z hz).2]
  exact hf' s _ (h0 z hz).1

end Path

end SymplecticKhovanov
