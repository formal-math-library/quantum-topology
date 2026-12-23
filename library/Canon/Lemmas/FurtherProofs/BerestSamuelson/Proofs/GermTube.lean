/-
A tube of a knot along the germ of an annulus.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Skein.LocalizedSkein
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Lasagna.DiffeoIsotopy.Rotation
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.ParallelGerm

/-!
# A tube along the germ of an annulus

The germ of an annulus along a knot in space gives a tube of the knot whose discs meet the annulus
in their real axes: the germ supplies the real direction of the discs and its normal the imaginary
one.

## Main definitions and results

* `Canon.PlatModel.germNormal`, `Canon.PlatModel.germDisc`: the normal of the annulus along the
  knot, and the discs.
* `Canon.PlatModel.IsParallelGerm.exists_parameter`: every parametrisation of the knot is the one
  of the germ after a smooth change of parameter without critical points.
* `Canon.PlatModel.IsParallelGerm.exists_tube_space`,
  `Canon.PlatModel.IsParallelGerm.exists_tube`: the tube in space, and in the 3-sphere.
-/

open scoped Manifold ContDiff
open Set Function Metric

noncomputable section

namespace Canon.PlatModel

/-- A continuous function that gains at least one on each shift by `c` is surjective. -/
theorem surjective_of_add_one_le {φ : ℝ → ℝ} {c : ℝ} (hφ : Continuous φ)
    (h : ∀ t, φ t + 1 ≤ φ (t + c)) : Surjective φ := by
  have hup : ∀ n : ℕ, φ 0 + n ≤ φ (n * c) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := h (n * c)
      push_cast
      rw [show ((n : ℝ) + 1) * c = n * c + c by ring]
      linarith
  have hdown : ∀ n : ℕ, φ (-(n * c)) ≤ φ 0 - n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := h (-((n + 1) * c))
      rw [show -(((n : ℝ) + 1) * c) + c = -(n * c) by ring] at h1
      push_cast
      linarith
  intro y
  obtain ⟨n, hn⟩ := exists_nat_ge (y - φ 0)
  obtain ⟨m, hm⟩ := exists_nat_ge (φ 0 - y)
  exact mem_range_of_exists_le_of_exists_ge hφ ⟨_, (hdown m).trans (by linarith)⟩
    ⟨_, le_trans (by linarith) (hup n)⟩

/-- A smooth function without critical points that changes by integers on the shift by `c` is
surjective. -/
theorem surjective_of_shift {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t, deriv φ t ≠ 0) (h : ∀ t, ∃ k : ℤ, φ (t + c) = φ t + k) : Surjective φ := by
  have hcont : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  -- the derivative has one sign
  have key : ∀ χ : ℝ → ℝ, Continuous χ → (∀ t, 0 < deriv χ t) →
      (∀ t, ∃ k : ℤ, χ (t + c) = χ t + k) → Surjective χ := by
    intro χ hχ hpos hk
    refine surjective_of_add_one_le (c := c) hχ fun t => ?_
    obtain ⟨k, hk⟩ := hk t
    have h1 : χ t < χ (t + c) := strictMono_of_deriv_pos hpos (by linarith)
    rw [hk] at h1 ⊢
    have h2 : (0 : ℝ) < k := by linarith
    have h3 : (1 : ℝ) ≤ k := by exact_mod_cast (Int.cast_pos.1 h2 : 0 < k)
    linarith
  by_cases h0 : 0 < deriv φ 0
  · refine key φ hφ.continuous (fun t => ?_) h
    by_contra ht
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨t, not_lt.1 ht⟩ ⟨0, h0.le⟩
    exact hd s hs
  · have hneg : ∀ t, 0 < deriv (fun t => -φ t) t := by
      intro t
      rw [deriv.fun_neg, neg_pos]
      by_contra ht
      obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨0, not_lt.1 h0⟩ ⟨t, not_lt.1 ht⟩
      exact hd s hs
    have hs := key (fun t => -φ t) hφ.continuous.neg hneg fun t => by
      obtain ⟨k, hk⟩ := h t
      exact ⟨-k, by simp [hk]; ring⟩
    intro y
    obtain ⟨t, ht⟩ := hs (-y)
    exact ⟨t, neg_injective ht⟩

/-- On the real axis the standard map of the plane onto the disc of radius `ε` is a function of one
variable. -/
theorem univBall_ofReal {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) ε (r : ℂ) = ((ε * (r / √(1 + r ^ 2)) : ℝ) : ℂ) := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hε]
  change OpenPartialHomeomorph.unitBallBall (0 : ℂ) ε hε (OpenPartialHomeomorph.univUnitBall _) = _
  rw [OpenPartialHomeomorph.univUnitBall_apply, OpenPartialHomeomorph.unitBallBall_apply,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp [div_eq_inv_mul]

/-- The profile of the discs increases. -/
theorem hasDerivAt_profile (ε r : ℝ) : HasDerivAt (fun r : ℝ => ε * (r / √(1 + r ^ 2)))
    (ε * (1 / ((1 + r ^ 2) * √(1 + r ^ 2)))) r := by
  have hpos : 0 < 1 + r ^ 2 := by positivity
  have hs : √(1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have h2 := (hasDerivAt_id' r).fun_div (h1.sqrt hpos.ne') hs
  refine (h2.const_mul ε).congr_deriv ?_
  have h3 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt hpos.le
  congr 1
  rw [h3]
  field_simp
  rw [h3]
  ring

/-- The cross product of the derivatives of the germ of an annulus along the knot. -/
def germNormal (P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  NormalFrame.crossRight (fderiv ℝ P (s, 0) (0, 1)) (fderiv ℝ P (s, 0) (1, 0))

variable {K' : Canon.Knot} {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

theorem IsParallelGerm.contDiff_fderiv (hP : IsParallelGerm K' P) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ fun s : ℝ => fderiv ℝ P (s, 0) v :=
  (((contDiff_infty_iff_fderiv.1 hP.smooth).2).comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

theorem IsParallelGerm.contDiff_germNormal (hP : IsParallelGerm K' P) :
    ContDiff ℝ ∞ (germNormal P) := by
  have h1 : ∀ i, ContDiff ℝ ∞ fun s : ℝ => fderiv ℝ P (s, 0) (1, 0) i := fun i =>
    contDiff_euclidean.1 (hP.contDiff_fderiv (1, 0)) i
  have h2 : ∀ i, ContDiff ℝ ∞ fun s : ℝ => fderiv ℝ P (s, 0) (0, 1) i := fun i =>
    contDiff_euclidean.1 (hP.contDiff_fderiv (0, 1)) i
  refine contDiff_euclidean.2 fun i => ?_
  have h3 : ∀ s, germNormal P s i = crossProduct (EuclideanSpace.equiv (Fin 3) ℝ
      (fderiv ℝ P (s, 0) (1, 0))) (EuclideanSpace.equiv (Fin 3) ℝ (fderiv ℝ P (s, 0) (0, 1))) i :=
    fun s => rfl
  simp_rw [h3, cross_apply]
  fin_cases i
  · exact ((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))
  · exact ((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))
  · exact ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))

/-- The derivative of the germ of an annulus is periodic. -/
theorem IsParallelGerm.fderiv_periodic (hP : IsParallelGerm K' P) (t u : ℝ) :
    fderiv ℝ P (t + 1, u) = fderiv ℝ P (t, u) := by
  have h : (fun p : ℝ × ℝ => P (p + (1, 0))) = P := by
    funext p
    have hp : p + ((1, 0) : ℝ × ℝ) = (p.1 + 1, p.2) := by ext <;> simp
    rw [hp]
    exact hP.periodic p.1 p.2
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := P) (x := (t, u)) ((1, 0) : ℝ × ℝ)
  rw [h] at h2
  simpa using h2.symm

/-- Discs along the germ of an annulus: the annulus on the real axis, its normal on the imaginary
axis. -/
def germDisc (P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → ℝ) (p : ℝ × ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  P (φ p.1, p.2.re) + p.2.im • germNormal P (φ p.1)

theorem IsParallelGerm.contDiff_germDisc (hP : IsParallelGerm K' P) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (germDisc P φ) := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => φ p.1 := hφ.comp contDiff_fst
  exact (hP.smooth.comp (h1.prodMk hre)).add (him.smul (hP.contDiff_germNormal.comp h1))

/-- The discs along the germ of an annulus are transverse to the knot. -/
theorem IsParallelGerm.exists_equiv_fderiv_germDisc (hP : IsParallelGerm K' P) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {t : ℝ} (ht : deriv φ t ≠ 0) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (germDisc P φ) (t, 0) := by
  set a := fderiv ℝ P (φ t, 0) (1, 0) with ha
  set v := fderiv ℝ P (φ t, 0) (0, 1) with hv
  have hφt : HasFDerivAt φ (fderiv ℝ φ t) t :=
    (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hre : HasFDerivAt (fun p : ℝ × ℂ => p.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    Complex.reCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) (hasFDerivAt_snd (p := ((t, 0) : ℝ × ℂ)))
  have him : HasFDerivAt (fun p : ℝ × ℂ => p.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    Complex.imCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) (hasFDerivAt_snd (p := ((t, 0) : ℝ × ℂ)))
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => φ p.1)
      ((fderiv ℝ φ t).comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) (t, 0) :=
    HasFDerivAt.comp ((t, 0) : ℝ × ℂ) (g := φ) hφt (hasFDerivAt_fst (p := ((t, 0) : ℝ × ℂ)))
  have hPd : HasFDerivAt P (fderiv ℝ P (φ t, 0)) (φ t, (0 : ℂ).re) :=
    (hP.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 := HasFDerivAt.comp ((t, 0) : ℝ × ℂ) (f := fun p : ℝ × ℂ => (φ p.1, p.2.re)) hPd
    (h1.prodMk hre)
  have hN : DifferentiableAt ℝ (fun p : ℝ × ℂ => germNormal P (φ p.1)) (t, 0) :=
    ((hP.contDiff_germNormal.comp (hφ.comp contDiff_fst)).differentiable
      (by simp)).differentiableAt
  have h3 := him.smul hN.hasFDerivAt
  have h4 : HasFDerivAt (germDisc P φ) _ (t, 0) := h2.add h3
  have hval : ∀ p : ℝ × ℂ, fderiv ℝ (germDisc P φ) (t, 0) p =
      (p.1 * deriv φ t) • a + p.2.re • v + p.2.im • NormalFrame.crossRight v a := by
    intro p
    rw [h4.fderiv]
    have h5 : fderiv ℝ P (φ t, 0) (p.1 * deriv φ t, p.2.re) =
        (p.1 * deriv φ t) • a + p.2.re • v := by
      rw [ha, hv, ← map_smul, ← map_smul, ← map_add]
      simp
    simp [h5, fderiv_eq_smul_deriv, germNormal, ← ha, ← hv]
  have hind := hP.independent (φ t)
  rw [← ha, ← hv, LinearIndependent.pair_iff] at hind
  have h0 : a ≠ 0 := fun h0 => by simpa using (hind 1 0 (by simp [h0])).1
  have hav : ∀ r : ℝ, v ≠ r • a := fun r hr => by simpa using (hind (-r) 1 (by simp [hr])).2
  have hinj : Function.Injective
      (fderiv ℝ (germDisc P φ) (t, 0) : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hp' := (hval p).symm.trans hp
    obtain ⟨h1, h2, h3⟩ := NormalFrame.eq_zero_of_combination_eq_zero h0 hav hp'
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_right ht) (Complex.ext h2 h3)
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  exact ⟨(LinearMap.linearEquivOfInjective _ hinj hfin).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun p => rfl⟩

/-- The parameter of a parametrisation of the knot along the germ of an annulus. -/
theorem IsParallelGerm.exists_parameter (hP : IsParallelGerm K' P)
    (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hM : M.carrier = K'.1.image) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, deriv φ t ≠ 0) ∧ ∀ t, M 0 t = P (φ t, 0) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the core of the germ with period `2π`
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => P (s / (2 * Real.pi), 0) with hγdef
  have hγ : ContDiff ℝ ∞ γ :=
    hP.smooth.comp ((contDiff_id.div_const _).prodMk contDiff_const)
  have hper : Function.Periodic γ (2 * Real.pi) := fun s => by
    simp only [hγdef]
    rw [add_div, div_self hpi.ne', hP.periodic]
  have hcore : ∀ s, HasDerivAt (fun s => P (s, 0)) (fderiv ℝ P (s, 0) (1, 0)) s := fun s =>
    ((hP.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s 0))
  have hne : ∀ s, fderiv ℝ P (s, 0) (1, 0) ≠ 0 := fun s => (hP.independent s).ne_zero 0
  have hγd : ∀ s, deriv γ s ≠ 0 := by
    intro s
    have h := (hcore (s / (2 * Real.pi))).scomp s ((hasDerivAt_id' s).div_const (2 * Real.pi))
    have h' : deriv γ s = _ := h.deriv
    rw [h']
    exact smul_ne_zero (by positivity) (hne _)
  have hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro s t h
    obtain ⟨k, hk⟩ := hP.injective _ _ h.symm
    refine ⟨k, ?_⟩
    field_simp at hk
    linarith
  have hrange : range (M 0) ⊆ range γ := by
    have h1 : range (M 0) ⊆ M.carrier := subset_iUnion (fun i => range (M i)) 0
    rw [hM, ← hP.range_eq] at h1
    refine h1.trans ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨s * (2 * Real.pi), by simp only [hγdef]; rw [mul_div_cancel_right₀ _ hpi.ne']⟩
  obtain ⟨φ, hφ, hφM⟩ := Knot.Link.exists_contDiff_lift_of_range_subset hγ hper hγd hinj
    (M.contDiff 0) hrange
  have hφd : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
  refine ⟨fun t => φ t / (2 * Real.pi), hφ.div_const _, fun t h0 => ?_, hφM⟩
  rw [deriv_div_const, div_eq_zero_iff, or_iff_left hpi.ne'] at h0
  apply M.deriv_ne_zero 0 t
  have h : M 0 = γ ∘ φ := funext hφM
  rw [h, (((hγ.differentiable (by simp)).differentiableAt.hasDerivAt).scomp t (hφd t)).deriv, h0,
    zero_smul]

/-- A tube in space along the germ of an annulus. -/
theorem IsParallelGerm.exists_tube_space (hP : IsParallelGerm K' P)
    (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hM : M.carrier = K'.1.image) :
    ∃ (T : Knot.Tube M) (φ ψ : ℝ → ℝ), ContDiff ℝ ∞ φ ∧ Surjective φ ∧ (∀ t, deriv φ t ≠ 0) ∧
      ContDiff ℝ ∞ ψ ∧ (∀ r, 0 < deriv ψ r) ∧ ψ 0 = 0 ∧
      ∀ t r : ℝ, T 0 (t, (r : ℂ)) = P (φ t, ψ r) := by
  obtain ⟨φ, hφ, hφd, hφM⟩ := hP.exists_parameter M hM
  have hshift : ∀ t, ∃ k : ℤ, φ (t + 2 * Real.pi) = φ t + k := fun t =>
    hP.injective _ _ (by rw [← hφM, ← hφM, M.periodic 0 t])
  have hnat : ∀ (k : ℤ) (s u : ℝ), P (s + k, u) = P (s, u) := fun k s u => by
    have h : Function.Periodic (fun s => P (s, u)) 1 := fun s => hP.periodic s u
    simpa using h.int_mul k s
  have hnormal : ∀ (k : ℤ) (s : ℝ), germNormal P (s + k) = germNormal P s := fun k s => by
    have h : Function.Periodic (germNormal P) 1 := fun s => by
      rw [germNormal, hP.fderiv_periodic, germNormal]
    simpa using h.int_mul k s
  obtain ⟨ε, hε, -, T, hT⟩ := Knot.Tube.exists_eq_comp_univBall M (fun _ => germDisc P φ)
    (fun _ => hP.contDiff_germDisc hφ)
    (fun _ t z => by
      obtain ⟨k, hk⟩ := hshift t
      simp only [germDisc, hk, hnat, hnormal])
    (fun i t => by rw [Subsingleton.elim i 0, hφM]; simp [germDisc])
    (fun _ t => hP.exists_equiv_fderiv_germDisc hφ (hφd t)) one_pos
  have hpos : ∀ r : ℝ, 0 < 1 + r ^ 2 := fun r => by positivity
  refine ⟨T, φ, fun r => ε * (r / √(1 + r ^ 2)), hφ,
    surjective_of_shift Real.two_pi_pos hφ hφd hshift, hφd, ?_, fun r => ?_, by simp,
    fun t r => ?_⟩
  · exact contDiff_const.mul (contDiff_id.div
      ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun r => (hpos r).ne')
      fun r => (Real.sqrt_pos.2 (hpos r)).ne')
  · rw [(hasDerivAt_profile ε r).deriv]
    have := hpos r
    positivity
  · rw [hT, univBall_ofReal hε]
    simp only [germDisc, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]

/-- **A tube along the germ of an annulus.** -/
theorem IsParallelGerm.exists_tube {K' : Canon.Knot} {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hP : IsParallelGerm K' P) {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hg : g '' K.carrier = K'.1.sphereImage) :
    ∃ (T : Knot.Tube K) (φ ψ : ℝ → ℝ), ContDiff ℝ ∞ φ ∧ Surjective φ ∧ (∀ t, deriv φ t ≠ 0) ∧
      ContDiff ℝ ∞ ψ ∧ (∀ r, 0 < deriv ψ r) ∧ ψ 0 = 0 ∧
      ∀ t r : ℝ, g (T 0 (t, (r : ℂ))) = toSphereThree (P (φ t, ψ r)) := by
  have hgd : ∀ (h : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x, Injective (mfderiv (𝓡 3) (𝓡 3) h x) :=
    fun h x => (h.mfderivToContinuousLinearEquiv (by simp) x).injective
  set L := K.map g g.contMDiff g.injective (hgd g) with hL
  have hLc : L.carrier = Canon.toSphereThree '' K'.1.image := (K.carrier_map _ _ _ _).trans hg
  obtain ⟨M, hM⟩ := Lasagna.exists_toSphere_eq L fun i t h => by
    have h1 : L i t ∈ L.carrier := L.apply_mem_carrier i t
    rw [hLc, Knot.toSphereThree_eq_stereoInv] at h1
    obtain ⟨y, -, hy⟩ := h1
    have h2 : Knot.stereoInv y ∈ ({Knot.spherePole}ᶜ : Set _) := by
      rw [← Knot.range_stereoInv_eq_compl_pole]
      exact ⟨y, rfl⟩
    exact h2 (hy.trans h)
  have hMc : M.carrier = K'.1.image := by
    have h1 : M.toSphere.carrier = Knot.stereoInv '' M.carrier := Knot.Link.carrier_map _ _ _ _ _
    rw [hM, hLc, Knot.toSphereThree_eq_stereoInv] at h1
    exact (Knot.stereoInv_injective.image_injective h1).symm
  obtain ⟨T, φ, ψ, hφ, hs, hφd, hψ, hψd, hψ0, hT⟩ := hP.exists_tube_space M hMc
  refine ⟨(T.toSphere.map g.symm g.symm.contMDiff g.symm.injective (hgd g.symm)).copy K
    fun i t => ?_, φ, ψ, hφ, hs, hφd, hψ, hψd, hψ0, fun t r => ?_⟩
  · have h1 : M.toSphere i t = g (K i t) := by rw [hM]; rfl
    exact (g.symm_apply_apply (K i t)).symm.trans (congrArg g.symm h1.symm)
  · rw [← hT, Knot.toSphereThree_eq_stereoInv]
    exact g.apply_symm_apply _

end Canon.PlatModel

end
