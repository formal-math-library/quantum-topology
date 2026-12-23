import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.Brieskorn.Chart
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SeifertBlocks.Coordinates

/-!
# The solid tori of a Brieskorn manifold

The solid torus around the exceptional orbit `i` is glued to the coordinates over the plane
without two points by the slope `-u i / p i`; near the core it is the map of the scaled section.

## Main definitions

* `FurtherProofs.DInvariant.Manifold3.sectionPoint`, `Manifold3.torusLog`,
  `FurtherProofs.DInvariant.Manifold3.torusMap`

## Main results

* `FurtherProofs.DInvariant.Manifold3.sectionPoint_eq_iff`,
  `FurtherProofs.DInvariant.Manifold3.torusMap_exp`,
  `FurtherProofs.DInvariant.Manifold3.torusMap_eq_core`
* `FurtherProofs.DInvariant.Manifold3.contMDiff_torusMap`,
  `FurtherProofs.DInvariant.Manifold3.preserves_torusMap` -/

open scoped Manifold ContDiff Topology ComplexConjugate

open Module Complex Set Filter Function Metric

open Manifold3.SeifertBlocks (flatCircle)
open FurtherProofs.DInvariant.Manifold3.SeifertBlocks (cusp)

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

variable {p : Fin 3 → ℕ} {u : Fin 3 → ℤ} {M : Type*} [Nonempty M] {F : M → EuclideanSpace ℂ (Fin 3)}

/-- The point over `ζ` moved by the angle `φ` along the circle action. -/
def sectionPoint (p : Fin 3 → ℕ) (u : Fin 3 → ℤ) (F : M → EuclideanSpace ℂ (Fin 3))
    (x : ℝ × ℂ) : M :=
  brieskornLift p F (sectionVector p u x)

/-- The flattened gluing of the `i`-th solid torus, in a logarithm of its second coordinate. -/
def torusGlue (p : Fin 3 → ℕ) (u : Fin 3 → ℤ) (i : Fin 3) (x : ℝ × ℂ) : ℝ × ℂ :=
  (((-u i : ℤ) : ℝ) * x.2.im + ((-endExponent p u i i : ℤ) : ℝ) * x.1,
    flatCircle (fun j => (p j : ℤ)) i x.2.re
      (((p i : ℤ) : ℝ) * x.2.im + ((-(brieskornWeight p i : ℤ) : ℤ) : ℝ) * x.1))

/-- The `i`-th solid torus. -/
def torusMap (p : Fin 3 → ℕ) (u : Fin 3 → ℤ) (F : M → EuclideanSpace ℂ (Fin 3)) (i : Fin 3)
    (x : ℝ × ℂ) : M :=
  if x.2 = 0 then brieskornLift p F (coreMap p u i x)
  else sectionPoint p u F (torusGlue p u i (x.1, Complex.log x.2))

variable (hu : ∑ i, u i * brieskornWeight p i = 1) (hp : ∀ i, 0 < p i)
  (hrange : range F = brieskornLink p)

include hp in
omit [Nonempty M] in
/-- The multiplicities are positive as integers. -/
theorem multiplicity_pos (i : Fin 3) : (0 : ℤ) < (p i : ℤ) := by exact_mod_cast hp i

include hp in
omit [Nonempty M] in
/-- The gluing runs in the coordinates. -/
theorem torusGlue_mem (i : Fin 3) (x : ℝ × ℂ) : torusGlue p u i x ∈ sectionDomain :=
  ⟨mem_univ _, SeifertBlocks.flatCircle_mem (multiplicity_pos hp) i _ _⟩

include hu hp hrange in
/-- **The fibres over the plane without two points**: two coordinates with one point differ by a
period of the angle. -/
theorem sectionPoint_eq_iff {x y : ℝ × ℂ} (hx : x ∈ sectionDomain) (hy : y ∈ sectionDomain) :
    sectionPoint p u F x = sectionPoint p u F y ↔
      x.2 = y.2 ∧ ∃ k : ℤ, x.1 - y.1 = k * (2 * Real.pi) := by
  rw [sectionPoint, sectionPoint, brieskornLift_eq_iff hp hrange (sectionVector_mem hu hp hx)
    (sectionVector_mem hu hp hy)]
  constructor
  · rintro ⟨r, hr⟩
    have hj : ∀ j, cexp ((brieskornWeight p j : ℂ) * ((y.1 : ℂ) * I)) * brieskornSection p u y.2 j =
        cexp ((brieskornWeight p j : ℂ) * (r + (x.1 : ℂ) * I)) * brieskornSection p u x.2 j :=
      fun j => by
        have := congrArg (fun z : (EuclideanSpace ℂ (Fin 3)) => z j) hr
        simpa only [sectionVector, weightScale_weightScale, weightScale_apply] using this
    set S : ℂ → ℂ := fun ζ =>
      ζ ^ (-(u 1 * brieskornWeight p 1)) * (1 - ζ) ^ (-(u 2 * brieskornWeight p 2))
    have hpow : ∀ j, cexp ((∏ k, p k : ℕ) * ((y.1 : ℂ) * I)) * (S y.2 * ![-1, y.2, 1 - y.2] j) =
        cexp ((∏ k, p k : ℕ) * (r + (x.1 : ℂ) * I)) * (S x.2 * ![-1, x.2, 1 - x.2] j) := by
      intro j
      have h := congrArg (· ^ p j) (hj j)
      simp only [mul_pow, ← Complex.exp_nat_mul, brieskornSection_pow hu hp hx.2,
        brieskornSection_pow hu hp hy.2] at h
      rw [show ((∏ k, p k : ℕ) : ℂ) = (p j : ℂ) * (brieskornWeight p j : ℂ) by
        rw [← brieskornWeight_mul p j]; push_cast; ring, mul_assoc (p j : ℂ),
        mul_assoc (p j : ℂ)]
      exact h
    have hSy : S y.2 ≠ 0 := by
      have hζ := hy.2
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hζ
      exact mul_ne_zero (zpow_ne_zero _ hζ.1) (zpow_ne_zero _ (sub_ne_zero.2 (Ne.symm hζ.2)))
    have h0 := hpow 0
    have h1 := hpow 1
    simp at h0 h1
    have hζ : x.2 = y.2 := by
      refine mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero
        (((∏ k, p k : ℕ) : ℂ) * ((y.1 : ℂ) * I))) hSy) ?_
      push_cast
      linear_combination x.2 * h0 - h1
    refine ⟨hζ, ?_⟩
    have hm : ∀ j, ∃ m : ℤ, (brieskornWeight p j : ℝ) * (x.1 - y.1) = m * (2 * Real.pi) := by
      intro j
      have h := hj j
      rw [hζ] at h
      have he := mul_right_cancel₀ (brieskornSection_ne_zero hy.2 j) h
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
      refine ⟨-m, ?_⟩
      have := congrArg Complex.im hm
      simp at this
      push_cast
      linear_combination -this
    choose m hm using hm
    refine ⟨∑ j, u j * m j, ?_⟩
    have hu' := congrArg (Int.cast : ℤ → ℝ) hu
    push_cast at hu' ⊢
    simp only [Fin.sum_univ_three] at hu' ⊢
    linear_combination (u 0 : ℝ) * hm 0 + (u 1 : ℝ) * hm 1 + (u 2 : ℝ) * hm 2 -
      (x.1 - y.1) * hu'
  · rintro ⟨hζ, k, hk⟩
    refine ⟨0, ?_⟩
    rw [ofReal_zero, weightScale_zero]
    ext j
    simp only [sectionVector, weightScale_apply, hζ]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(brieskornWeight p j * k : ℤ), ?_⟩
    have hk' := congrArg (Complex.ofReal : ℝ → ℂ) hk
    push_cast at hk' ⊢
    linear_combination (-(brieskornWeight p j : ℂ) * I) * hk'

omit [Nonempty M] in
/-- The flattened circles are periodic. -/
theorem flatCircle_add_int (β : Fin 3 → ℤ) (i : Fin 3) (s χ : ℝ) (m : ℤ) :
    flatCircle β i s (χ + m * (2 * Real.pi)) = flatCircle β i s χ := by
  have h : ∀ ε : ℤ, cexp ((ε : ℂ) * ((χ + m * (2 * Real.pi) : ℝ) : ℂ) * I) =
      cexp ((ε : ℂ) * (χ : ℂ) * I) := fun ε =>
    Complex.exp_eq_exp_iff_exists_int.2 ⟨ε * m, by push_cast; ring⟩
  have h1 := h 1
  have h2 := h (-1)
  simp at h1 h2
  fin_cases i <;> simp [flatCircle, h1, h2]

include hu hp hrange in
/-- The gluing in two logarithms of one number gives one point. -/
theorem torusMap_exp (i : Fin 3) (t : ℝ) (L : ℂ) :
    torusMap p u F i (t, cexp L) = sectionPoint p u F (torusGlue p u i (t, L)) := by
  rw [torusMap, if_neg (Complex.exp_ne_zero L)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log (Complex.exp_ne_zero L))
  rw [sectionPoint_eq_iff hu hp hrange (torusGlue_mem hp i _) (torusGlue_mem hp i _)]
  have hre : (Complex.log (cexp L)).re = L.re := by rw [hm]; simp
  have him : (Complex.log (cexp L)).im = L.im + m * (2 * Real.pi) := by rw [hm]; simp
  refine ⟨?_, -u i * m, ?_⟩
  · simp only [torusGlue, hre, him]
    conv_rhs => rw [← flatCircle_add_int (fun j => (p j : ℤ)) i L.re _ (p i * m)]
    congr 1
    push_cast
    ring
  · simp only [torusGlue, him]
    push_cast
    ring

include hu hp hrange in
/-- **Near the core the solid torus is the map of the scaled section.** -/
theorem torusMap_eq_core (i : Fin 3) {x : ℝ × ℂ} (hx : x ∈ coreDomain) :
    torusMap p u F i x = brieskornLift p F (coreMap p u i x) := by
  obtain ⟨t, w⟩ := x
  rcases eq_or_ne w 0 with rfl | hw
  · rw [torusMap, if_pos rfl]
  have hmem := torusGlue_mem (u := u) hp i (t, Complex.log w)
  rw [torusMap, if_neg hw, sectionPoint, eq_comm, brieskornLift_eq_iff hp hrange
    (coreMap_mem hu hp hx) (sectionVector_mem hu hp hmem)]
  have hle : (Complex.log w).re ≤ 0 := by
    rw [Complex.log_re]
    exact Real.log_nonpos (norm_nonneg w) (mem_ball_zero_iff.1 hx.2).le
  refine ⟨-(u i : ℝ) * (Complex.log w).re, ?_⟩
  have h := weightScale_brieskornSection_cusp hu hp i t (Complex.log w).re (Complex.log w).im
  rw [Complex.re_add_im, Complex.exp_log hw] at h
  rw [sectionVector, torusGlue, SeifertBlocks.flatCircle_of_nonpos (multiplicity_pos hp) i hle]
  simpa using h

omit [Nonempty M] in
/-- The flattened circles are smooth in the parameter and the angle. -/
theorem contDiff_flatCircle (β : Fin 3 → ℤ) :
    ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => flatCircle β i q.1 q.2 := by
  have ho : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      ((4 / 3 * SeifertBlocks.outerProfile (β 0) q.1 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp
      (contDiff_const.mul ((SeifertBlocks.contDiff_outerProfile _).comp contDiff_fst))
  have hi : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      ((4 / 3 * SeifertBlocks.innerProfile k q.1 : ℝ) : ℂ) := fun k =>
    ofRealCLM.contDiff.comp
      (contDiff_const.mul ((SeifertBlocks.contDiff_innerProfile k).comp contDiff_fst))
  have hp : ContDiff ℝ ∞ fun q : ℝ × ℝ => cexp ((q.2 : ℂ) * I) :=
    ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
  have hm : ContDiff ℝ ∞ fun q : ℝ × ℝ => cexp (-(q.2 : ℂ) * I) :=
    ((ofRealCLM.contDiff.comp contDiff_snd).neg.mul contDiff_const).cexp
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    and_true]
  exact ⟨ho.mul hp, (hi _).mul hm, contDiff_const.add ((hi _).mul hm)⟩

omit [Nonempty M] in
/-- The gluing is smooth. -/
theorem contDiff_torusGlue (i : Fin 3) : ContDiff ℝ ∞ (torusGlue p u i) := by
  have him : ContDiff ℝ ∞ fun y : ℝ × ℂ => y.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hre : ContDiff ℝ ∞ fun y : ℝ × ℂ => y.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hlin : ∀ c d : ℝ, ContDiff ℝ ∞ fun y : ℝ × ℂ => c * y.2.im + d * y.1 := fun c d =>
    (contDiff_const.mul him).add (contDiff_const.mul contDiff_fst)
  unfold torusGlue
  exact (hlin _ _).prodMk
    (ContDiff.comp (f := fun y : ℝ × ℂ => (y.2.re, ((p i : ℤ) : ℝ) * y.2.im +
        ((-(brieskornWeight p i : ℤ) : ℤ) : ℝ) * y.1))
      (contDiff_flatCircle (fun j => (p j : ℤ)) i) (hre.prodMk (hlin _ _)))

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (hF : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ F)
  (hor : IsLinkOrientationAlong p F o)

include hu hp hrange hF in
/-- The coordinates are smooth. -/
theorem contMDiffAt_sectionPoint {x : ℝ × ℂ} (hx : x ∈ sectionDomain) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sectionPoint p u F) x :=
  contMDiffAt_brieskornLift hp hrange hF isOpen_sectionDomain
    (fun _ hy => contDiffAt_sectionVector hy) (fun _ hy => sectionVector_mem hu hp hy) hx

include hu hp hrange in
omit [TopologicalSpace M] in
/-- Near a point off the core the solid torus is the gluing in a branch of the logarithm. -/
theorem torusMap_eventuallyEq (i : Fin 3) {x : ℝ × ℂ} (hx : x.2 ≠ 0) :
    torusMap p u F i =ᶠ[𝓝 x]
      sectionPoint p u F ∘ fun y : ℝ × ℂ =>
        torusGlue p u i (y.1, Complex.log (y.2 / x.2) + Complex.log x.2) := by
  filter_upwards [(isOpen_compl_singleton.preimage continuous_snd).mem_nhds hx] with y hy
  have he : cexp (Complex.log (y.2 / x.2) + Complex.log x.2) = y.2 := by
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hy hx), Complex.exp_log hx,
      div_mul_cancel₀ _ hx]
  conv_lhs => rw [← Prod.mk.eta (p := y), ← he]
  exact torusMap_exp hu hp hrange i y.1 _

omit [Nonempty M] in
/-- A branch of the logarithm has the differential `1 / w`. -/
theorem hasFDerivAt_logBranch {x : ℝ × ℂ} (hx : x.2 ≠ 0) :
    HasFDerivAt (fun y : ℝ × ℂ => Complex.log (y.2 / x.2) + Complex.log x.2)
      (x.2⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℂ) x := by
  have h := ((((hasDerivAt_id x.2).div_const x.2).clog
    (by simp [hx])).add_const (Complex.log x.2)).hasFDerivAt.restrictScalars ℝ
  refine (h.comp x hasFDerivAt_snd).congr_fderiv ?_
  ext <;> simp [hx, mul_comm]

include hu hp hrange hF in
/-- **The solid tori are smooth.** -/
theorem contMDiff_torusMap (i : Fin 3) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (torusMap p u F i) := fun x => by
  rcases eq_or_ne x.2 0 with hx | hx
  · have hmem : x ∈ coreDomain := ⟨mem_univ _, by simp [hx]⟩
    refine (contMDiffAt_brieskornLift hp hrange hF isOpen_coreDomain
      (fun _ hy => contDiffAt_coreMap hp hy) (fun _ hy => coreMap_mem (u := u) (i := i) hu hp hy)
      hmem).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_coreDomain.mem_nhds hmem] with y hy using
      torusMap_eq_core hu hp hrange i hy
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ (torusMap_eventuallyEq hu hp hrange i hx)
    have hlog : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => Complex.log (y.2 / x.2)) x :=
      ContDiffAt.comp (f := fun y : ℝ × ℂ => y.2 / x.2) x
        ((Complex.contDiffAt_log (n := ∞) (by simp [hx])).restrict_scalars ℝ)
        (contDiffAt_snd.div_const _)
    have hg : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ =>
        torusGlue p u i (y.1, Complex.log (y.2 / x.2) + Complex.log x.2)) x :=
      ContDiffAt.comp (g := torusGlue p u i) x (contDiff_torusGlue i).contDiffAt
        (contDiffAt_fst.prodMk (hlog.add contDiffAt_const))
    exact ContMDiffAt.comp (g := sectionPoint p u F) x
      (contMDiffAt_sectionPoint hu hp hrange hF (torusGlue_mem hp i _)) hg.contMDiffAt

include hu hp hrange hF hor in
/-- The differentials of the solid tori are bijective. -/
theorem bijective_mfderiv_torusMap (i : Fin 3) (hi : 2 ≤ p i) (x : ℝ × ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (torusMap p u F i) x) := by
  obtain ⟨t, w⟩ := x
  rcases eq_or_ne w 0 with rfl | hw
  · refine SurgeryData.bijective_mfderiv_of_preservesAt (o := Manifold.Orientation.ofModel
      𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) (o' := o) ?_
    refine (preservesAt_coreMap hu hp hrange hF hor i hi t).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_coreDomain.mem_nhds ⟨mem_univ _, mem_ball_self one_pos⟩] with y hy
      using (torusMap_eq_core hu hp hrange i hy).symm
  · rw [(torusMap_eventuallyEq hu hp hrange i (x := (t, w)) hw).mfderiv_eq]
    set L := Complex.log w
    set g : ℝ × ℂ → ℝ × ℂ := fun y =>
      torusGlue p u i (y.1, Complex.log (y.2 / w) + L) with hg
    obtain ⟨Λ, hΛ, hΛ'⟩ := SeifertBlocks.exists_hasFDerivAt_flatCircle (multiplicity_pos hp) i
      L.re (((p i : ℤ) : ℝ) * L.im + ((-(brieskornWeight p i : ℤ) : ℤ) : ℝ) * t)
    set α : ℝ := ((-u i : ℤ) : ℝ)
    set a : ℝ := ((-endExponent p u i i : ℤ) : ℝ)
    set β : ℝ := ((p i : ℤ) : ℝ)
    set b : ℝ := ((-(brieskornWeight p i : ℤ) : ℤ) : ℝ)
    have hdet : α * b - β * a = 1 := by
      have := endExponent_mul hu i i
      rw [if_pos rfl] at this
      have := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at this
      simp only [α, a, β, b]
      push_cast
      linear_combination this
    set ℓ : ℝ × ℂ →L[ℝ] ℂ := w⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℂ
    set f₁ : ℝ × ℂ →L[ℝ] ℝ := α • Complex.imCLM.comp ℓ + a • ContinuousLinearMap.fst ℝ ℝ ℂ
    set f₂ : ℝ × ℂ →L[ℝ] ℝ × ℝ := (Complex.reCLM.comp ℓ).prod
      (β • Complex.imCLM.comp ℓ + b • ContinuousLinearMap.fst ℝ ℝ ℂ)
    have hlog : HasFDerivAt (fun y : ℝ × ℂ => Complex.log (y.2 / w) + L) ℓ (t, w) :=
      hasFDerivAt_logBranch (x := (t, w)) hw
    have hval : Complex.log (w / w) + L = L := by simp [hw]
    have hd : HasFDerivAt g (f₁.prod (Λ.comp f₂)) (t, w) := by
      have h1 : HasFDerivAt (fun y : ℝ × ℂ => α * (Complex.log (y.2 / w) + L).im + a * y.1) f₁
          (t, w) :=
        ((Complex.imCLM.hasFDerivAt.comp (t, w) hlog).const_mul α).add
          (hasFDerivAt_fst.const_mul a)
      have h2 : HasFDerivAt (fun y : ℝ × ℂ => ((Complex.log (y.2 / w) + L).re,
          β * (Complex.log (y.2 / w) + L).im + b * y.1)) f₂ (t, w) :=
        (Complex.reCLM.hasFDerivAt.comp (t, w) hlog).prodMk
          (((Complex.imCLM.hasFDerivAt.comp (t, w) hlog).const_mul β).add
            (hasFDerivAt_fst.const_mul b))
      have hΛ'' : HasFDerivAt
          (fun q : ℝ × ℝ => flatCircle (fun j => (p j : ℤ)) i q.1 q.2) Λ
          ((Complex.log (w / w) + L).re, β * (Complex.log (w / w) + L).im + b * t) := by
        rw [hval]; exact hΛ'
      have h3 := HasFDerivAt.comp
        (f := fun y : ℝ × ℂ => ((Complex.log (y.2 / w) + L).re,
          β * (Complex.log (y.2 / w) + L).im + b * y.1)) (t, w) hΛ'' h2
      exact h1.prodMk h3
    have hinj : Injective (fderiv ℝ g (t, w)) := by
      rw [hd.fderiv, injective_iff_map_eq_zero]
      rintro ⟨s, v⟩ h
      have h1 : α * (w⁻¹ * v).im + a * s = 0 := by simpa [f₁, ℓ] using congrArg Prod.fst h
      have h2 := hΛ ((congrArg Prod.snd h).trans (map_zero Λ).symm)
      have h3 : (w⁻¹ * v).re = 0 := by simpa [f₂, ℓ] using congrArg Prod.fst h2
      have h4 : β * (w⁻¹ * v).im + b * s = 0 := by simpa [f₂, ℓ] using congrArg Prod.snd h2
      have hθ : (w⁻¹ * v).im = 0 := by
        linear_combination b * h1 - a * h4 - (w⁻¹ * v).im * hdet
      have hs : s = 0 := by linear_combination α * h4 - β * h1 - s * hdet
      have hv : w⁻¹ * v = 0 := Complex.ext (by simpa using h3) (by simpa using hθ)
      exact Prod.ext hs ((mul_eq_zero.1 hv).resolve_left (inv_ne_zero hw))
    rw [mfderiv_comp (f := g) (g := sectionPoint p u F) (t, w) ((contMDiffAt_sectionPoint hu hp
      hrange hF (torusGlue_mem hp i _)).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
    exact (SurgeryData.bijective_mfderiv_of_preservesAt
      (preservesAt_sectionVector hu hp hrange hF hor (torusGlue_mem hp i _))).comp
      ⟨hinj, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ g (t, w) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ))).1 hinj⟩

include hu hp hrange hF hor in
/-- **The solid tori are positive.** -/
theorem preserves_torusMap (i : Fin 3) (hi : 2 ≤ p i) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves o
      (torusMap p u F i) := fun x => by
  refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (contMDiff_torusMap hu hp hrange hF i y).of_le (by simp))
    (fun y _ => bijective_mfderiv_torusMap hu hp hrange hF hor i hi y)
    (mem_univ ((0 : ℝ), (0 : ℂ))) ?_ (mem_univ x)
  refine (preservesAt_coreMap hu hp hrange hF hor i hi 0).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_coreDomain.mem_nhds ⟨mem_univ _, mem_ball_self one_pos⟩] with y hy
    using (torusMap_eq_core hu hp hrange i hy).symm

end FurtherProofs.DInvariant.Manifold3
