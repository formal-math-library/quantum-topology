/-
The region of a step at the seam inside the band of the meridian.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.UprightWedge
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleWindowRegion
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.PairedStrands
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductBands
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.StepFamilies

/-!
# The triangle of a step at the seam

Two steps at the seam cross in the band of the meridian on both sides of its core, which is
between the crossings.  Over the heights from the core to either crossing the angles between the
two strands, a little widened, are free of the other strands and less than a turn.  In the
coordinates with the first strand as the axis and the heights reversed, turned by half a turn
left of the core, the core is upright.  So where the strands are in the order of a graph rising
from that crossing, what lies between them is the region of a small translate, which meets the
cores only in its short side.

## Main definitions

* `KnotFloer.SurgeryFormula.meridianLens`: the points between two strands up to a height.

## Main results

* `KnotFloer.SurgeryFormula.band_mem_meridianLens_iff`: its points in the band.
* `KnotFloer.SurgeryFormula.exists_strands_margin`: the margin beside two crossing strands.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_seamRegion`: the region, on either side.
* `KnotFloer.SurgeryFormula.stepLevel_seam_lt`: the order of two steps of the seam at the core.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.HS HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBand IsPositiveAt bandDeriv)

noncomputable section

namespace KnotFloer.SurgeryFormula

variable {μ : ℝ} {A B : ℝ → ℝ}

/-- The tilt has non-zero slope at zero. -/
theorem hasDerivAt_pairTilt_zero (hμ : 0 < μ) :
    HasDerivAt (pairTilt μ) (1 / (2 * pairWidth μ 0)) 0 := by
  have hw := pairWidth_pos hμ (0 : ℝ)
  have hd : HasDerivAt (fun D => D / (2 * pairWidth μ D)) (1 / (2 * pairWidth μ 0)) 0 := by
    refine ((hasDerivAt_id' (0 : ℝ)).div
      ((((contDiff_pairWidth hμ).differentiable (by simp) 0).hasDerivAt).const_mul 2)
      (by positivity)).congr_deriv ?_
    field_simp
    ring
  refine ((Real.hasDerivAt_tan (x := (0 : ℝ) / (2 * pairWidth μ 0)) (by simp)).comp 0
    hd).congr_deriv ?_
  simp

/-- The coordinates in which the strand `A` is the axis and the height is reversed, read in the
band. -/
def meridianCoord (A B : ℝ → ℝ) (μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (pairAngle 1 (fun y => B (-y)) (fun y => A (-y)) μ 1 p, -p.1)

/-- The height of the strand `B` in them. -/
def meridianHeight (A B : ℝ → ℝ) (μ : ℝ) (y : ℝ) : ℝ :=
  pairHeight 1 (fun y => B (-y)) (fun y => A (-y)) μ 1 y

/-- The first strand is the axis. -/
theorem meridianCoord_zero (hμ : 0 < μ) (y : ℝ) : meridianCoord A B μ (y, 0) = (A (-y), -y) :=
  Prod.ext (by simp [meridianCoord, pairAngle_zero hμ]) rfl

/-- The second is the graph of its height. -/
theorem meridianCoord_height (hμ : 0 < μ) (y : ℝ) :
    meridianCoord A B μ (y, meridianHeight A B μ y) = (B (-y), -y) :=
  Prod.ext (by simp [meridianCoord, meridianHeight, pairAngle_height hμ one_ne_zero]) rfl

/-- The angle increases with the height. -/
theorem strictMono_meridianCoord (hμ : 0 < μ) (y : ℝ) :
    StrictMono fun u => (meridianCoord A B μ (y, u)).1 :=
  fun _ _ h => strictMono_pairAngle (q := 1) (R := 1) (Λ' := fun z => B (-z))
    (Λ := fun z => A (-z)) hμ one_pos y h

/-- All angles lie in the widened segment. -/
theorem meridianCoord_mem (hμ : 0 < μ) (p : ℝ × ℝ) :
    (meridianCoord A B μ p).1 ∈
      Icc (min (A (-p.1)) (B (-p.1)) - μ) (max (A (-p.1)) (B (-p.1)) + μ) := by
  simpa [meridianCoord] using
    pairAngle_mem (q := 1) (R := 1) (Λ' := fun y => B (-y)) (Λ := fun y => A (-y)) hμ p

/-- The height has the sign of the difference of the strands. -/
theorem meridianHeight_pos_iff (hμ : 0 < μ) (y : ℝ) :
    0 < meridianHeight A B μ y ↔ A (-y) < B (-y) := by
  rw [← (strictMono_meridianCoord (A := A) (B := B) hμ y).lt_iff_lt]
  simp only [meridianCoord_zero hμ, meridianCoord_height hμ]

/-- It vanishes where they meet. -/
theorem meridianHeight_eq_zero_iff (hμ : 0 < μ) (y : ℝ) :
    meridianHeight A B μ y = 0 ↔ B (-y) = A (-y) := by
  rw [← (strictMono_meridianCoord (A := A) (B := B) hμ y).injective.eq_iff]
  simp only [meridianCoord_zero hμ, meridianCoord_height hμ]

/-- The coordinates are smooth. -/
theorem contDiff_meridianCoord (hμ : 0 < μ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (meridianCoord A B μ) :=
  (contDiff_pairAngle hμ (hB.comp contDiff_neg) (hA.comp contDiff_neg)).prodMk contDiff_fst.neg

/-- So is the height. -/
theorem contDiff_meridianHeight (hμ : 0 < μ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (meridianHeight A B μ) :=
  contDiff_pairHeight (q := 1) (R := 1) (Λ' := fun y => B (-y)) (Λ := fun y => A (-y)) hμ
    (hB.comp contDiff_neg) (hA.comp contDiff_neg)

/-- At a transverse crossing the height has non-zero slope. -/
theorem deriv_meridianHeight_ne_zero (hμ : 0 < μ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    {θ : ℝ} (h : A θ = B θ) (hd : deriv A θ ≠ deriv B θ) :
    deriv (meridianHeight A B μ) (-θ) ≠ 0 := by
  have e : meridianHeight A B μ = fun y => 2 * pairTilt μ (B (-y) - A (-y)) :=
    funext fun y => by simp [meridianHeight, pairHeight]
  have hn : HasDerivAt (fun y => B (-y) - A (-y)) (deriv A θ - deriv B θ) (-θ) := by
    have hA' : HasDerivAt A (deriv A θ) (- -θ) := by
      rw [neg_neg]; exact (hA.differentiable (by simp) θ).hasDerivAt
    have hB' : HasDerivAt B (deriv B θ) (- -θ) := by
      rw [neg_neg]; exact (hB.differentiable (by simp) θ).hasDerivAt
    exact ((hB'.comp (-θ) (hasDerivAt_neg _)).sub (hA'.comp (-θ) (hasDerivAt_neg _))).congr_deriv
      (by ring)
  have h0 : B (- -θ) - A (- -θ) = 0 := by rw [neg_neg, h, sub_self]
  have hT : HasDerivAt (pairTilt μ) (1 / (2 * pairWidth μ 0)) (B (- -θ) - A (- -θ)) := by
    rw [h0]
    exact hasDerivAt_pairTilt_zero hμ
  have h3 : HasDerivAt (fun y => 2 * pairTilt μ (B (-y) - A (-y)))
      (2 * (1 / (2 * pairWidth μ 0) * (deriv A θ - deriv B θ))) (-θ) :=
    (HasDerivAt.comp (h := fun y => B (-y) - A (-y)) (h₂ := pairTilt μ) (-θ) hT hn).const_mul 2
  rw [e, h3.deriv]
  have := pairWidth_pos hμ (0 : ℝ)
  exact mul_ne_zero two_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.2 hd))

/-- A function without zeros on an interval keeps its sign there. -/
theorem pos_of_forall_ne {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (ha : 0 < f a)
    (hne : ∀ x ∈ uIcc a b, f x ≠ 0) : 0 < f b := by
  by_contra hb
  obtain ⟨x, hx, e⟩ := intermediate_value_uIcc hf.continuousOn
    (show (0 : ℝ) ∈ uIcc (f a) (f b) from mem_uIcc.2 (Or.inr ⟨not_lt.1 hb, ha.le⟩))
  exact hne x hx e

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}

/-- *The meridian lens*: the points of the band of the meridian between two strands from the core
to a height on either side of it. -/
def meridianLens (F : WindingFrame S (t + 1)) (A B : ℝ → ℝ) (θc : ℝ) : Set S :=
  F.band F.μ '' {p | p.2 ∈ uIcc 0 θc ∧ p.1 ∈ uIcc (A p.2) (B p.2)}

/-- A height between the core and `θc` is at most as far from the core. -/
theorem abs_le_of_mem_uIcc_zero {θ θc : ℝ} (h : θ ∈ uIcc 0 θc) : |θ| ≤ |θc| := by
  simpa using abs_sub_left_of_mem_uIcc h

/-- **Its points in the band**: by the height and, up to turns, the angle. -/
theorem band_mem_meridianLens_iff {θc : ℝ} (hθc : |θc| < 1) {s θ : ℝ} (hθ : |θ| < 1) :
    F.band F.μ (s, θ) ∈ meridianLens F A B θc ↔
      θ ∈ uIcc 0 θc ∧ ∃ k : ℤ, s + k * (2 * π) ∈ uIcc (A θ) (B θ) := by
  refine ⟨?_, fun ⟨h, k, hk⟩ => ⟨(s + k * (2 * π), θ), ⟨h, hk⟩, (F.isBand F.μ).periodic_int k _ _⟩⟩
  rintro ⟨⟨s', θ'⟩, ⟨h, h'⟩, e⟩
  obtain ⟨e2, k, hk⟩ := (F.isBand F.μ).injective (s', θ') (s, θ)
    ((abs_le_of_mem_uIcc_zero h).trans_lt hθc) hθ e
  simp only at e2 hk h h'
  subst e2
  exact ⟨h, k, by rw [show s + k * (2 * π) = s' by linarith]; exact h'⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- An upright strand at the angle zero stays upright after a half turn. -/
theorem IsUprightStrand.scale {d : ℕ} {G : ℝ × ℝ → S} {a : Fin d → Circle → S} {k : Fin d}
    {η r κ : ℝ} (h : IsUprightStrand G a k 0 η r) (hκ : κ * κ = 1) :
    IsUprightStrand (fun p => G (κ • p)) a k 0 η r := by
  have habs : ∀ x, |κ * x| = |x| := fun x => by
    rcases mul_self_eq_one_iff.1 hκ with rfl | rfl <;> simp
  refine ⟨h.width_pos, h.height_pos, fun t ht => ?_, fun p hp hp' hmem => ?_, fun t ht u hu => ?_⟩
  · simpa using h.mem (κ * t) (abs_lt.1 ((habs t).trans_lt (abs_lt.2 ht)))
  · have := h.only (κ • p) (by simpa [habs] using hp) (by simpa [habs] using hp') hmem
    simpa [show κ ≠ 0 from fun e => by simp [e] at hκ] using this
  · obtain ⟨q, μ, hμ, hq, hq0, he⟩ := h.velocity (κ * t)
      (abs_lt.1 ((habs t).trans_lt (abs_lt.2 ht))) u (by simpa using hu)
    refine ⟨fun φ => κ • q φ, κ * μ, mul_ne_zero (fun e => by simp [e] at hκ) hμ, ?_, ?_, ?_⟩
    · exact (hq.const_smul κ).congr_deriv (Prod.ext (by simp) (by simp))
    · show κ • q 0 = _
      rw [hq0]
      exact Prod.ext (by simp) (by simp [← mul_assoc, hκ])
    · filter_upwards [he] with φ hφ
      simpa [smul_smul, hκ] using hφ

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A curve runs along the scaled direction in scaled coordinates. -/
theorem runsAlong_scale {G : ℝ × ℝ → S} {c : Circle → S} {p v : ℝ × ℝ} {κ : ℝ} (hκ : κ ≠ 0)
    (h : RunsAlong G c (κ • p) v) : RunsAlong (fun x => G (κ • x)) c p v := by
  obtain ⟨u, hu, q, μ, hμ, hq, hq0, he⟩ := h
  refine ⟨u, hu, fun φ => κ⁻¹ • q φ, κ⁻¹ * μ, mul_ne_zero (inv_ne_zero hκ) hμ, ?_, ?_, ?_⟩
  · exact (hq.const_smul κ⁻¹).congr_deriv (smul_smul _ _ _)
  · show κ⁻¹ • q 0 = p
    rw [hq0, inv_smul_smul₀ hκ]
  · filter_upwards [he] with φ hφ
    simpa [smul_inv_smul₀ hκ] using hφ

variable [RiemannSurface S]

/-- Coordinates composed with a map of positive Jacobian are positive. -/
theorem bandArea_comp_pos {G : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0)
    {φ : ℝ × ℝ → ℝ × ℝ} {φ' : ℝ × ℝ →L[ℝ] ℝ × ℝ} {p : ℝ × ℝ} (hφ : HasFDerivAt φ φ' p)
    (hs : |(φ p).2| < 1)
    (hdet : 0 < (φ' (1, 0)).1 * (φ' (0, 1)).2 - (φ' (1, 0)).2 * (φ' (0, 1)).1) :
    0 < bandArea (G ∘ φ) (G (φ p)) p := by
  set Γ : ℝ × ℝ → ℂ := fun r => chartAt ℂ (G (φ p)) (G r)
  have hD : HasFDerivAt Γ (fderiv ℝ Γ (φ p)) (φ p) :=
    ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ _)).differentiableAt one_ne_zero).hasFDerivAt
  rw [HS.bandArea, show (fun r => chartAt ℂ (G (φ p)) ((G ∘ φ) r)) = Γ ∘ φ from rfl,
    (hD.comp _ hφ).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Isotopy.signedArea_map _ (φ' (1, 0)) (φ' (0, 1))]
  exact mul_pos hdet (hG.bandArea_pos hpos hs)

/-- The coordinates are positive local coordinates of the band. -/
theorem meridianCoord_coordinates (hμ : 0 < μ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    {p : ℝ × ℝ} (hp : |p.1| < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (F.band F.μ ∘ meridianCoord A B μ) p ∧
      0 < bandArea (F.band F.μ ∘ meridianCoord A B μ) (F.band F.μ (meridianCoord A B μ p)) p := by
  have hφ := contDiff_meridianCoord hμ hA hB
  have hd := (hφ.differentiable (by simp) p).hasFDerivAt
  set φ' := fderiv ℝ (meridianCoord A B μ) p
  have h2 : ∀ w, (φ' w).2 = -w.1 := fun w => by
    have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := meridianCoord A B μ p)).comp p hd
    have h3 : HasFDerivAt (fun x : ℝ × ℝ => -x.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hasFDerivAt_fst.neg
    exact DFunLike.congr_fun (h1.unique h3) w
  have hu : 0 < (φ' (0, 1)).1 := by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := meridianCoord A B μ p)).comp p hd).comp_hasDerivAt
      p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    have h3 := hasDerivAt_pairAngle (q := 1) (Λ' := fun y => B (-y)) (Λ := fun y => A (-y))
      (μ := μ) (R := 1) p
    have := h1.unique h3
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst'] at this
    rw [this]
    exact mul_pos (pairWidth_pos hμ _) (mul_pos (one_div_pos.2 (by positivity)) one_pos)
  have hinj : Injective φ' := (injective_iff_map_eq_zero φ').2 fun w hw => by
    have e1 : w.1 = 0 := by simpa [h2] using congrArg Prod.snd hw
    have ew : w = w.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp [e1]) (by simp)
    rw [ew, map_smul] at hw
    have := congrArg Prod.fst hw
    simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_eq_zero, hu.ne', or_false] at this
    exact Prod.ext e1 this
  have hs : |(meridianCoord A B μ p).2| < 1 := by simpa [meridianCoord] using hp
  refine ⟨IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
      (by simp) BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hφ.contMDiff y)
      ?_) ((F.isBand F.μ).isLocalDiffeomorphAt _ hs),
    bandArea_comp_pos (F.isBand F.μ) (F.isPositiveAt_band _) hd hs ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (φ' : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) hinj⟩
  · rw [h2, h2]
    simpa using hu

omit [RiemannSurface S] in
/-- Coordinates composed with a multiple of the identity keep their orientation. -/
theorem scaled_coordinates {G : ℝ × ℝ → S} {κ : ℝ} (hκ : κ ≠ 0) {p : ℝ × ℝ}
    (hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G (κ • p))
    (hpos : 0 < bandArea G (G (κ • p)) (κ • p)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun x => G (κ • x)) p ∧
      0 < bandArea (fun x => G (κ • x)) (G (κ • p)) p := by
  refine ⟨IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ)
    (M₁ := ℝ × ℝ) (Units.mk0 κ hκ)).toDiffeomorph.isLocalDiffeomorph p) hG, ?_⟩
  rw [bandArea] at hpos ⊢
  rw [fderiv_comp_smul (f := fun x => chartAt ℂ (G (κ • p)) (G x))]
  simp only [smul_apply, signedArea, Complex.real_smul, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im] at hpos ⊢
  nlinarith [mul_pos (mul_self_pos.2 hκ) hpos]

omit [RiemannSurface S] in
/-- **The core is upright in the coordinates.** -/
theorem isUprightStrand_meridianCoord (hμ : 0 < μ) {η r : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (hr : 0 < r) :
    IsUprightStrand (F.band F.μ ∘ meridianCoord A B μ) F.core F.μ 0 η r := by
  refine ⟨hη, hr, fun u _ => ⟨Circle.exp (meridianCoord A B μ (0, u)).1,
    by simp [F.core_exp, meridianCoord]⟩, fun p hp _ hmem => ?_, fun u _ w hw => ?_⟩
  · obtain ⟨j, v, hv⟩ := mem_iUnion.1 hmem
    obtain ⟨s', -, hs'⟩ := F.exists_core_eq j v
    rw [hs'] at hv
    rw [sub_zero] at hp
    have h1 : |(meridianCoord A B μ p).2| < 1 := by simpa [meridianCoord] using hp.trans_le hη'
    obtain rfl := F.band_disjoint j F.μ (s', 0) (meridianCoord A B μ p) (by simp) h1 hv
    have h0 := ((F.isBand F.μ).injective (s', 0) _ (by simp) h1 hv).1
    simpa [meridianCoord] using h0.symm
  obtain ⟨s, rfl, hs⟩ := F.exists_core_eq F.μ w
  rw [hs] at hw
  obtain ⟨-, l, hl⟩ := (F.isBand F.μ).injective (s, 0) _ (by simp) (by simp [meridianCoord]) hw
  simp only [meridianCoord, pairAngle, Nat.cast_one, one_mul, neg_zero] at hl
  set D := B 0 - A 0
  set M := (A 0 + B 0) / 2
  set w₀ := pairWidth μ D
  have hw₀ : 0 < w₀ := pairWidth_pos hμ D
  set f : ℝ → ℝ := fun z => (s + z - l * (2 * π) - M) / w₀ with hf
  have hf0 : f 0 = Real.arctan (u - pairTilt μ D) := by
    rw [hf, div_eq_iff hw₀.ne']
    linarith
  have hIoo : f 0 ∈ Ioo (-(π / 2)) (π / 2) :=
    hf0 ▸ ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hcos := Real.cos_pos_of_mem_Ioo hIoo
  refine ⟨fun z => (0, Real.tan (f z) + pairTilt μ D), 1 / Real.cos (f 0) ^ 2 * (1 / w₀),
    (mul_pos (div_pos one_pos (pow_pos hcos 2)) (one_div_pos.2 hw₀)).ne', ?_, ?_, ?_⟩
  · have hfd : HasDerivAt f (1 / w₀) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_add s).sub_const _).sub_const _).div_const w₀
    exact (hasDerivAt_const 0 _).prodMk
      (((Real.hasDerivAt_tan hcos.ne').comp 0 hfd).add_const _)
  · refine Prod.ext rfl ?_
    simp only
    rw [hf0, Real.tan_arctan, sub_add_cancel]
  · have hc : Continuous f := by rw [hf]; fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hIoo.1 hIoo.2)] with z hz
    simp only [comp_apply, meridianCoord, pairAngle, Nat.cast_one, one_mul, neg_zero]
    rw [← Circle.exp_add, F.core_exp, add_sub_cancel_right, Real.arctan_tan hz.1 hz.2,
      show M + w₀ * f z = s + z + ((-l : ℤ) : ℝ) * (2 * π) by
        rw [hf, mul_div_cancel₀ _ hw₀.ne']; push_cast; ring]
    exact ((F.isBand F.μ).periodic_int _ _ _).symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ}
  {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r : ℤ}
  {l₁ h₁ l₂ h₂ : ℝ}

omit [RiemannSurface S] in
/-- **A curve runs along its strand** in the coordinates. -/
theorem IsFractionalCurve.runsAlong_meridianCoord
    (hγ : IsFractionalCurve T ι a₀ δ₀ σ q N L γ) (hL : IsBandStrands q N ε b L)
    (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι) (j : ℤ) {w : ℝ → ℝ} {w' y : ℝ}
    (hw : HasDerivAt w w' y) (he : ∀ z, meridianCoord A B μ (z, w z) = (L j (-z), -z))
    (hy : |y| < 3 / 4) :
    RunsAlong (F.band F.μ ∘ meridianCoord A B μ) γ (y, w y) (1, w') := by
  obtain ⟨n, l, rfl⟩ := (hL.isAngleStrands W hι).exists_window j
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  have hδ := W.pos.ne'
  set s₀ := (a₀ + n * (2 * π) + δ₀ * y) / q with hs₀
  have hval : ∀ z, |z| ≤ 3 / 4 → γ (Circle.exp ((a₀ + n * (2 * π) + δ₀ * z) / q)) =
      (F.band F.μ ∘ meridianCoord A B μ) (z, w z) := fun z hz => by
    have := hγ.apply_exp_band hL W hι n (θ := -z) (by rwa [abs_neg])
    rw [mul_neg, sub_neg_eq_add] at this
    rw [this, comp_apply, he, hL.add_mul, (F.isBand F.μ).periodic_int]
  have hc : Continuous fun φ : ℝ => y + q / δ₀ * φ := by fun_prop
  refine ⟨Circle.exp s₀, hval y hy.le, fun φ => (y + q / δ₀ * φ, w (y + q / δ₀ * φ)), q / δ₀,
    div_ne_zero hq hδ, ?_, by simp, ?_⟩
  · have h1 : HasDerivAt (fun φ : ℝ => y + q / δ₀ * φ) (q / δ₀) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul ((q : ℝ) / δ₀)).const_add y
    have h2 : HasDerivAt w w' (y + q / δ₀ * 0) := by simpa using hw
    simpa [mul_comm] using h1.prodMk (h2.comp 0 h1)
  · filter_upwards [hc.abs.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show |y + q / δ₀ * 0| < 3 / 4 by simpa using hy))] with φ hφ
    rw [comp_apply, ← hval _ (mem_Iio.1 hφ).le, ← Circle.exp_add, hs₀]
    congr 2
    field_simp
    ring

omit [RiemannSurface S] in
/-- **Beside two crossing strands.**  Over every compact interval the two strands keep a margin
from both pairs of their neighbours. -/
theorem exists_strands_margin (hP : IsStepPair q d r L' L l₁ h₁ l₂ h₂)
    (hL' : IsBandStrands q N ε b' L') (hL : IsBandStrands q N ε b L) {i : ℤ} {θc : ℝ}
    (he : L' (i + d) θc = L i θc) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    ∃ e, 0 < e ∧ ∀ θ ∈ Icc c₁ c₂,
      (L' (i + d - 1) θ + e < min (L' (i + d) θ) (L i θ) ∧
        max (L' (i + d) θ) (L i θ) + e < L' (i + d + 1) θ) ∧
      (L (i - 1) θ + e < min (L' (i + d) θ) (L i θ) ∧
        max (L' (i + d) θ) (L i θ) + e < L (i + 1) θ) := by
  have hc' : ∀ j, Continuous (L' j) := fun j => (hL'.contDiff j).continuous
  have hcL : ∀ j, Continuous (L j) := fun j => (hL.contDiff j).continuous
  have hlt' : ∀ {j k}, j ≠ k + d → L' j θc < L k θc → ∀ θ, L' j θ < L k θ :=
    fun {j k} hjk h θ => sub_pos.1 (pos_of_forall_ne (f := fun x => L k x - L' j x)
      ((hcL k).sub (hc' j)) (a := θc) (sub_pos.2 h)
      fun x _ hx => hjk (hP.meet k j x (sub_eq_zero.1 hx).symm).1)
  have hlt : ∀ {j k}, j ≠ k + d → L k θc < L' j θc → ∀ θ, L k θ < L' j θ :=
    fun {j k} hjk h θ => sub_pos.1 (pos_of_forall_ne (f := fun x => L' j x - L k x)
      ((hc' j).sub (hcL k)) (a := θc) (sub_pos.2 h)
      fun x _ hx => hjk (hP.meet k j x (sub_eq_zero.1 hx)).1)
  set g : ℝ → ℝ := fun θ => min (min (min (L' (i + d) θ) (L i θ) - L' (i + d - 1) θ)
      (L' (i + d + 1) θ - max (L' (i + d) θ) (L i θ)))
    (min (min (L' (i + d) θ) (L i θ) - L (i - 1) θ) (L (i + 1) θ - max (L' (i + d) θ) (L i θ)))
    with hg
  have hgc : Continuous g :=
    ((((hc' _).min (hcL _)).sub (hc' _)).min ((hc' _).sub ((hc' _).max (hcL _)))).min
      ((((hc' _).min (hcL _)).sub (hcL _)).min ((hcL _).sub ((hc' _).max (hcL _))))
  have hgpos : ∀ θ, 0 < g θ := fun θ => by
    simp only [hg, lt_min_iff, sub_pos, max_lt_iff]
    exact ⟨⟨⟨hL'.strictMono θ (sub_one_lt _),
        hlt' (by omega) (he ▸ hL'.strictMono θc (sub_one_lt _)) θ⟩,
      hL'.strictMono θ (lt_add_one _),
        hlt (by omega) (he ▸ hL'.strictMono θc (lt_add_one _)) θ⟩,
      ⟨hlt (by omega) (he.symm ▸ hL.strictMono θc (sub_one_lt _)) θ,
        hL.strictMono θ (sub_one_lt _)⟩,
      hlt' (by omega) (he.symm ▸ hL.strictMono θc (lt_add_one _)) θ,
        hL.strictMono θ (lt_add_one _)⟩
  obtain ⟨θm, -, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hc) hgc.continuousOn
  refine ⟨g θm / 2, half_pos (hgpos θm), fun θ hθ => ?_⟩
  have key : g θm / 2 < g θ :=
    (half_lt_self (hgpos θm)).trans_le (isMinOn_iff.1 hmin θ hθ)
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ :=
    (by simpa [hg, lt_min_iff] using key :
      (g θm / 2 < min (L' (i + d) θ) (L i θ) - L' (i + d - 1) θ ∧
        g θm / 2 < L' (i + d + 1) θ - max (L' (i + d) θ) (L i θ)) ∧
      g θm / 2 < min (L' (i + d) θ) (L i θ) - L (i - 1) θ ∧
      g θm / 2 < L (i + 1) θ - max (L' (i + d) θ) (L i θ))
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

omit [RiemannSurface S] in
/-- **Beside the segment from the core to a crossing.**  At a seam the order of the two strands at
the core lasts up to the crossing, and a little beyond the segment they keep a margin from their
neighbours and meet only there. -/
theorem exists_seam_margin (hP : IsStepPair q d r L' L l₁ h₁ l₂ h₂) (hh₁ : h₁ ≤ 0) (hl₂ : 0 ≤ l₂)
    (hL' : IsBandStrands q N ε b' L') (hL : IsBandStrands q N ε b L) {i : ℤ}
    (hi : (q : ℤ) ∣ i - r) {θc : ℝ} (hθc : θc ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂)
    (he : L' (i + d) θc = L i θc) (hsign : 0 < θc * (L i 0 - L' (i + d) 0)) {e₀ : ℝ}
    (he₀ : 0 < e₀) :
    (∀ θ ∈ uIcc 0 θc, θ ≠ θc → 0 < θc * (L i θ - L' (i + d) θ)) ∧
      ∃ e, 0 < e ∧ e ≤ e₀ ∧ ∀ θ ∈ Icc (min 0 θc - e) (max 0 θc + e),
        (L' (i + d - 1) θ + e < min (L' (i + d) θ) (L i θ) ∧
          max (L' (i + d) θ) (L i θ) + e < L' (i + d + 1) θ) ∧
        (L (i - 1) θ + e < min (L' (i + d) θ) (L i θ) ∧
          max (L' (i + d) θ) (L i θ) + e < L (i + 1) θ) ∧
        (θ ≠ θc → L' (i + d) θ ≠ L i θ) := by
  set f : ℝ → ℝ := fun x => L i x - L' (i + d) x with hf
  have hfd : Differentiable ℝ f := ((hL.contDiff i).differentiable (by simp)).sub
    ((hL'.contDiff _).differentiable (by simp))
  obtain ⟨θu, -, hu₁⟩ := hP.existsUnique_first i hi
  obtain ⟨θw, -, hu₂⟩ := hP.existsUnique_second i hi
  have hne : ∀ x ∈ uIcc 0 θc, x ≠ θc → f x ≠ 0 := by
    intro x hx hxc hx0
    have he' := (sub_eq_zero.1 hx0).symm
    rcases (hP.meet i _ x he').2.2 with hz | hz <;> rcases hθc with hc | hc
    · exact hxc ((hu₁ x ⟨hz, he'⟩).trans (hu₁ θc ⟨hc, he⟩).symm)
    · rw [uIcc_of_le (hl₂.trans hc.1.le)] at hx
      linarith [hx.1, hz.2]
    · rw [uIcc_of_ge (hc.2.le.trans hh₁)] at hx
      linarith [hx.2, hz.1]
    · exact hxc ((hu₂ x ⟨hz, he'⟩).trans (hu₂ θc ⟨hc, he⟩).symm)
  refine ⟨fun θ hθ hθne => pos_of_forall_ne (f := fun x => θc * f x)
    (continuous_const.mul hfd.continuous) (a := 0) hsign fun x hx hx0 => ?_, ?_⟩
  · refine hne x (uIcc_subset_uIcc left_mem_uIcc hθ hx) (fun e => hθne ?_)
      ((mul_eq_zero.1 hx0).resolve_left fun e => by simp [e] at hsign)
    subst e
    rcases mem_uIcc.1 hθ with h | h <;> rcases mem_uIcc.1 hx with h' | h' <;> linarith
  -- they meet only at the crossing also a little beyond
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := θc)).exists_thickening_subset_open
    (isOpen_interior (s := {x | x ≠ θc → f x ≠ 0})) fun x hx => mem_interior_iff_mem_nhds.2 <| by
      rcases eq_or_ne x θc with rfl | hxc
      · exact eventually_nhdsWithin_iff.1 ((hfd x).hasDerivAt.eventually_ne (c := 0) (by
          rw [hf, deriv_fun_sub ((hL.contDiff i).differentiable (by simp) x)
            ((hL'.contDiff _).differentiable (by simp) x)]
          exact sub_ne_zero.2 (hP.deriv_ne _ _ _ he).symm))
      · exact (hfd.continuous.continuousAt.eventually_ne (hne x hx hxc)).mono fun y hy _ => hy
  obtain ⟨e₁, he₁, hm⟩ := exists_strands_margin hP hL' hL he
    (show min 0 θc - e₀ ≤ max 0 θc + e₀ by linarith [min_le_max (a := (0 : ℝ)) (b := θc)])
  refine ⟨min e₀ (min e₁ (δ / 2)), lt_min he₀ (lt_min he₁ (half_pos hδ)), min_le_left _ _,
    fun θ hθ => ?_⟩
  set e := min e₀ (min e₁ (δ / 2))
  have h1 : e ≤ e₀ := min_le_left _ _
  have h2 : e ≤ e₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : e ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := hm θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have hθ' : θ ∈ Metric.thickening δ (uIcc 0 θc) := by
    have hmm := min_le_max (a := (0 : ℝ)) (b := θc)
    have he0 : 0 < e := lt_min he₀ (lt_min he₁ (half_pos hδ))
    obtain ⟨x, hx, hd⟩ : ∃ x ∈ uIcc 0 θc, |θ - x| ≤ e := by
      rcases lt_or_ge θ (min 0 θc) with h | h
      · exact ⟨min 0 θc, ⟨le_rfl, hmm⟩, abs_le.2 ⟨by linarith [hθ.1], by linarith⟩⟩
      rcases lt_or_ge (max 0 θc) θ with h' | h'
      · exact ⟨max 0 θc, ⟨hmm, le_rfl⟩, abs_le.2 ⟨by linarith, by linarith [hθ.2]⟩⟩
      · exact ⟨θ, ⟨h, h'⟩, by simp; linarith⟩
    exact Metric.mem_thickening_iff.2 ⟨x, hx, by rw [Real.dist_eq]; linarith⟩
  exact fun hne' e' => interior_subset (hsub hθ') hne' (sub_eq_zero.2 e'.symm)

/-- Less than a turn is no turn. -/
theorem int_eq_zero_of_abs_lt_turn {k : ℤ} (h : |(k : ℝ) * (2 * π)| < 2 * π) : k = 0 := by
  rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at h
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)

/-- A value strictly between the neighbours of a strand is only that one. -/
theorem eq_of_between_neighbours {f : ℤ → ℝ} (hf : StrictMono f) {k j : ℤ} (h₁ : f (k - 1) < f j)
    (h₂ : f j < f (k + 1)) : j = k := by
  have := hf.lt_iff_lt.1 h₁
  have := hf.lt_iff_lt.1 h₂
  omega

variable [PreconnectedSpace S]

/-- **The region of a step at the seam.**  From a crossing of two strands on either side of the
core, where they are in the order of a graph rising from it, the points between them up to the
core are the region of a small translate, which meets the cores only in its short side and misses
the tunnels. -/
theorem IsStepSystem.exists_seamRegion
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
    (hh₁ : h₁ ≤ 0) (hl₂ : 0 ≤ l₂) {i : ℤ} (hi : (q : ℤ) ∣ i - r) {θc : ℝ}
    (hθc : θc ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂) (he : L' (i + d) θc = L i θc)
    (hsign : 0 < θc * (L i 0 - L' (i + d) 0)) :
    ∃ (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
      IsTranslateRegion (circleSet F.core) (F.core F.μ) γ' γ
        (meridianLens F (L' (i + d)) (L i) θc)
        (circleSet F.core ∩ meridianLens F (L' (i + d)) (L i) θc) Φ Ψ φ ∧
      Ψ (-Complex.I) = F.band F.μ (L' (i + d) 0, 0) ∧
      Ψ Complex.I = F.band F.μ (L i 0, 0) ∧
      Ψ (-1) = F.band F.μ (L i θc, θc) ∧
      ∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| < 1 →
        F.band j p ∉ meridianLens F (L' (i + d)) (L i) θc := by
  have : T2Space S := F.isOfType.t2Space
  have W := D.upper.frame
  have hι := D.upper.injective
  have hL' := D.upper.strands
  have hL := D.lower.strands
  -- the half turn
  obtain ⟨κ, t₀, hκ, ht0, rfl⟩ : ∃ κ t₀ : ℝ, (κ = 1 ∨ κ = -1) ∧ 0 < t₀ ∧ κ * t₀ = θc := by
    rcases lt_trichotomy θc 0 with h | h | h
    · exact ⟨-1, -θc, Or.inr rfl, by linarith, by ring⟩
    · simp [h] at hsign
    · exact ⟨1, θc, Or.inl rfl, h, one_mul θc⟩
  have hκ2 : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hκ0 : κ ≠ 0 := fun e => by simp [e] at hκ2
  have habs : ∀ x, |κ * x| = |x| := fun x => by rcases hκ with rfl | rfl <;> simp
  have ht34 : t₀ < 3 / 4 := by
    have := (D.zone _ hθc).2
    rwa [habs, abs_of_pos ht0] at this
  obtain ⟨hlt, e, he0, hee, hm⟩ := exists_seam_margin D.pair hh₁ hl₂ hL' hL hi hθc he hsign
    (e₀ := min (min t₀ (3 / 4 - t₀)) (1 / 4)) (lt_min (lt_min ht0 (by linarith)) (by norm_num))
  simp only [le_min_iff] at hee
  obtain ⟨⟨het, he34⟩, he4⟩ := hee
  have hA := hL'.contDiff (i + d)
  have hB := hL.contDiff i
  set A := L' (i + d) with hAd
  set B := L i with hBd
  set μ := e / 2 with hμd
  have hμ : 0 < μ := half_pos he0
  set G : ℝ × ℝ → S := fun p => F.band F.μ (meridianCoord A B μ (κ • p)) with hG
  set h := meridianHeight A B μ with hh
  set hk : ℝ → ℝ := fun y => κ * h (κ * y) with hkd
  have hhs : ContDiff ℝ ∞ h := contDiff_meridianHeight hμ hA hB
  have hks : ContDiff ℝ ∞ hk := contDiff_const.mul (hhs.comp (contDiff_const.mul contDiff_id))
  have hseg : ∀ x, x ∈ uIcc 0 (κ * t₀) ↔ -(κ * x) ∈ Icc (-t₀) 0 := fun x => by
    rcases hκ with rfl | rfl
    · rw [one_mul, one_mul, uIcc_of_le ht0.le, mem_Icc, mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · rw [neg_one_mul, neg_one_mul, uIcc_of_ge (by linarith), mem_Icc, mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hinv : ∀ y, -(κ * -(κ * y)) = y := fun y => by linear_combination y * hκ2
  have hwin : ∀ y ∈ Icc (-t₀ - e) e,
      -(κ * y) ∈ Icc (min 0 (κ * t₀) - e) (max 0 (κ * t₀) + e) ∧ |κ * y| ≤ 3 / 4 := fun y hy => by
    refine ⟨?_, (habs y).trans_le (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)⟩
    rcases hκ with rfl | rfl
    · rw [one_mul, one_mul, min_eq_left ht0.le, max_eq_right ht0.le]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · rw [neg_one_mul, neg_one_mul, min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  -- the segments
  have hwidth : ∀ θ ∈ Icc (min 0 (κ * t₀) - e) (max 0 (κ * t₀) + e),
      max (A θ) (B θ) + e < min (A θ) (B θ) + 2 * π := by
    intro θ hθ
    obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, -⟩ := hm θ hθ
    have hq : (1 : ℤ) ≤ q := by exact_mod_cast hL.pos
    have h3 : L' (i + d + 1) θ ≤ A θ + 2 * π := by
      rw [hAd, ← hL'.add_q]; exact (hL'.strictMono θ).monotone (by omega)
    have h4 : L (i + 1) θ ≤ B θ + 2 * π := by
      rw [hBd, ← hL.add_q]; exact (hL.strictMono θ).monotone (by omega)
    rcases le_total (A θ) (B θ) with hab | hab
    · rw [min_eq_left hab]; linarith
    · rw [min_eq_right hab]; linarith
  have honly' : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-t₀ - e) e → G p ∈ range γ' → p.2 = 0 := by
    intro p hp hpγ
    obtain ⟨hp', hp4⟩ := hwin _ hp
    obtain ⟨j, hj⟩ :=
      (D.upper.curve.band_mem_middle_iff hL' W hι (θ := -(κ * p.1)) (by rwa [abs_neg])).1 hpγ
    obtain ⟨h1, h2⟩ := meridianCoord_mem (A := A) (B := B) hμ (κ • p)
    obtain ⟨⟨h3, h4⟩, -, -⟩ := hm _ hp'
    simp only [meridianCoord, Prod.smul_fst, smul_eq_mul] at hj h1 h2
    obtain rfl : j = i + d := eq_of_between_neighbours (hL'.strictMono (-(κ * p.1)))
      (by linarith) (by linarith)
    refine (mul_eq_zero.1 (?_ : κ * p.2 = 0)).resolve_left hκ0
    refine (strictMono_meridianCoord (A := A) (B := B) hμ (κ * p.1)).injective ?_
    simp only [meridianCoord_zero hμ]
    simpa [meridianCoord, hAd, Prod.smul_def] using hj
  have honly : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-t₀ - e) e → G p ∈ range γ → p.2 = hk p.1 := by
    intro p hp hpγ
    obtain ⟨hp', hp4⟩ := hwin _ hp
    obtain ⟨j, hj⟩ :=
      (D.lower.curve.band_mem_middle_iff hL W hι (θ := -(κ * p.1)) (by rwa [abs_neg])).1 hpγ
    obtain ⟨h1, h2⟩ := meridianCoord_mem (A := A) (B := B) hμ (κ • p)
    obtain ⟨-, ⟨h3, h4⟩, -⟩ := hm _ hp'
    simp only [meridianCoord, Prod.smul_fst, smul_eq_mul] at hj h1 h2
    obtain rfl : j = i := eq_of_between_neighbours (hL.strictMono (-(κ * p.1)))
      (by linarith) (by linarith)
    have : κ * p.2 = h (κ * p.1) := by
      refine (strictMono_meridianCoord (A := A) (B := B) hμ (κ * p.1)).injective ?_
      simp only [hh, meridianCoord_height hμ]
      simpa [meridianCoord, hBd, Prod.smul_def] using hj
    simp only [hkd]
    rw [← this, ← mul_assoc, hκ2, one_mul]
  -- the sign of the height
  have hkpos : ∀ y, 0 < κ * (B (-(κ * y)) - A (-(κ * y))) → 0 < hk y := fun y hy => by
    have h1 := meridianHeight_pos_iff (A := A) (B := B) hμ (κ * y)
    have h2 := meridianHeight_eq_zero_iff (A := A) (B := B) hμ (κ * y)
    rcases hκ with rfl | rfl
    · simp only [hkd, one_mul] at hy h1 ⊢
      exact h1.2 (by linarith)
    · simp only [hkd, neg_mul, one_mul, neg_pos] at hy h1 h2 ⊢
      refine lt_of_le_of_ne (not_lt.1 fun hc => ?_) fun hc => ?_
      · linarith [h1.1 hc]
      · linarith [h2.1 hc]
  have hpos : ∀ y, -t₀ < y → y ≤ 0 → 0 < hk y := fun y h1 h2 => by
    have hy : -(κ * y) ∈ uIcc 0 (κ * t₀) := (hseg _).2 (by rw [hinv]; exact ⟨h1.le, h2⟩)
    have := hlt _ hy fun e' => h1.ne (by
      have := hinv y
      rw [e', ← mul_assoc, hκ2, one_mul] at this
      exact this)
    rw [mul_assoc, mul_left_comm] at this
    exact hkpos y (pos_of_mul_pos_right this ht0.le)
  have h0 : hk (-t₀) = 0 := by
    have : h (-(κ * t₀)) = 0 := (meridianHeight_eq_zero_iff hμ _).2 (by rw [neg_neg, he])
    simp [hkd, this]
  have hnz : ∀ y ∈ Ioo (-t₀ - e) e, y ≠ -t₀ → hk y ≠ 0 := fun y hy hne hy0 =>
    (hm _ (hwin y (Ioo_subset_Icc_self hy)).1).2.2
      (fun hy' => hne (by
        have := hinv y
        rw [hy', ← mul_assoc, hκ2, one_mul] at this
        exact this.symm))
      ((meridianHeight_eq_zero_iff hμ _).1 ((mul_eq_zero.1 hy0).resolve_left hκ0)).symm
  have hmid : -t₀ ∈ Ioo (-t₀ - e) e := ⟨by linarith, by linarith⟩
  have h0pos : 0 < hk 0 := hpos 0 (by linarith) le_rfl
  have hderiv : ∀ y, HasDerivAt hk (deriv h (κ * y)) y := fun y => by
    have h1 : HasDerivAt (fun x => κ * x) κ y := by simpa using (hasDerivAt_id' y).const_mul κ
    exact (((hhs.differentiable (by simp) _).hasDerivAt.comp y h1).const_mul κ).congr_deriv
      (by linear_combination deriv h (κ * y) * hκ2)
  have hslope : 0 < deriv hk (-t₀) := by
    refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) fun e' => ?_
    · have := mul_sub_pos_of_deriv_pos (h := fun y => -hk y) hks.continuous.neg hmid
        (by simp [h0]) (by simpa [deriv.fun_neg] using hneg)
        (fun y hy hy' => neg_ne_zero.2 (hnz y hy hy')) (s := 0) ⟨by linarith, he0⟩ (by linarith)
      nlinarith [this, mul_pos ht0 h0pos]
    · rw [(hderiv _).deriv, mul_neg] at e'
      exact deriv_meridianHeight_ne_zero hμ hA hB he (D.pair.deriv_ne _ _ _ he) e'.symm
  -- the window
  set L₀ := -t₀ - e / 2 with hL₀
  set R₀ := e / 2 with hR₀
  have hLR : ∀ y ∈ Icc L₀ R₀, y ∈ Ioo (-t₀ - e) e := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -t₀ - e) (b := e)).exists_bound_of_continuousOn
    hks.continuous.continuousOn
  set r₀ := |C| + 1 with hr₀
  have hsmall : ∀ y ∈ Icc (-t₀ - e) e, |hk y| < r₀ := fun y hy => by
    have := hC y hy
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C]
  have hσ : IsUprightStrand G F.core F.μ 0 (e / 4) r₀ :=
    (isUprightStrand_meridianCoord (F := F) (A := A) (B := B) hμ
      (show (0 : ℝ) < e / 4 by linarith) (show e / 4 ≤ 1 by linarith)
      (show (0 : ℝ) < r₀ by positivity)).scale hκ2
  have hcoord : ∀ p ∈ Ioo (-t₀ - e) e ×ˢ Ioo (-(r₀ + 1)) (r₀ + 1), |(κ • p).1| < 1 := fun p hp =>
    (hwin _ (Ioo_subset_Icc_self hp.1)).2.trans_lt (by norm_num)
  have hinj : InjOn G (Ioo (-t₀ - e) e ×ˢ Ioo (-(r₀ + 1)) (r₀ + 1)) := fun p hp p' hp' heq => by
    obtain ⟨e2, k, hk'⟩ := (F.isBand F.μ).injective _ _
      (by simpa [meridianCoord] using hcoord p hp) (by simpa [meridianCoord] using hcoord p' hp')
      heq
    simp only [meridianCoord, Prod.smul_fst, smul_eq_mul, neg_inj] at e2 hk'
    have hw := hwidth _ (hwin _ (Ioo_subset_Icc_self hp.1)).1
    obtain ⟨a1, a2⟩ := meridianCoord_mem (A := A) (B := B) hμ (κ • p)
    obtain ⟨b1, b2⟩ := meridianCoord_mem (A := A) (B := B) hμ (κ • p')
    simp only [meridianCoord, Prod.smul_fst, smul_eq_mul] at a1 a2 b1 b2
    rw [← e2] at b1 b2
    obtain rfl : k = 0 :=
      int_eq_zero_of_abs_lt_turn (abs_lt.2 ⟨by linarith, by linarith⟩)
    refine Prod.ext (mul_left_cancel₀ hκ0 e2) (mul_left_cancel₀ hκ0
      ((strictMono_meridianCoord (A := A) (B := B) hμ (κ * p.1)).injective ?_))
    obtain ⟨y, z⟩ := p'
    simp only at e2
    simp only [meridianCoord, Prod.smul_mk, smul_eq_mul, ← e2] at hk' ⊢
    simpa [sub_eq_zero, Prod.smul_def] using hk'
  have hcoords : ∀ p ∈ Ioo (-t₀ - e) e ×ˢ Ioo (-(r₀ + 1)) (r₀ + 1),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G p ∧ 0 < bandArea G (G p) p := fun p hp => by
    obtain ⟨h1, h2⟩ := meridianCoord_coordinates (F := F) (A := A) (B := B) hμ hA hB (hcoord p hp)
    exact scaled_coordinates hκ0 h1 h2
  have hy34 : ∀ y ∈ Icc L₀ R₀, |κ * y| < 3 / 4 := fun y hy =>
    ((habs y).trans_le (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩ : |y| ≤ t₀ + e / 2)
      ).trans_lt (by linarith)
  have hrun' : ∀ y ∈ Icc L₀ R₀, RunsAlong G γ' (y, 0) (1, 0) := fun y hy =>
    runsAlong_scale (G := F.band F.μ ∘ meridianCoord A B μ) (p := (y, 0)) hκ0 <| by
    simpa using D.upper.curve.runsAlong_meridianCoord hL' W hι (i + d) (w := fun _ => (0 : ℝ))
      (hasDerivAt_const (κ * y) 0) (fun z => meridianCoord_zero (A := A) (B := B) hμ z) (hy34 y hy)
  have hrun : ∀ y ∈ Icc L₀ R₀, RunsAlong G γ (y, hk y) (1, deriv hk y) := fun y hy =>
    runsAlong_scale (G := F.band F.μ ∘ meridianCoord A B μ) (p := (y, hk y)) hκ0 <| by
      rw [(hderiv y).deriv, show κ • (y, hk y) = (κ * y, h (κ * y)) from
        Prod.ext rfl (by simp [hkd, ← mul_assoc, hκ2])]
      exact D.lower.curve.runsAlong_meridianCoord hL W hι i
        (hhs.differentiable (by simp) _).hasDerivAt
        (fun z => meridianCoord_height (A := A) (B := B) hμ z) (hy34 y hy)
  have hh0 : |hk 0| < r₀ := hsmall 0 ⟨by linarith, he0.le⟩
  have hp₁a := hσ.mem (hk 0) (abs_lt.1 hh0)
  obtain ⟨E, Φ, Ψ, φ, hreg, -, hmI, hI, h1⟩ := exists_windowRegion_wedge (G := G) (ρ := r₀ + 1)
    (fun p hp => (hcoords p hp).1) hinj (fun p hp => (hcoords p hp).2)
    (L := L₀) (R := R₀) (by linarith) (by linarith) F.isCurveFamily_core hσ.isStrand (by linarith)
    (Icc_subset_Icc (by linarith) (by linarith)) (θ := -t₀) ⟨by linarith, by linarith⟩
    (by rw [zero_sub, neg_neg, abs_of_pos ht0]; linarith)
    (h := hk) (hks.of_le (by simp)) h0 hslope
    (fun y hy hne => mul_sub_pos_of_deriv_pos hks.continuous hmid h0 hslope hnz (hLR y hy) hne)
    (fun y hy => hsmall y (Ioo_subset_Icc_self (hLR y hy))) (fun y _ => by simp) (β := γ') (γ := γ)
    hrun' hrun (fun p hp => honly' p (Ioo_subset_Icc_self (hLR _ hp.1)))
    (fun p hp => honly p (Ioo_subset_Icc_self (hLR _ hp.1)))
    (p₁ := (0, hk 0)) (by simpa using (show (0 : ℝ) < e / 4 by linarith)) hh0 hp₁a
    (by
      obtain ⟨u, hu, -⟩ := hrun 0 ⟨by linarith, by linarith⟩
      exact ⟨u, hu⟩)
  -- the wedge is the lens
  have hD : IsShapeData (-t₀) 0 (fun _ => (0 : ℝ)) hk (Ioo (-r₀) r₀) := by
    refine
      { convex := convex_Ioo _ _
        zero_mem := ⟨by linarith [abs_nonneg (hk 0)], by linarith [abs_nonneg (hk 0)]⟩
        top_mem := abs_lt.1 hh0
        zero := h0
        corner := rfl
        diff_strand := fun _ _ => differentiableAt_const _
        side := fun _ _ => by nlinarith
        diff_graph := fun _ _ _ _ => (hks.differentiable (by simp)) _
        pos := fun _ _ P hP => ?_
        height_mem := fun _ _ P hP => abs_lt.1 (hsmall _ ?_)
        flat := fun _ _ => by simp }
    · exact mul_pos (by linarith) (hpos _ (by nlinarith [hP.1]) (by nlinarith [hP.2]))
    · exact ⟨by nlinarith [hP.1], by nlinarith [hP.2]⟩
  have himg : G '' wedge (-t₀) 0 (fun _ => (0 : ℝ)) hk = meridianLens F A B (κ * t₀) := by
    rw [hD.wedge_eq_of_upright]
    ext z
    constructor
    · rintro ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩
      rw [uIcc_of_le (neg_nonpos.2 ht0.le)] at hy
      have hy' : -(κ * y) ∈ uIcc 0 (κ * t₀) := (hseg _).2 (by rw [hinv]; exact hy)
      refine ⟨meridianCoord A B μ (κ • (y, u)), ⟨hy', ?_⟩, rfl⟩
      have hu' : κ * u ∈ uIcc 0 (h (κ * y)) := by
        have := mem_image_of_mem (fun x => κ * x) hu
        rwa [image_const_mul_uIcc, mul_zero, hkd, ← mul_assoc, hκ2, one_mul] at this
      have := (strictMono_meridianCoord (A := A) (B := B) hμ (κ * y)).monotone.image_uIcc_subset
        (mem_image_of_mem _ hu')
      show (meridianCoord A B μ (κ * y, κ * u)).1 ∈ uIcc (A (-(κ * y))) (B (-(κ * y)))
      simpa only [meridianCoord_zero hμ, hh, meridianCoord_height hμ] using this
    · rintro ⟨⟨s, θ⟩, ⟨hθ, hs⟩, rfl⟩
      simp only at hθ hs
      have hcont : Continuous fun u => (meridianCoord A B μ (-θ, κ * u)).1 :=
        (contDiff_meridianCoord hμ hA hB).continuous.fst.comp (by fun_prop)
      have hval : κ * hk (-(κ * θ)) = h (-θ) := by
        simp only [hkd, ← mul_assoc, hκ2, one_mul]
        rw [show κ * -(κ * θ) = -θ by linear_combination -θ * hκ2]
      obtain ⟨u, hu, hue⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := hk (-(κ * θ)))
        hcont.continuousOn (show s ∈ uIcc _ _ by
          simp only [mul_zero, hval, meridianCoord_zero hμ, hh, meridianCoord_height hμ, neg_neg]
          exact hs)
      refine ⟨(-(κ * θ), u), ⟨by rw [uIcc_of_le (neg_nonpos.2 ht0.le)]; exact (hseg θ).1 hθ,
        hu⟩, ?_⟩
      show F.band F.μ (meridianCoord A B μ (κ * -(κ * θ), κ * u)) = _
      rw [show κ * -(κ * θ) = -θ by linear_combination -θ * hκ2]
      exact congrArg (F.band F.μ) (Prod.ext hue (neg_neg θ))
  rw [himg] at hreg
  have hGpt : G (0, 0) = F.band F.μ (A 0, 0) := by simp [hG, meridianCoord_zero hμ]
  have hGpt' : G (0, hk 0) = F.band F.μ (B 0, 0) := by
    simp [hG, hkd, ← mul_assoc, hκ2, hh, meridianCoord_height hμ]
  have eI : Ψ Complex.I = F.band F.μ (B 0, 0) := by rw [hI, hGpt']
  have eN : Ψ (-Complex.I) = F.band F.μ (A 0, 0) := by rw [hmI, hGpt]
  have hz1 : |κ * t₀| < 1 := (D.zone _ hθc).2.trans (by norm_num)
  have hoff : ∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| < 1 →
      F.band j p ∉ meridianLens F A B (κ * t₀) := by
    rintro j hj p hp ⟨p', ⟨hp', -⟩, e'⟩
    exact hj (F.band_disjoint F.μ j p' p ((abs_le_of_mem_uIcc_zero hp').trans_lt hz1) hp e').symm
  refine ⟨Φ, Ψ, φ, ?_, eN, eI, ?_, hoff⟩
  swap
  · rw [h1]
    show F.band F.μ (meridianCoord A B μ (κ • (-t₀, 0))) = _
    rw [show κ • (-t₀, (0 : ℝ)) = (-(κ * t₀), 0) from Prod.ext (by simp) (by simp),
      meridianCoord_zero hμ, neg_neg, he]
  -- the cores meet it in the segment at the height zero, which the short side covers
  set seg : ℝ → S := fun s => F.band F.μ (s, 0)
  have hcore : ∀ p ∈ meridianLens F A B (κ * t₀), p ∈ circleSet F.core →
      p ∈ seg '' uIcc (A 0) (B 0) ∧ p ∈ range (F.core F.μ) := by
    rintro _ ⟨⟨s, θ⟩, ⟨hθ, hs⟩, rfl⟩ hmem
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hmem
    obtain ⟨s', -, hs'⟩ := F.exists_core_eq j u
    rw [hs'] at hu
    simp only at hθ hs
    have hθ1 : |θ| < 1 := (abs_le_of_mem_uIcc_zero hθ).trans_lt hz1
    obtain rfl := F.band_disjoint j F.μ (s', 0) (s, θ) (by simp) hθ1 hu
    obtain ⟨hθ', -⟩ := (F.isBand F.μ).injective (s', 0) (s, θ) (by simp) hθ1 hu
    simp only at hθ'
    subst hθ'
    exact ⟨⟨s, hs, rfl⟩, ⟨Circle.exp s, F.core_exp _ _⟩⟩
  have harc : ∀ p ∈ seg '' uIcc (A 0) (B 0),
      ∃ τ ∈ Icc (-(π / 2)) (π / 2), Ψ (Complex.exp ((τ : ℝ) * Complex.I)) = p := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨σa, -, -, -, -, -, ha, -⟩ := hreg.directions
    have hdisc : ∀ τ : ℝ, Complex.exp (τ * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := fun τ =>
      mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I τ).le
    have hconn : IsPreconnected
        ((fun τ : ℝ => Ψ (Complex.exp (τ * Complex.I))) '' Icc (-(π / 2)) (π / 2)) :=
      isPreconnected_Icc.image _ (hreg.region.inv_continuousOn.comp
        (Continuous.continuousOn (by fun_prop)) fun τ _ => hdisc τ)
    set P := (fun τ : ℝ => Ψ (Complex.exp (τ * Complex.I))) '' Icc (-(π / 2)) (π / 2)
    have hend : ∀ (τ : ℝ) (z : ℂ), τ ∈ Icc (-(π / 2)) (π / 2) →
        Complex.exp (τ * Complex.I) = z → Ψ z ∈ P := fun τ z hτ e => ⟨τ, hτ, congrArg Ψ e⟩
    have hPsub : P ⊆ seg '' uIcc (A 0) s ∪ seg '' uIcc s (B 0) := by
      rintro _ ⟨τ, hτ, rfl⟩
      obtain ⟨⟨x, hx, hxe⟩, -⟩ := hcore _ (hreg.region.inv_mapsTo (hdisc τ))
        (mem_iUnion.2 ⟨F.μ, σa τ, ha τ hτ⟩)
      show Ψ (Complex.exp (τ * Complex.I)) ∈ _
      rw [← hxe, ← image_union]
      exact mem_image_of_mem seg (uIcc_subset_uIcc_union_uIcc hx)
    have hsegc : Continuous seg := (F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)
    obtain ⟨p, ⟨τ, hτ, rfl⟩, ⟨x, hx, hxe⟩, x', hx', hxe'⟩ :=
      isPreconnected_closed_iff.1 hconn _ _ (isCompact_uIcc.image hsegc).isClosed
        (isCompact_uIcc.image hsegc).isClosed hPsub
        ⟨Ψ (-Complex.I), hend (-(π / 2)) _ ⟨le_rfl, by linarith [Real.pi_pos]⟩
          (by rw [← Complex.exp_neg_pi_div_two_mul_I]; congr 1; push_cast; ring),
          A 0, left_mem_uIcc, eN.symm⟩
        ⟨Ψ Complex.I, hend (π / 2) _ ⟨by linarith [Real.pi_pos], le_rfl⟩
          (by push_cast; exact Complex.exp_pi_div_two_mul_I), B 0, right_mem_uIcc, eI.symm⟩
    refine ⟨τ, hτ, hxe'.symm.trans ?_⟩
    obtain ⟨-, k, hk'⟩ := (F.isBand F.μ).injective (x', 0) (x, 0) (by simp) (by simp)
      (hxe'.trans hxe.symm)
    simp only at hk'
    have hw := hwidth 0 ⟨by linarith [min_le_left 0 (κ * t₀)],
      by linarith [le_max_left 0 (κ * t₀)]⟩
    have hxB := uIcc_subset_uIcc left_mem_uIcc hs hx
    have hxB' := uIcc_subset_uIcc hs right_mem_uIcc hx'
    obtain rfl : k = 0 := int_eq_zero_of_abs_lt_turn (abs_lt.2
      ⟨by linarith [hxB.1, hxB.2, hxB'.1, hxB'.2], by linarith [hxB.1, hxB.2, hxB'.1, hxB'.2]⟩)
    obtain rfl : x' = x := by simp at hk'; linarith
    have : x' = s := by
      rw [mem_uIcc] at hs hx hx'
      rcases hs with hs | hs <;> rcases hx with hx | hx <;> rcases hx' with hx' | hx' <;> linarith
    rw [this]
  exact { hreg with
    region := { hreg.region with
      side_right := fun p hp hpE => by
        obtain ⟨τ, hτ, hτe⟩ := harc p (hcore p hp hpE.1).1
        rw [← hτe, hreg.region.right_inv _
          (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I τ).le)]
        exact ⟨Complex.norm_exp_ofReal_mul_I τ, by
          rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc hτ⟩ }
    isCompact_side := (isCompact_iUnion fun j =>
      isCompact_range (F.isCurveFamily_core.continuous j)).inter_right (hreg.region.image_eq ▸
        (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
          hreg.region.inv_continuousOn).isClosed
    side_subset := fun p hp => ⟨(hcore p hp.2 hp.1).2, hp.2⟩
    vertex_mem := ⟨mem_iUnion.2 ⟨F.μ, (hreg.side_subset hreg.vertex_mem).1⟩,
      (hreg.side_subset hreg.vertex_mem).2⟩
    isClosed_rest := by rw [Set.sdiff_self]; exact isClosed_empty }

omit [PreconnectedSpace S] in
/-- **Two steps at the seam are ordered at the core**: the upper one is below. -/
theorem stepLevel_seam_lt {q : ℕ} {n : ℤ} {m p : ℕ} {ε b ξ ζ : ℝ} {r i : ℤ} (hξ : 0 < ξ)
    (hζ : 0 < ζ) (hi : (q : ℤ) ∣ i - (r + p)) :
    stepLevel q n m ε b ξ (residueShift q r (-ζ) ζ) (fun _ : ℤ => (0 : ℝ)) (p + 1) (i + 1) 0 <
      stepLevel q n m ε b ξ (residueShift q r (-ζ) ζ) (fun _ : ℤ => (0 : ℝ)) p i 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := by norm_num
  rw [stepLevel_middle h0, stepLevel_middle h0, stepPlateau, stepPlateau,
    show i + 1 - ((p + 1 : ℕ) : ℤ) = i - p by push_cast; ring, residueShift,
    if_pos (show (q : ℤ) ∣ i - p - r by rwa [sub_sub, add_comm])]
  push_cast
  linarith

end KnotFloer.SurgeryFormula

end
