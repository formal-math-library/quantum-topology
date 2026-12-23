/-
The linking of a link in the sphere with its push-off along the vertical field of space.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Lasagna.GlTwo.Framing.Number
import Canon.Lemmas.Lasagna.GlTwo.Framing.Writhe
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The vertical push-off in the sphere

Inverse stereographic projection carries the vertical field along a link over a diagram to a field
tangent to the sphere.  The normalised push-off along it is seen in space as a push-off along a
field that tends to the vertical one, so for a small amount its linking with the link is the writhe.

## Main results

* `Lasagna.GlTwo.exists_stereoProj_push_eq`: the normalised push-off, seen in space.
* `Lasagna.GlTwo.exists_pos_sum_curvesLinking_vertical`: the linking numbers add up to the writhe.
* `Lasagna.GlTwo.framingNumber_eq_of_isVerticalMirror`: the framing number of a vertically framed
  mirror image is the number of negative crossings less that of positive ones.
-/

open scoped Manifold ContDiff
open Metric Set Function Knot

noncomputable section

namespace Lasagna.GlTwo

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The image in four-space of the vector `e` at `x` under inverse stereographic projection. -/
def stereoVector (e x : E3) : E4 := fderiv ℝ (fun z => (stereoInv z : E4)) x e

theorem hasDerivAt_stereoInv_line (e x : E3) :
    HasDerivAt (fun s : ℝ => (stereoInv (x + s • e) : E4)) (stereoVector e x) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    ((contDiff_coe_stereoInv.differentiable (by simp)) x).hasFDerivAt hl (by simp)

/-- The first three coordinates of the image of a vector. -/
theorem stereoVector_apply_castSucc (e x : E3) (i : Fin 3) :
    stereoVector e x i.castSucc =
      e i * (1 - (stereoInv x : E4) 3) - x i * stereoVector e x 3 := by
  have hc : ∀ k : Fin 4, HasDerivAt (fun s : ℝ => (stereoInv (x + s • e) : E4) k)
      (stereoVector e x k) 0 := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_stereoInv_line e x)
  have heq : ∀ s : ℝ, (stereoInv (x + s • e) : E4) i.castSucc =
      (x i + s * e i) * (1 - (stereoInv (x + s • e) : E4) 3) := by
    intro s
    have h := sub_ne_zero.2 (stereoInv_apply_three_ne_one (x + s • e)).symm
    have hi := congrArg (fun z : E3 => z i) (stereoProj_stereoInv (x + s • e))
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
    rw [← hi]
    fin_cases i <;> simp [stereoProj] <;> field_simp
  have h2 := ((((hasDerivAt_id (0 : ℝ)).mul_const (e i)).const_add (x i)).mul
    ((hc 3).const_sub 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => (heq s).trans rfl)
  rw [(hc i.castSucc).unique h2]
  simp
  ring

/-- The image of a vector is tangent to the sphere. -/
theorem inner_stereoInv_stereoVector (e x : E3) :
    inner ℝ (stereoInv x : E4) (stereoVector e x) = 0 := by
  have h := (hasDerivAt_stereoInv_line e x).norm_sq
  have h1 : (fun s : ℝ => ‖(stereoInv (x + s • e) : E4)‖ ^ 2) = fun _ => 1 := by
    funext s
    rw [norm_eq_of_mem_sphere, one_pow]
  rw [h1] at h
  have := h.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  simpa using this

theorem contDiff_stereoVector (e : E3) : ContDiff ℝ ∞ (stereoVector e) :=
  ((contDiff_coe_stereoInv.fderiv_right (by simp)).clm_apply contDiff_const)

/-- The vector of the tangent map of inverse stereographic projection, seen in four-space. -/
theorem mfderiv_coe_tangentMap_stereoInv (e x : E3) :
    mfderiv (𝓡 3) 𝓘(ℝ, E4) Subtype.val (stereoInv x)
      (tangentMap (𝓡 3) (𝓡 3) stereoInv ⟨x, e⟩).2 = stereoVector e x := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓘(ℝ, E4)) (g := Subtype.val)
    (f := stereoInv) x ((contMDiff_coe_sphere (m := ∞) (n := 3) _).mdifferentiableAt (by simp))
    ((contMDiff_stereoInv x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (fun T => T e) h).symm

theorem norm_stereoInv_add_smul (e x : E3) (ε : ℝ) :
    ‖(stereoInv x : E4) + ε • stereoVector e x‖ =
      √(1 + ε ^ 2 * ‖stereoVector e x‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg ((stereoInv x : E4) + ε • stereoVector e x))]
  congr 1
  rw [norm_add_sq_real, norm_eq_of_mem_sphere, inner_smul_right, inner_stereoInv_stereoVector,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **The normalised push-off seen in space.**  Along a closed curve, the normalised push-off of
its image by `ε` along the image of the vector `e` is the push-off of the curve by `ε` along a
field that depends smoothly on `ε`, is `e` at `0`, and is transverse for small `ε`. -/
theorem exists_stereoProj_push_eq {M : ℝ → E3} (hM : ContDiff ℝ ∞ M)
    (hp : Periodic M (2 * Real.pi)) (e : E3)
    (he : ∀ t, LinearIndependent ℝ ![deriv M t, e]) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ q : ℝ → ℝ → E3, (∀ t, q 0 t = e) ∧
      (∀ ε, Periodic (q ε) (2 * Real.pi)) ∧
      (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ u, |f u| ≤ δ) →
        ContDiff ℝ ∞ fun p : ℝ × ℝ => q (f p.1) p.2) ∧
      ∀ ε t, |ε| ≤ δ → LinearIndependent ℝ ![deriv M t, q ε t] ∧
        (stereoInv (M t) : E4) + ε • stereoVector e (M t) ≠ 0 ∧
        (‖(stereoInv (M t) : E4) + ε • stereoVector e (M t)‖⁻¹ •
          ((stereoInv (M t) : E4) + ε • stereoVector e (M t))) 3 ≠ 1 ∧
        stereoProj (‖(stereoInv (M t) : E4) + ε • stereoVector e (M t)‖⁻¹ •
          ((stereoInv (M t) : E4) + ε • stereoVector e (M t))) = M t + ε • q ε t := by
  let a : ℝ → E4 := fun t => stereoInv (M t)
  let ν : ℝ → E4 := fun t => stereoVector e (M t)
  let r : ℝ → ℝ → ℝ := fun ε t => √(1 + ε ^ 2 * ‖ν t‖ ^ 2)
  let den : ℝ → ℝ → ℝ := fun ε t => r ε t - (a t 3 + ε * ν t 3)
  let q : ℝ → ℝ → E3 := fun ε t =>
    (den ε t)⁻¹ • ((1 - a t 3) • e - (ε * ‖ν t‖ ^ 2 / (r ε t + 1)) • M t)
  have hpa : Periodic a (2 * Real.pi) := fun t => by simp only [a, hp t]
  have hpν : Periodic ν (2 * Real.pi) := fun t => by simp only [ν, hp t]
  have hpd : ∀ ε, Periodic (den ε) (2 * Real.pi) := fun ε t => by
    simp only [den, r, hpa t, hpν t]
  have hpq : ∀ ε, Periodic (q ε) (2 * Real.pi) := fun ε t => by
    simp only [q, r, hpd ε t, hpa t, hpν t, hp t]
  have ha3 : ∀ t, 1 - a t 3 ≠ 0 := fun t =>
    sub_ne_zero.2 (stereoInv_apply_three_ne_one (M t)).symm
  have hden0 : ∀ t, den 0 t = 1 - a t 3 := fun t => by simp [den, r]
  have hq0 : ∀ t, q 0 t = e := fun t => by
    simp [q, hden0, smul_smul, inv_mul_cancel₀ (ha3 t)]
  have hA : ContDiff ℝ ∞ fun z : ℝ × ℝ => a z.2 :=
    (contDiff_coe_stereoInv.comp hM).comp contDiff_snd
  have hV : ContDiff ℝ ∞ fun z : ℝ × ℝ => ν z.2 :=
    ((contDiff_stereoVector e).comp hM).comp contDiff_snd
  have hr : ContDiff ℝ ∞ fun z : ℝ × ℝ => r z.1 z.2 :=
    (contDiff_const.add ((contDiff_fst.pow 2).mul (hV.norm_sq ℝ))).sqrt fun z => by positivity
  have hd : ContDiff ℝ ∞ fun z : ℝ × ℝ => den z.1 z.2 :=
    hr.sub ((contDiff_euclidean.1 hA 3).add (contDiff_fst.mul (contDiff_euclidean.1 hV 3)))
  have hq : ∀ z : ℝ × ℝ, den z.1 z.2 ≠ 0 → ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => q z.1 z.2) z :=
    fun z hz => (hd.contDiffAt.inv hz).smul
      (((contDiff_const.sub (contDiff_euclidean.1 hA 3)).smul contDiff_const).sub
        (((contDiff_fst.mul (hV.norm_sq ℝ)).div (hr.add contDiff_const) fun z => by
          positivity).smul (hM.comp contDiff_snd))).contDiffAt
  have hdM : Continuous fun z : ℝ × ℝ => deriv M z.2 :=
    (hM.continuous_deriv (by simp)).comp continuous_snd
  have hloc : ∀ t, ∀ᶠ z : ℝ × ℝ in nhds (0, t),
      den z.1 z.2 ≠ 0 ∧ LinearIndependent ℝ ![deriv M z.2, q z.1 z.2] := by
    intro t
    have h0 : den 0 t ≠ 0 := by rw [hden0]; exact ha3 t
    refine (hd.continuous.continuousAt.eventually_ne h0).and ?_
    have hc : ContinuousAt (fun z : ℝ × ℝ => (![deriv M z.2, q z.1 z.2] : Fin 2 → E3)) (0, t) := by
      refine continuousAt_pi.2 fun k => ?_
      fin_cases k
      · exact hdM.continuousAt
      · exact (hq (0, t) h0).continuousAt
    refine hc.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds ?_)
    simpa [hq0] using he t
  have hev := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun ε t => den ε t ≠ 0 ∧ LinearIndependent ℝ ![deriv M t, q ε t])
    fun t _ => hloc t
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hgood : ∀ ε t, |ε| ≤ δ / 2 → den ε t ≠ 0 ∧
      LinearIndependent ℝ ![deriv M t, q ε t] := by
    intro ε t hε
    have hmem := toIcoMod_mem_Ico' Real.two_pi_pos t
    have h := hball (y := ε) (by rw [Real.dist_eq, sub_zero]; linarith) _ ⟨hmem.1, hmem.2.le⟩
    have e' := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t
    have hdM' : Periodic (deriv M) (2 * Real.pi) := fun s => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · s) (funext hp)
    rw [← e', (hpd ε).zsmul, (hpq ε).zsmul, hdM'.zsmul]
    exact h
  refine ⟨δ / 2, half_pos hδ, q, hq0, hpq, fun f hf hfb => contDiff_iff_contDiffAt.2 fun p => ?_,
    fun ε t hε => ?_⟩
  · exact ContDiffAt.comp (g := fun z : ℝ × ℝ => q z.1 z.2) (f := fun p : ℝ × ℝ => (f p.1, p.2)) p
      (hq (f p.1, p.2) (hgood _ _ (hfb p.1)).1)
      ((hf.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  obtain ⟨hd0, hli⟩ := hgood ε t hε
  have hn : ‖a t + ε • ν t‖ = r ε t := norm_stereoInv_add_smul e (M t) ε
  have hr0 : 0 < r ε t := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ε t ^ 2 = 1 + ε ^ 2 * ‖ν t‖ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨hli, fun h0 => hr0.ne' (by rw [← hn, h0, norm_zero]), ?_, ?_⟩
  · show (‖a t + ε • ν t‖⁻¹ • (a t + ε • ν t)) 3 ≠ 1
    rw [hn, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
    intro h
    rw [div_eq_one_iff_eq hr0.ne'] at h
    exact hd0 (by simp only [den, ← h]; simp)
  show stereoProj (‖a t + ε • ν t‖⁻¹ • (a t + ε • ν t)) = M t + ε • q ε t
  have hd0' : r ε t - (a t 3 + ε * ν t 3) ≠ 0 := hd0
  have hr1 : r ε t + 1 ≠ 0 := by positivity
  have hcoord : ∀ i : Fin 3, a t i.castSucc = M t i * (1 - a t 3) := fun i => by
    have h := sub_ne_zero.2 (stereoInv_apply_three_ne_one (M t)).symm
    have hi := congrArg (fun z : E3 => z i) (stereoProj_stereoInv (M t))
    simp only at hi
    show (stereoInv (M t) : E4) i.castSucc = M t i * (1 - (stereoInv (M t) : E4) 3)
    rw [← hi]
    fin_cases i <;> simp [stereoProj] <;> field_simp
  ext i
  have hνi : ν t i.castSucc = e i * (1 - a t 3) - M t i * ν t 3 :=
    stereoVector_apply_castSucc e (M t) i
  have hlhs : stereoProj (‖a t + ε • ν t‖⁻¹ • (a t + ε • ν t)) i =
      (a t i.castSucc + ε * ν t i.castSucc) / den ε t := by
    rw [hn]
    fin_cases i <;> simp [stereoProj] <;> field_simp <;> simp only [den] <;> ring
  rw [hlhs, hcoord, hνi]
  simp only [q, den, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp
  linear_combination (-(M t i)) * hr2

variable {n : ℕ}

/-- **The linking with the vertical push-off in the sphere.**  For all small `ε > 0` the images in
the sphere of the components of a link over a diagram miss their normalised push-offs by `ε`
along the image of the vertical field, and the linking numbers add up to the writhe. -/
theorem exists_pos_sum_curvesLinking_vertical {D : _root_.Diagram.PlaneDiagram n}
    {L : Knot.Link (𝓡 3) E3 n} (hD : D.IsProjectionOf L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ b : Fin n → ℝ → sphere (0 : E4) 1,
        (∀ j t, (b j t : E4) =
          ‖(stereoInv (L j t) : E4) + ε • stereoVector _root_.Diagram.vertical (L j t)‖⁻¹ •
            ((stereoInv (L j t) : E4) + ε • stereoVector _root_.Diagram.vertical (L j t))) →
        (∀ i, IsSphereLoop fun s => stereoInv (L i s)) ∧ (∀ j, IsSphereLoop (b j)) ∧
        (∀ i j s t, stereoInv (L i s) ≠ b j t) ∧
        ∑ i, ∑ j, curvesLinking (fun s => stereoInv (L i s)) (b j) = D.writhe := by
  classical
  set e : E3 := _root_.Diagram.vertical
  have hli : ∀ j t, LinearIndependent ℝ ![deriv (L j) t, e] := fun j t =>
    (LinearIndependent.pair_iff' (L.deriv_ne_zero j t)).2
      fun c h => hD.vertical_ne_smul_deriv j t c h.symm
  choose δ hδ q hq0 hqp hqs hqm using fun j =>
    exists_stereoProj_push_eq (L.contDiff j) (L.periodic j) e (hli j)
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ j, δ₀ ≤ δ j := by
    obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option (Fin n) => o.elim 1 δ
    refine ⟨o.elim 1 δ, ?_, fun j => ho (some j)⟩
    cases o with
    | none => exact one_pos
    | some j => exact hδ j
  let f : ℝ → ℝ := fun u => δ₀ * Real.sin (u * (Real.pi / 2))
  have hf : ∀ u, |f u| ≤ δ₀ := fun u => by
    simp only [f, abs_mul, abs_of_pos hδ₀]
    exact mul_le_of_le_one_right hδ₀.le (Real.abs_sin_le_one _)
  have hfs : ContDiff ℝ ∞ f :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const))
  obtain ⟨β, hβ, hband⟩ := NormalBand.exists_pos_band_family (c := fun _ k => L k)
    (v := fun u k => q k (f u)) Real.two_pi_pos
    (fun k => ((L.contDiff k).comp contDiff_snd).of_le ENat.LEInfty.out)
    (fun k => (hqs k f hfs fun u => (hf u).trans (hle k)).of_le ENat.LEInfty.out)
    (fun _ => L.periodic) (fun u k => hqp k (f u)) (fun _ _ _ _ _ _ h => L.injective h)
    fun u _ k t => (hqm k (f u) t ((hf u).trans (hle k))).1
  obtain ⟨ε₁, hε₁, hsum⟩ := exists_pos_sum_linkingIntegral_vertical hD
  refine ⟨min (min δ₀ β) ε₁, lt_min (lt_min hδ₀ hβ) hε₁, fun ε hε hlt b hb => ?_⟩
  obtain ⟨⟨hεδ, hεβ⟩, hε1⟩ := lt_min_iff.1 hlt |>.imp_left lt_min_iff.1
  -- the family from the vertical push-off to the seen push-off
  let σ : ℝ → ℝ := fun u => ε * Real.smoothTransition u
  have hσ : ∀ u, |σ u| ≤ δ₀ := fun u => by
    rw [abs_of_nonneg (mul_nonneg hε.le (Real.smoothTransition.nonneg u))]
    exact (mul_le_of_le_one_right hε.le (Real.smoothTransition.le_one u)).trans hεδ.le
  have hne : ∀ u i j s t, L i s ≠ L j t + ε • q j (σ u) t := by
    intro u i j s t h
    set x := σ u / δ₀
    have hx : x ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hε.le (Real.smoothTransition.nonneg u)) hδ₀.le,
        (div_le_one hδ₀).2 ((le_abs_self _).trans (hσ u))⟩
    have hpi : Real.pi / 2 ≠ 0 := by positivity
    set w := Real.arcsin x / (Real.pi / 2)
    have hw : w ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Real.arcsin_nonneg.2 hx.1) (by positivity),
        (div_le_one (by positivity)).2 (Real.arcsin_le_pi_div_two x)⟩
    have hfw : f w = σ u := by
      simp only [f, w]
      rw [div_mul_cancel₀ _ hpi, Real.sin_arcsin (by linarith [hx.1]) hx.2,
        mul_div_cancel₀ _ hδ₀.ne']
    exact hε.ne ((hband w hw).1 i j s t 0 ε (by simpa using hβ.le)
      (by rw [abs_of_pos hε]; exact hεβ.le) (by simpa [hfw] using h)).2.1
  have hrel : ∀ j t, stereoProj (b j t : E4) = L j t + ε • q j ε t ∧
      (b j t : E4) 3 ≠ 1 := fun j t => by
    obtain ⟨-, -, h3, hp⟩ := hqm j ε t (by rw [abs_of_pos hε]; exact hεδ.le.trans (hle j))
    rw [hb j t]
    exact ⟨hp, h3⟩
  have hloopA : ∀ i, IsSphereLoop fun s => stereoInv (L i s) := fun i =>
    ⟨contMDiff_stereoInv.comp (L.contMDiff i), fun s => congrArg stereoInv (L.periodic i s)⟩
  have hloopB : ∀ j, IsSphereLoop (b j) := fun j => by
    have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hy : ContDiff ℝ ∞ fun t => (stereoInv (L j t) : E4) + ε • stereoVector e (L j t) :=
      (contDiff_coe_stereoInv.comp (L.contDiff j)).add
        (((contDiff_stereoVector e).comp (L.contDiff j)).const_smul ε)
    have hy0 : ∀ t, (stereoInv (L j t) : E4) + ε • stereoVector e (L j t) ≠ 0 := fun t =>
      (hqm j ε t (by rw [abs_of_pos hε]; exact hεδ.le.trans (hle j))).2.1
    refine ⟨?_, fun t => Subtype.ext (by rw [hb, hb, L.periodic j t])⟩
    refine ContMDiff.codRestrict_sphere (f := fun t => (b j t : E4)) ?_ fun t => (b j t).2
    rw [show (fun t => (b j t : E4)) = _ from funext (hb j)]
    exact (((hy.norm ℝ hy0).inv fun t => norm_ne_zero_iff.2 (hy0 t)).smul hy).contMDiff
  have hsee : ∀ j t, (b j t : E4) = stereoInv (L j t + ε • q j ε t) := fun j t => by
    rw [← (hrel j t).1, stereoInv_stereoProj (by simp) (hrel j t).2]
  have hmiss : ∀ i j s t, stereoInv (L i s) ≠ b j t := fun i j s t h => by
    have h' := congrArg (fun z : sphere (0 : E4) 1 => stereoProj (z : E4)) h
    simp only [stereoProj_stereoInv, (hrel j t).1] at h'
    have := hne 1 i j s t
    simp only [σ, Real.smoothTransition.one_of_one_le le_rfl, mul_one] at this
    exact this h'
  refine ⟨hloopA, hloopB, hmiss, ?_⟩
  have hpair : ∀ i j, curvesLinking (fun s => stereoInv (L i s)) (b j) =
      curveLinkingNumber (L i) (fun t => L j t + ε • e) := by
    intro i j
    have hpole : ∀ x : sphere (0 : E4) 1, (x : E4) 3 ≠ 1 → x ≠ spherePole := fun x hx h =>
      hx (by rw [h]; simp [spherePole])
    rw [curvesLinking_eq_stereoProj (hloopA i) (hloopB j) (hmiss i j)
      (fun s => hpole _ (stereoInv_apply_three_ne_one _)) fun t => hpole _ (hrel j t).2]
    simp only [stereoProj_stereoInv, (hrel j _).1, curveLinkingNumber]
    congr 2
    have hfam := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ => L i)
      (g₂ := fun u t => L j t + ε • q j (σ u) t)
      (((L.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out)
      ((((L.contDiff j).comp contDiff_snd).add
        ((hqs j σ (contDiff_const.mul Real.smoothTransition.contDiff)
          fun u => (hσ u).trans (hle j)).const_smul ε)).of_le ENat.LEInfty.out)
      (fun _ => L.periodic i) (fun u t => by simp only [L.periodic j t, hqp j (σ u) t])
      (fun u => hne u i j) 1 0
    simpa [σ, Real.smoothTransition.one_of_one_le le_rfl,
      Real.smoothTransition.zero_of_nonpos le_rfl, hq0] using hfam
  obtain ⟨hdis, hval⟩ := hsum ε hε hε1
  simp only [hpair]
  have hcast : ∀ i j, (curveLinkingNumber (L i) (fun t => L j t + ε • e) : ℝ) =
      linkingIntegral (L i) (fun t => L j t + ε • e) / (4 * Real.pi) := fun i j => by
    obtain ⟨m, hm⟩ := exists_int_linkingIntegral ((L.contDiff i).of_le ENat.LEInfty.out)
      (((L.contDiff j).add contDiff_const).of_le ENat.LEInfty.out) (L.periodic i)
      (fun t => by simp only [L.periodic j t]) (hdis i j)
    rw [curveLinkingNumber, hm, show (4 * Real.pi * m) / (4 * Real.pi) = (m : ℝ) by field_simp,
      round_intCast]
  have hgoal : ((∑ i, ∑ j, curveLinkingNumber (L i) (fun t => L j t + ε • e) : ℤ) : ℝ) =
      (D.writhe : ℝ) := by
    push_cast
    simp only [hcast, ← Finset.sum_div]
    rw [hval]
    field_simp
  exact_mod_cast hgoal

/-- For the mirror image of the link of a frame the linking numbers add up to the number of
negative crossings less the number of positive ones. -/
theorem exists_pos_sum_curvesLinking_frame_mirror
    {X : BarNatan.OrientedTangleDiagram []} (F : Knot.Frame X.toCode) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ b : Fin F.n → ℝ → sphere (0 : E4) 1,
        (∀ j t, (b j t : E4) =
          ‖(stereoInv (F.link.mirror j t) : E4) +
              ε • stereoVector _root_.Diagram.vertical (F.link.mirror j t)‖⁻¹ •
            ((stereoInv (F.link.mirror j t) : E4) +
              ε • stereoVector _root_.Diagram.vertical (F.link.mirror j t))) →
        (∀ i, IsSphereLoop fun s => stereoInv (F.link.mirror i s)) ∧ (∀ j, IsSphereLoop (b j)) ∧
        (∀ i j s t, stereoInv (F.link.mirror i s) ≠ b j t) ∧
        ∑ i, ∑ j, curvesLinking (fun s => stereoInv (F.link.mirror i s)) (b j) =
          (X.numNegative : ℤ) - X.numPositive := by
  simpa [_root_.Diagram.PlaneDiagram.writhe_mirror, frame_writhe_eq F] using
    exists_pos_sum_curvesLinking_vertical F.isProjectionOf.mirror

/-- The vertical field along a curve, as vectors tangent to the sphere. -/
theorem contMDiff_stereoVector_field {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) (e : E3) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ fun t => tangentMap (𝓡 3) (𝓡 3) stereoInv ⟨c t, e⟩ := by
  have h : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ fun t => (⟨c t, e⟩ : TangentBundle (𝓡 3) E3) :=
    fun t => Bundle.contMDiffAt_totalSpace.2 ⟨hc.contMDiff t, by simpa using contMDiffAt_const⟩
  exact (contMDiff_stereoInv.contMDiff_tangentMap le_rfl).comp h

/-- **The framing number of a vertically framed mirror image** of the link of a frame is the
number of negative crossings less the number of positive ones. -/
theorem framingNumber_eq_of_isVerticalMirror {X : BarNatan.OrientedTangleDiagram []}
    (F : Knot.Frame X.toCode) {K : SphereLink} (hK : IsVerticalMirror K F.link) :
    framingNumber K = (X.numNegative : ℤ) - X.numPositive := by
  set e : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let M := F.link.mirror
  let P : FramedLoops K :=
    { n := F.n
      link := M.toSphere
      field := fun i t => tangentMap (𝓡 3) (𝓡 3) stereoInv ⟨M i t, e⟩
      contMDiff_field := fun i => contMDiff_stereoVector_field (M.contDiff i) e
      periodic_field := fun i t => congrArg (fun x => tangentMap (𝓡 3) (𝓡 3) stereoInv
        (⟨x, e⟩ : TangentBundle (𝓡 3) E3)) (M.periodic i t)
      proj_field := fun i t => rfl
      field_ne := fun i t c h => by
        have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.toSphere i) t (1 : ℝ) =
            mfderiv (𝓡 3) (𝓡 3) stereoInv (M i t) (deriv (M i) t) := by
          show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (stereoInv ∘ M i) t (1 : ℝ) = _
          rw [mfderiv_comp t (contMDiff_stereoInv.mdifferentiableAt (by simp))
            ((M.contDiff i).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
          rfl
        have hv := eq_of_heq ((Bundle.TotalSpace.mk.injEq ..).mp h).2
        change mfderiv (𝓡 3) (𝓡 3) stereoInv (M i t) e = _ at hv
        exact F.isProjectionOf.mirror.vertical_ne_smul_deriv i t c (mfderiv_stereoInv_injective _
          (hv.trans ((congrArg (c • ·) hm).trans (map_smul _ c _).symm)))
      tangents_eq := hK.1
      framing_eq := hK.2 }
  obtain ⟨ε₀, hε₀, hw⟩ := exists_pos_sum_curvesLinking_frame_mirror F
  have hpos : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), 0 < x ∧ x < ε₀ :=
    (show ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), 0 < x from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε₀))
  obtain ⟨ε, ⟨hε, hlt⟩, -, hsum⟩ := (hpos.and (eventually_linkingSum_push_eq P)).exists
  have hvec : ∀ i t, P.vec i t = stereoVector _root_.Diagram.vertical (M i t) := fun i t =>
    mfderiv_coe_tangentMap_stereoInv e (M i t)
  obtain ⟨-, -, -, h⟩ := hw ε hε hlt (P.push ε) fun j t => by
    rw [← hvec j t]
    exact P.coe_push ε j t
  exact hsum.symm.trans h

end Lasagna.GlTwo

end
