/-
Tubes around the cylinders of a concordance.
-/
import Canon.Lemmas.Analysis.ThinNormalTube
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Knot.ConcordanceComplement.Frames
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Tubes around the cylinders of a concordance

Small discs in the planes of a normal frame give disjoint open tubes around the cylinders of a
concordance. They are cones at both ends, and there they are smooth and
preserve orientation. Openness is invariance of domain: the frames are only continuous.

## Main definitions and results

* `Knot.CylinderTubes C`: tubes around the cylinders `C`.
* `Knot.ConcordanceCylinders.nonempty_cylinderTubes`: they exist.
-/

open scoped Topology ContDiff
open Set Filter

namespace Knot

/-- Tubes around the cylinders of a concordance: maps of the circle times the line times the plane
that on the discs of radius one are disjoint open embeddings, are cones at both ends, and are
positively oriented there. -/
structure CylinderTubes {m : ℕ} {p q : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)}
    (C : ConcordanceCylinders p q) where
  /-- The tubes. -/
  toFun : Fin m → Circle × ℝ × ℂ → EuclideanSpace ℝ (Fin 4)
  /-- The tubes are continuous. -/
  continuous : ∀ i, Continuous (toFun i)
  /-- The open discs sweep out open sets. -/
  isOpen_image : ∀ i (U : Set (Circle × ℝ × ℂ)), IsOpen U → (∀ x ∈ U, ‖x.2.2‖ < 1) →
    IsOpen (toFun i '' U)
  /-- The open discs are disjoint. -/
  injective : ∀ i j x y, ‖x.2.2‖ < 1 → ‖y.2.2‖ < 1 → toFun i x = toFun j y → i = j ∧ x = y
  /-- The tubes miss the origin. -/
  ne_zero : ∀ i x, ‖x.2.2‖ < 1 → toFun i x ≠ 0
  /-- The cores are the cylinders. -/
  core : ∀ i t u, toFun i (Circle.exp t, u, 0) = C.toFun i (t, u)
  /-- The lower ends are cones. -/
  apply_of_nonpos : ∀ i z u w, ‖w‖ < 1 → u ≤ 0 →
    toFun i (z, u, w) = Real.exp u • toFun i (z, 0, w)
  /-- The upper ends are cones. -/
  apply_of_one_le : ∀ i z u w, ‖w‖ < 1 → 1 ≤ u →
    toFun i (z, u, w) = Real.exp (u - 1) • toFun i (z, 1, w)
  /-- At both ends the tubes are smooth. -/
  contDiff_end : ∀ i, ∀ u : ℝ, u = 0 ∨ u = 1 →
    ContDiff ℝ ∞ fun x : ℝ × ℂ => toFun i (Circle.exp x.1, u, x.2)
  /-- At both ends the tubes preserve orientation. -/
  frameDet_pos : ∀ i, ∀ u : ℝ, u = 0 ∨ u = 1 → ∀ x : ℝ × ℂ, ‖x.2‖ < 1 →
    0 < Tube.frameDet (fun x => toFun i (Circle.exp x.1, u, x.2)) x

/-- The frame determinant of a map read at a rescaled disc coordinate. -/
theorem frameDet_comp_smul {f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)} (r : ℝ) (x : ℝ × ℂ)
    (hf : DifferentiableAt ℝ f (x.1, r • x.2)) :
    Tube.frameDet (fun x => f (x.1, r • x.2)) x = r * r * Tube.frameDet f (x.1, r • x.2) := by
  have h : HasFDerivAt (fun x => f (x.1, r • x.2))
      ((fderiv ℝ f (x.1, r • x.2)).comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (r • ContinuousLinearMap.snd ℝ ℝ ℂ))) x :=
    hf.hasFDerivAt.comp x ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (r • ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  simp only [Tube.frameDet, h.fderiv, ContinuousLinearMap.comp_apply]
  have e1 : ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℂ))
      ((1, 0) : ℝ × ℂ) = (1, 0) := by simp
  have e2 : ∀ z : ℂ, ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℂ))
      ((0, z) : ℝ × ℂ) = r • ((0, z) : ℝ × ℂ) := fun z => by simp
  simp only [e1, e2, map_smul]
  have := det₄_smul 1 1 r r (f (x.1, r • x.2)) (fderiv ℝ f (x.1, r • x.2) (1, 0))
    (fderiv ℝ f (x.1, r • x.2) (0, 1)) (fderiv ℝ f (x.1, r • x.2) (0, Complex.I))
  simpa only [det₄, one_smul, one_mul] using this

/-- A continuous map of the circle times the line times the plane that is injective on the open
discs carries their open sets to open sets. -/
theorem isOpen_image_of_injective {T : Circle × ℝ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hTc : Continuous T)
    (hinj : ∀ x y, ‖x.2.2‖ < 1 → ‖y.2.2‖ < 1 → T x = T y → x = y) {U : Set (Circle × ℝ × ℂ)}
    (hU : IsOpen U) (hU1 : ∀ x ∈ U, ‖x.2.2‖ < 1) : IsOpen (T '' U) := by
  let e : ℝ × ℝ × ℂ → Circle × ℝ × ℂ := fun x => (Circle.exp x.1, x.2)
  have hec : Continuous e := (Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd
  have himage : T '' U = ⋃ a : ℝ, (T ∘ e) '' ((Ioo (a - 1) (a + 1) ×ˢ univ) ∩ e ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨⟨z, x⟩, hx, rfl⟩
      refine mem_iUnion.2 ⟨Complex.arg (z : ℂ), (Complex.arg (z : ℂ), x),
        ⟨⟨⟨by linarith, by linarith⟩, trivial⟩, ?_⟩, ?_⟩
      · simpa only [e, mem_preimage, Circle.exp_arg] using hx
      · simp only [Function.comp_apply, e, Circle.exp_arg]
    · intro hy
      obtain ⟨a, x, ⟨-, hx⟩, rfl⟩ := mem_iUnion.1 hy
      exact ⟨e x, hx, rfl⟩
  rw [himage]
  refine isOpen_iUnion fun a => Brouwer.isOpen_image_of_injOn_of_finrank_eq ?_
    ((isOpen_Ioo.prod isOpen_univ).inter (hU.preimage hec))
    (hTc.comp hec).continuousOn ?_
  · simp [Module.finrank_prod, Complex.finrank_real_complex]
  · rintro ⟨t, x⟩ ⟨⟨ht, -⟩, hx⟩ ⟨t', x'⟩ ⟨⟨ht', -⟩, hx'⟩ he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj _ _ (hU1 _ hx) (hU1 _ hx') he)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
    have hk0 : k = 0 := by
      by_contra hk0
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have : |t - t'| < 2 := abs_lt.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
      have e3 : t - t' = k * (2 * Real.pi) := by linarith
      rw [e3, abs_mul, abs_of_pos Real.two_pi_pos] at this
      nlinarith [Real.two_le_pi]
    subst hk0
    exact Prod.ext (by simpa using hk) h2

/-- **Tubes exist.** A frame across the lower curves with positive determinant gives tubes around
the cylinders. -/
theorem ConcordanceCylinders.nonempty_cylinderTubes {m : ℕ}
    {p q : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)} (C : ConcordanceCylinders p q)
    {a₀ b₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)}
    (ha : ∀ i, ContDiff ℝ ∞ (a₀ i)) (hb : ∀ i, ContDiff ℝ ∞ (b₀ i))
    (hap : ∀ i t, a₀ i (t + 2 * Real.pi) = a₀ i t) (hbp : ∀ i t, b₀ i (t + 2 * Real.pi) = b₀ i t)
    (hdet : ∀ i t, 0 < det₄ (p i t) (deriv (p i) t) (a₀ i t) (b₀ i t)) :
    Nonempty (CylinderTubes C) := by
  obtain ⟨A, B, hc, hper, hn, hind, hlow, hhigh, hend, K, hK⟩ :=
    C.exists_normalFrames ha hb hap hbp hdet
  let Φ : Fin m → ℝ × ℝ → ℂ → EuclideanSpace ℝ (Fin 4) :=
    fun i => NormalTube.point (C.toFun i) (A i) (B i)
  have hΦlow : ∀ i t u w, u ≤ 0 → Φ i (t, u) w = Real.exp u • Φ i (t, 0) w := by
    intro i t u w hu
    simp only [Φ, NormalTube.point]
    rw [(hlow i t u hu).1, (hlow i t u hu).2, C.apply_of_lt i t u (hu.trans_lt C.ε_pos),
      C.apply_of_lt i t 0 C.ε_pos, Real.exp_zero, one_smul]
    module
  have hΦhigh : ∀ i t u w, 1 ≤ u → Φ i (t, u) w = Real.exp (u - 1) • Φ i (t, 1) w := by
    intro i t u w hu
    simp only [Φ, NormalTube.point]
    rw [(hhigh i t u hu).1, (hhigh i t u hu).2, C.apply_of_gt i t u (by linarith [C.ε_pos]),
      C.apply_of_gt i t 1 (by linarith [C.ε_pos])]
    simp only [smul_add, smul_smul, ← Real.exp_add, sub_add_cancel]
    module
  obtain ⟨r₁, hr₁, hinj⟩ := NormalTube.exists_pos_injective C.toFun A B
    (fun i => (C.contDiff i).of_le (by norm_cast)) (fun i => (hc i).1) (fun i => (hc i).2)
    C.periodic (fun i t u => (hper i t u).1) (fun i t u => (hper i t u).2) C.injective_fderiv
    (fun i x v => (hn i x v).1) (fun i x v => (hn i x v).2) hind (-2) 3 C.injective
  -- orientation at the ends
  have hend' : ∀ i, ∀ u : ℝ, u = 0 ∨ u = 1 → ContDiff ℝ ∞ (fun x : ℝ × ℂ => Φ i (x.1, u) x.2) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t, 0 < Tube.frameDet (fun x : ℝ × ℂ => Φ i (x.1, u) x.2) (t, w) := by
    intro i u hu
    obtain ⟨hA, hB, hd⟩ := hend i u hu
    have hG : ContDiff ℝ ∞ fun t => C.toFun i (t, u) :=
      (C.contDiff i).comp (contDiff_id.prodMk contDiff_const)
    have hf : ContDiff ℝ ∞ fun x : ℝ × ℂ => Φ i (x.1, u) x.2 :=
      (hG.comp contDiff_fst).add (((Complex.reCLM.contDiff.comp contDiff_snd).smul
        (hA.comp contDiff_fst)).add ((Complex.imCLM.contDiff.comp contDiff_snd).smul
          (hB.comp contDiff_fst)))
    refine ⟨hf, ?_⟩
    set f := fun x : ℝ × ℂ => Φ i (x.1, u) x.2 with hfdef
    have hcont : Continuous (Tube.frameDet f) := by
      have h0 := hf.continuous
      have h1 := hf.continuous_fderiv (by simp)
      refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
      fin_cases a <;> simp <;> fun_prop
    have hfp : ∀ t w, f (t + 2 * Real.pi, w) = f (t, w) := fun t w => by
      simp only [hfdef, Φ, NormalTube.point, C.periodic, (hper i t u).1, (hper i t u).2]
    have hcore : ∀ t, 0 < Tube.frameDet f (t, 0) := by
      intro t
      have hAd := (hA.differentiable (by simp) t).hasDerivAt
      have hBd := (hB.differentiable (by simp) t).hasDerivAt
      have hGd := ((C.contDiff i).differentiable (by simp) (t, u)).hasFDerivAt
      have e1 : fderiv ℝ f (t, 0) (1, 0) = fderiv ℝ (C.toFun i) (t, u) (1, 0) := by
        have h1 : HasDerivAt (fun s : ℝ => f (s, 0)) (fderiv ℝ f (t, 0) (1, 0)) t :=
          (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
            (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ)))
        have h2 : HasDerivAt (fun s : ℝ => f (s, 0)) (fderiv ℝ (C.toFun i) (t, u) (1, 0)) t := by
          have hl : HasDerivAt (fun s : ℝ => (s, u)) (1, 0) t :=
            HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t u)
          have h3 := hGd.comp_hasDerivAt t hl
          refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          simp [hfdef, Φ, NormalTube.point]
        exact h1.unique h2
      have e2 : ∀ z : ℂ, fderiv ℝ f (t, 0) (0, z) = z.re • A i (t, u) + z.im • B i (t, u) := by
        intro z
        have h1 : HasDerivAt (fun s : ℝ => f (t, s • z)) (fderiv ℝ f (t, 0) (0, z)) 0 := by
          have h3 : HasFDerivAt f (fderiv ℝ f (t, 0)) (t, (0 : ℝ) • z) := by
            rw [zero_smul]
            exact (hf.differentiable (by simp) _).hasFDerivAt
          have h4 : HasDerivAt (fun s : ℝ => s • z) z 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
          have h5 : HasDerivAt (fun s : ℝ => (t, s • z)) (0, z) 0 :=
            HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) t) h4
          exact h3.comp_hasDerivAt 0 h5
        have h2 : HasDerivAt (fun s : ℝ => f (t, s • z))
            (z.re • A i (t, u) + z.im • B i (t, u)) 0 := by
          have h3 : HasDerivAt (fun s : ℝ => C.toFun i (t, u) +
              s • (z.re • A i (t, u) + z.im • B i (t, u)))
              (z.re • A i (t, u) + z.im • B i (t, u)) 0 := by
            have h4 := (hasDerivAt_id (0 : ℝ)).smul_const (z.re • A i (t, u) + z.im • B i (t, u))
            rw [one_smul] at h4
            exact h4.const_add _
          refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          simp [hfdef, Φ, NormalTube.point, smul_add, smul_smul]
        exact h1.unique h2
      have := hd t
      simp only [det₄] at this
      simp only [Tube.frameDet, e1, e2]
      simpa [hfdef, Φ, NormalTube.point] using this
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < Tube.frameDet f (s, w) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
      have h : Continuous fun z : ℂ × ℝ => Tube.frameDet f (z.2, z.1) :=
        hcont.comp (continuous_snd.prodMk continuous_fst)
      exact (h.tendsto _).eventually (Ioi_mem_nhds (hcore s))
    filter_upwards [hev] with w hw t
    obtain ⟨s, hs, k, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    have h0 : f (s + k * (2 * Real.pi), w) = f (s, w) := ThinTube.apply_add_int_mul hfp s k w
    have h1 := ThinTube.fderiv_add_int_mul hfp s k w
    simpa only [Tube.frameDet, h0, h1] using hw s (Ico_subset_Icc_self hs)
  -- the radius
  obtain ⟨r, hr, hrr₁, hrK, hrdet⟩ : ∃ r > 0, r < r₁ ∧ r * (|K| + 1) ≤ 1 / 4 ∧
      ∀ i, ∀ u : ℝ, u = 0 ∨ u = 1 → ∀ w : ℂ, ‖w‖ < r → ∀ t,
        0 < Tube.frameDet (fun x : ℝ × ℂ => Φ i (x.1, u) x.2) (t, w) := by
    have hall : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ i, ∀ u : ℝ, u = 0 ∨ u = 1 → ∀ t,
        0 < Tube.frameDet (fun x : ℝ × ℂ => Φ i (x.1, u) x.2) (t, w) :=
      eventually_all.2 fun i => ((hend' i 0 (Or.inl rfl)).2.and (hend' i 1 (Or.inr rfl)).2).mono
        fun w hw u hu => by rcases hu with rfl | rfl <;> [exact hw.1; exact hw.2]
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hall
    refine ⟨min (min (r₁ / 2) δ) (1 / (4 * (|K| + 1))), by positivity, ?_, ?_,
      fun i u hu w hw t => hδ' ?_ i u hu t⟩
    · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
      field_simp
    · rw [dist_zero_right]
      exact hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  let T : Fin m → Circle × ℝ × ℂ → EuclideanSpace ℝ (Fin 4) :=
    fun i x => Φ i (Complex.arg (x.1 : ℂ), x.2.1) (r • x.2.2)
  have hT : ∀ i t u w, T i (Circle.exp t, u, w) = Φ i (t, u) (r • w) := by
    intro i t u w
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    change Φ i (Complex.arg (Circle.exp t : ℂ), u) (r • w) = _
    rw [hk]
    exact (show Function.Periodic (fun s => Φ i (s, u) (r • w)) (2 * Real.pi) from fun s => by
      simp only [Φ, NormalTube.point, C.periodic, (hper i s u).1, (hper i s u).2]).int_mul k t
  have hTc : ∀ i, Continuous (T i) := by
    intro i
    have hq : IsOpenQuotientMap
        (Prod.map Circle.exp (id : ℝ × ℂ → ℝ × ℂ)) :=
      (⟨fun z => ⟨_, Circle.exp_arg z⟩, Circle.exp.continuous,
        Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩ :
          IsOpenQuotientMap Circle.exp).prodMap .id
    refine hq.isQuotientMap.continuous_iff.2 ?_
    rw [show T i ∘ Prod.map Circle.exp (id : ℝ × ℂ → ℝ × ℂ) =
      fun x => Φ i (x.1, x.2.1) (r • x.2.2) from funext fun x => hT i x.1 x.2.1 x.2.2]
    have := (C.contDiff i).continuous
    have := (hc i).1
    have := (hc i).2
    simp only [Φ, NormalTube.point]
    fun_prop
  have hnorm : ∀ i t u (w : ℂ), ‖w‖ < 1 →
      3 / 4 * ‖C.toFun i (t, u)‖ ≤ ‖Φ i (t, u) (r • w)‖ ∧
        ‖Φ i (t, u) (r • w)‖ ≤ 5 / 4 * ‖C.toFun i (t, u)‖ := by
    intro i t u w hw
    have hrw : ‖r • w‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith [norm_nonneg w]
    have h1 : ‖(r • w).re • A i (t, u) + (r • w).im • B i (t, u)‖ ≤
        r * (‖A i (t, u)‖ + ‖B i (t, u)‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans hrw)
        (norm_nonneg _)) (mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans hrw)
        (norm_nonneg _))
    have h2 : r * (‖A i (t, u)‖ + ‖B i (t, u)‖) ≤ 1 / 4 * ‖C.toFun i (t, u)‖ := by
      refine (mul_le_mul_of_nonneg_left (hK i (t, u)) hr.le).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hrK) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self K]) hr.le
    have h3 := norm_add_le (C.toFun i (t, u)) ((r • w).re • A i (t, u) + (r • w).im • B i (t, u))
    have h4 := norm_sub_le_norm_add (C.toFun i (t, u))
      ((r • w).re • A i (t, u) + (r • w).im • B i (t, u))
    simp only [Φ, NormalTube.point]
    constructor <;> linarith
  have hG : ∀ i t u, (u ≤ 0 → ‖C.toFun i (t, u)‖ = Real.exp u) ∧
      (1 ≤ u → ‖C.toFun i (t, u)‖ = Real.exp u) ∧
      (0 ≤ u → 1 ≤ ‖C.toFun i (t, u)‖) ∧ (u ≤ 1 → ‖C.toFun i (t, u)‖ ≤ Real.exp 1) := by
    intro i t u
    have h1 : u ≤ 0 → ‖C.toFun i (t, u)‖ = Real.exp u := fun hu => by
      rw [C.apply_of_lt i t u (hu.trans_lt C.ε_pos), norm_smul, C.norm_bottom, mul_one,
        Real.norm_of_nonneg (Real.exp_pos u).le]
    have h2 : 1 ≤ u → ‖C.toFun i (t, u)‖ = Real.exp u := fun hu => by
      rw [C.apply_of_gt i t u (by linarith [C.ε_pos]), norm_smul, C.norm_top, mul_one,
        Real.norm_of_nonneg (Real.exp_pos u).le]
    refine ⟨h1, h2, fun hu => ?_, fun hu => ?_⟩
    · rcases lt_or_ge 0 u with h0 | h0
      · rcases lt_or_ge u 1 with h' | h'
        · exact (C.norm_mem i t u h0 h').1.le
        · rw [h2 h']
          exact Real.one_le_exp hu
      · rw [h1 h0]
        exact Real.one_le_exp hu
    · rcases lt_or_ge u 1 with h' | h'
      · rcases lt_or_ge 0 u with h0 | h0
        · exact (C.norm_mem i t u h0 h').2.le
        · rw [h1 h0]
          exact Real.exp_le_exp.2 hu
      · rw [h2 h']
        exact Real.exp_le_exp.2 hu
  have hscale : ∀ i t u c w,
      (u ≤ 0 → u + c ≤ 0 → Φ i (t, u + c) w = Real.exp c • Φ i (t, u) w) ∧
        (1 ≤ u → 1 ≤ u + c → Φ i (t, u + c) w = Real.exp c • Φ i (t, u) w) := by
    intro i t u c w
    constructor
    · intro hu huc
      rw [hΦlow i t _ _ huc, hΦlow i t u _ hu, smul_smul, ← Real.exp_add, add_comm u c]
    · intro hu huc
      rw [hΦhigh i t _ _ huc, hΦhigh i t u _ hu, smul_smul, ← Real.exp_add]
      ring_nf
  -- injectivity
  have hslab : ∀ i j t s u v (w w' : ℂ), u ∈ Icc (-2 : ℝ) 3 → v ∈ Icc (-2 : ℝ) 3 → ‖w‖ < 1 →
      ‖w'‖ < 1 → Φ i (t, u) (r • w) = Φ j (s, v) (r • w') →
        i = j ∧ u = v ∧ Circle.exp t = Circle.exp s ∧ w = w' := by
    intro i j t s u v w w' hu hv hw hw' he
    have hlt : ∀ z : ℂ, ‖z‖ < 1 → ‖r • z‖ < r₁ := fun z hz => by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith [norm_nonneg z]
    obtain ⟨h1, h2, ⟨k, hk⟩, h4⟩ := hinj i j t s u v _ _ hu hv (hlt w hw) (hlt w' hw') he
    exact ⟨h1, h2, Circle.exp_eq_exp.2 ⟨k, by linarith⟩, smul_right_injective _ hr.ne' h4⟩
  have hglobal : ∀ i j t s u v (w w' : ℂ), ‖w‖ < 1 → ‖w'‖ < 1 →
      Φ i (t, u) (r • w) = Φ j (s, v) (r • w') →
        i = j ∧ u = v ∧ Circle.exp t = Circle.exp s ∧ w = w' := by
    intro i j t s u v w w' hw hw' he
    have h53 : (5 : ℝ) / 3 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hnu := hnorm i t u w hw
    have hnv := hnorm j s v w' hw'
    rw [he] at hnu
    have hbound : ‖C.toFun i (t, u)‖ ≤ 5 / 3 * ‖C.toFun j (s, v)‖ ∧
        ‖C.toFun j (s, v)‖ ≤ 5 / 3 * ‖C.toFun i (t, u)‖ :=
      ⟨by linarith, by linarith⟩
    -- both parameters lie in the slab, or both lie at one end, close to each other
    have hcases : (u ∈ Icc (-2 : ℝ) 3 ∧ v ∈ Icc (-2 : ℝ) 3) ∨
        (((u ≤ 0 ∧ v ≤ 0) ∨ (1 ≤ u ∧ 1 ≤ v)) ∧ |u - v| < 1) := by
      have hexp : ∀ a b : ℝ, Real.exp a ≤ 5 / 3 * Real.exp b → a - b < 1 := fun a b h => by
        rw [← Real.exp_lt_exp, Real.exp_sub, div_lt_iff₀ (Real.exp_pos b)]
        exact h.trans_lt (mul_lt_mul_of_pos_right h53 (Real.exp_pos b))
      have hside : ∀ i j t s u v, ‖C.toFun i (t, u)‖ ≤ 5 / 3 * ‖C.toFun j (s, v)‖ →
          ‖C.toFun j (s, v)‖ ≤ 5 / 3 * ‖C.toFun i (t, u)‖ →
          (u < -2 → v ≤ 0 ∧ |u - v| < 1) ∧ (3 < u → 1 ≤ v ∧ |u - v| < 1) := by
        intro i j t s u v hb hb'
        refine ⟨fun hu => ?_, fun hu => ?_⟩
        · have hu' : u ≤ 0 := by linarith
          rw [(hG i t u).1 hu'] at hb hb'
          have hv : v ≤ 0 := by
            by_contra hv
            have h2 : Real.exp u ≤ Real.exp (-2) := Real.exp_le_exp.2 hu.le
            have h3 : Real.exp (-2) * Real.exp 1 ≤ 1 := by
              rw [← Real.exp_add]
              exact Real.exp_le_one_iff.2 (by norm_num)
            nlinarith [(hG j s v).2.2.1 (not_le.1 hv).le, Real.exp_pos (-2)]
          rw [(hG j s v).1 hv] at hb hb'
          exact ⟨hv, abs_lt.2 ⟨by linarith [hexp _ _ hb'], hexp _ _ hb⟩⟩
        · have hu' : 1 ≤ u := by linarith
          rw [(hG i t u).2.1 hu'] at hb hb'
          have hv : 1 ≤ v := by
            by_contra hv
            have h2 : Real.exp 1 * Real.exp 1 ≤ Real.exp u := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.2 (by linarith)
            nlinarith [(hG j s v).2.2.2 (not_le.1 hv).le, Real.exp_pos 1]
          rw [(hG j s v).2.1 hv] at hb hb'
          exact ⟨hv, abs_lt.2 ⟨by linarith [hexp _ _ hb'], hexp _ _ hb⟩⟩
      have hu := hside i j t s u v hbound.1 hbound.2
      have hv := hside j i s t v u hbound.2 hbound.1
      rw [abs_sub_comm v u] at hv
      by_cases h1 : u < -2
      · exact Or.inr ⟨Or.inl ⟨by linarith, (hu.1 h1).1⟩, (hu.1 h1).2⟩
      by_cases h2 : 3 < u
      · exact Or.inr ⟨Or.inr ⟨by linarith, (hu.2 h2).1⟩, (hu.2 h2).2⟩
      by_cases h3 : v < -2
      · exact Or.inr ⟨Or.inl ⟨(hv.1 h3).1, by linarith⟩, (hv.1 h3).2⟩
      by_cases h4 : 3 < v
      · exact Or.inr ⟨Or.inr ⟨(hv.2 h4).1, by linarith⟩, (hv.2 h4).2⟩
      exact Or.inl ⟨⟨not_lt.1 h1, not_lt.1 h2⟩, not_lt.1 h3, not_lt.1 h4⟩
    rcases hcases with ⟨hu, hv⟩ | ⟨h, huv⟩
    · exact hslab i j t s u v w w' hu hv hw hw' he
    · -- shift both parameters into the slab
      obtain ⟨c, hc', hu, hv, e1, e2⟩ : ∃ c : ℝ, c ≠ 0 ∧ u + Real.log c ∈ Icc (-2 : ℝ) 3 ∧
          v + Real.log c ∈ Icc (-2 : ℝ) 3 ∧
            Φ i (t, u + Real.log c) (r • w) = c • Φ i (t, u) (r • w) ∧
            Φ j (s, v + Real.log c) (r • w') = c • Φ j (s, v) (r • w') := by
        obtain ⟨hl, hl'⟩ := abs_lt.1 huv
        rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · refine ⟨Real.exp (-max u v), (Real.exp_pos _).ne', ?_⟩
          rw [Real.log_exp]
          have hm1 := le_max_left u v
          have hm2 := le_max_right u v
          have hm3 : max u v ≤ u + 1 ∧ max u v ≤ v + 1 :=
            ⟨max_le (by linarith) (by linarith), max_le (by linarith) (by linarith)⟩
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
            (hscale i t u _ _).1 hu (by linarith), (hscale j s v _ _).1 hv (by linarith)⟩
        · refine ⟨Real.exp (1 - min u v), (Real.exp_pos _).ne', ?_⟩
          rw [Real.log_exp]
          have hm1 := min_le_left u v
          have hm2 := min_le_right u v
          have hm3 : u - 1 ≤ min u v ∧ v - 1 ≤ min u v :=
            ⟨le_min (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
            (hscale i t u _ _).2 hu (by linarith), (hscale j s v _ _).2 hv (by linarith)⟩
      obtain ⟨h1, h2, h3, h4⟩ := hslab i j t s _ _ w w' hu hv hw hw' (by rw [e1, e2, he])
      exact ⟨h1, add_right_cancel h2, h3, h4⟩
  have hTinj : ∀ i j x y, ‖x.2.2‖ < 1 → ‖y.2.2‖ < 1 → T i x = T j y → i = j ∧ x = y := by
    rintro i j ⟨z, u, w⟩ ⟨z', v, w'⟩ hw hw' he
    obtain ⟨h1, h2, h3, h4⟩ := hglobal i j (Complex.arg (z : ℂ)) (Complex.arg (z' : ℂ)) u v w w'
      hw hw' he
    rw [Circle.exp_arg, Circle.exp_arg] at h3
    exact ⟨h1, by rw [h2, h3, h4]⟩
  have hopen : ∀ i (U : Set (Circle × ℝ × ℂ)), IsOpen U → (∀ x ∈ U, ‖x.2.2‖ < 1) →
      IsOpen (T i '' U) := fun i U hU hU1 =>
    isOpen_image_of_injective (hTc i) (fun x y hx hy h => (hTinj i i x y hx hy h).2) hU hU1
  refine ⟨⟨T, hTc, hopen, hTinj, ?_, fun i t u => ?_, fun i z u w _ hu => ?_,
    fun i z u w _ hu => ?_, fun i u hu => ?_, fun i u hu x hx => ?_⟩⟩
  · rintro i ⟨z, u, w⟩ hw
    have h1 := (hnorm i (Complex.arg (z : ℂ)) u w hw).1
    have h2 := norm_pos_iff.2 (C.ne_zero i (Complex.arg (z : ℂ), u))
    exact norm_pos_iff.1 (lt_of_lt_of_le (by linarith) h1)
  · simp only [hT, smul_zero, Φ, NormalTube.point, Complex.zero_re, Complex.zero_im, zero_smul,
      add_zero]
  · exact hΦlow i _ u _ hu
  · exact hΦhigh i _ u _ hu
  · simp only [hT]
    exact (hend' i u hu).1.comp (contDiff_fst.prodMk (contDiff_snd.const_smul r))
  · simp only [hT]
    rw [frameDet_comp_smul (f := fun x : ℝ × ℂ => Φ i (x.1, u) x.2) r x
      ((hend' i u hu).1.differentiable (by simp) _)]
    refine mul_pos (mul_pos hr hr) (hrdet i u hu _ ?_ _)
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith [norm_nonneg x.2]

end Knot
