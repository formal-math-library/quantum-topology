/-
Families of tubes in the level below a birth of indices two and three.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.OvalModel
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.TwoThree.Level
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing

/-!
# Graph tubes and planar tubes in the level

A function `f (s, v)` on the circle times the open disc which is strictly monotone along the real
direction of `v` gives the tube `(s, w) ↦ (f exp(i s), v.im k (f))`, `v = squash w`.  Such
functions with one sign of the slope form a convex set, so every such tube is isotopic to a planar
one, `(s, w) ↦ planarTube s (q w)`; the latter are tubes for every injective immersion `q` of the
plane into the disc of radius `4`.

## Main definitions

* `HandleCalculus.Cerf.discPair f`, `planarPair q`: the two kinds of pairs of functions.

## Main results

* `HandleCalculus.Cerf.isTubeSystem_discTube`, `isTubeSystem_planarLevel`.
-/

noncomputable section

open Set Filter Metric Function Real Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open BirthModel

/-- The angle and the squashed normal coordinate. -/
def discPoint (p : ℝ × ℂ) : ℝ × ℂ := (p.1, squash p.2)

/-- The circle times the open disc. -/
def discDomain : Set (ℝ × ℂ) := univ ×ˢ ball (0 : ℂ) 1

theorem discPoint_mem (p : ℝ × ℂ) : discPoint p ∈ discDomain :=
  ⟨mem_univ _, mem_ball_zero_iff.2 (norm_squash_lt_one p.2)⟩

theorem contDiff_discPoint : ContDiff ℝ ∞ discPoint :=
  contDiff_fst.prodMk (contDiff_squash.comp contDiff_snd)

theorem isOpen_discDomain : IsOpen discDomain := isOpen_univ.prod isOpen_ball

/-- The derivative of the squashing is injective. -/
theorem fderiv_squash_injective (w : ℂ) : Injective (fderiv ℝ squash w) := by
  have hd := (contDiffAt_unsquash (norm_squash_lt_one w)).differentiableAt (by simp)
  have e : fderiv ℝ (unsquash ∘ squash) w = ContinuousLinearMap.id ℝ ℂ := by
    rw [show unsquash ∘ squash = id from funext unsquash_squash, fderiv_id]
  rw [fderiv_comp w hd (contDiff_squash.differentiable (by simp) w)] at e
  exact fun u v huv => (DFunLike.congr_fun e u).symm.trans
    ((congrArg (fderiv ℝ unsquash (squash w)) huv).trans (DFunLike.congr_fun e v))

theorem fderiv_discPoint_apply (p : ℝ × ℂ) (v : ℝ × ℂ) :
    fderiv ℝ discPoint p v = (v.1, fderiv ℝ squash p.2 v.2) := by
  have h : HasFDerivAt discPoint _ p := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    ((contDiff_squash.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  rw [h.fderiv]
  rfl

/-- The pair of functions of a function on the circle times the disc. -/
def discPair (f : ℝ × ℂ → ℝ) (k : ℝ → ℝ) : (ℝ × ℂ → ℝ) × (ℝ × ℂ → ℝ) :=
  (fun p => f (discPoint p), fun p => (squash p.2).im * k (f (discPoint p)))

/-- The pair of functions of a map of the plane, giving a planar tube. -/
def planarPair (q : ℂ → ℂ) : (ℝ × ℂ → ℝ) × (ℝ × ℂ → ℝ) :=
  (fun p => 1 + (q p.2).re / 8, fun p => (q p.2).im / 8)

theorem polarPair_planarPair (q : ℂ → ℂ) (p : ℝ × ℂ) :
    polarPair (planarPair q).1 (planarPair q).2 p = planarTube p.1 (q p.2) := rfl

theorem planarPair_bounds {q : ℂ → ℂ} (hb : ∀ w, ‖q w‖ < 4) (p : ℝ × ℂ) :
    0 < (planarPair q).1 p ∧ (planarPair q).1 p < 4 ∧ |(planarPair q).2 p| < 1 := by
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (hb p.2))
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (hb p.2))
  simp only [planarPair, abs_lt]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {ψ : OpenPartialHomeomorph M (BirthModel.Space 3)}
  (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (ht : closedBall 0 128 ⊆ ψ.target)
  {h : M → ℝ} {α : ℝ} (hcut : ∀ x ∈ ψ.source, h x = α * (flat (morseSign 2) (ψ x) + 100000))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
theorem discPair_bounds {f : ℝ × ℂ → ℝ} {k : ℝ → ℝ}
    (hr : ∀ z ∈ discDomain, 0 < f z ∧ f z < 4 ∧ 0 < k (f z) ∧ k (f z) ≤ 1) (p : ℝ × ℂ) :
    0 < (discPair f k).1 p ∧ (discPair f k).1 p < 4 ∧ |(discPair f k).2 p| < 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hr _ (discPoint_mem p)
  refine ⟨h1, h2, ?_⟩
  rw [show (discPair f k).2 p = (squash p.2).im * k (f (discPoint p)) from rfl, abs_mul,
    abs_of_pos h3]
  exact (mul_le_of_le_one_right (abs_nonneg _) h4).trans_lt
    ((Complex.abs_im_le_norm _).trans_lt (norm_squash_lt_one p.2))

include hψ ht hcut

/-- A function strictly monotone along the real direction of the disc gives a tube. -/
theorem isTubeSystem_discTube {f : ℝ × ℂ → ℝ} {k : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f discDomain)
    (hk : ContDiffOn ℝ ∞ k (Ioo 0 4))
    (hr : ∀ z ∈ discDomain, 0 < f z ∧ f z < 4 ∧ 0 < k (f z) ∧ k (f z) ≤ 1)
    (hper : ∀ s, ∀ v ∈ ball (0 : ℂ) 1, f (s + 2 * π, v) = f (s, v))
    (hmono : ∀ z ∈ discDomain, fderiv ℝ f z (0, 1) ≠ 0) :
    IsTubeSystem {x | h x = 0}
      (fun _ : Fin 1 => levelTube ψ (discPair f k).1 (discPair f k).2) := by
  have ha : ContDiff ℝ ∞ (discPair f k).1 :=
    hf.comp_contDiff contDiff_discPoint discPoint_mem
  have hka : ContDiff ℝ ∞ fun p => k ((discPair f k).1 p) :=
    hk.comp_contDiff ha fun p => ⟨(hr _ (discPoint_mem p)).1, (hr _ (discPoint_mem p)).2.1⟩
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => (squash p.2).im :=
    Complex.imCLM.contDiff.comp (contDiff_squash.comp contDiff_snd)
  have hfd : ∀ z ∈ discDomain, DifferentiableAt ℝ f z := fun z hz =>
    (hf.contDiffAt (isOpen_discDomain.mem_nhds hz)).differentiableAt (by simp)
  refine isTubeSystem_levelTube hψ ht hcut ha (him.mul hka) (discPair_bounds hr)
    (fun s w => ?_) (fun s w w' e₁ e₂ => ?_) fun p w e₁ e₂ => ?_
  · have e := hper s (squash w) (mem_ball_zero_iff.2 (norm_squash_lt_one w))
    simp only [discPair, discPoint, e, and_self]
  · simp only [discPair, discPoint] at e₁ e₂
    rw [e₁] at e₂
    have hk0 := (hr _ (discPoint_mem (s, w'))).2.2.1
    have hi := mul_right_cancel₀ (show k (f (s, squash w')) ≠ 0 from hk0.ne') e₂
    suffices hre : (squash w).re = (squash w').re by
      have := congrArg unsquash (Complex.ext hre hi)
      simpa using this
    by_contra hne
    set v := squash w
    set v' := squash w'
    have hb : ∀ t ∈ Icc (0 : ℝ) 1, v + (t * (v'.re - v.re) : ℝ) ∈ ball (0 : ℂ) 1 := fun t ht => by
      have e : v + ((t * (v'.re - v.re) : ℝ) : ℂ) = (1 - t) • v + t • v' := by
        refine Complex.ext ?_ ?_ <;> simp [Complex.real_smul] <;> [skip; rw [hi]] <;> ring
      rw [e]
      exact convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 (norm_squash_lt_one w))
        (mem_ball_zero_iff.2 (norm_squash_lt_one w')) (by linarith [ht.2]) ht.1 (by ring)
    have hd : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => f (s, v + ((t * (v'.re - v.re) : ℝ) : ℂ)))
          ((v'.re - v.re) * fderiv ℝ f (s, v + ((t * (v'.re - v.re) : ℝ) : ℂ)) (0, 1)) t := by
      intro t ht
      have hl : HasDerivAt (fun t : ℝ => ((s, v + ((t * (v'.re - v.re) : ℝ) : ℂ)) : ℝ × ℂ))
          (0, (((v'.re - v.re) : ℝ) : ℂ)) t :=
        (hasDerivAt_const t s).prodMk
          (((hasDerivAt_id t).mul_const (v'.re - v.re)).ofReal_comp.const_add v |>.congr_deriv
            (by simp))
      refine ((hfd _ ⟨mem_univ _, hb t ht⟩).hasFDerivAt.comp_hasDerivAt t hl).congr_deriv ?_
      rw [show ((0 : ℝ), (((v'.re - v.re) : ℝ) : ℂ)) = (v'.re - v.re) • ((0 : ℝ), (1 : ℂ)) from
        Prod.ext (by simp) (by simp [Complex.real_smul]), map_smul, smul_eq_mul]
    have hends : f (s, v + (((0 : ℝ) * (v'.re - v.re) : ℝ) : ℂ)) =
        f (s, v + (((1 : ℝ) * (v'.re - v.re) : ℝ) : ℂ)) := by
      have e : v + ((v'.re - v.re : ℝ) : ℂ) = v' := by
        refine Complex.ext ?_ ?_ <;> simp [hi]
      simp only [zero_mul, one_mul, Complex.ofReal_zero, add_zero, e]
      exact e₁
    obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_zero zero_lt_one
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) hends
      (fun t ht => hd t (Ioo_subset_Icc_self ht))
    exact hmono _ ⟨mem_univ _, hb t (Ioo_subset_Icc_self ht)⟩
      ((mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 fun e' => hne e'.symm))
  · have hz := discPoint_mem p
    set u := fderiv ℝ squash p.2 w
    have hA : HasFDerivAt (discPair f k).1
        ((fderiv ℝ f (discPoint p)).comp (fderiv ℝ discPoint p)) p :=
      (hfd _ hz).hasFDerivAt.comp p (contDiff_discPoint.differentiable (by simp) p).hasFDerivAt
    rw [hA.fderiv, ContinuousLinearMap.comp_apply, fderiv_discPoint_apply] at e₁
    have hI : HasFDerivAt (fun p : ℝ × ℂ => (squash p.2).im)
        (Complex.imCLM.comp ((fderiv ℝ squash p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
      Complex.imCLM.hasFDerivAt.comp p
        ((contDiff_squash.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
    have hK : HasFDerivAt (fun p => k ((discPair f k).1 p))
        ((fderiv ℝ k ((discPair f k).1 p)).comp
          ((fderiv ℝ f (discPoint p)).comp (fderiv ℝ discPoint p))) p :=
      ((hk.contDiffAt (isOpen_Ioo.mem_nhds ⟨(hr _ hz).1, (hr _ hz).2.1⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp p hA
    have hB : HasFDerivAt (discPair f k).2 _ p := hI.mul hK
    rw [hB.fderiv] at e₂
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      Complex.imCLM_apply, fderiv_discPoint_apply, ContinuousLinearMap.coe_snd'] at e₂
    rw [e₁, map_zero, mul_zero, zero_add, mul_eq_zero] at e₂
    have hu : u.im = 0 := e₂.resolve_left (hr _ hz).2.2.1.ne'
    have hu' : ((0 : ℝ), u) = u.re • ((0 : ℝ), (1 : ℂ)) :=
      Prod.ext (by simp) (Complex.ext (by simp) (by simp [hu]))
    rw [hu', map_smul, smul_eq_mul, mul_eq_zero] at e₁
    have hu0 : u = 0 := Complex.ext (e₁.resolve_right (hmono _ hz)) hu
    exact fderiv_squash_injective p.2 (hu0.trans (map_zero _).symm)

/-- An injective immersion of the plane into the disc of radius `4` gives a planar tube. -/
theorem isTubeSystem_planarLevel {q : ℂ → ℂ} (hq : ContDiff ℝ ∞ q) (hinj : Injective q)
    (hd : ∀ w, Injective (fderiv ℝ q w)) (hb : ∀ w, ‖q w‖ < 4) :
    IsTubeSystem {x | h x = 0}
      (fun _ : Fin 1 => levelTube ψ (planarPair q).1 (planarPair q).2) := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => (q p.2).re :=
    Complex.reCLM.contDiff.comp (hq.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => (q p.2).im :=
    Complex.imCLM.contDiff.comp (hq.comp contDiff_snd)
  refine isTubeSystem_levelTube hψ ht hcut (contDiff_const.add (hre.div_const 8))
    (him.div_const 8) (planarPair_bounds hb) (fun s w => ⟨rfl, rfl⟩) (fun s w w' e₁ e₂ => ?_)
    fun p w e₁ e₂ => ?_
  · exact hinj (Complex.ext (by simpa [planarPair] using e₁) (by simpa [planarPair] using e₂))
  · have hQ : HasFDerivAt (fun p : ℝ × ℂ => q p.2)
        ((fderiv ℝ q p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      (hq.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd
    have h1 : HasFDerivAt (planarPair q).1 _ p :=
      ((Complex.reCLM.hasFDerivAt.comp p hQ).mul_const (8 : ℝ)⁻¹).const_add 1
    have h2 : HasFDerivAt (planarPair q).2 _ p :=
      (Complex.imCLM.hasFDerivAt.comp p hQ).mul_const (8 : ℝ)⁻¹
    rw [h1.fderiv] at e₁
    rw [h2.fderiv] at e₂
    simp at e₁ e₂
    exact hd p.2 ((Complex.ext (by simpa using e₁) (by simpa using e₂)).trans (map_zero _).symm)

end HandleCalculus.Cerf

end
