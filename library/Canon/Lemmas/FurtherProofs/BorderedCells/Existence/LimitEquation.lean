/-
The equation of the inverse of a solution on the disc, and its limits.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.CellCoefficient
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.DiscSolutions
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.InteriorLimit

/-!
# The equation of the inverse

The inverse of the solution for the coefficient of the structures at a function `w` solves the
equation of the structures at the values of `w`.  If the functions converge locally uniformly and
the inverses uniformly, the limit is smooth and solves the limit equation.

## Main results

* `FurtherProofs.BorderedCells.contDiffOn_of_tendsto_inverse`: limits of solutions.
* `FurtherProofs.BorderedCells.fderiv_discMap_symm`: the equation of the inverse.
* `FurtherProofs.BorderedCells.contDiffOn_discMap_symm_of_tendsto`: its limits.
-/

open Set Filter Metric HeegaardFloer BorderedFloer FloerTheory.BorderedNice Kleinian.Uniformisation
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedCells

/-- **Limits of solutions.** If homeomorphisms of the disc solve the equations of smooth structures
`D` at the values of some functions, and everything converges, the limit is smooth and solves the
limit equation. -/
theorem contDiffOn_of_tendsto_inverse {D : ℝ → ℂ → ℂ →L[ℝ] ℂ}
    (hD : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => D q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ ball 0 1))
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, ∀ v, D s z (D s z v) = -v)
    {w : ℕ → ℂ → ℝ} {u : ℕ → ℂ → ℂ} {θ η : ℂ → ℂ} {r : ℂ → ℝ}
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (ball 0 1))
    (hηn : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, u n z ∈ ball (0 : ℂ) 1)
    (hw : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, w n z ∈ Icc (0 : ℝ) 1)
    (hsol : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      fderiv ℝ (u n) z Complex.I = D (w n (u n z)) (u n z) (fderiv ℝ (u n) z 1))
    (hgd : IsDiscHomeo θ η) (hθb : ∀ z ∈ ball (0 : ℂ) 1, θ z ∈ ball (0 : ℂ) 1)
    (hηb : ∀ z ∈ ball (0 : ℂ) 1, η z ∈ ball (0 : ℂ) 1)
    (hlim : TendstoUniformlyOn u η atTop (closedBall 0 1)) (hr : ContDiffOn ℝ ∞ r (ball 0 1))
    (hr' : ∀ z ∈ ball (0 : ℂ) 1, r z ∈ Icc (0 : ℝ) 1)
    (hwlim : TendstoLocallyUniformlyOn w (fun z => r (θ z)) atTop (ball 0 1)) :
    ContDiffOn ℝ ∞ η (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1,
      fderiv ℝ η z Complex.I = D (r z) (η z) (fderiv ℝ η z 1) := by
  set c : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  set U : Set (ℝ × ℝ) := c ⁻¹' ball 0 1
  have hU : IsOpen U := isOpen_ball.preimage c.continuous
  set A : (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ := fun q => D (r (c q.1)) q.2
  set T : ℕ → ℝ × ℝ → ℂ →L[ℝ] ℂ := fun n q =>
    D (w n (u n (c q))) (u n (c q))
  have hder : ∀ {f : ℂ → ℂ} {q : ℝ × ℝ}, DifferentiableAt ℝ f (c q) →
      fderiv ℝ (f ∘ c) q (1, 0) = fderiv ℝ f (c q) 1 ∧
        fderiv ℝ (f ∘ c) q (0, 1) = fderiv ℝ f (c q) Complex.I := fun {f q} hf => by
    have h1 : fderiv ℝ (f ∘ c) q = (fderiv ℝ f (c q)).comp (c : ℝ × ℝ →L[ℝ] ℂ) :=
      (hf.hasFDerivAt.comp q c.hasFDerivAt).fderiv
    have e1 : c (1, 0) = 1 := Complex.ext rfl rfl
    have e2 : c (0, 1) = Complex.I := Complex.ext rfl rfl
    simp [h1, e1, e2]
  have hdn : ∀ n, ∀ q ∈ U, DifferentiableAt ℝ (u n) (c q) := fun n q hq =>
    ((hu n).differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hq)
  have hA : ContDiffOn ℝ ∞ A (U ×ˢ ball 0 1) :=
    hD.comp ((hr.comp (c.contDiff.comp contDiff_fst).contDiffOn
      fun q hq => hq.1).prodMk contDiffOn_snd) fun q hq => ⟨hr' _ hq.1, hq.2⟩
  have hlim' : TendstoLocallyUniformlyOn (fun n => u n ∘ c) (η ∘ c) atTop U :=
    ((hlim.mono ball_subset_closedBall).comp c).tendstoLocallyUniformlyOn
  have hT : TendstoLocallyUniformlyOn T (fun q => A (q, (η ∘ c) q)) atTop U := by
    refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun q hq => ?_
    have hηc : ContinuousOn (η ∘ c) U :=
      (hgd.continuousOn_inv.mono ball_subset_closedBall).comp c.continuous.continuousOn
        fun q hq => hq
    have hmem : ∀ᶠ y in (atTop : Filter ℕ) ×ˢ 𝓝[U] q, y.2 ∈ U :=
      tendsto_snd.eventually self_mem_nhdsWithin
    have k1 : Tendsto (fun y : ℕ × (ℝ × ℝ) => (η ∘ c) y.2) (atTop ×ˢ 𝓝[U] q) (𝓝 (η (c q))) :=
      (hηc q hq).tendsto.comp tendsto_snd
    have k2 : Tendsto (fun y : ℕ × (ℝ × ℝ) => u y.1 (c y.2)) (atTop ×ˢ 𝓝[U] q)
        (𝓝 (η (c q))) :=
      k1.congr_uniformity (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hlim' q hq)
    have k3 : Tendsto (fun y : ℕ × (ℝ × ℝ) => u y.1 (c y.2)) (atTop ×ˢ 𝓝[U] q)
        (𝓝[ball 0 1] (η (c q))) :=
      tendsto_nhdsWithin_iff.2 ⟨k2, hmem.mono fun y hy => hηn y.1 _ hy⟩
    have hinv : θ (η (c q)) = c q := hgd.invOn.2 (ball_subset_closedBall hq)
    have k4 : Tendsto (fun z => r (θ z)) (𝓝[ball 0 1] (η (c q))) (𝓝 (r (c q))) := by
      have h1 := hr.continuousOn.comp (hgd.continuousOn.mono ball_subset_closedBall)
        hθb (η (c q)) (hηb _ hq)
      rw [ContinuousWithinAt, Function.comp_apply, hinv] at h1
      exact h1
    have k5 : Tendsto (fun y : ℕ × (ℝ × ℝ) => w y.1 (u y.1 (c y.2)))
        (atTop ×ˢ 𝓝[U] q) (𝓝 (r (c q))) :=
      (k4.comp k3).congr_uniformity ((tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hwlim _
        (hηb _ hq)).comp (tendsto_fst.prodMk k3))
    have k6 : Tendsto (fun y : ℕ × (ℝ × ℝ) => r (c y.2)) (atTop ×ˢ 𝓝[U] q) (𝓝 (r (c q))) :=
      ((hr.continuousOn.comp c.continuous.continuousOn fun q hq => hq) q hq).tendsto.comp
        tendsto_snd
    have hDt := (hD.continuousOn (r (c q), η (c q))
      ⟨hr' _ hq, hηb _ hq⟩).tendsto
    have k7 := hDt.comp (tendsto_nhdsWithin_iff.2 ⟨k6.prodMk_nhds k1,
      hmem.mono fun y hy => ⟨hr' _ hy, hηb _ hy⟩⟩)
    have k8 := hDt.comp (tendsto_nhdsWithin_iff.2 ⟨k5.prodMk_nhds k2,
      hmem.mono fun y hy => ⟨hw y.1 _ (hηn y.1 _ hy), hηn y.1 _ hy⟩⟩)
    exact (k7.prodMk_nhds k8).mono_right (nhds_le_uniformity _)
  have heq : ∀ n, ∀ q ∈ U, fderiv ℝ (u n ∘ c) q (1, 0) +
      T n q (fderiv ℝ (u n ∘ c) q (0, 1)) = 0 := fun n q hq => by
    obtain ⟨e1, e2⟩ := hder (hdn n q hq)
    rw [e1, e2, hsol n _ hq]
    simp only [T]
    rw [hsq _ (hw n _ (hηn n _ hq)) _ (hηn n _ hq), add_neg_cancel]
  obtain ⟨h1, h2⟩ := contDiffOn_of_tendsto (g := η ∘ c) hU (hU.prod isOpen_ball) hA
    (fun q hq => hsq _ (hr' _ hq.1) _ hq.2)
    (fun n => ((hu n).of_le (by simp)).comp c.contDiff.contDiffOn
      fun q hq => hq) heq (fun q hq => ⟨hq, hηb _ hq⟩) hlim' hT
  have hc : ∀ z ∈ ball (0 : ℂ) 1, c.symm z ∈ U := fun z hz => by
    rw [mem_preimage, c.apply_symm_apply]
    exact hz
  have h3 : ContDiffOn ℝ ∞ η (ball 0 1) :=
    (h1.comp c.symm.contDiff.contDiffOn hc).congr fun z _ => by simp
  refine ⟨h3, fun z hz => ?_⟩
  have h5 := h2 _ (hc z hz)
  have h6 := hder (f := η) (q := c.symm z) (by
    rw [c.apply_symm_apply]
    exact (h3.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz))
  rw [h6.1, h6.2] at h5
  simp only [A, c.apply_symm_apply, Function.comp_apply] at h5
  have h7 := congrArg (D (r z) (η z)) h5
  rw [map_add, hsq _ (hr' _ hz) _ (hηb _ hz), map_zero] at h7
  exact (add_neg_eq_zero.1 h7).symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} {C : Cell H x y ρs n}
  {Φ : ℂ → H.Surface} {J : H.StructureFamily} {V : Set H.Surface} {w : ℂ → ℝ}
  (hΦ : C.IsDiscParam Φ)
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include hΦ hJ

/-- **The equation of the inverse** of a solution for the coefficient of the structures. -/
theorem fderiv_discMap_symm {h : ℂ ≃ₜ ℂ} (hh : IsDiscSolution (cellCoefficient Φ J w) h)
    (hw : ∀ z ∈ ball (0 : ℂ) 1, w z ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    fderiv ℝ (discMap h.symm) z Complex.I =
      discStructure Φ J (w (discMap h.symm z)) (discMap h.symm z)
        (fderiv ℝ (discMap h.symm) z 1) := by
  set θ := discMap h
  set η := discMap h.symm
  have hθη := hh.isDiscHomeo
  have hp : η z ∈ ball (0 : ℂ) 1 := hh.toIsUpperMap.symm.discMap_mem_ball hz
  have hθp : θ (η z) = z := hθη.invOn.2 (ball_subset_closedBall hz)
  have hdη : HasFDerivAt η (fderiv ℝ η z) z := ((hh.contDiffOn_discMap_symm.differentiableOn
    (by simp)).differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt
  have hdθ : HasFDerivAt θ (fderiv ℝ θ (η z)) (η z) := ((hh.contDiffOn_discMap.differentiableOn
    (by simp)).differentiableAt (isOpen_ball.mem_nhds hp)).hasFDerivAt
  have h1 : ∀ v, fderiv ℝ θ (η z) (fderiv ℝ η z v) = v := fun v => by
    have h := (hdθ.comp z hdη).congr_of_eventuallyEq (f₁ := id) (by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact (hθη.invOn.2 (ball_subset_closedBall hy)).symm)
    exact (DFunLike.congr_fun (h.unique (hasFDerivAt_id z)) v)
  have h2 : ∀ v, fderiv ℝ η z (fderiv ℝ θ (η z) v) = v := fun v => by
    have hdη' : HasFDerivAt η (fderiv ℝ η z) (θ (η z)) := by rwa [hθp]
    have h := (hdη'.comp (η z) hdθ).congr_of_eventuallyEq (f₁ := id) (by
      filter_upwards [isOpen_ball.mem_nhds hp] with y hy
      exact (hθη.invOn.1 (ball_subset_closedBall hy)).symm)
    exact (DFunLike.congr_fun (h.unique (hasFDerivAt_id (η z))) v)
  have h3 := hh.isDilatationOn.fderiv_tensor hp
    (fun v => (discStructure_sq hΦ hJ (hw _ hp) hp v).1) (im_discStructure_pos hΦ hJ (hw _ hp) hp)
    (fderiv ℝ η z 1)
  rw [h1, mul_one] at h3
  rw [← h3, h2]

/-- **The limit of the inverses.** If the inverses converge uniformly, and the functions to the
values of a smooth function `r` at the limit homeomorphism, the limit of the inverses is smooth and
solves the equation of the structures at `r`. -/
theorem contDiffOn_discMap_symm_of_tendsto {w : ℕ → ℂ → ℝ} {h : ℕ → ℂ ≃ₜ ℂ} {g : ℂ ≃ₜ ℂ}
    (hh : ∀ n, IsDiscSolution (cellCoefficient Φ J (w n)) (h n))
    (hw : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, w n z ∈ Icc (0 : ℝ) 1) (hg : IsUpperMap g)
    (hlim : TendstoUniformlyOn (fun n => discMap (h n).symm) (discMap g.symm) atTop
      (closedBall 0 1))
    {r : ℂ → ℝ} (hr : ContDiffOn ℝ ∞ r (ball 0 1))
    (hr' : ∀ z ∈ ball (0 : ℂ) 1, r z ∈ Icc (0 : ℝ) 1)
    (hwlim : TendstoLocallyUniformlyOn w (fun z => r (discMap g z)) atTop (ball 0 1)) :
    ContDiffOn ℝ ∞ (discMap g.symm) (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1,
      fderiv ℝ (discMap g.symm) z Complex.I =
        discStructure Φ J (r z) (discMap g.symm z) (fderiv ℝ (discMap g.symm) z 1) :=
  contDiffOn_of_tendsto_inverse (contDiffOn_discStructure hΦ hJ)
    (fun _ hs _ hz v => (discStructure_sq hΦ hJ hs hz v).1)
    (fun n => (hh n).contDiffOn_discMap_symm)
    (fun n _ hz => (hh n).toIsUpperMap.symm.discMap_mem_ball hz) hw
    (fun n _ hz => fderiv_discMap_symm hΦ hJ (hh n) (hw n) hz) hg.isDiscHomeo
    (fun _ hz => hg.discMap_mem_ball hz) (fun _ hz => hg.symm.discMap_mem_ball hz) hlim hr hr'
    hwlim

end FurtherProofs.BorderedCells
