/-
The covariant operators on the product cylinder at a connection without time component.
-/
import Canon.Lemmas.TopologicalTheories.Excision.EndOperators
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Variations

/-!
# The covariant operators on the product cylinder

At a connection without time component the covariant derivative of a 1-form and its adjoint are
the derivative along time and the operators of space at the connections of the path.

## Main results

* `GaugeAnalysis.WebProductCylinder.covCurl_window`: over the windows.
* `GaugeAnalysis.WebProductCylinder.operators_join`: the operators by time and space.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open FarTopology.Excision

noncomputable section

namespace GaugeAnalysis.WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {P : BifoldBundle A}
  {C u : FrameOneForm (atlas A)}

/-- On a window the covariant derivative of a 1-form is that over all times. -/
theorem covCurl_window (hu : (bundle P).IsOneForm u) {q : (atlas A).Index} {z : Coord 4}
    (hz : z ∈ (atlas A).domain q) (hC : C q z = C (none, q.2) z) :
    covCurl C u q z = covCurl C u (none, q.2) z ∧
      covAdjoint (metric g) C u q z = covAdjoint (metric g) C u (none, q.2) z := by
  have hn : (atlas A).domain q ∈ 𝓝 z := ((atlas A).isOpen_domain q).mem_nhds hz
  have e : ∀ ν, (fun y => u q y ν) =ᶠ[𝓝 z] fun y => u (none, q.2) y ν := fun ν => by
    filter_upwards [hn] with y hy
    rw [oneForm_window hu hy]
  have hu' : u q z = u (none, q.2) z := oneForm_window hu hz
  have hr : ∀ μ, raised (metric g) u q μ =ᶠ[𝓝 z] raised (metric g) u (none, q.2) μ := fun μ => by
    filter_upwards [hn] with y hy
    simp only [raised, oneForm_window hu hy]
    rfl
  refine ⟨funext fun μ => funext fun ν => ?_, ?_⟩
  · simp only [covCurl, pderiv, (e ν).fderiv_eq, (e μ).fderiv_eq, hC, hu']
  · simp only [covAdjoint, pderiv, (hr _).fderiv_eq, fun μ => (hr μ).eq_of_nhds, hC]
    rfl

/-- The covariant derivative and the adjoint on the product, at a connection without time
component. -/
theorem operators_join (hu : (bundle P).IsOneForm u) {t : ℝ} {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (hC : C (none, i) (joinTime t x) 0 = 0) :
    (∀ k : Fin 3, covCurl C u (none, i) (joinTime t x) 0 k.succ =
        deriv (fun s => (timePath u s).2 i x k) t -
          covDeriv (timePath C t).2 (timePath u t).1 i x k) ∧
      (∀ a b : Fin 3, covCurl C u (none, i) (joinTime t x) a.succ b.succ =
        covCurl (timePath C t).2 (timePath u t).2 i x a b) ∧
      covAdjoint (metric g) C u (none, i) (joinTime t x) =
        -deriv (fun s => (timePath u s).1 i x) t +
          covAdjoint g (timePath C t).2 (timePath u t).2 i x := by
  have hz : joinTime t x ∈ (atlas A).domain (none, i) :=
    ⟨trivial, (spaceProj_joinTime t x).symm ▸ hx⟩
  have hdu : ∀ ν, DifferentiableAt ℝ (fun z => u (none, i) z ν) (joinTime t x) := fun ν =>
    ((hu.1 (none, i) ν).contDiffAt (((atlas A).isOpen_domain _).mem_nhds hz)).differentiableAt
      (by simp)
  have p0 : ∀ ν, pderiv (0 : Fin 4) (fun z => u (none, i) z ν) (joinTime t x) =
      deriv (fun s => u (none, i) (joinTime s x) ν) t := fun ν =>
    EndOperators.pderiv_zero (t := t) (x := x) (hdu ν)
  have ps : ∀ (k : Fin 3) ν, pderiv k.succ (fun z => u (none, i) z ν) (joinTime t x) =
      pderiv k (fun y => u (none, i) (joinTime t y) ν) x := fun k ν =>
    EndOperators.pderiv_succ (t := t) (x := x) (hdu ν) k
  refine ⟨fun k => ?_, fun a b => ?_, ?_⟩
  · simp only [covCurl, covDeriv, p0, ps, hC, timePath, LinearMap.coe_mk, AddHom.coe_mk]
    simp
    abel
  · simp only [covCurl, ps, timePath, LinearMap.coe_mk, AddHom.coe_mk]
  -- the raised components
  · obtain ⟨hroot, hadj⟩ := contDiffOn_gram_aux (g := g) i
    have hinv : ∀ a b, ContDiffOn ℝ ∞ (fun y => (g.gram i y)⁻¹ a b) (A.domain i) := fun a b => by
      refine ContDiffOn.congr
        (((hroot.mul hroot).inv fun y hy => ?_).smul (hadj a b)) fun y hy => ?_
      · exact (mul_pos (Real.sqrt_pos.2 (g.posDef_gram i y hy).det_pos)
          (Real.sqrt_pos.2 (g.posDef_gram i y hy).det_pos)).ne'
      · simp [Matrix.inv_def, Real.mul_self_sqrt (g.posDef_gram i y hy).det_pos.le]
    have hev : ∀ᶠ z in 𝓝 (joinTime t x), spaceProj z ∈ A.domain i :=
      ((A.isOpen_domain i).preimage spaceProj.continuous).mem_nhds hz.2
    have r0 : raised (metric g) u (none, i) 0 =ᶠ[𝓝 (joinTime t x)]
        fun z => Real.sqrt (g.gram i (spaceProj z)).det • u (none, i) z 0 := by
      filter_upwards [hev] with z hz'
      simp only [raised, metric, det_blockOne]
      rw [← EndOperators.productGram_eq,
        EndOperators.inv_productGram (g.posDef_gram i _ hz').det_pos.ne']
      simp [productGram, Fin.sum_univ_succ (n := 3), zero_smul_end]
    have rs : ∀ k : Fin 3, raised (metric g) u (none, i) k.succ =ᶠ[𝓝 (joinTime t x)]
        fun z => Real.sqrt (g.gram i (spaceProj z)).det •
          ∑ ν, (g.gram i (spaceProj z))⁻¹ k ν • u (none, i) z ν.succ := fun k => by
      filter_upwards [hev] with z hz'
      simp only [raised, metric, det_blockOne]
      rw [← EndOperators.productGram_eq,
        EndOperators.inv_productGram (g.posDef_gram i _ hz').det_pos.ne']
      simp [productGram, Fin.sum_univ_succ (n := 3), zero_smul_end]
    have hd3 : ∀ {f : Coord 3 → ℝ}, ContDiffOn ℝ ∞ f (A.domain i) →
        DifferentiableAt ℝ (fun z : Coord 4 => f (spaceProj z)) (joinTime t x) := fun {f} hf =>
      ((hf.comp spaceProj.contDiff.contDiffOn fun z (hz : z ∈ spaceProj ⁻¹' A.domain i) =>
        hz).contDiffAt (((A.isOpen_domain i).preimage spaceProj.continuous).mem_nhds
          hz.2)).differentiableAt (by simp)
    have d0 : DifferentiableAt ℝ
        (fun z => Real.sqrt (g.gram i (spaceProj z)).det • u (none, i) z 0) (joinTime t x) :=
      (hd3 hroot).smul (hdu 0)
    have ds : ∀ k : Fin 3, DifferentiableAt ℝ (fun z => Real.sqrt (g.gram i (spaceProj z)).det •
        ∑ ν, (g.gram i (spaceProj z))⁻¹ k ν • u (none, i) z ν.succ) (joinTime t x) := fun k =>
      (hd3 hroot).smul (DifferentiableAt.fun_sum fun ν _ => (hd3 (hinv k ν)).smul (hdu ν.succ))
    have hline : DifferentiableAt ℝ (fun s => u (none, i) (joinTime s x) 0) t :=
      (hdu 0).comp (x := t) (f := fun s => joinTime s x)
        ((contDiff_joinTime.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t)
    have e0 : pderiv (0 : Fin 4) (raised (metric g) u (none, i) 0) (joinTime t x) =
        Real.sqrt (g.gram i x).det • deriv (fun s => u (none, i) (joinTime s x) 0) t := by
      rw [pderiv, r0.fderiv_eq]
      refine (EndOperators.pderiv_zero (t := t) (x := x) d0).trans ?_
      refine HasDerivAt.deriv ?_
      refine (hline.hasDerivAt.const_smul (Real.sqrt (g.gram i x).det)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      change Real.sqrt (g.gram i (spaceProj (joinTime s x))).det • _ = _
      rw [spaceProj_joinTime]
      rfl
    have rspace : ∀ (k : Fin 3) y,
        Real.sqrt (g.gram i (spaceProj (joinTime t y))).det •
          ∑ ν, (g.gram i (spaceProj (joinTime t y)))⁻¹ k ν • u (none, i) (joinTime t y) ν.succ =
        raised g (timePath u t).2 i k y := fun k y => by
      rw [spaceProj_joinTime]
      rfl
    have es : ∀ k : Fin 3, pderiv k.succ (raised (metric g) u (none, i) k.succ) (joinTime t x) =
        pderiv k (raised g (timePath u t).2 i k) x := fun k => by
      rw [pderiv, (rs k).fderiv_eq]
      refine (EndOperators.pderiv_succ (t := t) (x := x) (ds k) k).trans ?_
      exact congrArg (fun f => pderiv k f x) (funext (rspace k))
    have hr : ∀ k : Fin 3, raised (metric g) u (none, i) k.succ (joinTime t x) =
        raised g (timePath u t).2 i k x := fun k => (rs k).eq_of_nhds.trans (rspace k x)
    have hdet : ((metric g).gram (none, i) (joinTime t x)).det = (g.gram i x).det := by
      rw [← det_blockOne]
      change (blockOne (g.gram i (spaceProj (joinTime t x)))).det = _
      rw [spaceProj_joinTime]
    have h0 : Real.sqrt (g.gram i x).det ≠ 0 :=
      (Real.sqrt_pos.2 (g.posDef_gram i x hx).det_pos).ne'
    simp only [covAdjoint, hdet, Fin.sum_univ_succ (n := 3), e0, es, hr, hC]
    simp only [timePath, LinearMap.coe_mk, AddHom.coe_mk]
    simp [smul_add, smul_smul, inv_mul_cancel₀ h0]
    abel

end GaugeAnalysis.WebProductCylinder

end
