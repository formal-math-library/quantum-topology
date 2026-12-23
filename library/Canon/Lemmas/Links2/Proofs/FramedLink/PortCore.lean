/-
Curves of smooth framed links and cores of tubes in a thickened surface.
-/
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Tube
import Canon.Skein.Surface.SimpleDiagram

/-!
# The curves of a framed link in a thickened surface

A `Port.FramedLink` is a family of disjoint embedded smooth curves with a vector field along them.
A `FramedLink` is a family of disjoint closed tubes, each with a ribbon in its middle.  Tubes
*follow* a smooth framed link when each segment of their ribbons passes through the curve with a
positive multiple of the framing as its velocity there.  Every framed link of an oriented
three-manifold without boundary has such tubes.

In a thickened surface `F × (-1, 1)` the loops under the cores of tubes that follow a framed link,
`SurfaceFramedLink.core`, are the projections of its curves, `Port.FramedLink.curve`.

## Main definitions and results

* `Published2.Links.FramedLink.TubesFollow`: tubes that follow a framed link.
* `Published2.Links.FramedLink.exists_tubesFollow`: they exist.
* `Published2.Links.FramedLink.surfaceCore_eq_curve`: the curves in a thickened surface.
-/

open Set Function Module
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Published2.Links.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The tubes of `T` follow the smooth framed link `K`, with the component `i` in the tube `ν i`:
the segment of the ribbon at the point `exp (2 π i t)` of the core passes through the point `t` of
the curve, with a positive multiple of the framing as its velocity there. -/
def TubesFollow (T : _root_.FramedLink M) (K : Port.FramedLink I M)
    (ν : Fin K.numComponents ≃ T.ι) : Prop :=
  ∀ i t, ∃ c : ℝ, 0 < c ∧ tangentMap 𝓘(ℝ) I
    (fun s : ℝ => T.ribbonMap (ν i, Circle.exp (2 * π * t), projIcc 0 1 zero_le_one s))
      ⟨1 / 2, (1 : ℝ)⟩ = ⟨(K.band i t).proj, c • (K.band i t).2⟩

/-- The cores of tubes that follow a framed link are its curves. -/
theorem TubesFollow.core_eq {T : _root_.FramedLink M} {K : Port.FramedLink I M}
    {ν : Fin K.numComponents ≃ T.ι} (h : TubesFollow T K ν) (i : Fin K.numComponents) (t : ℝ) :
    T.core (ν i) (Circle.exp (2 * π * t)) = K.curve i t := by
  obtain ⟨c, -, hc⟩ := h i t
  have h1 : _root_.FramedLink.band (projIcc 0 1 zero_le_one (1 / 2)) =
      ⟨1 / 2, by norm_num, by norm_num⟩ := by
    rw [projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
    exact Subtype.ext (by norm_num [_root_.FramedLink.band])
  exact (congrArg (fun s => T.toFun (ν i) (_, s, _)) h1.symm).trans
    (congrArg (Bundle.TotalSpace.proj (F := E)) hc)

/-- Every framed link of an oriented three-manifold without boundary has tubes that follow it. -/
theorem exists_tubesFollow [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    (hE : finrank ℝ E = 3) (o : Canon.ManifoldOrientation I M) (K : Port.FramedLink I M) :
    ∃ (T : _root_.FramedLink M) (ν : Fin K.numComponents ≃ T.ι), TubesFollow T K ν := by
  obtain ⟨ψ, hψ, hper, hcurve, hframe, ε, hε, -, hinj⟩ := Canon.Skein.exists_tubes hE o
    ⟨K.numComponents, K.band, K.isFramedLinkBand.smooth, K.isFramedLinkBand.periodic,
      K.isFramedLinkBand.injective, K.isFramedLinkBand.independent⟩
  let w : unitInterval × unitInterval → Fin 2 → ℝ := fun x =>
    ![ε * ((x.1 : ℝ) - 1 / 2), ε * ((x.2 : ℝ) - 1 / 2)]
  have hw : Continuous w := by
    refine continuous_pi fun j => ?_
    fin_cases j <;> simp [w] <;> fun_prop
  have hwε (x) : ‖w x‖ ≤ ε := by
    have h (s : unitInterval) : ‖ε * ((s : ℝ) - 1 / 2)‖ ≤ ε := by
      rw [norm_mul, Real.norm_of_nonneg hε.le]
      exact mul_le_of_le_one_right hε.le (abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
    refine (pi_norm_le_iff_of_nonneg hε.le).2 fun j => ?_
    fin_cases j
    exacts [h x.1, h x.2]
  have hwi : Injective w := fun x y h => by
    have h' (j) := congrFun h j
    exact Prod.ext (Subtype.ext (by simpa [w, hε.ne'] using h' 0))
      (Subtype.ext (by simpa [w, hε.ne'] using h' 1))
  let q : C(ℝ × (unitInterval × unitInterval), Circle × (unitInterval × unitInterval)) :=
    ⟨Prod.map (fun t => Circle.exp (2 * π * t)) id, by fun_prop⟩
  have hq : Topology.IsQuotientMap q := by
    have h1 : IsOpenQuotientMap Circle.exp :=
      ⟨Circle.exp_surjective, Circle.exp.continuous, Circle.isCoveringMap_exp.isOpenMap⟩
    exact ((h1.comp (Homeomorph.mulLeft₀ (2 * π) Real.two_pi_pos.ne').isOpenQuotientMap).prodMap
      .id).isQuotientMap
  have hexp (s t : ℝ) : Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ k : ℤ, t = s + k := by
    rw [eq_comm, Circle.exp_eq_exp]
    refine exists_congr fun k => ?_
    rw [show 2 * π * s + k * (2 * π) = 2 * π * (s + k) by ring]
    exact mul_right_inj' Real.two_pi_pos.ne'
  let g (i : Fin K.numComponents) : C(ℝ × (unitInterval × unitInterval), M) :=
    ⟨fun x => ψ i (x.1, w x.2), (hψ i).continuous.comp (by fun_prop)⟩
  have hg (i) : FactorsThrough (g i) q := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨k, hk⟩ := (hexp _ _).1 h1
    have hp : Periodic (fun t => ψ i (t, w x.2)) 1 := fun t => hper i t _
    have := hp.int_mul k x.1
    change ψ i (x.1, w x.2) = ψ i (y.1, w y.2)
    rw [hk, ← show x.2 = y.2 from h2]
    simpa using this.symm
  have hlift (i) (x) : hq.lift (g i) (hg i) (q x) = ψ i (x.1, w x.2) :=
    congrArg (fun f : C(ℝ × (unitInterval × unitInterval), M) => f x) (hq.lift_comp (g i) (hg i))
  let T : _root_.FramedLink M := ⟨Fin K.numComponents, fun i => hq.lift (g i) (hg i), by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain ⟨x, rfl⟩ := hq.surjective x
    obtain ⟨y, rfl⟩ := hq.surjective y
    obtain ⟨rfl, h2, k, hk⟩ := hinj i j x.1 y.1 _ _ (hwε x.2) (hwε y.2)
      ((hlift i x).symm.trans (h.trans (hlift j y)))
    exact Prod.ext rfl (Prod.ext ((hexp _ _).2 ⟨k, hk⟩) (hwi h2))⟩
  refine ⟨T, Equiv.refl _, fun i t => ⟨ε / 2, half_pos hε, ?_⟩⟩
  let F (w : Fin 2 → ℝ) : M := ψ i (t, w)
  let p (s : ℝ) : Fin 2 → ℝ := (s - 1 / 2) • (ε / 2) • ![1, 0]
  have hp : HasDerivAt p ((ε / 2) • ![1, 0]) (1 / 2) :=
    (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).smul_const _).congr_deriv (one_smul _ _)
  have hp0 : p (1 / 2) = 0 := by simp [p]
  have hF : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I F (p (1 / 2)) :=
    ((hψ i).comp (contDiff_prodMk_right t).contMDiff).mdifferentiable (by simp) _
  have hf : (fun s : ℝ => T.ribbonMap (i, Circle.exp (2 * π * t), projIcc 0 1 zero_le_one s))
      =ᶠ[𝓝 (1 / 2)] F ∘ p := by
    filter_upwards [Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (by norm_num) (by norm_num)] with s hs
    refine (hlift i (t, _)).trans (congrArg F ?_)
    ext j
    fin_cases j <;> simp [w, p, _root_.FramedLink.band, projIcc_of_mem _ hs]
    ring
  have hd : mfderiv 𝓘(ℝ) I (F ∘ p) (1 / 2) (1 : ℝ) = (ε / 2) • ((K.band i t).2 : E) := by
    rw [mfderiv_comp _ hF hp.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, Fin 2 → ℝ) I F (p (1 / 2)) (fderiv ℝ p (1 / 2) 1) = _
    rw [fderiv_apply_one_eq_deriv, hp.deriv, hp0]
    exact (map_smul (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I F 0 : (Fin 2 → ℝ) →L[ℝ] E) _ _).trans
      (congrArg ((ε / 2) • ·) (hframe i t))
  refine Bundle.TotalSpace.ext (hf.eq_of_nhds.trans ?_) (heq_of_eq ?_)
  · change F (p (1 / 2)) = _
    rw [hp0]
    exact hcurve i t
  · exact (congrArg (fun A : ℝ →L[ℝ] E => A 1) hf.mfderiv_eq).trans hd

/-- In a thickened surface, the loop under the core of a tube that follows a framed link is the
projection of its curve. -/
theorem surfaceCore_eq_curve {F : Type*} [TopologicalSpace F] [ChartedSpace H (F × Ioo (-1 : ℝ) 1)]
    [IsManifold I ∞ (F × Ioo (-1 : ℝ) 1)] {T : _root_.FramedLink (F × Ioo (-1 : ℝ) 1)}
    {K : Port.FramedLink I (F × Ioo (-1 : ℝ) 1)} {ν : Fin K.numComponents ≃ T.ι}
    (h : TubesFollow T K ν) (i : Fin K.numComponents) (t : ℝ) :
    SurfaceFramedLink.core T (ν i) (Circle.exp (2 * π * t)) = (K.curve i t).1 :=
  congrArg Prod.fst (h.core_eq i t)

end Published2.Links.FramedLink

end
