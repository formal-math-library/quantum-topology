/-
Complex structures with jointly smooth holomorphic coordinates are jointly smooth.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFrame

/-!
# Smooth families of complex structures

Let `J t` be complex structures on a manifold, for parameters `t`, with holomorphic coordinates that
are smooth in `t` and the point together.  Then so is `J t`.

## Main results

* `FurtherTheory.Faithful.exists_contDiffAt_rotation`: in a vector space;
* `FurtherTheory.Faithful.contMDiffAt_rawDeriv_complexStructure`: on a manifold;
* `FurtherTheory.Faithful.contDiffAt_complexStructure`: at one point of a manifold.
-/

open Filter Function Set Disproofs
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {T E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ}

/-- The rotations that become multiplication by `√-1` in the coordinates `ζ t` depend smoothly on
the parameter `t` and the point. -/
theorem exists_contDiffAt_rotation {ζ : T × E → Fin N → ℂ} {x₀ : T × E}
    (hζ : ContDiffAt ℝ ∞ ζ x₀) (hb : Bijective fun v : E => fderiv ℝ ζ x₀ (0, v)) :
    ∃ B : T × E → E →L[ℝ] E, ContDiffAt ℝ ∞ B x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ v w,
      fderiv ℝ ζ x (0, w) = Complex.I • fderiv ℝ ζ x (0, v) → w = B x v := by
  set A : T × E → E →L[ℝ] Fin N → ℂ := fun x => (fderiv ℝ ζ x).comp (.inr ℝ T E)
  have hAs : ContDiffAt ℝ ∞ A x₀ := (hζ.fderiv_right (by simp)).clm_comp contDiffAt_const
  obtain ⟨L, hL⟩ : ∃ L : E ≃L[ℝ] (Fin N → ℂ), (L : E →L[ℝ] Fin N → ℂ) = A x₀ :=
    ⟨ContinuousLinearEquiv.ofBijective (A x₀) (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2), by ext; simp⟩
  set R : (Fin N → ℂ) →L[ℝ] Fin N → ℂ :=
    ((Complex.I : ℂ) • ContinuousLinearMap.id ℂ (Fin N → ℂ)).restrictScalars ℝ
  refine ⟨fun x => (A x).inverse.comp (R.comp (A x)), ?_, ?_⟩
  · refine ContDiffAt.clm_comp ?_ (contDiffAt_const.clm_comp hAs)
    exact ContDiffAt.comp x₀ (hL ▸ contDiffAt_map_inverse L) hAs
  · have h1 : ∀ᶠ x in 𝓝 x₀, ∃ L' : E ≃L[ℝ] (Fin N → ℂ), (L' : E →L[ℝ] Fin N → ℂ) = A x :=
      hAs.continuousAt.eventually (hL ▸ L.nhds)
    filter_upwards [h1] with x ⟨L', hL'⟩ v w hvw
    have h2 : A x w = R (A x v) := hvw
    change w = (A x).inverse (R (A x v))
    rw [← h2, ← hL', ContinuousLinearMap.inverse_equiv]
    exact (L'.symm_apply_apply w).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [CompleteSpace E] in
/-- A smooth vector field, read in the chart at a point, is smooth near that point. -/
theorem contMDiffAt_rawDeriv_chartAt {Y : Π m : M, TangentSpace 𝓘(ℝ, E) m} {m₀ : M}
    (hY : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun m => (⟨m, Y m⟩ : TangentBundle 𝓘(ℝ, E) M)) m₀) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun m => rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E m₀) m (Y m)) m₀ := by
  refine ((Bundle.contMDiffAt_section m₀).1 hY).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E m₀).open_source.mem_nhds (mem_chart_source E m₀)] with m hm
  have h1 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, E)) hm
  have h2 : m ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) m₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have h3 := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) m₀).continuousLinearMapAt_apply_of_mem
    (R := ℝ) h2 (Y m)
  rw [← h3, h1]
  rfl

variable {ζ : T → M → Fin N → ℂ} {J : T → M → E → E} {t₀ : T} {m₀ : M}

section Coordinates

variable (hζ : ∀ᶠ x in 𝓝 (t₀, m₀), ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin N → ℂ) ∞
    (fun x : T × M => ζ x.1 x.2) x)
  (hb : Bijective (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℂ) (ζ t₀) m₀))
  (hJ : ∀ᶠ x in 𝓝 (t₀, m₀), ∀ v, rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℂ) (ζ x.1) x.2 (J x.1 x.2 v) =
    Complex.I • rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℂ) (ζ x.1) x.2 v)

include hζ hb hJ

/-- Complex structures with jointly smooth holomorphic coordinates are jointly smooth in a chart of
the manifold. -/
theorem exists_contDiffAt_rotation_chartAt :
    ∃ B : T × E → E →L[ℝ] E, ContDiffAt ℝ ∞ B (t₀, chartAt E m₀ m₀) ∧
      ∀ᶠ x in 𝓝 (t₀, m₀), ∀ v, rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E m₀) x.2 (J x.1 x.2 v) =
        B (x.1, chartAt E m₀ x.2) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E m₀) x.2 v) := by
  set c := chartAt E m₀
  have hci : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hcs : m₀ ∈ c.source := mem_chart_source E m₀
  have hcd : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨(contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp), hci.mdifferentiableOn (by simp)⟩
  have hinv : ∀ m ∈ c.source, ∀ v, rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c m)
      (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c m v) = v := fun m hm v =>
    congrArg (fun L : E →L[ℝ] E => L v) (hcd.symm_comp_deriv hm)
  have hcm : c.symm (c m₀) = m₀ := c.left_inv hcs
  have hct : Tendsto (fun x : T × M => (x.1, c x.2)) (𝓝 (t₀, m₀)) (𝓝 (t₀, c m₀)) :=
    (continuousAt_fst.prodMk ((c.continuousAt hcs).comp continuousAt_snd)).tendsto
  have h0 := fderiv_comp_chart hci (x := (t₀, c m₀)) (c.map_source hcs)
    (by simpa only [hcm] using hζ.self_of_nhds)
  obtain ⟨B, hBs, hB⟩ := exists_contDiffAt_rotation h0.1 (by
    rw [funext h0.2, hcm]
    exact hb.comp (hcd.symm.mfderiv_bijective (c.map_source hcs)))
  refine ⟨B, hBs, ?_⟩
  filter_upwards [hζ, hJ, hct.eventually hB,
    continuousAt_snd.eventually (c.open_source.mem_nhds hcs)] with x hx hJx hBx hxs v
  have hcx : c.symm (c x.2) = x.2 := c.left_inv hxs
  have h2 : ∀ v : E, fderiv ℝ (fun y : T × E => ζ y.1 (c.symm y.2)) (x.1, c x.2)
      (0, rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c x.2 v) =
        rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℂ) (ζ x.1) x.2 v := fun v => by
    rw [(fderiv_comp_chart hci (x := (x.1, c x.2)) (c.map_source hxs)
      (by simpa only [hcx] using hx)).2, hinv _ hxs, hcx]
  exact hBx _ _ ((h2 _).trans ((hJx _).trans (congrArg (Complex.I • ·) (h2 _).symm)))

/-- Complex structures with jointly smooth holomorphic coordinates are jointly smooth: they turn
smooth fields into smooth fields. -/
theorem contMDiffAt_rawDeriv_complexStructure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : M → G} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ f m₀) {Y : Π m : M, TangentSpace 𝓘(ℝ, E) m}
    (hY : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun m => (⟨m, Y m⟩ : TangentBundle 𝓘(ℝ, E) M)) m₀) :
    ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E)) 𝓘(ℝ, G) ∞
      (fun x : T × M => rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, G) f x.2 (J x.1 x.2 (Y x.2))) (t₀, m₀) := by
  obtain ⟨B, hBs, hB⟩ := exists_contDiffAt_rotation_chartAt hζ hb hJ
  set c := chartAt E m₀
  have hci : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hcs : m₀ ∈ c.source := mem_chart_source E m₀
  have hcd : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨(contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp), hci.mdifferentiableOn (by simp)⟩
  have hfc : ContDiffAt ℝ ∞ (fun y => f (c.symm y)) (c m₀) :=
    (ContMDiffAt.comp (g := f) (c m₀) (by rwa [c.left_inv hcs])
      (hci.contMDiffAt (c.open_target.mem_nhds (c.map_source hcs)))).contDiffAt
  have hcsm : ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun x : T × M => c x.2) (t₀, m₀) :=
    (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hcs)).comp (t₀, m₀) contMDiffAt_snd
  have h1 : ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E)) 𝓘(ℝ, G) ∞ (fun x : T × M =>
      fderiv ℝ (fun y => f (c.symm y)) (c x.2) (B (x.1, c x.2)
        (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c x.2 (Y x.2)))) (t₀, m₀) :=
    ((hfc.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp (t₀, m₀) hcsm).clm_apply
      ((hBs.contMDiffAt.comp (t₀, m₀) (contMDiffAt_fst.prodMk_space hcsm)).clm_apply
        ((contMDiffAt_rawDeriv_chartAt hY).comp (t₀, m₀) contMDiffAt_snd))
  have hfd : ∀ᶠ m in 𝓝 m₀, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) f m :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp))).mono
      fun m hm => hm.mdifferentiableAt (by simp)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hB, continuousAt_snd.eventually hfd,
    continuousAt_snd.eventually (c.open_source.mem_nhds hcs)] with x hBx hfx hxs
  have hcx : c.symm (c x.2) = x.2 := c.left_inv hxs
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) f (c.symm (c x.2)) := by rwa [hcx]
  have h3 : ∀ v : E, fderiv ℝ (fun y => f (c.symm y)) (c x.2) v =
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, G) f (c.symm (c x.2))
        (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x.2) v) := fun v =>
    congrArg (fun L : E →L[ℝ] G => L v) (mfderiv_eq_fderiv.symm.trans
      (h2.hasMFDerivAt.comp (c x.2)
        (hcd.mdifferentiableAt_symm (c.map_source hxs)).hasMFDerivAt).mfderiv)
  have h4 : ∀ v : E, rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x.2)
      (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c x.2 v) = v := fun v =>
    congrArg (fun L : E →L[ℝ] E => L v) (hcd.symm_comp_deriv hxs)
  have h5 : ∀ v : E, rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, G) f x.2 (J x.1 x.2 v) =
      fderiv ℝ (fun y => f (c.symm y)) (c x.2)
        (B (x.1, c x.2) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c x.2 v)) := fun v => by
    rw [← hBx, h3, h4, hcx]
  exact h5 _

/-- Complex structures with jointly smooth holomorphic coordinates depend smoothly on the parameter
at every point. -/
theorem contDiffAt_complexStructure (v : E) : ContDiffAt ℝ ∞ (fun t => J t m₀ v) t₀ := by
  obtain ⟨B, hBs, hB⟩ := exists_contDiffAt_rotation_chartAt hζ hb hJ
  set c := chartAt E m₀
  have hcs : m₀ ∈ c.source := mem_chart_source E m₀
  have hcd : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨(contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp),
      (contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp)⟩
  have h1 : ContDiffAt ℝ ∞ (fun t => rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c m₀)
      (B (t, c m₀) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c m₀ v))) t₀ :=
    contDiffAt_const.clm_apply ((ContDiffAt.comp t₀ hBs
      (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hB] with t ht
  exact (congrArg (fun L : E →L[ℝ] E => L (J t m₀ v)) (hcd.symm_comp_deriv hcs)).symm.trans
    (congrArg (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c m₀)) (ht v))

end Coordinates

end FurtherTheory.Faithful
