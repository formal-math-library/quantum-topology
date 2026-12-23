/-
The lift of a sum in the torus is holomorphic where the sum intertwines the structures.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DivisorCount
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Pinch
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathHolomorphic

/-!
# Holomorphic lifts of sums in the torus

Let a solution on the strip be given and a continuous lift to the plane of the sum in the torus of
a smooth function of its points.  At a time with distinct points the sum is differentiable; where
its derivative turns the structure into `i` the lift is complex differentiable.  Isolated times
with repeated points are removable.

## Main results

* `FloerAnalysis.Stab.mdifferentiableAt_torusSum_of_nodup`: the sum at distinct points.
* `FloerAnalysis.Stab.differentiableAt_lift`: the lift.
* `FloerAnalysis.Stab.eventually_differentiableAt_of_finite`: finitely many times are removable.
* `FloerAnalysis.Stab.finite_repeated_times`: a disc of a path has finitely many such times.
-/

open Set Filter Topology Metric SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open HeegaardFloer PairBlend

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- **Distinct points.**  The sum in the torus of a smooth function is differentiable at a tuple
of distinct points. -/
theorem mdifferentiableAt_torusSum_of_nodup {π : S → AngleTorus}
    (hπ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π) {y : SymmetricProductSpace S d}
    (hy : (points y).Nodup) :
    MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (torusSum π) y := by
  obtain ⟨p₀, rfl⟩ := mk_surjective y
  obtain ⟨W, σ, hW, hp₀W, hσ₀, hσs, hσ, -⟩ := exists_localSection (S := S) (nodup_points_mk.1 hy)
  obtain ⟨q, hq⟩ := exists_chart_torus (F := range fun k => π (p₀ k)) (finite_range _)
  obtain ⟨k₀, hk₀⟩ := exists_centredProj_chart q
  have hpi : ∀ k, ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => π (σ x k))
      (SymmetricProductSpace.mk p₀) := fun k =>
    hπ.contMDiffAt.comp _ ((hσs k).contMDiffAt (hW.mem_nhds hp₀W))
  have hsrc : ∀ k, π (σ (SymmetricProductSpace.mk p₀) k) ∈ (chartAt ℂ q).source := fun k => by
    rw [hσ₀]; exact hq _ ⟨k, rfl⟩
  have hlift : ∀ k, MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ)
      (fun x => chartAt ℂ q (π (σ x k)) + k₀) (SymmetricProductSpace.mk p₀) := fun k => by
    have hch : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ q)
        (π (σ (SymmetricProductSpace.mk p₀) k)) :=
      (contMDiffOn_real (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q))).contMDiffAt
        ((chartAt ℂ q).open_source.mem_nhds (hsrc k))
    exact ((ContMDiffAt.comp (g := chartAt ℂ q) (f := fun x => π (σ x k))
      (SymmetricProductSpace.mk p₀) hch (hpi k)).add contMDiffAt_const).mdifferentiableAt (by simp)
  have hsum : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ)
      (fun x => ∑ k, (chartAt ℂ q (π (σ x k)) + k₀)) (SymmetricProductSpace.mk p₀) := by
    have h := MDifferentiableAt.sum (t := Finset.univ) fun k _ => hlift k
    rwa [Finset.sum_fn] at h
  have hproj : ∀ z : ℂ, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) centredProj z := fun z => by
    have hc := (mdifferentiable_centredProj z).hasMFDerivAt
    set D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) centredProj z
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) z centredProj) D
        (Set.range 𝓘(ℂ)) (extChartAt 𝓘(ℂ) z z) := hc.2
    have hr : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) centredProj z (D.restrictScalars ℝ) :=
      ⟨hc.1, h2.restrictScalars ℝ⟩
    exact hr.mdifferentiableAt
  refine ((hproj _).comp _ hsum).congr_of_eventuallyEq ?_
  filter_upwards [hW.mem_nhds hp₀W, eventually_all.2 fun k => (hpi k).continuousAt.eventually
    ((chartAt ℂ q).open_source.mem_nhds (hsrc k))] with x hx hxs
  rw [Function.comp_apply]
  conv_lhs => rw [← (hσ x hx).1]
  rw [torusSum_eq_centredProj_sum (h := fun a => chartAt ℂ q (π a) + k₀) fun a ha => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    exact hk₀ _ (hxs k)]
  rw [points_mk, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
  rfl

/-- **The lift is complex differentiable** at an interior time at which the derivative of the sum
turns the structure into `i`. -/
theorem differentiableAt_lift {π : S → AngleTorus} {T₀ T₁ : Set (SymmetricProductSpace S d)}
    {J : ℝ × ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → SymmetricProductSpace S d}
    (hv : IsStripSolution T₀ T₁ J D v) {F : ℝ × ℝ → ℂ} {w : ℂ}
    (hw : Complex.equivRealProdCLM w ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hJ : ∀ a, J (Complex.equivRealProdCLM w) (v (Complex.equivRealProdCLM w))
      (J (Complex.equivRealProdCLM w) (v (Complex.equivRealProdCLM w)) a) = -a)
    (hFc : ContinuousAt F (Complex.equivRealProdCLM w))
    (hF : ∀ᶠ z in 𝓝 (Complex.equivRealProdCLM w), AngleTorus.proj (F z) = torusSum π (v z))
    (hsum : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (torusSum π)
      (v (Complex.equivRealProdCLM w)))
    (hhol : ∀ a : Fin d → ℂ,
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (torusSum π) (v (Complex.equivRealProdCLM w))
          (J (Complex.equivRealProdCLM w) (v (Complex.equivRealProdCLM w)) a) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (torusSum π)
          (v (Complex.equivRealProdCLM w)) a)) :
    DifferentiableAt ℂ (F ∘ Complex.equivRealProdCLM) w := by
  set e := Complex.equivRealProdCLM with he
  obtain ⟨hd, -⟩ := Bubble.mdifferentiableAt_comp_equivRealProd hv hw
  have hed : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) e w :=
    e.differentiableAt.mdifferentiableAt
  have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (e w) :=
    ((hv.contMDiffOn _ ⟨hw.1, prod_mono Ioo_subset_Icc_self Subset.rfl hw.2⟩).contMDiffAt
      (inter_mem (hv.isOpen.mem_nhds hw.1) (mem_of_superset
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw.2)
          (prod_mono Ioo_subset_Icc_self Subset.rfl)))).mdifferentiableAt (by simp)
  have hfd : ∀ a : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (v ∘ e) w a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (e w) (e a) := fun a => by
    rw [mfderiv_comp w hvd hed, mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  -- the velocities
  have heq := hv.equation _ hw
  have h10 : e (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) := by simp [he]
  have h01 : e Complex.I = ((0 : ℝ), (1 : ℝ)) := by simp [he]
  have hI : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (v ∘ e) w Complex.I =
      J (e w) (v (e w)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (v ∘ e) w (1 : ℂ)) := by
    rw [hfd, hfd, h10, h01]
    exact eq_apply_of_add_apply_eq_zero (J (e w) _) hJ heq
  -- the sum along the strip, in a chart
  set p := torusSum π (v (e w)) with hp
  have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusSum π ∘ (v ∘ e)) w := hsum.comp w hd
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusSum π ∘ (v ∘ e)) w with hL
  have hch := StandardDisk.hasFDerivAt_chartAt_comp hcomp hL
  have hFw : AngleTorus.proj (F (e w)) = p := hF.self_of_nhds
  obtain ⟨k, hk⟩ := AngleTorus.eventually_chartAt_proj p (F (e w))
    (hFw ▸ mem_chart_source ℂ p)
  have hFe : ContinuousAt (F ∘ e) w := hFc.comp e.continuous.continuousAt
  have hev : (fun z => chartAt ℂ p (torusSum π (v (e z))) - k) =ᶠ[𝓝 w] (F ∘ e) := by
    filter_upwards [e.continuous.continuousAt.eventually hF, hFe.eventually hk] with z hz hz'
    simp only [Function.comp_apply] at hz' ⊢
    rw [← hz, hz', add_sub_cancel_right]
  have hder : HasFDerivAt (F ∘ e) L w := (hch.sub_const k).congr_of_eventuallyEq hev.symm
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hder.differentiableAt, ?_⟩
  rw [hder.fderiv, smul_eq_mul]
  have hval : ∀ a : ℂ, L a = mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (torusSum π) (v (e w))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (v ∘ e) w a) := fun a => by
    rw [hL, mfderiv_comp w hsum hd]
    rfl
  rw [hval, hval, hI]
  exact hhol _

/-- **Finitely many times are removable**: a continuous function that is differentiable near a
point off a finite set is differentiable near it. -/
theorem eventually_differentiableAt_of_finite {f : ℂ → ℂ} {G N : Set ℂ} (hG : IsOpen G)
    (hN : N.Finite) (hfc : ContinuousOn f G)
    (hf : ∀ z ∈ G, z ∉ N → DifferentiableAt ℂ f z) {z : ℂ} (hz : z ∈ G) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w := by
  have hopen : IsOpen (G \ (N \ {z})) := hG.sdiff (hN.sdiff).isClosed
  have hd : DifferentiableOn ℂ f (G \ (N \ {z})) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (hopen.mem_nhds ⟨hz, by simp⟩)).1 ⟨fun w hw => ?_, hfc.continuousAt (hG.mem_nhds hz)⟩
    refine (hf w hw.1.1 fun h => hw.1.2 ⟨h, hw.2⟩).differentiableWithinAt
  filter_upwards [hopen.mem_nhds (x := z) ⟨hz, by simp⟩] with w hw
  exact hd.differentiableAt (hopen.mem_nhds hw)

/-- **Repeated points.**  A disc of a path of the data has finitely many times of the open strip
with a repeated point. -/
theorem finite_repeated_times {D : PointedDiagram} (A : AnalyticData D)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) {x y : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x y φ) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | ¬ (points (stripForm u z)).Nodup}.Finite := by
  obtain ⟨J₀, ⟨-, -, hV, hdiag, -, hT, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hfin := finite_diagonalPreimage hV hdiag hJ.2.1 hT hu
  set F : ℝ × ℝ → ℂ := HeegaardFloer.stripMap ∘ Complex.equivRealProdCLM.symm
  set N := {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | ¬ (points (stripForm u z)).Nodup}
  have hre : ∀ z ∈ N, (Complex.equivRealProdCLM.symm z).re ∈ Ioo (0 : ℝ) 1 := fun z hz => by
    rw [StripDisc.re_equivRealProdCLM_symm]
    exact hz.1.1
  refine Set.Finite.of_finite_image (f := F) (hfin.subset ?_) fun z hz z' hz' h => ?_
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨StripDisc.stripMap_mem_ball (hre z hz), ?_⟩
    have h := hz.2
    rw [StripDisc.stripForm_eq] at h
    exact h
  · refine Complex.equivRealProdCLM.symm.injective ?_
    rw [← stripInv_stripMap (Ioo_subset_Icc_self (hre z hz)),
      ← stripInv_stripMap (Ioo_subset_Icc_self (hre z' hz'))]
    exact congrArg stripInv h

/-- The Jacobian of a function of the strip read in the complex coordinate is at most the sum of
the squares of its partial derivatives. -/
theorem abs_det_comp_equivRealProd_le (F : ℝ × ℝ → ℂ) (w : ℂ) :
    |(fderiv ℝ (F ∘ Complex.equivRealProdCLM) w).det| ≤
      Pinch.sqLength F (Complex.equivRealProdCLM w) := by
  refine le_trans (le_of_eq ?_) (Pinch.abs_jacobian_le F _)
  rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Pinch.jacobian, Pinch.partialS, Pinch.partialT,
    Complex.coe_basisOneI_repr, Complex.equivRealProdCLM_apply]

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
