/-
The connections with parallel curvature over the product of a sphere and a torus.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Equality
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.ProductCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Sphere
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Splitting
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Torus

/-!
# Connections with parallel curvature

The product of a round sphere and a flat torus of the same area carries the bundle `ℂ + L j`, where
the degrees of `L` on the two factors are one.  A connection whose curvature is the constant
anti-self-dual form times a parallel section is reducible, and it is equivalent to the connection of
`L` plus a harmonic form of the torus: the two differ by a flat line bundle, and the sphere is
simply connected.

## Main definitions

* `FurtherProofs.InstantonKnot.wallFrame`, `FurtherProofs.InstantonKnot.wallBundle`: the product
  and the bundle.
* `FurtherProofs.InstantonKnot.wallForm`: the harmonic forms.

## Main result

* `FurtherProofs.InstantonKnot.exists_isGaugeEquivalent_wallForm`: the classification.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Metric Real Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The product of the round sphere and of the flat torus of the same area. -/
def wallFrame : MetricFrame ((𝓡 2).prod (𝓡 2))
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) 4 := roundSphere.prod squareTorus

/-- The bundle over the product which is odd on both factors, with a reducible connection. -/
def wallBundle : QuaternionBundle wallFrame :=
  LineBundle.toQuaternionBundle (T := wallFrame) (hopfLine.prod squareLine)

/-- The difference of two reducible connections, a harmonic form along the torus. -/
def wallForm (θ : ℝ × ℝ) (_ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) : FormSpace :=
  WithLp.toLp 2 ![0, 0, ⟨0, θ.1, 0, 0⟩, ⟨0, θ.2, 0, 0⟩]

/-- The line bundle of the reducible connection. -/
private abbrev wallLine : LineBundle wallFrame := hopfLine.prod squareLine

private theorem isSurfaceTimesPlane_wallFrame : wallFrame.IsSurfaceTimesPlane 4 :=
  MetricFrame.isSurfaceTimesPlane_prod (fun _ _ hk => riemann_roundSphere hk)
    (fun _ _ hl => turn_squareTorus hl) fun _ _ hl => connection_squareTorus hl

private theorem hasConstantCurvature_wallLine : MetricBundle.HasConstantCurvature (T := wallFrame)
    wallLine.toMetricBundle (LinearMap.mulLeft ℝ Complex.I) 2 2 :=
  LineBundle.hasConstantCurvature_prod (fun _ _ hk => by simpa using gaugeCurvature_hopfLine hk)
    fun _ _ hl => by simpa using gaugeCurvature_squareLine hl

/-- The functions `exp (i ℓ)` on the torus near a point, for linear functions `ℓ` of the plane. -/
private theorem frameDeriv_wave (ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (c : ℂ) (q : FlatTorus 2) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun z => c * Complex.exp (ℓ (extChartAt (𝓡 2) q z) * Complex.I)) q ∧ ∀ j,
    frameDeriv squareTorus.frame j
      (fun z => c * Complex.exp (ℓ (extChartAt (𝓡 2) q z) * Complex.I)) q =
        c * Complex.exp (ℓ (extChartAt (𝓡 2) q q) * Complex.I) *
          (((√π)⁻¹ * ℓ (EuclideanSpace.single j 1) : ℝ) * Complex.I) := by
  have hf (y : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt
      (fun y => c * Complex.exp (ℓ y * Complex.I))
      (c • Complex.exp (ℓ y * Complex.I) • ℓ.smulRight Complex.I) y := by
    refine (HasFDerivAt.cexp ?_).const_mul c
    exact (ℓ.smulRight Complex.I).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun y => by simp)
  refine ⟨?_, fun j => ?_⟩
  · have h : ContDiff ℝ ∞ fun y => c * Complex.exp (ℓ y * Complex.I) :=
      contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp ℓ.contDiff).mul contDiff_const).cexp
    exact h.contMDiff.contMDiffAt.comp q contMDiffAt_extChartAt
  · set y := extChartAt (𝓡 2) q q with hy
    have hq : FlatTorus.proj y = q := FlatTorus.proj_extChartAt q (mem_extChartAt_source q)
    set f : FlatTorus 2 → ℂ := fun z => c * Complex.exp (ℓ (extChartAt (𝓡 2) q z) * Complex.I)
    have h1 : f ∘ FlatTorus.proj =ᶠ[𝓝 y] fun y => c * Complex.exp (ℓ y * Complex.I) := by
      have h2 : FlatTorus.proj y ∈ (extChartAt (𝓡 2) q).source := by
        rw [hq]
        exact mem_extChartAt_source q
      filter_upwards [FlatTorus.eventually_extChartAt_proj q h2] with z hz
      rw [hq, ← hy, sub_self, add_zero] at hz
      exact congrArg (fun y => c * Complex.exp (ℓ y * Complex.I)) hz
    have h2 : frameDeriv squareTorus.frame j f q = (√π)⁻¹ • frameDeriv FlatTorus.torusFrame j f q :=
      map_smul (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f q) (√π)⁻¹ (FlatTorus.torusFrame j q)
    have h3 := FlatTorus.frameDeriv_torusFrame_proj j f y
    rw [hq, h1.fderiv_eq, (hf y).fderiv] at h3
    rw [h2, h3]
    simp
    ring

/-- The exponential of a linear function takes away the holonomies along the torus. -/
private theorem exists_phase {X : Type*} {w : X × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}
    {c : Fin 2 → Circle}
    (hc : ∀ j b, w (b.1, b.2 + EuclideanSpace.single j 1) = w b * ((c j : ℂ) : ℍ[ℝ])) :
    ∃ ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, ∀ x y y', FlatTorus.proj y = FlatTorus.proj y' →
      w (x, y') * ((Circle.exp (ℓ y') : ℂ) : ℍ[ℝ]) =
        w (x, y) * ((Circle.exp (ℓ y) : ℂ) : ℍ[ℝ]) := by
  let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    ∑ j, (-Complex.arg (c j)) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have hℓ (j : Fin 2) : c j * Circle.exp (ℓ (EuclideanSpace.single j 1)) = 1 := by
    have h2 : ℓ (EuclideanSpace.single j 1) = -Complex.arg (c j) := by
      fin_cases j <;> simp [ℓ]
    rw [h2, Circle.exp_neg, Circle.exp_arg, mul_inv_cancel]
  let W (x : X) (y : EuclideanSpace ℝ (Fin 2)) : ℍ[ℝ] :=
    w (x, y) * ((Circle.exp (ℓ y) : ℂ) : ℍ[ℝ])
  let S : AddSubgroup (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {v | ∀ x y, W x (y + v) = W x y}
      zero_mem' := fun x y => by rw [add_zero]
      add_mem' := fun {v v'} h h' x y => by rw [← add_assoc, h', h]
      neg_mem' := fun {v} h x y => by
        have h2 := h x (y + -v)
        rw [neg_add_cancel_right] at h2
        exact h2.symm }
  have hS (j : Fin 2) : EuclideanSpace.single j 1 ∈ S := fun x y => by
    have h2 : c j * Circle.exp (ℓ (y + EuclideanSpace.single j 1)) = Circle.exp (ℓ y) := by
      rw [map_add, Circle.exp_add, mul_left_comm, hℓ, mul_one]
    show w (x, y + EuclideanSpace.single j 1) * _ = w (x, y) * _
    rw [hc j (x, y), mul_assoc, ← Quaternion.coeComplex_mul, ← Circle.coe_mul, h2]
  refine ⟨ℓ, fun x y y' h => ?_⟩
  choose n hn using FlatTorus.proj_eq_proj_iff.1 h
  have h2 : y' = y + ∑ j, n j • EuclideanSpace.single j 1 := by
    ext i
    fin_cases i <;> simp [← hn]
  rw [h2]
  exact S.sum_mem (fun j _ => S.zsmul_mem (hS j) (n j)) x y

/-- **The reducible connections of constant curvature.** -/
theorem exists_isGaugeEquivalent_wallForm
    {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hA : wallBundle.IsConnection A)
    {σ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
    (hσ : wallBundle.IsSmooth σ) (h1 : ∀ x, ‖σ x‖ = 1 ∧ (σ x).re = 0)
    (hd : ∀ i x, wallBundle.deriv i σ x + ⁅A x i, σ x⁆ = 0)
    (hc : ∀ i j x, wallBundle.curvature A i j x =
      (planeForm 0 1 i j - planeForm 2 3 i j) • σ x) :
    ∃ θ, wallBundle.IsGaugeEquivalent A (wallForm θ) := by
  have hloc := LineBundle.exists_isSplitting (L := wallLine) hA hσ h1 hd fun k x i j => by
    have h2 := isSurfaceTimesPlane_wallFrame.sum_turn_planeForm 1 x i j (wallBundle.read k σ x)
    have h3 (p q : Fin 4) : wallBundle.turn k x (wallBundle.curvature A p q x) =
        (1 * (planeForm 0 1 p q - planeForm 2 3 p q)) • wallBundle.read k σ x := by
      rw [hc, map_smul, one_mul]
      rfl
    refine (QuaternionBundle.sum_turn_curvature (hA.1.isDiffAt x) i j).symm.trans ?_
    simp only [h3]
    refine h2.trans (congrArg (· • _) ?_)
    rw [hasConstantCurvature_wallLine.gaugeCurvature x.2]
    simp [← mul_sub]
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have := SimplyConnectedSpace.prod (X := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Y := EuclideanSpace ℝ (Fin 2))
  obtain ⟨w, hw, ht⟩ := LineBundle.exists_continuation
    (p := Prod.map id FlatTorus.proj) (continuous_id.prodMap FlatTorus.continuous_proj) hA.2 hloc
  -- the holonomies along the torus
  choose c hc using fun j => ht (fun b => (b.1, b.2 + EuclideanSpace.single j 1)) (by fun_prop)
    fun b => Prod.ext rfl (FlatTorus.proj_add_single_one b.2 j)
  obtain ⟨ℓ, hℓ⟩ := exists_phase hc
  let u (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) : ℍ[ℝ] :=
    w (q.1, FlatTorus.lift q.2) * ((Circle.exp (ℓ (FlatTorus.lift q.2)) : ℂ) : ℍ[ℝ])
  let θ (j : Fin 2) : ℝ := (√π)⁻¹ * ℓ (EuclideanSpace.single j 1)
  have key (q) : wallBundle.IsSmoothAt u q ∧ ‖u q‖ = 1 ∧ ∀ i, wallBundle.deriv i u q =
      -(A q i * u q) + u q * wallForm (θ 0, θ 1) q i := by
    set y := extChartAt (𝓡 2) q.2 q.2 with hy
    have hpy : FlatTorus.proj y = q.2 :=
      FlatTorus.proj_extChartAt q.2 (mem_extChartAt_source q.2)
    obtain ⟨V, v, hV, hyV, hv, c', hc'⟩ := hw (q.1, y)
    have hqV : q ∈ V := by
      have h2 : Prod.map id FlatTorus.proj (q.1, y) = q := Prod.ext rfl hpy
      rwa [h2] at hyV
    obtain ⟨hs, hf⟩ := frameDeriv_wave ℓ c' q.2
    set f : FlatTorus 2 → ℂ :=
      fun z => c' * Complex.exp (ℓ (extChartAt (𝓡 2) q.2 z) * Complex.I) with hf'
    have hu : u =ᶠ[𝓝 q] fun p => v p * ((f p.2 : ℂ) : ℍ[ℝ]) := by
      have h2 : ContinuousAt (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 =>
          (p.1, extChartAt (𝓡 2) q.2 p.2)) q :=
        continuousAt_fst.prodMk ((continuousAt_extChartAt q.2).comp continuousAt_snd)
      filter_upwards [h2.eventually hc', continuousAt_snd.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := 𝓡 2) q.2)] with p hp hp'
      have h3 : FlatTorus.proj (extChartAt (𝓡 2) q.2 p.2) = p.2 := FlatTorus.proj_extChartAt q.2 hp'
      have h4 : Prod.map id FlatTorus.proj (p.1, extChartAt (𝓡 2) q.2 p.2) = p := Prod.ext rfl h3
      rw [h4] at hp
      refine (hℓ p.1 _ _ (h3.trans (FlatTorus.proj_lift p.2).symm)).trans ?_
      rw [hp, mul_assoc, ← Quaternion.coeComplex_mul, Circle.coe_exp]
    have hs' : ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 => f p.2) q :=
      hs.comp q contMDiffAt_snd
    have hd' (i : Fin 4) : frameDeriv wallFrame.frame i (fun p => f p.2) q =
        f q.2 * ((![0, 0, θ 0, θ 1] i : ℝ) * Complex.I) := by
      have h2 := hs'.mdifferentiableAt (by simp)
      refine Fin.addCases (m := 2) (n := 2) (fun i => ?_) (fun j => ?_) i
      · refine (frameDeriv_productFrame_castAdd h2 i).trans
          ((frameDeriv_fun_const _ i (f q.2) _).trans ?_)
        fin_cases i <;> simp
      · refine (frameDeriv_productFrame_natAdd h2 j).trans ((hf j).trans ?_)
        fin_cases j <;> rfl
    have hs2 : wallBundle.IsSmoothAt (fun p => ((f p.2 : ℂ) : ℍ[ℝ])) q :=
      wallLine.isParallel_ofComplex.isSmoothAt hs'
    refine ⟨(QuaternionBundle.isSmoothAt_mul (hv.isSmoothAt q hqV) hs2).congr_of_eventuallyEq hu,
      ?_, fun i => ?_⟩
    · rw [hu.self_of_nhds, norm_mul, hv.norm_eq_one q hqV, one_mul, norm_coeComplex, hf', norm_mul,
        Circle.norm_coe, Complex.norm_exp_ofReal_mul_I, one_mul]
    · have h2 : wallBundle.deriv i (fun p => ((f p.2 : ℂ) : ℍ[ℝ])) q =
          ((frameDeriv wallFrame.frame i (fun p => f p.2) q : ℂ) : ℍ[ℝ]) :=
        (wallLine.isParallel_ofComplex.deriv (hs'.mdifferentiableAt (by simp)) i).trans
          (congrArg _ (MetricBundle.deriv_trivial i _ q))
      have h3 : wallForm (θ 0, θ 1) q i =
          (((![0, 0, θ 0, θ 1] i : ℝ) * Complex.I : ℂ) : ℍ[ℝ]) := by
        fin_cases i <;> ext <;> simp [wallForm]
      have h4 : wallBundle.deriv i (fun p => v p * ((f p.2 : ℂ) : ℍ[ℝ])) q =
          wallBundle.deriv i v q * ((f q.2 : ℂ) : ℍ[ℝ]) +
            v q * wallBundle.deriv i (fun p => ((f p.2 : ℂ) : ℍ[ℝ])) q :=
        QuaternionBundle.deriv_mul (hv.isSmoothAt q hqV).isDiffAt hs2.isDiffAt
      have h5 : wallBundle.deriv i v q = -(A q i * v q) := hv.deriv_eq i q hqV
      rw [MetricBundle.deriv_congr_of_eventuallyEq hu, hu.self_of_nhds, h4, h5, h2, hd', h3,
        Quaternion.coeComplex_mul (f q.2), neg_mul, mul_assoc, mul_assoc]
  refine ⟨(θ 0, θ 1), u, ⟨MetricBundle.isSmooth_iff.2 fun q => (key q).1, fun q => (key q).2.1⟩,
    funext fun q => PiLp.ext fun i => ?_⟩
  have h2 : u q ≠ 0 := norm_ne_zero_iff.1 (by simp [(key q).2.1])
  rw [QuaternionBundle.gaugeTransform_apply, (key q).2.2, mul_add, inv_mul_cancel_left₀ h2, mul_neg,
    mul_assoc, add_neg_cancel_left]

end FurtherProofs.InstantonKnot
