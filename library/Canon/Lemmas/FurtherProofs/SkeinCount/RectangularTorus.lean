/-
Complex tori of different shapes.
-/
import Canon.Lemmas.Manifold.SquareTorus
import Canon.Lemmas.FurtherProofs.SkeinCount.Unbordered

/-!
# Rectangular tori

## Main definition and result

* `SkeinCount.RectangularTorus t`: the torus `ℂ / (ℤ + i eᵗ ℤ)`.
* `SkeinCount.RectangularTorus.exists_eventuallyEq`: the identity of two of these tori, in charts.
-/

open Set Filter Topology Manifold EuclideanHalfSpace
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

/-- The real linear map `x + i y ↦ x + i eᵗ y` of the plane. -/
def stretch (t : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp Complex.reCLM +
    (Real.exp t * Complex.I) • Complex.ofRealCLM.comp Complex.imCLM

theorem stretch_apply (t : ℝ) (z : ℂ) : stretch t z = z.re + Real.exp t * Complex.I * z.im := rfl

theorem stretch_stretch (s t : ℝ) (z : ℂ) : stretch s (stretch t z) = stretch (s + t) z := by
  simp only [stretch_apply, Real.exp_add]
  apply Complex.ext <;> simp [mul_assoc]

theorem stretch_zero (z : ℂ) : stretch 0 z = z := by
  rw [stretch_apply, Real.exp_zero]
  apply Complex.ext <;> simp

/-- The torus `ℂ / (ℤ + i eᵗ ℤ)`: the square torus with another complex structure. -/
@[nolint unusedArguments]
def RectangularTorus (_t : ℝ) : Type := SquareTorus

namespace RectangularTorus

variable (t : ℝ)

instance : TopologicalSpace (RectangularTorus t) := inferInstanceAs (TopologicalSpace SquareTorus)

instance : CompactSpace (RectangularTorus t) := inferInstanceAs (CompactSpace SquareTorus)

instance : T2Space (RectangularTorus t) := inferInstanceAs (T2Space SquareTorus)

instance : ConnectedSpace (RectangularTorus t) :=
  inferInstanceAs (ConnectedSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

instance : Nontrivial (RectangularTorus t) :=
  ⟨SquareTorus.proj ⟨1 / 2, 0⟩, SquareTorus.proj ⟨0, 0⟩, fun h => by
    have h1 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by norm_num)
      (by norm_num)).1 (congrArg Prod.fst h)
    norm_num at h1⟩

/-- The projection of the plane. -/
def proj (z : ℂ) : RectangularTorus t := SquareTorus.proj (stretch (-t) z)

/-- A representative. -/
def lift (q : RectangularTorus t) : ℂ := stretch t (SquareTorus.lift q)

theorem proj_lift (q : RectangularTorus t) : proj t (lift t q) = q := by
  rw [proj, lift, stretch_stretch, neg_add_cancel, stretch_zero]
  exact SquareTorus.proj_lift q

theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj t) :=
  SquareTorus.isLocalHomeomorph_proj.comp (Homeomorph.isLocalHomeomorph
    { toFun := stretch (-t)
      invFun := stretch t
      left_inv := fun z => by rw [stretch_stretch, add_neg_cancel, stretch_zero]
      right_inv := fun z => by rw [stretch_stretch, neg_add_cancel, stretch_zero]
      continuous_toFun := (stretch (-t)).continuous
      continuous_invFun := (stretch t).continuous })

instance : ChartedSpace ℂ (RectangularTorus t) :=
  (isLocalHomeomorph_proj t).chartedSpaceOfRightInverse (proj_lift t)

/-- Two points with one image are exchanged by a translation over the torus. -/
theorem proj_add_sub {x y : ℂ} (h : proj t x = proj t y) (z : ℂ) :
    proj t (z + (y - x)) = proj t z := by
  rw [proj, map_add, map_sub]
  exact SquareTorus.exists_translation h _

instance : RiemannSurface (RectangularTorus t) where
  toIsManifold := (isLocalHomeomorph_proj t).isManifold_chartedSpaceOfRightInverse (proj_lift t)
    fun x y h => ⟨fun z => z + (y - x), (contDiff_id.add contDiff_const).contMDiff.contMDiffAt,
      by simp, .of_forall (proj_add_sub t h)⟩

/-- The identity between two of the tori. -/
def ident (s t : ℝ) (p : Unbordered (RectangularTorus s)) : Unbordered (RectangularTorus t) := p

/-- In the charts the identity of the torus is a stretching, followed by a translation. -/
theorem exists_eventuallyEq (s t : ℝ) {e : OpenPartialHomeomorph _ (EuclideanHalfSpace 2)}
    (he : e ∈ atlas _ (Unbordered (RectangularTorus s)))
    {e' : OpenPartialHomeomorph _ (EuclideanHalfSpace 2)}
    (he' : e' ∈ atlas _ (Unbordered (RectangularTorus t))) {z : ℂ} (hz : 0 < z.im)
    (h : ofComplex z ∈ e.target ∩ e.symm ⁻¹' (ident s t ⁻¹' e'.source)) :
    ∃ c, toComplex ∘ (e' ∘ ident s t ∘ e.symm) ∘ ofComplex =ᶠ[𝓝 z]
      fun w => stretch (t - s) w + c := by
  obtain ⟨x, rfl⟩ := he
  obtain ⟨y, rfl⟩ := he'
  set a := Complex.I - chartAt ℂ x x
  set b := Complex.I - chartAt ℂ y y
  set σ := (isLocalHomeomorph_proj t).localInverseAt (lift t y)
  have h1 (w : ℂ) (hw : 0 ≤ w.im) : @Eq SquareTorus
      ((Unbordered.chart x).symm (ofComplex w)) (proj t (stretch (t - s) (w + -a))) := by
    have h2 : @Eq SquareTorus ((Unbordered.chart x).symm (ofComplex w))
        (SquareTorus.proj (stretch (-s) (w + -a))) := by
      show @Eq SquareTorus ((chartAt ℂ x).symm (toComplex (ofComplex w) + _)) _
      rw [toComplex_ofComplex hw]
      exact congrFun ((isLocalHomeomorph_proj s).localInverseAt_symm _) _
    refine h2.trans (congrArg SquareTorus.proj (Eq.symm ?_))
    rw [stretch_stretch]
    congr 2
    ring
  obtain ⟨-, ⟨hy, -⟩, hi⟩ := h
  have hy : proj t (stretch (t - s) (z + -a)) ∈ σ.source :=
    (h1 z hz.le).subst (motive := fun q => (show RectangularTorus t from q) ∈ σ.source) hy.1
  have hi : 0 < (σ (proj t (stretch (t - s) (z + -a))) + b).im :=
    (h1 z hz.le).subst (motive := fun q => 0 < (σ (show RectangularTorus t from q) + b).im) hi
  set v := stretch (t - s) (z + -a)
  have h3 : ∀ᶠ v' in 𝓝 v, σ (proj t v') = v' + (σ (proj t v) - v) :=
    (isLocalHomeomorph_proj t).localInverseAt_comp_eventuallyEq (y := σ (proj t v))
      (φ := fun v' => v' + (σ (proj t v) - v)) (continuous_id.add continuous_const).continuousAt
      (add_sub_cancel _ _) (.of_forall (proj_add_sub t
        ((isLocalHomeomorph_proj t).apply_localInverseAt_of_mem hy).symm)) (σ.map_source hy)
  have hc : Continuous fun w => stretch (t - s) (w + -a) :=
    (stretch _).continuous.comp (continuous_id.add continuous_const)
  refine ⟨σ (proj t v) - v - stretch (t - s) a + b, ?_⟩
  have h4 : ∀ᶠ w in 𝓝 z, 0 < (stretch (t - s) (w + -a) + (σ (proj t v) - v) + b).im :=
    (Complex.continuous_im.comp
      ((hc.add continuous_const).add continuous_const)).continuousAt.eventually <| lt_mem_nhds <| by
        show 0 < (v + (σ (proj t v) - v) + b).im
        rwa [add_sub_cancel]
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz),
    hc.continuousAt.eventually h3, h4] with w h5 h6 h7
  have h8 : @Eq ℂ (toComplex (Unbordered.chart y ((Unbordered.chart x).symm (ofComplex w))))
      (toComplex (ofComplex (σ (proj t (stretch (t - s) (w + -a))) + b))) :=
    congrArg (fun q => toComplex (Unbordered.chart (S := RectangularTorus t) y q)) (h1 w h5.le)
  refine h8.trans ?_
  rw [h6, toComplex_ofComplex h7.le, map_add, map_neg]
  ring

end RectangularTorus

end SkeinCount
