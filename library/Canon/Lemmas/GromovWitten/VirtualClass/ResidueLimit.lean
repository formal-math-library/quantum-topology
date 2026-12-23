/-
The residues of converging maps with marked fibres.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Operations
import Canon.Lemmas.GromovWitten.VirtualClass.FibreLimit
import Canon.Lemmas.GromovWitten.VirtualClass.ModelParameters

/-!
# Residues of converging maps

The residue of a function at a simple pole is a tangent vector.  If stable curves marked by the
fibres of maps to the sphere tend to a curve marked by the fibres of a map, then the residues of the
maps at their poles tend to those of the limit, in the total space of the tangent lines at marks.

## Main definitions

* `GromovWitten.IsResidue`: the residue at a simple pole.

## Main results

* `GromovWitten.IsResidue.tendsto_mul`, `GromovWitten.isResidue_coordinate_iff`: other coordinates.
* `GromovWitten.FixedMaps.StableMap.IsFibreMap.tendsto_residue`: the residues converge.
-/

open Function Set Filter Topology StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The tangent vector `v` at `x` is the **residue** of the function `f`, which has at most a simple
pole there: `f` is `v / z` up to a factor that tends to `1`, in the coordinate `z` at `x`. -/
def IsResidue (f : X → ℂ) (x : X) (v : ℂ) : Prop :=
  Tendsto (fun y => (chartAt ℂ x y - chartAt ℂ x x) * f y) (𝓝[≠] x) (𝓝 v)

/-- The residue in any coordinate. -/
theorem IsResidue.tendsto_mul {f z : X → ℂ} {x : X} {v : ℂ} (h : IsResidue f x v)
    (hz : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) z x) (h0 : z x = 0) :
    Tendsto (fun y => z y * f y) (𝓝[≠] x) (𝓝 (curveDeriv z x v)) := by
  set ψ := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  have hd : DifferentiableAt ℂ (z ∘ ψ.symm) (ψ x) := by
    simpa [writtenInExtChartAt, extChartAt, chartAt_self_eq, differentiableWithinAt_univ] using
      ((mdifferentiableAt_iff _ _).1 hz).2
  have h1 : Tendsto (fun y => slope (z ∘ ψ.symm) (ψ x) (ψ y)) (𝓝[≠] x) _ :=
    (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).comp (tendsto_chartAt_punctured x)
  have h2 : curveDeriv z x v = deriv (z ∘ ψ.symm) (ψ x) * v := by
    rw [← curveDeriv_eq_deriv hz, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h2]
  refine (h1.mul h).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ψ.open_source.mem_nhds hx)]
    with y hy hys
  have hne : ψ y - ψ x ≠ 0 := sub_ne_zero.2 fun h => hy (ψ.injOn hys hx h)
  simp only [comp_apply, slope_def_field, ψ.left_inv hys, ψ.left_inv hx, h0, sub_zero]
  change z y / (ψ y - ψ x) * ((ψ y - ψ x) * f y) = z y * f y
  field_simp

/-- The residue of a map to the sphere at a pole, in the coordinate `1 / z` of the sphere. -/
theorem isResidue_coordinate_iff {φ : X → OnePoint ℂ} {x : X} (hφ : ContinuousAt φ x)
    (hx : φ x = ∞) {v : ℂ} : IsResidue (fun y => FixedMaps.coordinate (φ y)) x v ↔
      Tendsto (fun y => (chartAt ℂ x y - chartAt ℂ x x) / chartInfty (φ y)) (𝓝[≠] x) (𝓝 v) := by
  refine tendsto_congr' (nhdsWithin_le_nhds ?_)
  filter_upwards [hφ (chartInfty.open_source.mem_nhds (by
    rw [hx, chartInfty_source, mem_preimage, sphereInv_infty]; exact mem_range_self 0))]
    with y (hy : φ y ∈ chartInfty.source)
  rw [div_eq_mul_inv]
  congr 1
  generalize φ y = q at hy ⊢
  induction q using OnePoint.rec with
  | infty => simp [chartInfty_apply]
  | coe z =>
    rw [chartInfty_source, mem_preimage] at hy
    rw [FixedMaps.coordinate_coe, chartInfty_apply, (chartZero_sphereInv hy).2, inv_inv]

end Surface

section Frame

variable {g n : ℕ} {C D : StableNodalCurve g n} {F : CoverDiscs C}
  {hN : ∃ f P r, F.Normalises f P r} {a : Fin F.paramDim → ℂ}

/-- The frame of a tangent line is the derivative of the coordinate at the mark. -/
theorem markFrame_eq_curveDeriv (i : Fin n) (v : ℂ) : markFrame F hN i a v =
    curveDeriv (familyCoord F hN i a) ((F.curveFamily hN a).mark i) v := by
  have h := curveDeriv_familyCoord hN i a (markFrame F hN i a v)
  rw [familyPatch_zero] at h
  exact h.symm.trans (congrArg _ ((markFrame F hN i a).symm_apply_apply v))

/-- The coordinate at a mark is zero only there. -/
theorem eventually_familyCoord_ne_zero (i : Fin n) :
    ∀ᶠ P in 𝓝[≠] (F.curveFamily hN a).mark i, familyCoord F hN i a P ≠ 0 := by
  have hx := Param.norm_mark_lt (F.norm_familyParam_lt a) i
  have h := eventually_discPoint (F.norm_familyParam_lt a) (i := i)
    (hx.trans (by norm_num)) (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx))
  rw [discPoint_mark] at h
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with P hP hP' h0
  obtain ⟨ζ, hζ, rfl⟩ := hP'
  have h1 := sub_eq_zero.1 h0
  rw [markCoord_discPoint _ ((mem_ball_zero_iff.1 hζ).le.trans (by norm_num))] at h1
  exact hP (h1 ▸ discPoint_mark _)

/-- **The residue in the frame** is the coefficient of the polar part. -/
theorem IsResidue.markFrame_markDeriv {s : Fin n → ℂ} {f : (F.curveFamily hN a).carrier → ℂ}
    (hf : IsPolarFunction (F.curveFamily hN a) (fun i P => s i / familyCoord F hN i a P) f)
    {e : RiemannSurface.Biholomorph D.carrier (F.curveFamily hN a).carrier}
    (he : IsNodalIso D (F.curveFamily hN a) e) {i : Fin n} {v : ℂ}
    (hv : IsResidue (fun x => f (e.toEquiv x)) (D.mark i) v) :
    markFrame F hN i a (markDeriv i e v) = s i := by
  set z := familyCoord F hN i a with hz
  set m := (F.curveFamily hN a).mark i with hm
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hzd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) z m := by
    rw [hm, ← familyPatch_zero]
    exact mdifferentiableAt_familyCoord h0
  have hz0 : z m = 0 := by rw [hz, hm, ← familyPatch_zero, familyCoord_familyPatch h0]
  have h1 : Tendsto (fun P => z P * f P) (𝓝[≠] m) (𝓝 (s i)) := by
    have h := ((hzd.continuousAt.tendsto.mul (hf.sub i).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := {m}ᶜ))).add_const (s i)
    rw [hz0, zero_mul, zero_add] at h
    refine h.congr' ((eventually_familyCoord_ne_zero i).mono fun P hP => ?_)
    rw [mul_sub, mul_div_cancel₀ _ hP, sub_add_cancel]
  have hem : e.toEquiv (D.mark i) = m := (he.2 i).symm
  have hed : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.toEquiv (D.mark i) := e.mdifferentiable_toFun _
  have h2 : Tendsto e.toEquiv (𝓝[≠] D.mark i) (𝓝[≠] m) :=
    tendsto_nhdsWithin_iff.2 ⟨hem ▸ hed.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun x hx h => hx (e.toEquiv.injective (h.trans hem.symm))⟩
  have h3 := hv.tendsto_mul ((hem.symm ▸ hzd).comp _ hed) ((congrArg z hem).trans hz0)
  rw [curveDeriv_comp_at (hem.symm ▸ hzd) hed, hem] at h3
  have := (tendsto_chartAt_symm_punctured (D.mark i)).neBot
  rw [markFrame_eq_curveDeriv]
  exact tendsto_nhds_unique h3 (h1.comp h2)

end Frame

namespace FixedMaps.StableMap.IsFibreMap

universe u

variable {g n d : ℕ} {q : Fin 3 → OnePoint ℂ}

/-- The residues of a map with marked fibres in the frames. -/
theorem markFrame_markDeriv {C D : StableNodalCurve g (n + 3 * d)} {F : CoverDiscs C}
    {hN : ∃ f P r, F.Normalises f P r} {a : Fin F.paramDim → ℂ} {φ : D.carrier → OnePoint ℂ}
    {ψ : (F.curveFamily hN a).carrier → OnePoint ℂ} (h : IsFibreMap D q φ) (hq : q 0 = ∞)
    {e : RiemannSurface.Biholomorph D.carrier (F.curveFamily hN a).carrier}
    (he : IsNodalIso D (F.curveFamily hN a) e) (hψ : ∀ x, ψ (e.toEquiv x) = φ x)
    {s : Fin (n + 3 * d) → ℂ} {f : (F.curveFamily hN a).carrier → ℂ}
    (hf : IsPolarCoordinate hN ψ s f) {i : Fin (n + 3 * d)} {v : ℂ}
    (hv : IsResidue (fun x => coordinate (φ x)) (D.mark i) v) :
    markFrame F hN i a (markDeriv i e v) = s i := by
  refine IsResidue.markFrame_markDeriv hf.isPolarFunction he (hv.congr' ?_)
  have hφ := (h.finite_preimage 0).compl_mem_cofinite
  filter_upwards [nhdsNE_le_cofinite _ hφ] with x hx
  rw [hf.apply_eq _ fun hx' => hx ((hψ x).symm.trans (hx'.trans hq.symm)), hψ]

/-- **The residues converge**: let stable curves marked by the fibres of maps tend to a curve marked
by the fibres of a map.  Then the residues at the marked points tend to those of the limit. -/
theorem tendsto_residue {α : Type u} {l : Filter α} {D : α → StableNodalCurve g (n + 3 * d)}
    {D₀ : StableNodalCurve g (n + 3 * d)} {φ : ∀ a, (D a).carrier → OnePoint ℂ}
    {φ₀ : D₀.carrier → OnePoint ℂ} (h₀ : IsFibreMap D₀ q φ₀)
    (hφ : ∀ᶠ a in l, IsFibreMap (D a) q (φ a)) (hq : Injective q) (hinf : q 0 = ∞) (hd : 0 < d)
    (hD : Tendsto (fun a => StableNodalCurve.Moduli.mk (D a)) l
      (𝓝 (StableNodalCurve.Moduli.mk D₀))) {κ : Type} [Finite κ] (σ : κ → Fin (n + 3 * d))
    {v : α → κ → ℂ} {v₀ : κ → ℂ}
    (hv : ∀ᶠ a in l, ∀ j, IsResidue (fun x => coordinate (φ a x)) ((D a).mark (σ j)) (v a j))
    (hv₀ : ∀ j, IsResidue (fun x => coordinate (φ₀ x)) (D₀.mark (σ j)) (v₀ j)) :
    Tendsto (fun a => (CurveBundle.Total.mk (C := D a)
        (V := CurveBundle.pi fun j => tangentBundle (σ j)) (v a))) l
      (𝓝 (CurveBundle.Total.mk (C := D₀) (V := CurveBundle.pi fun j => tangentBundle (σ j))
        v₀)) := by
  set V : CurveBundle g (n + 3 * d) _ := CurveBundle.pi fun j => tangentBundle (σ j)
  obtain ⟨F, hN, hC, hF⟩ := exists_tendsto_param D₀
  obtain ⟨w, hw, hwl, hwD⟩ := hF hD
  set p : α → Fin F.paramDim → ℂ := fun a => F.paramEquiv.symm (w a)
  have hp (a) : F.familyParam (p a) = w a :=
    (F.familyParam_eq (by simpa only [p, F.paramEquiv.apply_symm_apply] using hw a)).trans
      (F.paramEquiv.apply_symm_apply _)
  have hp0 : F.familyParam 0 = 0 := (F.familyParam_eq (by simp)).trans (map_zero _)
  have hpl : Tendsto p l (𝓝 0) := by
    have h := (F.paramEquiv.symm.continuous.tendsto 0).comp hwl
    rwa [map_zero] at h
  obtain ⟨e₀, he₀⟩ : Isomorphic D₀ (F.curveFamily hN 0) := by
    simpa only [CoverDiscs.curveFamily, hp0] using hC
  -- the maps on the model curves
  have hex (a) : ∃ ψ : (F.curveFamily hN (p a)).carrier → OnePoint ℂ,
      Isomorphic (F.curve (w a) hN (hw a)) (D a) → ∃ e : RiemannSurface.Biholomorph (D a).carrier
        (F.curveFamily hN (p a)).carrier, IsNodalIso _ _ e ∧ ψ = φ a ∘ e.toEquiv.symm := by
    by_cases h : Isomorphic (F.curveFamily hN (p a)) (D a)
    · obtain ⟨e, he⟩ := h
      exact ⟨φ a ∘ e.toEquiv, fun _ => ⟨biholSymm e, he.symm, rfl⟩⟩
    · exact ⟨fun _ => ∞, fun h' => absurd (by simpa only [CoverDiscs.curveFamily, hp] using h') h⟩
  choose ψ hψ using hex
  obtain ⟨s, s₀, Φ, Φ₀, hΦ, hΦ₀, hs, -⟩ := exists_tendsto (w := fun a => F.familyParam (p a))
    (hw := fun a => F.norm_familyParam_lt _) (w₀ := F.familyParam 0)
    (hw₀ := F.norm_familyParam_lt _) (hN := hN) (φ := ψ) (by simpa only [hp, hp0] using hwl) hd hq
    hinf (h₀.comp he₀.symm) (by
      filter_upwards [hwD, hφ] with a ha ha'
      obtain ⟨e, he, h⟩ := hψ a ha
      exact h ▸ ha'.comp he.symm)
  -- the points of the total space in the frame
  have hmk {E : StableNodalCurve g (n + 3 * d)} {b : Fin F.paramDim → ℂ}
      {χ : E.carrier → OnePoint ℂ} (hχ : IsFibreMap E q χ)
      {e : RiemannSurface.Biholomorph E.carrier (F.curveFamily hN b).carrier}
      (he : IsNodalIso _ _ e) {s : Fin (n + 3 * d) → ℂ} {f : (F.curveFamily hN b).carrier → ℂ}
      (hf : IsPolarCoordinate hN (χ ∘ e.toEquiv.symm) s f) {u : κ → ℂ}
      (hu : ∀ j, IsResidue (fun x => coordinate (χ x)) (E.mark (σ j)) (u j)) :
      CurveBundle.Total.mk (C := E) (V := V) u =
        CurveBundle.Total.ofFrame V F hN (b, fun i => s (σ i.1)) :=
    CurveBundle.Total.mk_eq_mk_iff.2 ⟨e, he, (LinearEquiv.eq_symm_apply _).2 <| funext fun i =>
      hχ.markFrame_markDeriv hinf he (fun x => congrArg χ (e.toEquiv.symm_apply_apply x)) hf
        (hu i.1)⟩
  rw [hmk h₀ he₀ hΦ₀ hv₀]
  refine Tendsto.congr' (f₁ := fun a => CurveBundle.Total.ofFrame V F hN
    (p a, fun i => s a (σ i.1))) ?_ (((CurveBundle.Total.continuousOn_ofFrame F hN).continuousAt
      (prod_mem_nhds (((V.isOpen_domain F hN).inter (isOpen_lt F.paramEquiv.continuous.norm
        continuous_const)).mem_nhds ⟨V.zero_mem_domain F hN, by simp⟩) univ_mem)).tendsto.comp
          (hpl.prodMk_nhds (tendsto_pi_nhds.2 fun i => hs (σ i.1))))
  filter_upwards [hwD, hφ, hΦ, hv] with a ha hφa hΦa hva
  obtain ⟨e, he, h⟩ := hψ a ha
  exact (hmk hφa he (h ▸ hΦa) hva).symm

end FixedMaps.StableMap.IsFibreMap

end GromovWitten
