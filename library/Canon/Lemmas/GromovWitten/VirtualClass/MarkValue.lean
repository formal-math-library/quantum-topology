/-
The values of regular differentials at the marks of converging curves.
-/
import Canon.Lemmas.GromovWitten.BranchMap.FormContinuity
import Canon.Lemmas.GromovWitten.CurveBundle.VectorLimit
import Canon.Lemmas.GromovWitten.VirtualClass.ResidueLimit

/-!
# Values of differentials at marks

A regular differential has a value on every tangent vector at a mark.  Isomorphisms of curves keep
it, and on converging curves it converges with the differential and the vector.

## Main results

* `GromovWitten.mul_coefficient_regularMap`: isomorphisms keep the value.
* `GromovWitten.tendsto_mul_coefficient`: the value converges.
-/

open Filter Set Topology Metric RiemannSurface StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- The value of a differential on a tangent vector, in any coordinate. -/
theorem curveDeriv_mul_coefficient {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {ψ : OpenPartialHomeomorph X ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {x : X} (hx : x ∈ ψ.source)
    (θ : atlas ℂ X → ℂ → ℂ) (v : ℂ) :
    curveDeriv ψ x v * coefficient ψ x θ = v * coefficient (chartAt ℂ x) x θ := by
  have hχ : chartAt ℂ x ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := IsManifold.chart_mem_maximalAtlas x
  have hx' := mem_chart_source ℂ x
  have h1 := curveDeriv_eq_deriv
    ((contMDiffAt_of_mem_maximalAtlas hψ hx).mdifferentiableAt (n := ω) (by simp))
  have h2 := (curveDeriv ψ x).map_smul v (1 : ℂ)
  rw [smul_eq_mul, mul_one] at h2
  have h3 := coefficient_eq_mul_deriv hχ hψ hx' hx θ
  rw [h2, h1, h3, smul_eq_mul]
  ring

variable {g n : ℕ} {C D : StableNodalCurve g n} {i : Fin n}

/-- **Isomorphisms keep the values** of regular differentials on tangent vectors at a mark. -/
theorem mul_coefficient_regularMap {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    (v : ℂ) (θ : regularOneForms C.node) :
    markDeriv i e v * coefficient (chartAt ℂ (D.mark i)) (D.mark i)
        (regularMap e he θ : atlas ℂ D.carrier → ℂ → ℂ) =
      v * coefficient (chartAt ℂ (C.mark i)) (C.mark i) (θ : atlas ℂ C.carrier → ℂ → ℂ) := by
  have hψ : chartAt ℂ (D.mark i) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.carrier :=
    IsManifold.chart_mem_maximalAtlas _
  have hx := mem_chart_source ℂ (D.mark i)
  have hm : e.toEquiv.symm (D.mark i) = C.mark i := e.toEquiv.symm_apply_eq.2 (he.2 i)
  have h1 := coefficient_regularMap he θ hψ hx (mark_notMem_branchSet D i)
  have h2 : curveDeriv (comapCoordinate e (chartAt ℂ (D.mark i))) (C.mark i) v =
      curveDeriv (chartAt ℂ (D.mark i)) (D.mark i) (markDeriv i e v) := by
    have h3 := (contMDiffAt_of_mem_maximalAtlas hψ hx).mdifferentiableAt (n := ω) (by simp)
    rw [he.2 i] at h3 ⊢
    exact curveDeriv_comp_at h3 (e.mdifferentiable_toFun _) v
  rw [← curveDeriv_mul_coefficient hψ hx, h1, hm, ← h2]
  exact curveDeriv_mul_coefficient (comapCoordinate_mem e hψ) (he.2 i ▸ hx) _ v

/-- The value of a differential at a mark of a curve of a model family, in the coordinate of the
disc round the mark. -/
private theorem markFrame_mul_coefficient {F : CoverDiscs C} (hN : ∃ f P r, F.Normalises f P r)
    (a : Fin F.paramDim → ℂ) (v : ℂ) (θ : atlas ℂ (F.curveFamily hN a).carrier → ℂ → ℂ) :
    markFrame F hN i a v * coefficient (discCoord F hN a i) ((F.curveFamily hN a).mark i) θ =
      v * coefficient (chartAt ℂ ((F.curveFamily hN a).mark i))
        ((F.curveFamily hN a).mark i) θ := by
  have h0 := mark_mem_discCoord hN a i
  rw [← curveDeriv_mul_coefficient (discCoord_mem_maximalAtlas hN a i) h0.1,
    markFrame_eq_curveDeriv]
  have h1 : familyCoord F hN i a =ᶠ[𝓝 ((F.curveFamily hN a).mark i)]
      (· - (F.familyParam a).2.2 i) ∘ discCoord F hN a i := by
    have hw := Param.norm_mark_lt (F.norm_familyParam_lt a) i
    have h2 := eventually_discPoint (F.norm_familyParam_lt a) (i := i) (hw.trans (by norm_num))
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))
    rw [discPoint_mark] at h2
    filter_upwards [h2] with P hP
    obtain ⟨ζ, hζ, rfl⟩ := hP
    have hζ2 : ‖ζ‖ ≤ 2 := (mem_ball_zero_iff.1 hζ).le.trans (by norm_num)
    have h3 := (discCoord F hN a i).right_inv (mem_target_discCoord hN a i hζ2)
    rw [discCoord_symm_apply a i hζ2] at h3
    exact congrArg (· - (F.familyParam a).2.2 i) ((markCoord_discPoint _ hζ2).trans h3.symm)
  have h2 := (contMDiffAt_of_mem_maximalAtlas (discCoord_mem_maximalAtlas hN a i)
    h0.1).mdifferentiableAt (n := ω) (by simp)
  have h3 := curveDeriv_comp_at (f' := (· - (F.familyParam a).2.2 i)) ((differentiable_id.sub_const
    ((F.familyParam a).2.2 i)).differentiableAt.mdifferentiableAt) h2 v
  rw [curveDeriv, h1.mfderiv_eq]
  refine congrArg (· * _) (h3.trans ?_)
  rw [curveDeriv, mfderiv_eq_fderiv, fderiv_sub_const, fderiv_fun_id]
  rfl

/-- The values at a mark, in the coordinates of the discs, are continuous. -/
private theorem continuousOn_coefficient_mark {F : CoverDiscs C} (hN : ∃ f P r, F.Normalises f P r)
    (i : Fin n) (y : Fin g → ℂ) : ContinuousOn (fun a => coefficient (discCoord F hN a i)
      ((F.curveFamily hN a).mark i) ((hodgeFrame F hN a).symm y :
        atlas ℂ (F.curveFamily hN a).carrier → ℂ → ℂ)) (frameDomain F hN) := by
  refine (continuousOn_iteratedDeriv_of_sphere (by norm_num : (7 / 4 : ℝ) < 2)
    (U := frameDomain F hN) (t := fun a ζ => coefficient (discCoord F hN a i)
      ((discCoord F hN a i).symm ζ) ((hodgeFrame F hN a).symm y :
        atlas ℂ (F.curveFamily hN a).carrier → ℂ → ℂ))
    (w := fun a => (F.familyParam a).2.2 i) (fun a _ ζ hζ => ?_)
    ((continuousOn_coefficient_hodgeFrame i y).mono (prod_mono_right fun ζ hζ => ?_)) ?_
    (fun a _ => ?_) 0).congr fun a _ => ?_
  · have hθ := Subtype.prop ((hodgeFrame F hN a).symm y)
    have hζ2 := (mem_ball_zero_iff.1 hζ).le
    have ht := mem_target_discCoord hN a i hζ2
    have := analyticAt_coefficient (fun e e' => (hθ.1 e e').2.2)
      (discCoord_mem_maximalAtlas hN a i) ((discCoord F hN a i).map_target ht)
      (analyticAt_of_mem_regularOneForms hθ ⟨chartAt ℂ _, chart_mem_atlas ℂ _⟩
        (mem_chart_target ℂ _) fun k => by
          change _ ≠ (chartAt ℂ _).symm (chartAt ℂ _ _) ∧ _ ≠ (chartAt ℂ _).symm (chartAt ℂ _ _)
          rw [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)]
          exact node_ne_discCoord_symm hN a i hζ2 k)
    rw [(discCoord F hN a i).right_inv ht] at this
    exact this.differentiableAt.differentiableWithinAt
  · rw [mem_sphere_zero_iff_norm] at hζ
    constructor <;> rw [hζ] <;> norm_num
  · refine ContinuousOn.congr (f := fun a => (F.paramEquiv a).2.2 i)
      (Continuous.continuousOn (by fun_prop)) fun a ha => ?_
    rw [F.familyParam_eq ha.1]
  · exact mem_ball_zero_iff.2 ((Param.norm_mark_lt (F.norm_familyParam_lt a) i).trans (by norm_num))
  · beta_reduce
    rw [iteratedDeriv_zero, discCoord_symm_mark]

/-- **The values at a mark converge**: those of converging regular differentials on converging
tangent vectors. -/
theorem tendsto_mul_coefficient {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier}
    (H : IsNearLimit C D h) {v : ℕ → ℂ} {v₀ : ℂ}
    (hv : (tangentBundle i).TendsToVector h (fun k => v k) v₀)
    {θ : ∀ k, regularOneForms (D k).node} {θ₀ : regularOneForms C.node}
    (hθ : (hodgeBundle g n).TendsToVector h θ θ₀) :
    Tendsto (fun k => v k * coefficient (chartAt ℂ ((D k).mark i)) ((D k).mark i)
        (θ k : atlas ℂ (D k).carrier → ℂ → ℂ)) atTop
      (𝓝 (v₀ * coefficient (chartAt ℂ (C.mark i)) (C.mark i)
        (θ₀ : atlas ℂ C.carrier → ℂ → ℂ))) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨χ, E, F, hN, a, p, h', e, γ, hχ, rfl, H', he, hγ, hl, -⟩ := (H.comp hnψ).exists_model
  have h1 := tendsto_pi_nhds.1 (hv E F hN 0 ((tangentBundle i).zero_mem_domain F hN) p h' H' _
    (hnψ.comp hχ) e he γ hγ hl) ()
  have h2 := hθ E F hN 0 zero_mem_frameDomain p h' H' _ (hnψ.comp hχ) e he γ hγ hl
  let M (a) : (Fin g → ℂ) →ₗ[ℂ] ℂ :=
    coefficient (discCoord F hN a i) ((F.curveFamily hN a).mark i) ∘ₗ
      Submodule.subtype _ ∘ₗ (hodgeFrame F hN a).symm.toLinearMap
  have h3 (y) : Tendsto (fun k => M (p k) y) atTop (𝓝 (M 0 y)) :=
    ((continuousOn_coefficient_mark hN i y).continuousAt
      (isOpen_frameDomain.mem_nhds zero_mem_frameDomain)).tendsto.comp H'.tendsto
  have h4 : Tendsto (fun k => M (p k) (hodgeFrame F hN (p k) (regularMap (e k) (he k)
      (θ (ns (ψ (χ k))))))) atTop (𝓝 (M 0 (hodgeFrame F hN 0 (regularMap γ hγ θ₀)))) := by
    classical
    rw [(M 0).pi_apply_eq_sum_univ]
    exact (tendsto_finsetSum _ fun l _ => (tendsto_pi_nhds.1 h2 l).smul (h3 _)).congr fun k =>
      ((M (p k)).pi_apply_eq_sum_univ _).symm
  have h5 {E' : StableNodalCurve g n} {b : Fin F.paramDim → ℂ}
      {e : Biholomorph E'.carrier (F.curveFamily hN b).carrier} (he : IsNodalIso _ _ e) (v : ℂ)
      (θ : regularOneForms E'.node) : markFrame F hN i b (markDeriv i e v) *
        M b (hodgeFrame F hN b (regularMap e he θ)) =
          v * coefficient (chartAt ℂ (E'.mark i)) (E'.mark i) (θ : atlas ℂ E'.carrier → ℂ → ℂ) := by
    rw [← mul_coefficient_regularMap he, ← markFrame_mul_coefficient hN]
    exact congrArg (fun η : regularOneForms _ => _ * coefficient _ _ η.1)
      ((hodgeFrame F hN b).symm_apply_apply _)
  exact ⟨fun k => ψ (χ k), h5 hγ v₀ θ₀ ▸ (h1.mul h4).congr fun k => h5 (he k) _ _⟩

end GromovWitten
