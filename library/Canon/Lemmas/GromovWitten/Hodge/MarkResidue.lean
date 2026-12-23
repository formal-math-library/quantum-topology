/-
Residues at the marks of differentials on converging curves.
-/
import Canon.Lemmas.GromovWitten.BranchMap.MarkPowerSum
import Canon.Lemmas.GromovWitten.Functions.PairingLimits
import Canon.Lemmas.GromovWitten.Hodge.Frame
import Canon.Lemmas.GromovWitten.Hodge.Join
import Canon.Lemmas.GromovWitten.Tangent.MarkConvergence

/-!
# Residues at the marks

The discs at the marks are coordinate discs of all curves of a model family.  When curves of the
family converge and differentials on them with simple poles at the marks converge off the special
points, then their residues at the marks converge, as integrals round the marks.

## Main results

* `GromovWitten.IsModelLimit.isCoordinateLimit_discCoord`: the coordinates at the marks follow each
  other.
* `RiemannSurface.circleIntegral_coefficient`: the residue as an integral.
* `GromovWitten.IsModelLimit.tendsto_residue`: residues converge.
-/

open Filter Set Topology Metric StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*}
  [Finite κ] {node : κ → X × X} {φ : OpenPartialHomeomorph X ℂ}

/-- **The residue of a regular differential** as an integral round the only pole of a disc. -/
theorem circleIntegral_coefficient {θ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ regularOneForms node)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {c w r : ℂ} {ρ : ℝ}
    (hsub : closedBall c ρ ⊆ φ.target) (hw : w ∈ ball c ρ)
    (hfree : ∀ ζ ∈ closedBall c ρ, ζ ≠ w → φ.symm ζ ∉ branches node)
    (hr : HasSimpleResidue θ (φ.symm w) r) :
    ∮ ζ in C(c, ρ), coefficient φ (φ.symm ζ) θ = 2 * Real.pi * Complex.I * r := by
  set f : ℂ → ℂ := fun ζ => coefficient φ (φ.symm ζ) θ
  have hwt : w ∈ φ.target := hsub (ball_subset_closedBall hw)
  have hlim := hr.tendsto_coefficient hθ hφ (φ.map_target hwt)
  rw [φ.right_inv hwt] at hlim
  have hd : ∀ ζ ∈ closedBall c ρ, ζ ≠ w → DifferentiableAt ℂ (Function.update
      (fun ζ => (ζ - w) * f ζ) w r) ζ := fun ζ hζ hne =>
    (((differentiableAt_id.sub_const w).mul
      (differentiableAt_coefficient hθ hφ (hsub hζ) (hfree ζ hζ hne)))).congr_of_eventuallyEq <| by
        filter_upwards [isOpen_ne.mem_nhds hne] with v hv
        exact Function.update_of_ne hv _ _
  have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (countable_singleton w) hw (f := Function.update (fun ζ => (ζ - w) * f ζ) w r)
    (fun ζ hζ => ?_) fun ζ hζ => hd ζ (ball_subset_closedBall hζ.1) hζ.2
  · rw [Function.update_self, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Complex.two_pi_I_ne_zero] at h
    rw [← h]
    refine circleIntegral.integral_congr (dist_nonneg.trans hw.le) fun ζ hζ => ?_
    have hne : ζ ≠ w := fun he => (mem_ball.1 hw).ne (he ▸ hζ)
    rw [Function.update_of_ne hne, smul_eq_mul, inv_mul_cancel_left₀ (sub_ne_zero.2 hne)]
  · by_cases he : ζ = w
    · subst he
      exact (continuousAt_update_same.2 hlim).continuousWithinAt
    · exact (hd ζ hζ he).continuousAt.continuousWithinAt

end RiemannSurface

namespace GromovWitten

open RiemannSurface

variable {g n : ℕ}

section Mark

variable {C : StableNodalCurve g n} {F : CoverDiscs C}
  {hN : ∃ f P r, F.Normalises f P r} {a : Fin F.paramDim → ℂ} {p : ℕ → Fin F.paramDim → ℂ}
  {h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}

/-- The places of the marks in their discs converge. -/
theorem IsModelLimit.tendsto_mark (H : IsModelLimit F hN a p h) (ha : ‖F.paramEquiv a‖ < 1 / 8)
    (i : Fin n) : Tendsto (fun k => (F.familyParam (p k)).2.2 i) atTop
      (𝓝 ((F.familyParam a).2.2 i)) := by
  have hopen : IsOpen {a : Fin F.paramDim → ℂ | ‖F.paramEquiv a‖ < 1 / 8} :=
    isOpen_lt F.paramEquiv.continuous.norm continuous_const
  rw [F.familyParam_eq ha]
  refine (((show Continuous fun b => (F.paramEquiv b).2.2 i by fun_prop).tendsto a).comp
    H.tendsto).congr' ?_
  filter_upwards [H.tendsto.eventually (hopen.mem_nhds ha)] with k hk
  rw [F.familyParam_eq hk]
  rfl

variable (hN a) in
/-- The points of the disc at a mark. -/
theorem discCoord_symm_eq (i : Fin n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) : (discCoord F hN a i).symm ζ =
    discPoint F (F.familyParam a) (F.norm_familyParam_lt a) i ζ := by
  rw [discPoint_eq _ hζ]
  exact F.corePatch_apply _ _ (symm_mem_core hζ)

/-- The maps of converging curves are translations in the coordinates at the marks. -/
theorem IsModelLimit.apply_discCoord_symm (H : IsModelLimit F hN a p h) : ∀ᶠ k in atTop, ∀ i,
    ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 4 → h k ((discCoord F hN a i).symm ζ) = (discCoord F hN (p k) i).symm
      (ζ + ((F.familyParam (p k)).2.2 i - (F.familyParam a).2.2 i)) := by
  filter_upwards [H.apply_mark] with k hk i ζ hζ
  have h1 := Param.norm_mark_lt (F.norm_familyParam_lt (p k)) i
  have h2 := Param.norm_mark_lt (F.norm_familyParam_lt a) i
  have h3 := norm_sub_le ((F.familyParam (p k)).2.2 i) ((F.familyParam a).2.2 i)
  rw [discCoord_symm_eq hN a i (hζ.trans (by norm_num)), discCoord_symm_eq hN (p k) i
    ((norm_add_le _ _).trans (by linarith))]
  exact hk i ζ hζ

/-- **The coordinates at the marks follow each other** on converging curves. -/
theorem IsModelLimit.isCoordinateLimit_discCoord (H : IsModelLimit F hN a p h)
    (ha : ‖F.paramEquiv a‖ < 1 / 8) (i : Fin n) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ‖c‖ + r ≤ 1 / 4) :
    IsCoordinateLimit atTop h (discCoord F hN a i) c r fun k => discCoord F hN (p k) i := by
  have hδ : ∀ ε > 0, ∀ᶠ k in atTop,
      ‖(F.familyParam (p k)).2.2 i - (F.familyParam a).2.2 i‖ < ε := fun ε hε => by
    filter_upwards [Metric.tendsto_nhds.1 (H.tendsto_mark ha i) ε hε] with k hk
    rwa [← dist_eq_norm]
  have hball : ∀ w ∈ closedBall c r, ‖w‖ ≤ 1 / 4 := fun w hw => by
    have := mem_closedBall.1 hw
    rw [dist_eq_norm] at this
    linarith [norm_sub_norm_le w c]
  refine ⟨discCoord_mem_maximalAtlas hN a i, hr, fun w hw => mem_target_discCoord hN a i
    ((hball w hw).trans (by norm_num)), ?_, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  · filter_upwards [H.apply_discCoord_symm, hδ (r / 2) (by linarith)] with k hk hs
    set δ := (F.familyParam (p k)).2.2 i - (F.familyParam a).2.2 i
    refine ⟨discCoord_mem_maximalAtlas hN (p k) i, fun w hw => ?_, fun w hw => ?_, ?_⟩
    · have hw' := hball w (ball_subset_closedBall hw)
      beta_reduce
      rw [hk i w hw']
      exact (discCoord F hN (p k) i).map_target (mem_target_discCoord hN (p k) i
        ((norm_add_le _ _).trans (by linarith [norm_nonneg c])))
    · exact mem_target_discCoord hN (p k) i ((hball w (ball_subset_closedBall
        (ball_subset_ball (by linarith) hw))).trans (by norm_num))
    · rintro _ ⟨v, hv, rfl⟩
      have hv' : v - δ ∈ ball c r := by
        rw [mem_ball, dist_eq_norm] at hv ⊢
        rw [sub_right_comm]
        linarith [norm_sub_le (v - c) δ]
      exact ⟨_, ⟨_, hv', rfl⟩, by
        rw [hk i _ (hball _ (ball_subset_closedBall hv')), sub_add_cancel]⟩
  · filter_upwards [H.apply_discCoord_symm, hδ ε hε, hδ 1 one_pos] with k hk hs hs1 w hw
    have hw' := hball w (ball_subset_closedBall hw)
    rw [hk i w hw', (discCoord F hN (p k) i).right_inv (mem_target_discCoord hN (p k) i
      ((norm_add_le _ _).trans (by linarith))), dist_comm, dist_eq_norm, id, add_sub_cancel_left]
    exact hs

/-- In the disc at a mark there is no other special point. -/
theorem discCoord_symm_notMem_special (i : Fin n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 4)
    (hne : ζ ≠ (F.familyParam a).2.2 i) :
    (discCoord F hN a i).symm ζ ∉ range (specialPoint (F.curveFamily hN a)) := by
  have h1 := Param.norm_mark_lt (F.norm_familyParam_lt a) i
  have h2 := familyPatch_notMem_special (hN := hN) (i := i) (a := a)
    ((norm_sub_le ζ _).trans_lt (by linarith)) (sub_ne_zero.2 hne)
  rwa [familyPatch, add_sub_cancel, ← discCoord_symm_eq hN a i (hζ.trans (by norm_num)),
    ← range_specialPoint] at h2

end Mark

variable {C : StableNodalCurve g (n + 2)} {F : CoverDiscs C}
  {hN : ∃ f P r, F.Normalises f P r} {a : Fin F.paramDim → ℂ} {p : ℕ → Fin F.paramDim → ℂ}
  {h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}

/-- **Residues converge**: when differentials with simple poles at the last two marks converge,
their residues there do. -/
theorem IsModelLimit.tendsto_residue (H : IsModelLimit F hN a p h) (ha : ‖F.paramEquiv a‖ < 1 / 8)
    {θ : ∀ k, regularOneForms (joinMarks (F.curveFamily hN (p k))).node}
    {θ₀ : regularOneForms (joinMarks (F.curveFamily hN a)).node}
    (hθ : TendsToForm atTop h (range (specialPoint (joinMarks (F.curveFamily hN a))))
      (fun k => (θ k : atlas ℂ (F.curveFamily hN (p k)).carrier → ℂ → ℂ)) θ₀)
    (i : Fin (n + 2)) {r : ℕ → ℂ} {r₀ : ℂ} (hr : ∀ k, HasSimpleResidue
      (θ k : atlas ℂ (F.curveFamily hN (p k)).carrier → ℂ → ℂ)
        ((F.curveFamily hN (p k)).mark i) (r k))
    (hr₀ : HasSimpleResidue (θ₀ : atlas ℂ (F.curveFamily hN a).carrier → ℂ → ℂ)
      ((F.curveFamily hN a).mark i) r₀) : Tendsto r atTop (𝓝 r₀) := by
  have hmark : ∀ b, ‖(F.familyParam b).2.2 i‖ < 1 / 8 := fun b =>
    Param.norm_mark_lt (F.norm_familyParam_lt b) i
  have hfree : ∀ b, ∀ ζ ∈ closedBall (0 : ℂ) (3 / 16), ζ ≠ (F.familyParam b).2.2 i →
      (discCoord F hN b i).symm ζ ∉ branches (joinMarks (F.curveFamily hN b)).node :=
    fun b ζ hζ hne hb => discCoord_symm_notMem_special (hN := hN) i
      ((mem_closedBall_zero_iff.1 hζ).trans (by norm_num)) hne (by
        rw [← range_specialPoint_joinMarks, range_specialPoint]
        exact Or.inl hb)
  have htgt : ∀ b, closedBall (0 : ℂ) (3 / 16) ⊆ (discCoord F hN b i).target := fun b ζ hζ =>
    mem_target_discCoord hN b i ((mem_closedBall_zero_iff.1 hζ).trans (by norm_num))
  have hint : ∀ b (η : regularOneForms (joinMarks (F.curveFamily hN b)).node) s,
      HasSimpleResidue (η : atlas ℂ (F.curveFamily hN b).carrier → ℂ → ℂ)
        ((F.curveFamily hN b).mark i) s → (2 * Real.pi * Complex.I)⁻¹ *
          ∮ ζ in C(0, 3 / 16), coefficient (discCoord F hN b i) ((discCoord F hN b i).symm ζ)
            (η : atlas ℂ (F.curveFamily hN b).carrier → ℂ → ℂ) = s := fun b η s hs => by
    rw [circleIntegral_coefficient η.2 (discCoord_mem_maximalAtlas hN b i) (htgt b)
      (mem_ball_zero_iff.2 ((hmark b).trans (by norm_num))) (hfree b)
      (by rwa [discCoord_symm_mark]), inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
  have hcont : ∀ b (η : regularOneForms (joinMarks (F.curveFamily hN b)).node), ContinuousOn
      (fun ζ => coefficient (discCoord F hN b i) ((discCoord F hN b i).symm ζ)
        (η : atlas ℂ (F.curveFamily hN b).carrier → ℂ → ℂ)) (sphere 0 (3 / 16)) :=
    fun b η ζ hζ => (differentiableAt_coefficient η.2 (discCoord_mem_maximalAtlas hN b i)
      (htgt b (sphere_subset_closedBall hζ)) (hfree b ζ (sphere_subset_closedBall hζ) fun he => by
        have := hmark b
        rw [← he, mem_sphere_zero_iff_norm.1 hζ] at this
        norm_num at this)).continuousAt.continuousWithinAt
  rw [← hint a θ₀ r₀ hr₀]
  refine ((tendsto_circleIntegral (by norm_num) (fun s hs => ?_) (hcont a θ₀)
    (Eventually.of_forall fun k => hcont (p k) (θ k))).const_mul _).congr fun k =>
      hint (p k) (θ k) (r k) (hr k)
  rw [mem_sphere_zero_iff_norm] at hs
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have hu1 : Tendsto (fun j => (u j).1) atTop atTop := tendsto_fst.comp hu
  have hu2 : Tendsto (fun j => (u j).2) atTop (𝓝 s) := tendsto_snd.comp hu
  have hst : s ∈ (discCoord F hN a i).target := mem_target_discCoord hN a i (by rw [hs]; norm_num)
  refine hθ.comp_tendsto H.isNearLimit.joinMarks.isCurveLimit hu1 ((discCoord F hN a i).symm s)
    ?_ (discCoord F hN a i) (1 / 16) (fun j => discCoord F hN (p (u j).1) i)
    ((discCoord F hN a i).map_target hst) ?_ _ fun V hV => ?_
  · rw [range_specialPoint_joinMarks]
    refine discCoord_symm_notMem_special i (by rw [hs]; norm_num) fun he => ?_
    have := hmark a
    rw [← he, hs] at this
    norm_num at this
  · rw [(discCoord F hN a i).right_inv hst]
    exact (H.isCoordinateLimit_discCoord ha i (by norm_num) (by rw [hs]; norm_num)).comp_tendsto hu1
  · have hv : Tendsto (fun j => (u j).2 - ((F.familyParam (p (u j).1)).2.2 i -
        (F.familyParam a).2.2 i)) atTop (𝓝 s) := by
      simpa using hu2.sub (((H.tendsto_mark ha i).comp hu1).sub_const ((F.familyParam a).2.2 i))
    filter_upwards [hu1.eventually H.apply_discCoord_symm, hv.eventually
      (((discCoord F hN a i).continuousAt_symm hst).preimage_mem_nhds hV),
      hv.norm.eventually (ge_mem_nhds (show ‖s‖ < 1 / 4 by rw [hs]; norm_num))] with j h1 h2 h3
    exact ⟨_, h2, by rw [h1 i _ h3, sub_add_cancel]⟩

end GromovWitten
