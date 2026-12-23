/-
Extension of gauge transformations in open subsets of connected manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceTwist
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.OuterExtension
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Extending gauge transformations in an open set

A function to the unit quaternions is defined near a small hole in an open subset of a connected
manifold.  If a point of the manifold is missing in the open subset, the function extends to the
complement of the hole: its degree is carried to this point.

## Main result

* `FurtherProofs.InstantonKnot.hasOuterExtension_opens`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Metric Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The cone about the vector `v` with the apex `a`, as a tube which goes to `a`. -/
private theorem exists_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E) {v : E}
    (hv : v ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Submodule ℝ E) (j : OpenPartialHomeomorph E (ℝ × F)), j.target = univ ∧
      (∀ p, j.symm p = a + Real.exp (-p.1) • (v + δ • (p.2 : E))) ∧
      ContDiffOn ℝ ∞ j j.source ∧ a ∉ j.source ∧ a + v ∈ j.source ∧ j (a + v) = 0 := by
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  let P : E →L[ℝ] f.ker :=
    (ContinuousLinearMap.id ℝ E - f.smulRight v).codRestrict f.ker fun u => by simp [hf]
  have hP (u : E) : (P u : E) = u - f u • v := rfl
  have hfw (w : f.ker) : f w = 0 := w.2
  have hs : ContDiffOn ℝ ∞ (fun u => (-Real.log (f (u - a)), (δ * f (u - a))⁻¹ • P (u - a)))
      {u | 0 < f (u - a)} := by
    have h1 : ContDiffOn ℝ ∞ (fun u => f (u - a)) {u | 0 < f (u - a)} :=
      (f.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
    refine (h1.log fun u hu => ne_of_gt hu).neg.prodMk (((contDiffOn_const.mul h1).inv fun u hu =>
      (mul_pos hδ hu).ne').smul (P.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)
  refine ⟨f.ker,
    { toFun := fun u => (-Real.log (f (u - a)), (δ * f (u - a))⁻¹ • P (u - a))
      invFun := fun p => a + Real.exp (-p.1) • (v + δ • (p.2 : E))
      source := {u | 0 < f (u - a)}
      target := univ
      map_source' := fun _ _ => trivial
      map_target' := fun p _ => by simp [hf, hfw, Real.exp_pos]
      left_inv' := fun u (hu : 0 < f (u - a)) => by
        simp only [neg_neg, Real.exp_log hu, Submodule.coe_smul, hP, smul_smul, smul_add]
        rw [show f (u - a) * (δ * (δ * f (u - a))⁻¹) = 1 by field_simp, one_smul]
        abel
      right_inv' := fun p _ => by
        have h1 : f (Real.exp (-p.1) • (v + δ • (p.2 : E))) = Real.exp (-p.1) := by simp [hf, hfw]
        refine Prod.ext ?_ (Subtype.ext ?_)
        · simp only [add_sub_cancel_left, h1, Real.log_exp, neg_neg]
        · simp only [add_sub_cancel_left, h1, Submodule.coe_smul, hP]
          rw [← smul_sub, add_sub_cancel_left, smul_smul, smul_smul, mul_assoc,
            show (δ * Real.exp (-p.1))⁻¹ * (Real.exp (-p.1) * δ) = 1 by field_simp, one_smul]
      open_source := isOpen_lt continuous_const (by fun_prop)
      open_target := isOpen_univ
      continuousOn_toFun := hs.continuousOn
      continuousOn_invFun := by fun_prop }, rfl, fun _ => rfl, hs, ?_, ?_, ?_⟩
  · simp
  · simp [hf]
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [hf]
    · simp [hP, hf]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Functions extend in an open set if they do so in a larger one. -/
private theorem hasOuterExtension_of_le {U V : Opens M} (h : U ≤ V) {x : U}
    (hx : PropertyP.HasOuterExtension I (1 : TrivialGroup V → ℍ[ℝ]) (Opens.inclusion h x)) :
    PropertyP.HasOuterExtension I (1 : TrivialGroup U → ℍ[ℝ]) x := by
  intro N hN
  have ho : Topology.IsOpenEmbedding (Opens.inclusion h) := Opens.isOpenEmbedding_of_le h
  obtain ⟨B, hB, hBN, hv⟩ := hx _ (ho.image_mem_nhds.2 hN)
  refine ⟨Opens.inclusion h ⁻¹' B, ho.continuous.continuousAt.preimage_mem_nhds hB,
    fun y hy => ho.injective.mem_set_image.1 (hBN hy), fun K hK v hvK => ?_⟩
  let w : M → ℍ[ℝ] := Function.extend Subtype.val v 1
  have hw (y : U) : w y = v y := Subtype.val_injective.extend_apply _ _ _
  have hws (y : U) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : V => w z) (Opens.inclusion h y) ↔
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v y := by
    refine contMDiffAt_subtype_iff.trans ((contMDiffAt_subtype_iff (x := y)).symm.trans ?_)
    simp only [hw]
  obtain ⟨f, c, hc, -, hf, hfv⟩ := hv (Opens.inclusion h '' K) (image_subset_iff.2 hK)
    (fun z => w z) (by
      rintro _ ⟨⟨y, hy, rfl⟩, hyK⟩
      obtain ⟨h1, h2⟩ := hvK y ⟨hy, fun h => hyK (mem_image_of_mem _ h)⟩
      exact ⟨(hws y).2 h1, (congrArg norm (hw y)).trans h2⟩)
  refine ⟨f ∘ Opens.inclusion h, c, hc, isTwisted_trivialGroup _, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := hf (Opens.inclusion h y) fun g => by
      rw [smul_trivialGroup, ho.injective.mem_set_image]
      exact smul_trivialGroup (1 : TrivialGroup U) y ▸ hy 1
    exact ⟨h1.comp y (contMDiff_inclusion h y), h2⟩
  · exact (hfv _ ⟨hy.1, fun h => hy.2 (ho.injective.mem_set_image.1 h)⟩).trans
      (congrArg (· * c) (hw y))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]

/-- The complement of a point. -/
private def punctured (z : M) : Opens M := ⟨{z}ᶜ, isOpen_compl_singleton⟩

/-- Functions extend from small holes near the missing point. -/
private theorem eventually_hasOuterExtension (z : M) : ∀ᶠ x in 𝓝 z, ∀ hx : x ∈ punctured z,
    PropertyP.HasOuterExtension I (1 : TrivialGroup (punctured z) → ℍ[ℝ])
      (⟨x, hx⟩ : punctured z) := by
  let φ := (chartAt H z).transHomeomorph I.toHomeomorph
  have hz : z ∈ φ.source := mem_chart_source H z
  have hφ : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source := contMDiffOn_extChartAt
  have hφ' : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm φ.target :=
    (contMDiffOn_extChartAt_symm z).mono fun y hy => by
      rw [extChartAt_target, I.range_eq_univ, inter_univ]
      exact hy
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (φ.open_target.mem_nhds (φ.map_source hz))
  filter_upwards [φ.open_source.mem_nhds hz, (φ.continuousAt hz).preimage_mem_nhds
    (ball_mem_nhds _ (by positivity : 0 < R / 6))] with x hxs hxR hx
  set a := φ z
  have hv : φ x - a ≠ 0 := fun h => hx (φ.injOn hxs hz (sub_eq_zero.1 h))
  obtain ⟨F, j, hjt, hj, hjs, haj, hxj, hj0⟩ := exists_cone a hv (by positivity : 0 < R / 6)
  rw [add_sub_cancel] at hxj hj0
  have hV : Nonempty (punctured z) := ⟨⟨x, hx⟩⟩
  let c := (punctured z).openPartialHomeomorphSubtypeCoe hV
  let J := c.trans (φ.trans j)
  -- the points of the cone
  have hcone (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 3) (w : F) (hw : ‖w‖ ≤ 1) :
      a + s • (φ x - a + (R / 6) • (w : E)) ∈ φ.target := by
    refine hball ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs]
    have h1 : ‖φ x - a‖ < R / 6 := mem_ball_iff_norm.1 hxR
    have h2 : ‖φ x - a + (R / 6) • (w : E)‖ < R / 3 := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h3 : R / 6 * ‖(w : E)‖ ≤ R / 6 := mul_le_of_le_one_right (by positivity) hw
      linarith
    nlinarith [norm_nonneg (φ x - a + (R / 6) • (w : E))]
  have hmem (p : ℝ × F) (hp : j.symm p ∈ φ.target) : φ.symm (j.symm p) ∈ punctured z := fun h => by
    have h1 : j.symm p = a := by rw [← φ.right_inv hp, show φ.symm (j.symm p) = z from h]
    exact haj (h1 ▸ j.map_target (hjt ▸ mem_univ p))
  have hct : c.target = punctured z := Opens.openPartialHomeomorphSubtypeCoe_target _ hV
  have hJt (p : ℝ × F) (hp : j.symm p ∈ φ.target) : p ∈ J.target :=
    ⟨⟨hjt ▸ mem_univ p, hp⟩, (Set.ext_iff.1 hct _).2 (hmem p hp)⟩
  have hJ (p : ℝ × F) (hp : j.symm p ∈ φ.target) : (J.symm p : M) = φ.symm (j.symm p) :=
    c.right_inv ((Set.ext_iff.1 hct _).2 (hmem p hp))
  have hj3 (p : ℝ × F) (hp : -1 ≤ p.1) (hp' : ‖p.2‖ ≤ 1) : j.symm p ∈ φ.target := by
    rw [hj]
    refine hcone _ (Real.exp_pos _).le ?_ _ hp'
    exact (Real.exp_le_exp.2 (neg_le.1 hp)).trans Real.exp_one_lt_three.le
  have h : PropertyP.IsTube I (TrivialGroup (punctured z)) J :=
    { contMDiffOn := fun y hy => by
        have h1 : ContMDiffAt I 𝓘(ℝ, ℝ × F) ∞ (fun y : M => j (φ y)) y :=
          (hjs.contDiffAt (j.open_source.mem_nhds hy.2.2)).contMDiffAt.comp (y : M)
            (hφ.contMDiffAt (φ.open_source.mem_nhds hy.2.1))
        exact (contMDiffAt_subtype_iff.2 h1).contMDiffWithinAt
      contMDiffOn_symm := fun p hp => by
        refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_ |>.contMDiffWithinAt
        have h1 : ContDiff ℝ ∞ j.symm := by
          rw [funext hj]
          exact contDiff_const.add ((Real.contDiff_exp.comp contDiff_fst.neg).smul
            (contDiff_const.add (contDiff_const.smul (F.subtypeL.contDiff.comp contDiff_snd))))
        refine ((hφ'.contMDiffAt (φ.open_target.mem_nhds hp.1.2)).comp p
          h1.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [(φ.open_target.preimage h1.continuous).mem_nhds hp.1.2] with q hq
        exact hJ q hq
      subset_target := fun p hp => hJt p (hj3 p hp.1.le hp.2.le)
      isClosed := fun r hr hr1 => by
        have h1 : IsCompact (φ.symm '' ((fun q : ℝ × F =>
            a + q.1 • (φ x - a + (R / 6) • (q.2 : E))) ''
              (Icc 0 (Real.exp r) ×ˢ closedBall 0 r))) := by
          refine ((isCompact_Icc.prod (isCompact_closedBall 0 r)).image
            (by fun_prop)).image_of_continuousOn (φ.continuousOn_symm.mono ?_)
          rintro _ ⟨q, hq, rfl⟩
          exact hcone _ hq.1.1 (hq.1.2.trans ((Real.exp_le_exp.2 hr1.le).trans
            Real.exp_one_lt_three.le)) _ ((mem_closedBall_zero_iff.1 hq.2).trans hr1.le)
        convert h1.isClosed.preimage (continuous_subtype_val (p := (· ∈ punctured z))) using 1
        ext y
        refine ⟨?_, ?_⟩
        · rintro ⟨p, hp, rfl⟩
          refine ⟨j.symm p, ⟨(Real.exp (-p.1), p.2), ⟨⟨(Real.exp_pos _).le, Real.exp_le_exp.2
            (neg_le.1 hp.1)⟩, mem_closedBall_zero_iff.2 hp.2⟩, (hj p).symm⟩, (hJ p ?_).symm⟩
          exact hj3 p (by linarith [hp.1]) (hp.2.trans hr1.le)
        · rintro ⟨_, ⟨q, hq, rfl⟩, hqy⟩
          have hq0 : 0 < q.1 := by
            refine hq.1.1.lt_of_ne fun h => y.2 ?_
            have h2 := hqy
            simp only [← h, zero_smul, add_zero] at h2
            exact h2.symm.trans (φ.left_inv hz)
          have h2 : j.symm (-Real.log q.1, q.2) = a + q.1 • (φ x - a + (R / 6) • (q.2 : E)) := by
            rw [hj, neg_neg, Real.exp_log hq0]
          have h3 : -r ≤ -Real.log q.1 := neg_le_neg ((Real.log_le_iff_le_exp hq0).2 hq.1.2)
          have h4 := mem_closedBall_zero_iff.1 hq.2
          refine ⟨(-Real.log q.1, q.2), ⟨h3, h4⟩, Subtype.ext ?_⟩
          exact (hJ (-Real.log q.1, q.2) (hj3 _ (by linarith) (h4.trans hr1.le))).trans
            ((congrArg φ.symm h2).trans hqy)
      eq_one_of_smul_mem := fun g _ _ _ => Subsingleton.elim g 1 }
  have h1 := h.hasOuterExtension (isTwist_trivialGroup fun (_ : Empty) y => (0 : TangentSpace I y))
  have h2 : J.symm (J ⟨x, hx⟩) = ⟨x, hx⟩ := J.left_inv ⟨mem_univ _, hxs, hxj⟩
  rwa [← h2, show J ⟨x, hx⟩ = 0 from hj0]

/-- **Functions extend from small holes** in an open subset of a connected manifold in which a point
is missing. -/
theorem hasOuterExtension_opens [PreconnectedSpace M] {U : Opens M} (hU : U ≠ ⊤) (x : U) :
    PropertyP.HasOuterExtension I (1 : TrivialGroup U → ℍ[ℝ]) x := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ U := by
    by_contra! h
    exact hU (eq_top_iff.2 fun y _ => h y)
  have hUz : U ≤ punctured z := fun y hy h => hz (h ▸ hy)
  have h1 := PropertyP.isClopen_hasOuterExtension (I := I)
    (isTwist_trivialGroup fun (_ : Empty) (y : punctured z) => (0 : TangentSpace I y))
  set S : Set (punctured z) :=
    {y | PropertyP.HasOuterExtension I (1 : TrivialGroup (punctured z) → ℍ[ℝ]) y}
  have ho : IsOpenMap (Subtype.val : punctured z → M) := (punctured z).2.isOpenMap_subtype_val
  have h2 : IsClopen {y : M | ∀ hy : y ∈ punctured z, (⟨y, hy⟩ : punctured z) ∈ S} := by
    refine ⟨⟨?_⟩, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    · convert ho _ h1.compl.isOpen using 1
      ext y
      simp
    · by_cases hyz : y ∈ punctured z
      · filter_upwards [(ho _ h1.isOpen).mem_nhds (mem_image_of_mem _ (hy hyz))]
        rintro _ ⟨w, hw, rfl⟩ _
        exact hw
      · obtain rfl : y = z := not_not.1 hyz
        exact eventually_hasOuterExtension y
  exact hasOuterExtension_of_le hUz ((h2.eq_univ ⟨z, fun h => (h rfl).elim⟩).symm.subset
    (mem_univ (x : M)) (hUz x.2))

end FurtherProofs.InstantonKnot
