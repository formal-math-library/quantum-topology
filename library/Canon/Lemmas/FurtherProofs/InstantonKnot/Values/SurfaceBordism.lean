/-
Cylinders without a tube about a surface, as bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Turned
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.UnitSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.BentIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.SideCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SurfaceTube

/-!
# The cylinder without a tube about a surface

The cylinder over a closed three-manifold with a surface is cut along the boundary of a tube about
the surface.  Outside the tube it is a bordism, whose second incoming end is the cylinder over the
product of the surface with the circle.

## Main results

* `FurtherProofs.InstantonKnot.exists_isCut_tubeNeck`: the cut.
* `FurtherProofs.InstantonKnot.exists_surfaceBordism`: the bordism, with a map to the circle.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function Topology
open Supplements (isOpenEmbedding_collarTube isLocalDiffeomorph_collarTube)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Fibres of a cylinder may be identified anew, so that an isomorphism becomes the identity. -/
theorem exists_bundleTurn {N K : FloerSlice} {c : OpenPartialHomeomorph (ℝ × K.Space) (ℝ × N.Space)}
    (hc : K.frame.cylinder.IsPositive N.frame.cylinder c) {W : ℝ × K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hmul : ∀ x p q, W x (p * q) = W x p * W x q)
    (hW : K.bundle.cylinder.IsCovered N.bundle.cylinder.toMetricBundle c W) :
    ∃ R : ℝ × N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, R x (p * q) = R x p * R x q) ∧
      (∀ p, @Measurable (ℝ × N.Space) ℍ[ℝ] (borel _) (borel _) fun x => (R x).symm p) ∧
        (∀ x ∈ c.source, ∀ p, R (c x) (W x p) = p) ∧ ∀ y ∉ c.target, R y = .refl ℝ ℍ[ℝ] := by
  obtain ⟨F₁, R, h2, h3, h4, h5, -⟩ := QuaternionBundle.exists_agreesAlong hc hmul hW
  refine ⟨R, h3, fun p => ?_, fun x hx p => ?_, h5⟩
  · obtain ⟨w, hw, hw'⟩ := MetricBundle.measurable_of_isCovered (h2.symm contMDiff_id.contMDiffOn) p
    have h6 : w = fun x => (R x).symm p := funext fun x => hw' x trivial
    exact h6 ▸ hw
  · rw [h4 x hx, LinearIsometryEquiv.symm_apply_apply]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [CompactSpace S] [Nonempty S] {N K : FloerSlice} {u : S × ℝ → N.Space} (hu : IsOpenEmbedding u)
  {e : K.Space ≃ₜ S × Circle}

open Join

/-- **A cylinder is cut along the boundary of a tube about a surface.** -/
theorem exists_isCut_tubeNeck
    (hc : K.frame.cylinder.IsPositive N.frame.cylinder (tubeNeck (isOpenEmbedding_collarTube hu) e))
    {W : ℝ × K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hmul : ∀ x p q, W x (p * q) = W x p * W x q)
    (hW : K.bundle.cylinder.IsCovered N.bundle.cylinder.toMetricBundle
      (tubeNeck (isOpenEmbedding_collarTube hu) e) W) {a : ℝ} (ha : 0 < a)
    (ha' : Real.exp (2 * Real.pi) ≤ a) :
    ∃ (R : ℝ × N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (hmul : ∀ x p q, R x (p * q) = R x p * R x q)
      (hR : ∀ p, @Measurable (ℝ × N.Space) ℍ[ℝ] (borel _) (borel _) fun x => (R x).symm p)
      (h : ∀ x, a < |x.1| → R x = .refl ℝ ℍ[ℝ]),
      (LineData.turned ha hmul hR h).toBordism.IsCut (K := fun _ : Unit => K) (K' := noSlice)
        (fun _ => tubeNeck (isOpenEmbedding_collarTube hu) e) (fun k => k.elim)
          (collarTube u '' {q | ‖q.2‖ < 1}) (collarTube u '' {q | ‖q.2‖ ≤ 1})ᶜ := by
  obtain ⟨R, hRmul, hR, hRW, hR0⟩ := exists_bundleTurn hc hmul hW
  have h1 {x : ℝ × N.Space} (hx : x ∈ (tubeNeck (isOpenEmbedding_collarTube hu) e).target) :
      |x.1| < a := by
    obtain ⟨p, hp, rfl⟩ := target_tubeNeck_subset _ _ hx
    exact (Complex.abs_im_le_norm p.2).trans_lt (hp.2.trans_le ha')
  have h2 (x : ℝ × N.Space) (hx : a < |x.1|) : R x = .refl ℝ ℍ[ℝ] := hR0 x fun h => hx.not_gt (h1 h)
  have hc' : K.frame.cylinder.IsPositive N.lineFrame
      (tubeNeck (isOpenEmbedding_collarTube hu) e) := by
    simpa using hc.trans N.isPositive_lineFrame
  have h3 {x : ℝ × N.Space} (hx : a < |x.1|) : x ∈ (collarTube u '' {q | ‖q.2‖ ≤ 1})ᶜ := by
    rintro ⟨q, hq, rfl⟩
    have h3 : |q.2.im| ≤ 1 := (Complex.abs_im_le_norm q.2).trans hq
    exact (h3.trans ((Real.one_le_exp Real.two_pi_pos.le).trans ha')).not_gt hx
  have h4 (i) {x : ℝ × N.Space} (hx : x ∈ (LineData.turned ha hRmul hR h2).toBordism.target i) :
      a < |x.1| := by
    rcases i with (k | _) | (k | _)
    · exact k.elim
    · have h : a < -1 * x.1 := (LineData.turned ha hRmul hR h2).mem_target_incomingMap.1 hx
      exact lt_abs.2 (.inr (by linarith))
    · exact k.elim
    · have h : a < 1 * x.1 := (LineData.turned ha hRmul hR h2).mem_target_outgoingMap.1 hx
      exact lt_abs.2 (.inl (by linarith))
  refine ⟨R, hRmul, hR, h2, ?_, ?_, ?_, fun _ => ⟨hc', (hW.regauge _ _ _).congr fun x hx =>
    (LinearIsometryEquiv.ext fun p => hRW x hx p).symm⟩,
    fun k => k.elim, ?_, fun k => k.elim, fun _ => ?_, fun k => k.elim, fun _ => ?_⟩
  · have h := isCut_tubeNeck (η := Unit) (η' := Empty) (Z' := fun k => (noSlice k).Space)
      (fun _ => isOpenEmbedding_collarTube hu) (fun _ => e) (fun i j h => (h rfl).elim)
        fun k => k.elim
    rwa [iUnion_const, iUnion_const] at h
  · exact ⟨_, (Classical.arbitrary S, 0), by simp, rfl⟩
  · exact ⟨(a + 1, Classical.arbitrary N.Space), h3 (lt_abs.2 (.inl (lt_add_one a)))⟩
  · rintro ((_ | k) | i) ((_ | k') | j) hij
    exacts [(hij rfl).elim, k'.elim,
      disjoint_left.2 fun x hx hx' => (h4 j hx').not_gt (h1 hx), k.elim, k.elim, k.elim,
      disjoint_left.2 fun x hx hx' => (h4 i hx).not_gt (h1 hx'), k'.elim,
      (LineData.turned ha hRmul hR h2).toBordism.disjoint fun h => hij (congrArg _ h)]
  · exact fun x hx => h3 (h4 (.inl (.inr ())) hx)
  · exact fun x hx => h3 (h4 (.inr (.inr ())) hx)

/-- **The cylinder without a tube about a surface** as a bordism. -/
theorem exists_surfaceBordism (V : Values) [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S)
    (hus : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (hc : K.frame.cylinder.IsPositive N.frame.cylinder (tubeNeck (isOpenEmbedding_collarTube hu) e))
    {W : ℝ × K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hmul : ∀ x p q, W x (p * q) = W x p * W x q)
    (hW : K.bundle.cylinder.IsCovered N.bundle.cylinder.toMetricBundle
      (tubeNeck (isOpenEmbedding_collarTube hu) e) W) :
    ∃ (L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => K))
      (R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => K)
        (Sum.elim (fun _ : Unit => N) noSlice))
      (X : Bordism (Sum.elim noSlice fun _ : Unit => N) (Sum.elim noSlice fun _ : Unit => N))
      (left : _) (right : _) (c : _) (c' : _), X.IsComposite L R left right c c' ∧
        V.IsPairing X ∧ (∀ i, L.HasFormIndex i → Even i) ∧ (∃ s, L.bundle.IsUnitSection s) ∧
          PreconnectedSpace R.Space ∧ ∃ θ f g, R.IsCircleFunction θ f g ∧
          PropertyP.IsCircleMap (f (.inl ())) ∧ IsDual (f (.inl ())) u ∧
            (∀ y, g (.inl ()) y = -1) ∧
              ∀ z, f (.inr ()) z = lowerCircle (Real.exp (2 * Real.pi)) (e z).2 := by
  set b := Real.exp (2 * Real.pi) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have hb1 : 1 ≤ b := Real.one_le_exp Real.two_pi_pos.le
  obtain ⟨R, hR1, hR2, hR3, h⟩ :=
    exists_isCut_tubeNeck hu hc hmul hW (a := b + 1) (by positivity) (by linarith)
  obtain ⟨L, R', left, right, hl, hr, h⟩ := h.exists_isComposite
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => sideCircle u b (-(b + 1), y) := fun y =>
    (contMDiffAt_sideCircle hu hus hb0 fun s hs => by
      have h1 : -(b + 1) = 0 := congrArg Prod.fst hs
      linarith).comp y (contMDiff_const.prodMk contMDiff_id y)
  obtain ⟨s, hs⟩ := LineData.exists_isUnitSection (.turned (by positivity) hR1 hR2 hR3)
  refine ⟨L, R', _, left, right, _, _, h, V.isPairing_turned _ _ _ _, fun i hi =>
    (h.isNeck ()).even_formIndex o (isLocalDiffeomorph_collarTube hus) h.source_left hl
      h.agreesAlong_left hi,
    ⟨_, hs.comp h.agreesAlong_left h.source_left⟩, ⟨?_⟩, sideCircle u b ∘ right,
    Sum.rec (fun _ y => sideCircle u b (-(b + 1), y)) fun _ z => lowerCircle b (e z).2,
    fun _ _ => -1, ⟨fun x => ?_, fun x => norm_sideCircle hu b _, ?_, ?_⟩,
    ⟨hf, fun y => norm_sideCircle hu b _⟩, isDual_sideCircle hu hb0.le le_rfl hf.continuous,
    fun _ => rfl, fun _ => rfl⟩
  · have h1 : IsPreconnected right.target := hr.symm ▸ isPreconnected_compl_collarTube hu.injective
    have h2 := h1.image right.symm right.continuousOn_symm
    rwa [right.symm_image_target_eq_source, h.source_right] at h2
  · have hx : x ∈ right.source := h.source_right ▸ trivial
    refine (contMDiffAt_sideCircle hu hus hb0 fun s hs => ?_).comp x
      (h.agreesAlong_right.isPositive.contMDiffOn.contMDiffAt (right.open_source.mem_nhds hx))
    exact hr.le (right.map_source hx) ⟨(s, 0), by simp, hs.symm⟩
  · rintro (_ | _) p hp
    · have h1 : right (R'.incoming (.inl ()) p) = (-(b + 1 + -p.1), p.2) :=
        (h.incoming_inr () p (by linarith)).symm
      exact (congrArg (sideCircle u b) h1).trans
        (sideCircle_congr hu hb0.le (by linarith) le_rfl _)
    · have h1 : 1 < 1 - p.1 := by linarith
      have h2 := (h.isNeck ()).apply_pos (1 - p.1)⁻¹ p.2 (by positivity) (inv_lt_one_of_one_lt₀ h1)
      rw [one_div, inv_inv, sub_sub_cancel] at h2
      have h3 : -1 ≤ ((e p.2).2 : ℂ).im :=
        (abs_le.1 ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _))).1
      have h4 : Real.exp (2 * Real.pi * (1 - p.1)⁻¹) ≤ b := Real.exp_le_exp.2
        (mul_le_of_le_one_right Real.two_pi_pos.le (inv_le_one_of_one_le₀ h1.le))
      have h5 := Real.exp_pos (2 * Real.pi * (1 - p.1)⁻¹)
      have h6 : -b ≤ ((e p.2).2 : ℂ).im := by linarith
      have h7 : -b ≤ Real.exp (2 * Real.pi * (1 - p.1)⁻¹) * ((e p.2).2 : ℂ).im := by nlinarith
      exact (congrArg (sideCircle u b) h2.symm).trans ((sideCircle_apply hu b _ _).trans
        (lowerCircle_real_mul h5 h6 h7))
  · rintro (_ | k) p hp
    · have h1 : right (R'.outgoing (.inl ()) p) = (b + 1 + p.1, p.2) :=
        (h.outgoing_inr () p (by linarith)).symm
      exact (congrArg (sideCircle u b) h1).trans (sideCircle_of_nonneg hu b (by positivity))
    · exact k.elim

end FurtherProofs.InstantonKnot
