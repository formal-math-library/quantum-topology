/-
The targets of the discs on a link and of the discs of a cobordism: scale, ends and tangent vectors.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignedDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TameTargets

/-!
# Conic targets

The frames of the boundary of a link do not see the scale of covectors, and they span the velocities
of paths in its cones.  Those of a cobordism span them too, and at its ends they are those of the
links.

## Main results

* `KnotContact.isConic_linkTarget`, `KnotContact.spansVelocities_linkTarget`
* `KnotContact.Cobordism.agreesOn_lower`, `KnotContact.Cobordism.exists_agreesOn_upper`
* `KnotContact.Cobordism.spansVelocities_target`
* `KnotContact.Cobordism.isTame_upper`
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace KnotContact

section Link

variable {K : SpaceKnot} {p : Space} {γ : ℝ → Phase} {t : ℝ}

/-- A path in the cones of a link stays in one of them for a while. -/
theorem eventually_mem_conormalCone_or (hp : ∀ s, K 0 s ≠ p) (hγ : ContinuousAt γ t)
    (h : ∀ᶠ s in 𝓝 t, γ s ∈ conormalCone K ∪ fibreCone p) :
    (∀ᶠ s in 𝓝 t, γ s ∈ conormalCone K) ∨ ∀ᶠ s in 𝓝 t, γ s ∈ fibreCone p := by
  have hc : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).isClosed
  rcases h.self_of_nhds with ⟨-, s, hs, -⟩ | ht
  · left
    filter_upwards [h, hγ.fst.eventually_ne (hs ▸ hp s)] with r hr h1
    exact hr.resolve_right fun h2 => h1 h2.1
  · right
    have h0 : (γ t).1 ∉ range (K 0) := fun ⟨s, hs⟩ => hp s (hs.trans ht.1)
    filter_upwards [h, hγ.fst.eventually (hc.isOpen_compl.mem_nhds h0)] with r hr h1
    exact hr.resolve_left fun ⟨_, s, hs, _⟩ => h1 ⟨s, hs⟩

/-- The global frame spans the velocities of paths in the cones of a link. -/
theorem LinkField.deriv_mem_range_frame (V : LinkField K p)
    (h : ∀ᶠ s in 𝓝 t, γ s ∈ conormalCone K ∪ fibreCone p) (hγ : DifferentiableAt ℝ γ t) :
    deriv γ t ∈ range (V.frame (γ t)) := by
  have h1 : HasDerivAt (fun s => (γ s).1) (deriv γ t).1 t :=
    (hasFDerivAt_fst (p := γ t)).comp_hasDerivAt t hγ.hasDerivAt
  have h2 : HasDerivAt (fun s => (γ s).2) (deriv γ t).2 t :=
    (hasFDerivAt_snd (p := γ t)).comp_hasDerivAt t hγ.hasDerivAt
  rcases eventually_mem_conormalCone_or V.knot_ne hγ.continuousAt h with h | h
  · -- the parameter of the knot along the path
    obtain ⟨h0, s₀, hs₀, hi⟩ := h.self_of_nhds
    obtain ⟨σ, U, hU, hsU, hσ, hσ0, -, hσK⟩ := Compactness.exists_smooth_parameter K s₀
    rw [hs₀] at hsU hσ0
    obtain ⟨a, ha⟩ : ∃ a, HasDerivAt (fun s => σ (γ s).1) a t :=
      ⟨_, ((hσ.contDiffAt (hU.mem_nhds hsU)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t h1⟩
    have hK : ContDiff ℝ ∞ (deriv (K 0)) := (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2
    have h3 : ∀ᶠ s in 𝓝 t, K 0 (σ (γ s).1) = (γ s).1 ∧ ⟪(γ s).2, deriv (K 0) (σ (γ s).1)⟫ = 0 := by
      filter_upwards [h, h1.continuousAt.eventually (hU.mem_nhds hsU)] with s ⟨_, r, hr, hr'⟩ hsU
      have h4 := hσK _ hsU ⟨r, hr⟩
      refine ⟨h4, ?_⟩
      rw [← (deriv_parameter K (σ (γ s).1)).1, h4, ← hr, (deriv_parameter K r).1, hr']
    have h4 := ((K.contDiff 0).differentiable (by simp) (σ (γ t).1)).hasDerivAt.scomp t ha
    have h5 := h2.inner ℝ ((hK.differentiable (by simp) (σ (γ t).1)).hasDerivAt.scomp t ha)
    refine (V.mem_range_frame_iff h0 hs₀ hi).2 ⟨a, ?_, ?_⟩
    · rw [← hσ0]
      exact h1.unique (h4.congr_of_eventuallyEq (h3.mono fun s hs => hs.1.symm))
    · have h6 := h5.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (h3.mono fun s hs => hs.2))
      simp only [Function.comp_apply, hσ0, real_inner_smul_right] at h6
      linarith
  · refine (V.mem_range_frame_iff_of_fibreCone h.self_of_nhds).2 (h1.unique ?_)
    exact (hasDerivAt_const t p).congr_of_eventuallyEq (h.mono fun s hs => hs.1)

/-- The frames of the boundary span the velocities of paths on the cones of a link. -/
theorem spansVelocities_linkTarget (J : Phase → Phase →L[ℝ] Phase) (hp : ∀ s, K 0 s ≠ p) :
    (linkTarget K p J).SpansVelocities (conormalCone K ∪ fibreCone p) := fun γ t h hγ => by
  obtain ⟨V⟩ := nonempty_linkField hp
  exact (V.range_linkFrame h.self_of_nhds).ge (V.deriv_mem_range_frame h hγ)

/-- The target of a link does not see the scale of covectors. -/
theorem isConic_linkTarget {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    (hp : ∀ s, K 0 s ≠ p) : (linkTarget K p J).IsConic (conormalCone K ∪ fibreCone p) := by
  obtain ⟨N, -, hN, hNe⟩ := exists_linkFrame_extension hp
  refine ⟨isInvariant_linkTarget hJ, fun c hc x hx e => ?_⟩
  change linkFrame K p _ e = scaleFibre c (linkFrame K p x e)
  rw [← hNe _ ((Compactness.isLagrangianCone_union hp).scale_mem x hx c hc), ← hNe x hx, hN c hc]

end Link

section PullBack

variable (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) {T : FramedTarget}

/-- The derivative of a cotangent lift commutes with the scaling of covectors, and so does its
inverse. -/
theorem inverse_fderiv_cotangentLift_scaleFibre (c : ℝ) (x v : Phase) :
    (fderiv ℝ (cotangentLift φ) (scaleFibre c x)).inverse (scaleFibre c v) =
      scaleFibre c ((fderiv ℝ (cotangentLift φ) x).inverse v) := by
  rw [(isInvertible_fderiv_cotangentLift φ _).inverse_apply_eq,
    Compactness.fderiv_cotangentLift_scaleFibre,
    (isInvertible_fderiv_cotangentLift φ x).self_apply_inverse]

/-- Complex frames, carried back by a cotangent lift. -/
theorem FramedTarget.IsComplex.pullBack (hT : T.IsComplex) :
    (T.pullBack (cotangentLift φ)).IsComplex where
  contDiffOn_acs := contDiffOn_pullBack φ hT.contDiffOn_acs
  apply_apply x hx v := by
    have h := isInvertible_fderiv_cotangentLift φ x
    change (fderiv ℝ (cotangentLift φ) x).inverse (T.acs _ (fderiv ℝ (cotangentLift φ) x
      ((fderiv ℝ (cotangentLift φ) x).inverse (T.acs _ _)))) = _
    rw [h.self_apply_inverse, hT.apply_apply _ (cotangentLift_snd_ne_zero φ hx), map_neg]
    exact congrArg _ (h.inverse_apply_self v)
  contDiffOn_frame := (KnotContact.contDiffOn_inverse ((contDiff_cotangentLift φ).fderiv_right
    (by simp)).contDiffOn fun x _ => isInvertible_fderiv_cotangentLift φ x).clm_comp
      (hT.contDiffOn_frame.comp (contDiff_cotangentLift φ).contDiffOn
        fun _ hx => cotangentLift_snd_ne_zero φ hx)
  bijective x hx := (isInvertible_fderiv_cotangentLift φ x).inverse.bijective.comp
    (hT.bijective _ (cotangentLift_snd_ne_zero φ hx))
  map_I_smul x hx ζ := by
    change (fderiv ℝ (cotangentLift φ) x).inverse (T.frame _ (Complex.I • ζ)) =
      (fderiv ℝ (cotangentLift φ) x).inverse (T.acs _ (fderiv ℝ (cotangentLift φ) x
        ((fderiv ℝ (cotangentLift φ) x).inverse (T.frame _ ζ))))
    rw [(isInvertible_fderiv_cotangentLift φ x).self_apply_inverse,
      hT.map_I_smul _ (cotangentLift_snd_ne_zero φ hx)]

/-- Invariant frames, carried back by a cotangent lift. -/
theorem FramedTarget.IsInvariant.pullBack (hT : T.IsInvariant) :
    (T.pullBack (cotangentLift φ)).IsInvariant := fun c x hc hx => by
  obtain ⟨h1, h2⟩ := hT c (cotangentLift φ x) hc (cotangentLift_snd_ne_zero φ hx)
  refine ⟨fun v => ?_, fun ζ => ?_⟩
  · change (fderiv ℝ (cotangentLift φ) _).inverse (T.acs _ (fderiv ℝ (cotangentLift φ) _ _)) =
      scaleFibre c ((fderiv ℝ (cotangentLift φ) x).inverse _)
    rw [Compactness.fderiv_cotangentLift_scaleFibre, cotangentLift_scaleFibre, h1,
      inverse_fderiv_cotangentLift_scaleFibre]
    rfl
  · change (fderiv ℝ (cotangentLift φ) _).inverse (T.frame _ ζ) =
      scaleFibre c ((fderiv ℝ (cotangentLift φ) x).inverse _)
    rw [cotangentLift_scaleFibre, h2, inverse_fderiv_cotangentLift_scaleFibre]
    rfl

end PullBack

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)

/-- The frames of the boundary of a short cobordism span the velocities of paths in its cones. -/
theorem spansVelocities_target (hC : C.IsShort) (hp : ∀ s, K₀ 0 s ≠ p₀) :
    C.target.SpansVelocities (conormalCone K₀ ∪ fibreCone p₀) := fun γ t h hγ => by
  obtain ⟨V⟩ := nonempty_linkField hp
  exact (C.range_boundary V hC h.self_of_nhds).ge (V.deriv_mem_range_frame h hγ)

/-- At its lower end the target of a cobordism is that of the lower link. -/
theorem agreesOn_lower : C.target.AgreesOn (conormalCone K₀ ∪ fibreCone p₀)
    (linkTarget K₀ p₀ J₀) {x | x.2 ≠ 0 ∧ ‖x.2‖ ≤ 1} := fun x ⟨hx, h⟩ => by
  refine ⟨C.lower x hx h, (C.complexFrame_of_norm_le hx h).symm, fun _ => ?_⟩
  ext1 e
  simp [target, linkTarget, joined, C.height_eq_zero h]

/-- At its upper end it is that of the upper link, carried back. -/
theorem exists_agreesOn_upper : ∃ b > 0, C.target.AgreesOn (conormalCone K₀ ∪ fibreCone p₀)
    ((linkTarget K₁ p₁ J₁).pullBack (cotangentLift C.map)) {x | 1 ≤ b * ‖x.2‖} := by
  obtain ⟨m, hm, hmx⟩ := Compactness.exists_mul_norm_le C
  refine ⟨m / C.ratio, div_pos hm C.ratio_pos, fun x hx => ?_⟩
  have h : C.ratio ≤ ‖(cotangentLift C.map x).2‖ := by
    refine le_trans ?_ (hmx x)
    have h1 : 1 ≤ m / C.ratio * ‖x.2‖ := hx
    rwa [div_mul_eq_mul_div, one_le_div₀ C.ratio_pos] at h1
  refine ⟨C.upper x h, ?_, fun _ => ?_⟩
  · ext1 ζ
    exact ((isInvertible_fderiv_cotangentLift C.map x).inverse_apply_eq.2
      (DFunLike.congr_fun (C.complexFrame_of_ratio_le h) ζ)).symm
  · ext1 e
    simp [target, linkTarget, FramedTarget.pullBack, joined, C.height_eq_one h]

/-- The target of the upper link, carried back, is tame and does not see the scale of covectors. -/
theorem isTame_upper (hJ : IsCylindrical J₁) (hp : ∀ s, K₀ 0 s ≠ p₀) :
    let F := (linkTarget K₁ p₁ J₁).pullBack (cotangentLift C.map)
    F.IsTame (conormalCone K₀ ∪ fibreCone p₀) ∧ F.IsConic (conormalCone K₀ ∪ fibreCone p₀) ∧
      F.SpansVelocities (conormalCone K₀ ∪ fibreCone p₀) := by
  intro F
  have hp₁ : ∀ s, K₁ 0 s ≠ p₁ := fun s h =>
    hp s (C.map.injective ((C.map_knot s).trans (h.trans C.map_point.symm)))
  have hL : ∀ {x}, x ∈ conormalCone K₀ ∪ fibreCone p₀ →
      cotangentLift C.map x ∈ conormalCone K₁ ∪ fibreCone p₁ := (Set.ext_iff.1 C.preimage_union _).2
  have hi : F.IsInvariant := (isInvariant_linkTarget (K := K₁) (p := p₁) hJ).pullBack C.map
  obtain ⟨N, hN, hNs, hNe⟩ := exists_linkFrame_extension hp₁
  refine ⟨⟨(isComplex_linkTarget hJ).pullBack C.map,
    fun x => (fderiv ℝ (cotangentLift C.map) x).inverse.comp (N (cotangentLift C.map x)), ?_,
    fun x hx => ?_, 1, one_pos, fun c x hc hx _ => ⟨(hi c x hc hx).1, (hi c x hc hx).2,
      fun e => ?_⟩⟩, ⟨hi, fun c hc x hx e => ?_⟩, fun γ t h hγ => ?_⟩
  · exact (contDiffOn_inverse ((contDiff_cotangentLift C.map).fderiv_right
      (by simp)).contDiffOn fun x _ => isInvertible_fderiv_cotangentLift C.map x).clm_comp
        (hN.comp (contDiff_cotangentLift C.map).contDiffOn
          fun _ hx => cotangentLift_snd_ne_zero C.map hx)
  · dsimp only
    rw [hNe _ (hL hx)]
    rfl
  · simp only [ContinuousLinearMap.comp_apply]
    rw [cotangentLift_scaleFibre, hNs c hc, inverse_fderiv_cotangentLift_scaleFibre]
  · change (fderiv ℝ (cotangentLift C.map) _).inverse (linkFrame K₁ p₁ _ e) =
      scaleFibre c ((fderiv ℝ (cotangentLift C.map) x).inverse (linkFrame K₁ p₁ _ e))
    rw [cotangentLift_scaleFibre, ← inverse_fderiv_cotangentLift_scaleFibre]
    exact congrArg _ ((isConic_linkTarget hJ hp₁).2 c hc _ (hL hx) e)
  · have h1 : HasDerivAt (fun s => cotangentLift C.map (γ s))
        (fderiv ℝ (cotangentLift C.map) (γ t) (deriv γ t)) t :=
      ((contDiff_cotangentLift C.map).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        hγ.hasDerivAt
    obtain ⟨e, he⟩ := spansVelocities_linkTarget J₁ hp₁ _ t (h.mono fun _ => hL) h1.differentiableAt
    rw [h1.deriv] at he
    exact ⟨e, (isInvertible_fderiv_cotangentLift C.map (γ t)).inverse_apply_eq.2 he⟩

end Cobordism

end KnotContact

end
