/-
Diagrams reframed to cross a given sphere along a link.
-/
import Canon.Lemmas.Lasagna.Twist.Base.FlatCylinder
import Canon.Lemmas.Lasagna.Twist.Shells.Straighten
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Many.Sheared
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.Many.Crossing
import Canon.Models.FurtherNotions.BareSkein

/-!
# Diagrams that cross a given sphere

If a field tangent to the surface of a diagram points out of a ball where the surface meets its
sphere, then tangent vectors added to the framing make it tangent to the sphere, and the surface
crosses the sphere along a link.

## Main results

* `Lasagna.Diagram.exists_crosses`: the isotopic diagram.
-/

open scoped Manifold ContDiff Topology
open Set Function Bundle Module Metric Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- The square of the norm in the coordinates of a ball has at its sphere the derivative of the
square of the norm. -/
private theorem fderiv_norm_sq_ball {b : Ball (Manifold.Orientation.euclidean 4)} {U V : Set E4}
    {f : E4 → E4} (hU : IsOpen U) (hcU : closedBall 0 1 ⊆ U) (hV : IsOpen V)
    (hVU : V = b.toFun '' U) (hf : ContDiffOn ℝ ∞ f V) (hfb : ∀ p ∈ U, f (b.toFun p) = p)
    (hb : ∀ p ∈ U, MDifferentiableAt (𝓡 4) (𝓡 4) b.toFun p) (p : sphere (0 : E4) 1) (a : E4) :
    fderiv ℝ (fun x => ‖f x‖ ^ 2) (b.toFun p) (fderiv ℝ b.toFun p a) = 2 * inner ℝ (p : E4) a := by
  have hp : (p : E4) ∈ U := hcU (sphere_subset_closedBall p.2)
  have hpV : b.toFun p ∈ V := hVU ▸ mem_image_of_mem _ hp
  have h1 : DifferentiableAt ℝ (fun x => ‖f x‖ ^ 2) (b.toFun p) :=
    (((hf.norm_sq ℝ).contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp))
  have h2 : DifferentiableAt ℝ b.toFun (p : E4) :=
    mdifferentiableAt_iff_differentiableAt.1 (hb p hp)
  have h3 := h1.hasFDerivAt.comp (p : E4) h2.hasFDerivAt
  have h4 : (fun x => ‖f x‖ ^ 2) ∘ b.toFun =ᶠ[𝓝 (p : E4)] fun x => ‖x‖ ^ 2 := by
    filter_upwards [hU.mem_nhds hp] with x hx
    simp [hfb x hx]
  have h5 := (h3.congr_of_eventuallyEq h4.symm).unique
    (hasStrictFDerivAt_norm_sq (p : E4)).hasFDerivAt
  have h6 := DFunLike.congr_fun h5 a
  simpa using h6

/-- **A diagram reframed to cross the sphere of a ball.** -/
theorem Diagram.exists_crosses (D : Diagram L T) (b : Ball (Manifold.Orientation.euclidean 4))
    {O : Set E4} (hO : IsOpen O) {u : E4 → E4} (hu : ContDiffOn ℝ ∞ u O)
    (hut : ∀ q ∈ D.surface.frames, q.1.proj ∈ O →
      u q.1.proj ∈ Submodule.span ℝ ({fibreVec q.1, fibreVec q.2} : Set E4))
    (hbd : Disjoint D.surface.boundary (range b.sphereMap))
    (hout : ∀ p : sphere (0 : E4) 1, b.sphereMap p ∈ D.surface.carrier → b.sphereMap p ∈ O ∧
      ∃ a : E4, inner ℝ (p : E4) a ≠ 0 ∧ u (b.sphereMap p) = fderiv ℝ b.toFun p a) :
    ∃ (D' : Diagram L T) (K : SphereLink), D'.ball = D.ball ∧
      D'.surface.carrier = D.surface.carrier ∧ D'.surface.frames = D.surface.frames ∧
      D.IsIsotopicRel D' ∧ D'.surface.Crosses b K := by
  classical
  obtain ⟨U, V, f, hU, hcU, hV, hVU, hf, -, hfb, -, hbd', -, -, hTb⟩ := b.exists_inverse
  have hfV : ContDiffOn ℝ ∞ f V := contMDiffOn_iff_contDiffOn.1 hf
  -- the square of the norm in the ball
  let g : E4 → ℝ := fun x => ‖f x‖ ^ 2
  have hg : ContDiffOn ℝ ∞ g V := hfV.norm_sq ℝ
  let dg : E4 → E4 →L[ℝ] ℝ := fun x => fderiv ℝ g x
  have hdg : ContDiffOn ℝ ∞ dg V := hg.fderiv_of_isOpen hV (by simp)
  have hdb : ∀ (p : sphere (0 : E4) 1) a, dg (b.sphereMap p) (fderiv ℝ b.toFun p a) =
      2 * inner ℝ (p : E4) a := fderiv_norm_sq_ball hU hcU hV hVU hfV hfb hbd'
  have hsV : ∀ p : sphere (0 : E4) 1, b.sphereMap p ∈ V := fun p =>
    hVU ▸ mem_image_of_mem _ (hcU (sphere_subset_closedBall p.2))
  let s : E4 → ℝ := fun x => dg x (u x)
  have hs : ContDiffOn ℝ ∞ s (V ∩ O) :=
    (hdg.mono inter_subset_left).clm_apply (hu.mono inter_subset_right)
  have hbc : IsClosed D.surface.boundary := by
    obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, -, -, -, -, -, -, hb, -, -⟩ :=
      D.surface.exists_parametrization'
    rw [hb]
    exact (((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact.image hi.continuous).isClosed
  let O' : Set E4 := ((V ∩ O) ∩ s ⁻¹' {0}ᶜ) ∩ (D.surface.boundary)ᶜ
  have hO' : IsOpen O' :=
    (hs.continuousOn.isOpen_inter_preimage (hV.inter hO) isOpen_compl_singleton).inter
      hbc.isOpen_compl
  let Z : Set E4 := D.surface.carrier ∩ range b.sphereMap
  have hbc' : Continuous b.sphereMap := continuous_iff_continuousAt.2 fun p =>
    (hbd' p (hcU (sphere_subset_closedBall p.2))).continuousAt.comp
      continuous_subtype_val.continuousAt
  have hZ : IsCompact Z :=
    (isCompact_range hbc').inter_left D.surface.isClosed_carrier_and_boundary_subset.1
  have hZO : Z ⊆ O' := by
    rintro _ ⟨hx, p, rfl⟩
    obtain ⟨hpO, a, ha, hua⟩ := hout p hx
    refine ⟨⟨⟨hsV p, hpO⟩, ?_⟩, fun h => disjoint_left.1 hbd h ⟨p, rfl⟩⟩
    show dg _ (u _) ≠ 0
    rw [hua, hdb]
    exact mul_ne_zero two_ne_zero ha
  obtain ⟨C, hC, hZC, hCO⟩ := exists_compact_between hZ hO' hZO
  obtain ⟨χ, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, E4) hZ.isClosed hZC
  let A : E4 → E4 →L[ℝ] E4 := fun x => (-(χ x / s x)) • (dg x).smulRight (u x)
  have hAn : ∀ x n, A x n = (-(χ x / s x) * dg x n) • u x := fun x n => by
    show (-(χ x / s x)) • (dg x n • u x) = _
    rw [smul_smul]
  have hA0 : ∀ x ∉ C, A x = 0 := fun x hx => ContinuousLinearMap.ext fun n => by
    rw [hAn, hχ0 x hx, zero_div, neg_zero, zero_mul, zero_smul]
    rfl
  have hA : ContDiff ℝ ∞ A := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ O'
    · have h1 : ContDiffOn ℝ ∞ A O' :=
        ((χ.contMDiff.contDiff.contDiffOn.div (hs.mono fun y hy => hy.1.1)
          fun y hy => hy.1.2).neg).smul
          ((hdg.mono fun y hy => hy.1.1.1).smulRight (hu.mono fun y hy => hy.1.1.2))
      exact h1.contDiffAt (hO'.mem_nhds hx)
    · refine (contDiffAt_const (c := (0 : E4 →L[ℝ] E4))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hx (hCO h)] with y hy
        using hA0 y hy
  obtain ⟨D', hb, hc, hbo, hfr, hno, hiso⟩ := D.exists_sheared hA (fun q hq n => by
      by_cases hx : q.1.proj ∈ O'
      · rw [hAn]
        exact Submodule.smul_mem _ _ (hut q hq hx.1.1.2)
      · rw [hA0 _ fun h => hx (hCO h)]
        exact zero_mem _)
    fun x hx => hA0 x fun h => (hCO h).2 hx
  -- vectors of the sphere
  have hker : ∀ w : TangentBundle (𝓡 3) (sphere (0 : E4) 1), dg (b.sphereMap w.proj)
      (fibreVec (tangentMap (𝓡 3) (𝓡 4) b.sphereMap w)) = 0 := fun w => by
    have h1 := FurtherNotions.CrossingLink.mfderiv_sphereMap b w.proj w.2
    show dg _ (mfderiv (𝓡 3) (𝓡 4) b.sphereMap w.proj w.2) = 0
    rw [h1, mfderiv_eq_fderiv]
    refine (hdb w.proj _).trans (mul_eq_zero_of_right _ ?_)
    exact (real_inner_comm _ _).trans (FurtherNotions.CrossingLink.inner_eq_zero w.proj w.2 rfl)
  suffices h : ∃ K : SphereLink, D'.surface.Crosses b K by
    obtain ⟨K, hK⟩ := h
    exact ⟨D', K, hb, hc, hfr, hiso, hK⟩
  refine D'.surface.exists_crosses_of_transverse b (hbo ▸ hbd) (fun x hx => ?_) fun v hv hvr => ?_
  · rw [hc] at hx
    obtain ⟨⟨⟨-, hxO⟩, hsx⟩, -⟩ := hZO hx
    obtain ⟨hxc, p, rfl⟩ := hx
    obtain ⟨W, T₁, T₂, hW, -, -, hT⟩ := D.surface.exists_local_frames hxc
    have hq := hT _ ⟨hxc, mem_of_mem_nhds hW⟩
    obtain ⟨α, β, he⟩ := Submodule.mem_span_pair.1 (hut _ hq hxO)
    have hnot : ∀ v : TangentBundle (𝓡 4) E4, v.proj = b.sphereMap p →
        dg (b.sphereMap p) (fibreVec v) ≠ 0 →
        v ∉ range (tangentMap (𝓡 3) (𝓡 4) b.sphereMap) := by
      rintro _ hv h ⟨w, rfl⟩
      exact h (hv ▸ hker w)
    by_cases h1 : dg (b.sphereMap p) (T₁ (b.sphereMap p)) = 0
    · refine ⟨_, hfr ▸ D.surface.mem_frames_of_combination hq (a := 0) (b := 1) (c := -1) (d := 0)
        (by norm_num), rfl, hnot _ rfl fun h2 => hsx ?_⟩
      have h3 : dg (b.sphereMap p)
          ((0 : ℝ) • T₁ (b.sphereMap p) + (1 : ℝ) • T₂ (b.sphereMap p)) = 0 := h2
      rw [zero_smul, zero_add, one_smul] at h3
      show dg _ (u _) = 0
      rw [← he, map_add, map_smul, map_smul]
      simp [h1, h3]
    · exact ⟨_, hfr ▸ hq, rfl, hnot _ rfl h1⟩
  · rw [hno] at hv
    obtain ⟨v₀, hv₀, rfl⟩ := hv
    obtain ⟨p, hp⟩ := hvr
    have hp₀ : b.sphereMap p = v₀.proj := hp
    have hx : b.sphereMap p ∈ D.surface.carrier := hp₀ ▸
      D.surface.proj_mem_carrier_of_mem_normal hv₀
    have hχ : χ (b.sphereMap p) = 1 := hχ1.self_of_nhdsSet _ ⟨hx, p, rfl⟩
    have hsx : s (b.sphereMap p) ≠ 0 := (hZO ⟨hx, p, rfl⟩).1.2
    set v := shearVec A v₀ with hv
    have hvp : v.proj = b.sphereMap p := hp.symm
    have h0 : dg (b.sphereMap p) (fibreVec v) = 0 := by
      have h1 : fibreVec v = fibreVec v₀ + A v₀.proj (fibreVec v₀) := rfl
      rw [h1, show v₀.proj = b.sphereMap p from hvp, hAn, map_add, map_smul, hχ, smul_eq_mul]
      show _ + _ * s (b.sphereMap p) = 0
      field_simp
      ring
    have hw : (tangentMap (𝓡 4) (𝓡 4) f v).proj = (p : E4) :=
      (congrArg f hvp).trans (hfb p (hcU (sphere_subset_closedBall p.2)))
    set a : E4 := fibreVec (tangentMap (𝓡 4) (𝓡 4) f v) with ha
    have hva : fderiv ℝ b.toFun p a = fibreVec v := by
      rw [← congrArg fibreVec (hTb v (hvp ▸ hsV p)), ← hw]
      exact (DFunLike.congr_fun mfderiv_eq_fderiv a).symm
    have ha0 : inner ℝ a (p : E4) = 0 := by
      rw [← hva, hdb] at h0
      exact (real_inner_comm _ _).trans ((mul_eq_zero.1 h0).resolve_left two_ne_zero)
    obtain ⟨w, hw'⟩ := FurtherNotions.LasagnaBalls.mem_range_mfderiv_sphereMap b p ha0
    refine ⟨⟨p, w⟩, Bundle.TotalSpace.ext hp (heq_of_eq (hw'.trans (.trans ?_ hva)))⟩
    exact DFunLike.congr_fun mfderiv_eq_fderiv a

end Lasagna

end
