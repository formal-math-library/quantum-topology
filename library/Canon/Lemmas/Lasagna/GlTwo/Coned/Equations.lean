/-
Co-orienting equations of surfaces of four-space relative to a region.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Coordinates
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Equations of surfaces relative to a region

A pair of equations of a surface `S` within a region `c` cuts out `S` in the part of the region in
its domain, has surjective differential along `S` and gives it the orientation of its frames.
They exist at every point when `c` contains `S` and, near each boundary point, is bounded by a
level of a function whose differential does not vanish on the surface there.

## Main definitions and results

* `Lasagna.GlTwo.IsSurfaceEquation S c U g`: the pairs of equations.
* `IsSurfaceEquation.pairDet_pos`: two pairs give one co-orientation.
* `Lasagna.GlTwo.exists_surfaceEquation`: existence.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A pair of co-orienting equations of the surface within the region `c`. -/
structure IsSurfaceEquation (S : Surface (𝓡 4) E4) (c U : Set E4) (g : E4 → ℝ × ℝ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The equations are smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ g U
  /-- In the region they cut out the surface. -/
  mem_iff : ∀ y ∈ U ∩ c, y ∈ S.carrier ↔ g y = 0
  /-- Their differential is surjective along the surface. -/
  surjective : ∀ y ∈ U, y ∈ S.carrier → Surjective (fderiv ℝ g y)
  /-- It vanishes on frames. -/
  tangent : ∀ p ∈ S.frames, p.1.proj ∈ U →
    fderiv ℝ g p.1.proj (vec p.1) = 0 ∧ fderiv ℝ g p.1.proj (vec p.2) = 0
  /-- Frames completed by preimages of the unit vectors are positive. -/
  positive : ∀ p ∈ S.frames, p.1.proj ∈ U → ∀ a b, fderiv ℝ g p.1.proj a = (1, 0) →
    fderiv ℝ g p.1.proj b = (0, 1) →
      0 < frameDet (spaceTime (vec p.1)) (spaceTime (vec p.2)) (spaceTime a) (spaceTime b)

/-- At every point of a surface there is a frame, of independent vectors. -/
theorem exists_frame_at (S : Surface (𝓡 4) E4) {x : E4} (hx : x ∈ S.carrier) :
    ∃ p ∈ S.frames, p.1.proj = x ∧
      ∀ a b : ℝ, a • (vec p.1) + b • (vec p.2) = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨T, _, _, _, _, _, oT, j, ν, -, -, hjd, -, -, -, hc, -, hf, -⟩ := S.exists_parametrization'
  rw [hc] at hx
  obtain ⟨s, rfl⟩ := hx
  let b₁ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
    (b₁ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)).adjustToOrientation
      (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oT.toFun s))
  rw [hf]
  refine ⟨_, ⟨s, b, Basis.orientation_adjustToOrientation _ _, rfl⟩, rfl, fun c d h => ?_⟩
  have h' : mfderiv (𝓡∂ 2) (𝓡 4) j s (c • b 0 + d • b 1) = 0 := by
    rw [map_add, map_smul, map_smul]
    exact h
  have h0 := hjd s (h'.trans (map_zero _).symm)
  have := Fintype.linearIndependent_iff.1 b.linearIndependent ![c, d]
    (by simpa [Fin.sum_univ_two] using h0)
  exact ⟨this 0, this 1⟩

namespace IsSurfaceEquation

variable {S : Surface (𝓡 4) E4} {c U U' : Set E4} {g g' : E4 → ℝ × ℝ}

/-- Two pairs of equations give one co-orientation. -/
theorem pairDet_pos (h : IsSurfaceEquation S c U g) (h' : IsSurfaceEquation S c U' g') {y : E4}
    (hy : y ∈ S.carrier) (hU : y ∈ U) (hU' : y ∈ U') {a b : E4} (ha : fderiv ℝ g y a = (1, 0))
    (hb : fderiv ℝ g y b = (0, 1)) : 0 < pairDet (fderiv ℝ g' y a) (fderiv ℝ g' y b) := by
  obtain ⟨p, hp, rfl, hli⟩ := exists_frame_at S hy
  obtain ⟨n₁, hn₁⟩ := h'.surjective _ hU' hy (1, 0)
  obtain ⟨n₂, hn₂⟩ := h'.surjective _ hU' hy (0, 1)
  set D := (fderiv ℝ g' p.1.proj).comp (spaceTime.symm : R3 × ℝ →L[ℝ] E4)
  have hD : ∀ v, D (spaceTime v) = fderiv ℝ g' p.1.proj v := fun v => by simp [D]
  obtain ⟨hu, hw⟩ := h'.tangent p hp hU'
  have hli' : ∀ x z : ℝ, x • spaceTime (vec p.1) + z • spaceTime (vec p.2) = 0 → x = 0 ∧ z = 0 :=
    fun x z e => hli x z (spaceTime.injective (by simpa using e))
  obtain ⟨r, s, e₁⟩ := exists_eq_of_apply_eq ((hD _).trans hu) ((hD _).trans hw) hli'
    ((hD _).trans hn₁) ((hD _).trans hn₂) (spaceTime a)
  obtain ⟨r', s', e₂⟩ := exists_eq_of_apply_eq ((hD _).trans hu) ((hD _).trans hw) hli'
    ((hD _).trans hn₁) ((hD _).trans hn₂) (spaceTime b)
  have hpos := h.positive p hp hU a b ha hb
  rw [e₁, e₂, frameDet_change_right, hD, hD] at hpos
  exact (mul_pos_iff_of_pos_right (h'.positive p hp hU' n₁ n₂ hn₁ hn₂)).1 hpos

/-- Where a functional does not vanish on a frame, its kernel is enough for the surjection. -/
theorem exists_preimage_mem_ker (h : IsSurfaceEquation S c U g) {ℓ : E4 →L[ℝ] ℝ}
    {p : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hp : p ∈ S.frames)
    (hpS : p.1.proj ∈ S.carrier) (hpU : p.1.proj ∈ U) (hℓ : ℓ (vec p.1) ≠ 0) (y : ℝ × ℝ) :
    ∃ w, ℓ w = 0 ∧ fderiv ℝ g p.1.proj w = y := by
  obtain ⟨w, hw⟩ := h.surjective _ hpU hpS y
  refine ⟨w - (ℓ w / ℓ (vec p.1)) • (vec p.1), ?_, ?_⟩
  · simp [div_mul_cancel₀ _ hℓ]
  · rw [map_sub, map_smul, (h.tangent p hp hpU).1, smul_zero, sub_zero, hw]

end IsSurfaceEquation

namespace IsCoordinates

variable {S : Surface (𝓡 4) E4} {Φ : OpenPartialHomeomorph E4 ((ℝ × ℝ) × (ℝ × ℝ))}

/-- The differential of the inverse undoes that of the coordinates. -/
theorem fderiv_symm_apply (hΦ : IsCoordinates S Φ) {y : E4} (hy : y ∈ Φ.source) (v : E4) :
    fderiv ℝ Φ.symm (Φ y) (fderiv ℝ Φ y v) = v := by
  have h1 : DifferentiableAt ℝ Φ y :=
    (hΦ.contDiffOn.contDiffAt (Φ.open_source.mem_nhds hy)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ Φ.symm (Φ y) :=
    (hΦ.contDiffOn_symm.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hy))).differentiableAt
      (by simp)
  have hev : Φ.symm ∘ Φ =ᶠ[𝓝 y] id :=
    eventually_of_mem (Φ.open_source.mem_nhds hy) fun z hz => Φ.left_inv hz
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp y h2 h1, hev.fderiv_eq, fderiv_id]
  rfl

/-- The differential of the coordinates is surjective. -/
theorem surjective_fderiv (hΦ : IsCoordinates S Φ) {y : E4} (hy : y ∈ Φ.source) :
    Surjective (fderiv ℝ Φ y) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ Φ y).toLinearMap) (by simp [finrank_prod])).1
      (fun v w h => by
        rw [← hΦ.fderiv_symm_apply hy v, ← hΦ.fderiv_symm_apply hy w]
        exact congrArg _ h)

/-- Inside a smaller domain the last pair of coordinates is a pair of equations. -/
theorem isSurfaceEquation (hΦ : IsCoordinates S Φ) {c U : Set E4} (hU : IsOpen U)
    (hUΦ : U ⊆ Φ.source) (hside : ∀ y ∈ U ∩ c, (Φ y).2 = 0 → 0 ≤ (Φ y).1.1) :
    IsSurfaceEquation S c U fun y => (Φ y).2 := by
  have hd : ∀ y ∈ U, ∀ v, fderiv ℝ (fun z => (Φ z).2) y v = (fderiv ℝ Φ y v).2 := fun y hy v => by
    rw [((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt.comp y
      ((hΦ.contDiffOn.contDiffAt (Φ.open_source.mem_nhds (hUΦ hy))).differentiableAt
        (by simp)).hasFDerivAt).fderiv (f := fun z => (Φ z).2)]
    rfl
  refine ⟨hU, (contDiff_snd.comp_contDiffOn hΦ.contDiffOn).mono hUΦ, fun y hy => ?_,
    fun y hy _ z => ?_, fun p hp hpU => ?_, fun p hp hpU a b ha hb => ?_⟩
  · rw [hΦ.mem_iff y (hUΦ hy.1)]
    exact ⟨fun h => h.1, fun h => ⟨h, hside y hy h⟩⟩
  · obtain ⟨v, hv⟩ := hΦ.surjective_fderiv (hUΦ hy) (0, z)
    exact ⟨v, by rw [hd y hy, hv]⟩
  · rw [hd _ hpU, hd _ hpU]
    exact hΦ.tangent p hp (hUΦ hpU)
  · rw [hd _ hpU] at ha hb
    exact hΦ.positive p hp (hUΦ hpU) a b ha hb

/-- Where a function that bounds the region has nonzero differential on the surface, the zeros of
the equations in the region lie on the side of the surface. -/
theorem exists_side (hΦ : IsCoordinates S Φ) {c : Set E4} (hc : S.carrier ⊆ c) {x : E4}
    (hx : x ∈ Φ.source) (hxb : x ∈ S.boundary) {ρ : E4 → ℝ} {V : Set E4} (hV : IsOpen V)
    (hxV : x ∈ V) (hρ : ContDiffOn ℝ ∞ ρ V) (hρc : ∀ y ∈ V ∩ c, 0 ≤ ρ y)
    (hρb : ∀ y ∈ V ∩ S.boundary, ρ y = 0)
    (hρd : ∃ p ∈ S.frames, p.1.proj = x ∧ fderiv ℝ ρ x (vec p.1) ≠ 0) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ Φ.source ∧
      ∀ y ∈ U ∩ c, (Φ y).2 = 0 → 0 ≤ (Φ y).1.1 := by
  obtain ⟨h2, h1⟩ := (hΦ.mem_boundary_iff x hx).1 hxb
  set r₀ := (Φ x).1
  have hr₀ : Φ x = (r₀, 0) := Prod.ext rfl h2
  set sec : ℝ × ℝ → E4 := fun r => Φ.symm (r, 0)
  have hsec₀ : sec r₀ = x := by
    show Φ.symm (r₀, 0) = x
    rw [← hr₀, Φ.left_inv hx]
  set T : Set (ℝ × ℝ) := {r | (r, (0 : ℝ × ℝ)) ∈ Φ.target}
  have hT : IsOpen T := Φ.open_target.preimage (continuous_id.prodMk continuous_const)
  have hr₀T : r₀ ∈ T := show (r₀, (0 : ℝ × ℝ)) ∈ Φ.target from hr₀ ▸ Φ.map_source hx
  have hsec : ContDiffOn ℝ ∞ sec T :=
    hΦ.contDiffOn_symm.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun r hr => hr
  set T' : Set (ℝ × ℝ) := T ∩ sec ⁻¹' V
  have hT' : IsOpen T' := hsec.continuousOn.isOpen_inter_preimage hT hV
  set f : ℝ × ℝ → ℝ := fun r => ρ (sec r)
  have hf : ContDiffOn ℝ ∞ f T' := hρ.comp (hsec.mono inter_subset_left) fun r hr => hr.2
  have hΦsec : ∀ r ∈ T, Φ (sec r) = (r, 0) := fun r hr => Φ.right_inv hr
  have hf0 : ∀ r ∈ T', r.1 = 0 → f r = 0 := fun r hr h0 => by
    refine hρb _ ⟨hr.2, (hΦ.mem_boundary_iff _ (Φ.map_target hr.1)).2 ?_⟩
    rw [hΦsec r hr.1]
    exact ⟨rfl, h0⟩
  have hfpos : ∀ r ∈ T', 0 ≤ r.1 → 0 ≤ f r := fun r hr h0 => by
    refine hρc _ ⟨hr.2, hc ((hΦ.mem_iff _ (Φ.map_target hr.1)).2 ?_)⟩
    rw [hΦsec r hr.1]
    exact ⟨rfl, h0⟩
  have hr₀' : r₀ ∈ T' := ⟨hr₀T, show sec r₀ ∈ V from hsec₀.symm ▸ hxV⟩
  have hfd : HasFDerivAt f (fderiv ℝ f r₀) r₀ :=
    ((hf.contDiffAt (hT'.mem_nhds hr₀')).differentiableAt (by simp)).hasFDerivAt
  have hvert : fderiv ℝ f r₀ (0, 1) = 0 := by
    have hline : HasDerivAt (fun t : ℝ => (r₀.1, r₀.2 + t)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) r₀.1).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).const_add r₀.2)
    have hcomp := hfd.comp_hasDerivAt_of_eq 0 hline (by simp)
    refine hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hline.continuousAt.preimage_mem_nhds
      (hT'.mem_nhds (by simpa using hr₀'))] with t ht
    exact hf0 _ ht h1
  have hne : fderiv ℝ f r₀ (1, 0) ≠ 0 := by
    intro h0
    obtain ⟨p, hp, rfl, hpne⟩ := hρd
    obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ, fderiv ℝ Φ p.1.proj (vec p.1) = (w, 0) :=
      ⟨_, Prod.ext rfl (hΦ.tangent p hp hx).1⟩
    have hsd : fderiv ℝ sec r₀ w = (vec p.1) := by
      have h := (((hΦ.contDiffOn_symm.contDiffAt (Φ.open_target.mem_nhds hr₀T)).differentiableAt
        (by simp)).hasFDerivAt.comp r₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) r₀ (0 : ℝ × ℝ))).fderiv
      rw [show fderiv ℝ sec r₀ = _ from h]
      show fderiv ℝ Φ.symm (r₀, 0) (w, 0) = (vec p.1)
      rw [← hr₀, ← hw, hΦ.fderiv_symm_apply hx]
    apply hpne
    have hρd' : DifferentiableAt ℝ ρ (sec r₀) := by
      rw [hsec₀]
      exact (hρ.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)
    have h := fderiv_comp r₀ hρd'
      ((hsec.contDiffAt (hT.mem_nhds hr₀T)).differentiableAt (by simp))
    have hw' : fderiv ℝ f r₀ w = 0 := by
      rw [Knot.continuousLinearMap_apply_prodMk _ w.1 w.2, h0, hvert]
      simp
    rw [show fderiv ℝ f r₀ = _ from h, ContinuousLinearMap.comp_apply, hsd, hsec₀] at hw'
    exact hw'
  have hge : 0 ≤ fderiv ℝ f r₀ (1, 0) := by
    have hline : HasDerivAt (fun t : ℝ => (r₀.1 + t, r₀.2)) ((1 : ℝ), (0 : ℝ)) 0 :=
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_add r₀.1 :
        HasDerivAt (fun t : ℝ => r₀.1 + t) 1 0).prodMk (hasDerivAt_const (0 : ℝ) r₀.2)
    have hd := hfd.comp_hasDerivAt_of_eq 0 hline (by simp)
    refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [nhdsWithin_le_nhds (hline.continuousAt.preimage_mem_nhds
      (hT'.mem_nhds (by simpa using hr₀'))), self_mem_nhdsWithin] with t ht (htp : 0 < t)
    have h0 : (f ∘ fun t : ℝ => (r₀.1 + t, r₀.2)) 0 = 0 := by
      show f (r₀.1 + 0, r₀.2) = 0
      rw [add_zero]
      exact hf0 r₀ hr₀' h1
    rw [zero_add, h0, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 htp.le) (hfpos _ ht (show 0 ≤ r₀.1 + t by
      rw [show r₀.1 = 0 from h1]; linarith))
  have hopen : IsOpen {r | r ∈ T' ∧ 0 < fderiv ℝ f r (1, 0)} :=
    ((hf.continuousOn_fderiv_of_isOpen hT' (by simp)).clm_apply
      continuousOn_const).isOpen_inter_preimage hT' isOpen_Ioi
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen r₀ ⟨hr₀', hge.lt_of_ne hne.symm⟩
  refine ⟨Φ.source ∩ (fun y => (Φ y).1) ⁻¹' Metric.ball r₀ δ,
    (continuous_fst.comp_continuousOn Φ.continuousOn).isOpen_inter_preimage Φ.open_source
      isOpen_ball, ⟨hx, mem_ball_self hδ⟩, inter_subset_left, fun y hy hy0 => ?_⟩
  obtain ⟨⟨hyΦ, hyr⟩, hyc⟩ := hy
  by_contra hneg
  set r := (Φ y).1
  have hry : Φ y = (r, 0) := Prod.ext rfl hy0
  have hysec : sec r = y := by
    show Φ.symm (r, 0) = y
    rw [← hry, Φ.left_inv hyΦ]
  have hseg : ∀ t ∈ Icc r.1 0, ((t, r.2) : ℝ × ℝ) ∈ Metric.ball r₀ δ := fun t ht => by
    have hd : max (dist r.1 r₀.1) (dist r.2 r₀.2) < δ := hyr
    obtain ⟨hd1, hd2⟩ := max_lt_iff.1 hd
    refine max_lt ?_ hd2
    rw [Real.dist_eq, abs_lt] at hd1 ⊢
    constructor <;> linarith [ht.1, ht.2, show r₀.1 = 0 from h1]
  have hcd : ∀ t ∈ Icc r.1 0, HasDerivAt (fun s : ℝ => f (s, r.2))
      (fderiv ℝ f (t, r.2) (1, 0)) t := fun t ht =>
    ((hf.contDiffAt (hT'.mem_nhds (hball (hseg t ht)).1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t r.2)) rfl
  have hmono : StrictMonoOn (fun s : ℝ => f (s, r.2)) (Icc r.1 0) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hcd t ht).continuousAt.continuousWithinAt) fun t ht => by
        rw [(hcd t (interior_subset ht)).deriv]
        exact (hball (hseg t (interior_subset ht))).2
  have hlt := hmono ⟨le_rfl, (not_le.1 hneg).le⟩ ⟨(not_le.1 hneg).le, le_rfl⟩ (not_le.1 hneg)
  have h00 : f (0, r.2) = 0 := hf0 _ (hball (hseg 0 ⟨(not_le.1 hneg).le, le_rfl⟩)).1 rfl
  have hrT := (hball hyr).1
  have hge' : 0 ≤ f r := hρc _ ⟨hrT.2, by rw [hysec]; exact hyc⟩
  simp only [Prod.mk.eta, h00] at hlt
  exact absurd hge' (not_le.2 hlt)

end IsCoordinates

/-- **Equations exist.** -/
theorem exists_surfaceEquation (S : Surface (𝓡 4) E4) {c : Set E4} (hc : S.carrier ⊆ c)
    (hbd : ∀ x ∈ S.boundary, ∃ (ρ : E4 → ℝ) (V : Set E4), IsOpen V ∧ x ∈ V ∧
      ContDiffOn ℝ ∞ ρ V ∧ (∀ y ∈ V ∩ c, 0 ≤ ρ y) ∧ (∀ y ∈ V ∩ S.boundary, ρ y = 0) ∧
      ∃ p ∈ S.frames, p.1.proj = x ∧ fderiv ℝ ρ x (vec p.1) ≠ 0)
    {x : E4} (hx : x ∈ S.carrier) :
    ∃ U g, IsSurfaceEquation S c U g ∧ x ∈ U := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := exists_coordinates S hx
  by_cases hxb : x ∈ S.boundary
  · obtain ⟨ρ, V, hV, hxV, hρ, hρc, hρb, hρd⟩ := hbd x hxb
    obtain ⟨U, hU, hxU, hUΦ, hside⟩ :=
      hΦ.exists_side hc hxΦ hxb hV hxV hρ hρc hρb hρd
    exact ⟨U, _, hΦ.isSurfaceEquation hU hUΦ hside, hxU⟩
  · have hpos : 0 < (Φ x).1.1 := by
      obtain ⟨h2, h1⟩ := (hΦ.mem_iff x hxΦ).1 hx
      exact h1.lt_of_ne fun h => hxb ((hΦ.mem_boundary_iff x hxΦ).2 ⟨h2, h.symm⟩)
    exact ⟨_, _, hΦ.isSurfaceEquation
      ((continuous_fst.comp_continuousOn (continuous_fst.comp_continuousOn Φ.continuousOn))
        |>.isOpen_inter_preimage Φ.open_source (isOpen_Ioi (a := (0 : ℝ))))
      inter_subset_left fun y hy _ => (show 0 < (Φ y).1.1 from hy.1.2).le, hxΦ, hpos⟩

end Lasagna.GlTwo

end
