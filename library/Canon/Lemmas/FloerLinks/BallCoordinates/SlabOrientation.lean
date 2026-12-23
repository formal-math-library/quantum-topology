/-
The orientation of a parametrised surface of four-space read on a slab.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.SurfaceTangent
import Canon.Lemmas.Knot.Cobordism.Charts
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Positive pairs read on a slab

A diffeomorphism `M` of an open subset of `ℝ³ × ℝ` onto one of `ℝ⁴` reads the positive pairs of a
parametrised surface, in the other order, as pairs on which some two forms are positive; along a
cylinder in the surface the pair (velocity, upward vector) is positive everywhere or nowhere.

## Main results

* `FloerLinks.LinkedBall.exists_forms_pos`: forms positive on the pairs at one point.
* `FloerLinks.LinkedBall.forall_wedge_pos_of_pos`: one pair decides.
* `FloerLinks.LinkedBall.mem_pairs_of_wedge_pos`: tangent pairs of positive product are
  positive.
* `FloerLinks.LinkedBall.mem_pairs_cylinder_iff`: positivity along a cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The space `ℝ³ × ℝ`. -/
private abbrev G4 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- The plane `ℝ²`. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

variable {F C : Set E4} {P : Set (E4 × E4 × E4)} {M : G4 → E4}

/-- The plane of a parametrisation pulled back by a bijective differential. -/
theorem exists_pullback_plane {D : Set E2} {e : E2 → E4} {q : E2}
    (h : IsSurfaceParam F C P D e) (hq : q ∈ D) {p : G4}
    (hM : Bijective (fderiv ℝ M p)) :
    ∃ T : E2 →L[ℝ] G4, Injective T ∧ ∀ a, fderiv ℝ M p (T a) = fderiv ℝ e q a := by
  let A : G4 ≃L[ℝ] E4 :=
    (LinearEquiv.ofBijective (fderiv ℝ M p).toLinearMap hM).toContinuousLinearEquiv
  exact ⟨(A.symm : E4 →L[ℝ] G4).comp (fderiv ℝ e q), A.symm.injective.comp (h.injective q hq),
    fun a => A.apply_symm_apply _⟩

/-- **Forms positive on the pairs at a point.** -/
theorem exists_forms_pos
    (hpar : ∀ z ∈ F, ∃ (D : Set E2) (e : E2 → E4) (q : E2), q ∈ D ∧ 0 ≤ q 0 ∧ e q = z ∧
      IsSurfaceParam F C P D e)
    {p : G4} (hp : M p ∈ F) (hM : Bijective (fderiv ℝ M p)) :
    ∃ ab : (G4 →L[ℝ] ℝ) × (G4 →L[ℝ] ℝ),
      ∀ u v, (M p, fderiv ℝ M p v, fderiv ℝ M p u) ∈ P → 0 < Knot.wedge ab u v := by
  obtain ⟨D, e, q, hq, h0, he, h⟩ := hpar _ hp
  obtain ⟨T, hT, hTM⟩ := exists_pullback_plane h hq hM
  obtain ⟨ab, hab⟩ := exists_forms_map_plane hT
  refine ⟨ab, fun u v huv => ?_⟩
  rw [← he] at huv
  obtain ⟨a, b, hd, hv, hu⟩ := (h.mem_pairs q hq h0 _ _).1 huv
  rw [hM.1 (hu.trans (hTM b).symm), hM.1 (hv.trans (hTM a).symm), hab]
  exact hd

/-- **One pair decides**: forms that are positive on one positive pair are so on all. -/
theorem forall_wedge_pos_of_pos {D : Set E2} {e : E2 → E4} {q : E2}
    (h : IsSurfaceParam F C P D e) (hq : q ∈ D) (h0 : 0 ≤ q 0) {p : G4} (he : e q = M p)
    (hM : Bijective (fderiv ℝ M p)) {ab : (G4 →L[ℝ] ℝ) × (G4 →L[ℝ] ℝ)} {u₀ v₀ : G4}
    (huv : (M p, fderiv ℝ M p v₀, fderiv ℝ M p u₀) ∈ P) (hw : 0 < Knot.wedge ab u₀ v₀)
    (u v : G4) (h' : (M p, fderiv ℝ M p v, fderiv ℝ M p u) ∈ P) : 0 < Knot.wedge ab u v := by
  obtain ⟨T, -, hTM⟩ := exists_pullback_plane h hq hM
  rw [← he] at huv h'
  obtain ⟨a₀, b₀, hd₀, hv₀, hu₀⟩ := (h.mem_pairs q hq h0 _ _).1 huv
  obtain ⟨a, b, hd, hv, hu⟩ := (h.mem_pairs q hq h0 _ _).1 h'
  rw [hM.1 (hu₀.trans (hTM b₀).symm), hM.1 (hv₀.trans (hTM a₀).symm), wedge_map_plane] at hw
  rw [hM.1 (hu.trans (hTM b).symm), hM.1 (hv.trans (hTM a).symm), wedge_map_plane]
  exact mul_pos hd ((mul_pos_iff_of_pos_left hd₀).1 hw)

/-- **Tangent pairs of positive product are positive**, for forms positive on the positive
pairs. -/
theorem mem_pairs_of_wedge_pos {D : Set E2} {e : E2 → E4} {q : E2}
    (h : IsSurfaceParam F C P D e) (hq : q ∈ D) (h0 : 0 ≤ q 0) {p : G4} (he : e q = M p)
    (hM : Bijective (fderiv ℝ M p)) {ab : (G4 →L[ℝ] ℝ) × (G4 →L[ℝ] ℝ)}
    (hab : ∀ u v, (M p, fderiv ℝ M p v, fderiv ℝ M p u) ∈ P → 0 < Knot.wedge ab u v)
    {u v : G4} (hu : fderiv ℝ M p u ∈ range (fderiv ℝ e q))
    (hv : fderiv ℝ M p v ∈ range (fderiv ℝ e q)) (hw : 0 < Knot.wedge ab u v) :
    (M p, fderiv ℝ M p v, fderiv ℝ M p u) ∈ P := by
  obtain ⟨T, -, hTM⟩ := exists_pullback_plane h hq hM
  obtain ⟨b, hb⟩ := hu
  obtain ⟨a, ha⟩ := hv
  have hk : 0 < Knot.wedge ab (T (EuclideanSpace.single 1 1)) (T (EuclideanSpace.single 0 1)) :=
    hab _ _ (by rw [← he, hTM, hTM, h.mem_pairs_iff hq h0]; simp [planeDet])
  rw [hM.1 (hb.symm.trans (hTM b).symm), hM.1 (ha.symm.trans (hTM a).symm),
    wedge_map_plane] at hw
  rw [← ha, ← hb, ← he, h.mem_pairs_iff hq h0]
  exact (mul_pos_iff_of_pos_right hk).1 hw

/-- A differential of a curve in the plane of a parametrisation. -/
theorem exists_plane_tangent
    (hpar : ∀ z ∈ F, ∃ (D : Set E2) (e : E2 → E4) (q : E2), q ∈ D ∧ 0 ≤ q 0 ∧ e q = z ∧
      IsSurfaceParam F C P D e)
    {p : G4} (hp : M p ∈ F) :
    ∃ (D : Set E2) (e : E2 → E4) (q : E2), q ∈ D ∧ 0 ≤ q 0 ∧ e q = M p ∧
      IsSurfaceParam F C P D e ∧
      ∀ {γ : ℝ → E4} {w : E4} {A : Set ℝ} {t : ℝ}, HasDerivWithinAt γ w A t →
        UniqueDiffWithinAt ℝ A t → γ t = M p → (∀ᶠ r in 𝓝[A] t, γ r ∈ F) →
          w ∈ range (fderiv ℝ e q) := by
  obtain ⟨D, e, q, hq, h0, he, h⟩ := hpar _ hp
  obtain ⟨W, ρ, hW, hWm, hρ, hρq, hinv⟩ := h.exists_inverse hq h0
  refine ⟨D, e, q, hq, h0, he, h, fun {γ w A t} hγ hA ht hev => ?_⟩
  rw [he, ← ht] at hWm hρq
  rw [← hρq]
  exact ⟨_, h.fderiv_inverse_of_curve hW hρ hinv hγ hA ⟨ht.symm ▸ hp, hWm⟩ hev⟩

/-- **Positivity along a cylinder.**  Over a link whose cylinder lies in the surface, the pair
(velocity, upward vector) is read as positive at all heights of an interval or at none. -/
theorem mem_pairs_cylinder_iff
    (hpar : ∀ z ∈ F, ∃ (D : Set E2) (e : E2 → E4) (q : E2), q ∈ D ∧ 0 ≤ q 0 ∧ e q = z ∧
      IsSurfaceParam F C P D e)
    {U : Set G4} (hU : IsOpen U) (hM : ContDiffOn ℝ ∞ M U)
    (hMd : ∀ p ∈ U, Bijective (fderiv ℝ M p)) {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (s : ℝ) {J : Set ℝ}
    (hJ : IsPreconnected J) (hJd : UniqueDiffOn ℝ J)
    (hJU : ∀ r, ∀ t ∈ J, (L i r, t) ∈ U ∧ M (L i r, t) ∈ F) {t t' : ℝ} (ht : t ∈ J)
    (ht' : t' ∈ J) :
    (M (L i s, t), fderiv ℝ M (L i s, t) (0, 1),
        fderiv ℝ M (L i s, t) (deriv (L i) s, 0)) ∈ P ↔
      (M (L i s, t'), fderiv ℝ M (L i s, t') (0, 1),
        fderiv ℝ M (L i s, t') (deriv (L i) s, 0)) ∈ P := by
  have hLd : HasDerivAt (L i) (deriv (L i) s) s :=
    ((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
  refine hJ.induction₂ (fun t t' =>
    (M (L i s, t), fderiv ℝ M (L i s, t) (0, 1),
        fderiv ℝ M (L i s, t) (deriv (L i) s, 0)) ∈ P ↔
      (M (L i s, t'), fderiv ℝ M (L i s, t') (0, 1),
        fderiv ℝ M (L i s, t') (deriv (L i) s, 0)) ∈ P)
    (fun t₀ ht₀ => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) ht ht'
  set p : ℝ → G4 := fun r => (L i s, r)
  obtain ⟨hU₀, hF₀⟩ := hJU s t₀ ht₀
  obtain ⟨D, e, q, hq, h0, he, h⟩ := hpar _ hF₀
  obtain ⟨W, ρ, hW, hWm, hρ, -, hinv⟩ := h.exists_inverse hq h0
  rw [he] at hWm
  have hpc : Continuous p := Continuous.prodMk_right _
  -- the two vectors in the plane
  set a : ℝ → E2 := fun r =>
    fderiv ℝ ρ (M (p r)) (fderiv ℝ M (p r) (deriv (L i) s, 0)) with ha
  set b : ℝ → E2 := fun r => fderiv ℝ ρ (M (p r)) (fderiv ℝ M (p r) (0, 1)) with hb
  have hMc : ContinuousOn (fun r => M (p r)) J :=
    hM.continuousOn.comp hpc.continuousOn fun r hr => (hJU s r hr).1
  have hN : J ∩ (fun r => M (p r)) ⁻¹' W ∈ 𝓝[J] t₀ :=
    inter_mem self_mem_nhdsWithin ((hMc t₀ ht₀).preimage_mem_nhdsWithin (hW.mem_nhds hWm))
  have hkey : ∀ r ∈ J ∩ (fun r => M (p r)) ⁻¹' W, planeDet (b r) (a r) ≠ 0 ∧
      ((M (p r), fderiv ℝ M (p r) (0, 1), fderiv ℝ M (p r) (deriv (L i) s, 0)) ∈ P ↔
        0 < planeDet (b r) (a r)) := by
    rintro r ⟨hr, hrW⟩
    obtain ⟨hrU, hrF⟩ := hJU s r hr
    have hd := ((hM.contDiffAt (hU.mem_nhds hrU)).differentiableAt (by simp)).hasFDerivAt
    obtain ⟨hrD, hr0, hre⟩ := hinv _ ⟨hrF, hrW⟩
    have ea : fderiv ℝ e (ρ (M (p r))) (a r) = fderiv ℝ M (p r) (deriv (L i) s, 0) :=
      h.fderiv_inverse_of_curve (γ := fun x => M (L i x, r)) hW hρ hinv
        (hd.comp_hasDerivWithinAt s (hLd.prodMk (hasDerivAt_const s r)).hasDerivWithinAt)
        uniqueDiffWithinAt_univ ⟨hrF, hrW⟩ (Eventually.of_forall fun x => (hJU x r hr).2)
    have eb : fderiv ℝ e (ρ (M (p r))) (b r) = fderiv ℝ M (p r) (0, 1) :=
      h.fderiv_inverse_of_curve (γ := fun x => M (p x)) hW hρ hinv
        (hd.comp_hasDerivWithinAt r
          ((hasDerivAt_const r (L i s)).prodMk (hasDerivAt_id r)).hasDerivWithinAt)
        (hJd r hr) ⟨hrF, hrW⟩ (eventually_of_mem self_mem_nhdsWithin fun x hx => (hJU s x hx).2)
    refine ⟨fun hzero => ?_, ?_⟩
    · obtain ⟨T, -, hTM⟩ := exists_pullback_plane (M := M) h hrD (hMd _ hrU)
      have hw := Knot.wedge_collarCoframe_pos (L.deriv_ne_zero i s)
      rw [(hMd _ hrU).1 (ea.symm.trans (hTM _).symm), (hMd _ hrU).1 (eb.symm.trans (hTM _).symm),
        wedge_map_plane, hzero, zero_mul] at hw
      exact lt_irrefl _ hw
    · have hiff := h.mem_pairs_iff hrD hr0 (b r) (a r)
      rwa [eb, ea, hre] at hiff
  have hcont : ∀ v : G4, ContinuousOn (fun r => fderiv ℝ ρ (M (p r)) (fderiv ℝ M (p r) v))
      (J ∩ (fun r => M (p r)) ⁻¹' W) := fun v =>
    (((hρ.continuousOn_fderiv_of_isOpen hW (by simp)).comp (hMc.mono inter_subset_left)
      fun r hr => hr.2).clm_apply (((hM.continuousOn_fderiv_of_isOpen hU (by simp)).comp
        hpc.continuousOn fun r hr => (hJU s r hr.1).1).clm_apply continuousOn_const))
  have hdet : ContinuousWithinAt (fun r => planeDet (b r) (a r))
      (J ∩ (fun r => M (p r)) ⁻¹' W) t₀ := by
    have hp : ∀ v (j : Fin 2), ContinuousOn
        (fun r => fderiv ℝ ρ (M (p r)) (fderiv ℝ M (p r) v) j)
        (J ∩ (fun r => M (p r)) ⁻¹' W) := fun v j =>
      ((EuclideanSpace.proj j : E2 →L[ℝ] ℝ).continuous.comp_continuousOn (hcont v))
    exact (((hp _ 0).mul (hp _ 1)).sub ((hp _ 1).mul (hp _ 0))) t₀ ⟨ht₀, hWm⟩
  have hev : ∀ᶠ r in 𝓝[J] t₀, (0 < planeDet (b t₀) (a t₀) ↔ 0 < planeDet (b r) (a r)) := by
    rw [← nhdsWithin_inter_of_mem (show (fun r => M (p r)) ⁻¹' W ∈ 𝓝[J] t₀ from
      mem_of_superset hN inter_subset_right)]
    rw [inter_comm]
    rcases lt_or_gt_of_ne (hkey t₀ ⟨ht₀, hWm⟩).1 with hlt | hgt
    · filter_upwards [hdet.eventually (Iio_mem_nhds hlt)] with r hr
      exact ⟨fun h' => absurd h' hlt.not_gt, fun h' => absurd h' (not_lt.2 (le_of_lt hr))⟩
    · filter_upwards [hdet.eventually (Ioi_mem_nhds hgt)] with r hr
      exact ⟨fun _ => hr, fun _ => hgt⟩
  filter_upwards [hev, hN] with r hr hrN
  rw [(hkey t₀ ⟨ht₀, hWm⟩).2, (hkey r hrN).2]
  exact hr

end FloerLinks.LinkedBall

end
