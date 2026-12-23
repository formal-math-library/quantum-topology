/-
Exteriors of links with a map that is the angle around the meridians: the version of the proofs.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceExterior
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Links2.Proofs.Knot.CircleTubes
import Canon.Published2.LinkExterior.MeridionalAngle

/-!
# The exterior of a link with a meridional angle

The proofs about the detection of links use tubes about the components of a link of the sphere, the
exterior of the tubes as a compact side, and a map to the plane that is the angle of the discs of
the tubes near the boundary of the exterior.  In official terms the tubes are a tube of a link with
the same components, the side is its exterior, and the map is the official meridional angle, not
only for this tube but for all the tubes of a radius between one half and two.

## Main results

* `Published2.Links.LinkExterior.forall_isMeridionalAngle_iff`: the condition on the map.
* `Published2.Links.LinkExterior.isLinkExterior_iff`: the whole notion.
-/

open Set Metric
open scoped Manifold ContDiff

namespace Published2.Links.LinkExterior

section Angle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L)

/-- The exterior of the tube of radius `r`. -/
theorem mem_exterior_scale_iff {r : ℝ} (h0 : r ≠ 0) (hr : 0 < r) {x : M} :
    x ∈ (T.scale r h0).exterior ↔ ∀ i t, ∀ w : ℂ, T i (t, w) = x → r ≤ ‖w‖ := by
  constructor
  · rintro hx i t w rfl
    have h : T i (t, w) = T.scale r h0 i (t, w / r) := by
      rw [T.scale_apply, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0)]
    rwa [h, Knot.Tube.apply_mem_exterior_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hr.le, one_le_div hr] at hx
  · intro hx h
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
    have := hx i t (r * w) rfl
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at this
    nlinarith

/-- A continuous map to the plane of absolute value one on the exterior of a tube is the angle of
the discs at the points at a distance between one half and two from the core exactly if it is the
official meridional angle for all tubes of these radii. -/
theorem forall_isMeridionalAngle_iff {φ : M → ℂ} (hφ : Continuous φ)
    (hn : ∀ x ∈ T.exterior, ‖φ x‖ = 1) :
    (∀ r (h0 : r ≠ 0), 1 / 2 < r → r < 2 → ∃ θ : (T.scale r h0).exterior → Circle,
      (∀ x, (θ x : ℂ) = φ x) ∧ Published2.LinkExterior.IsMeridionalAngle _ θ) ↔
      ∀ i t, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 → φ (T i (t, w)) = w / (‖w‖ : ℂ) := by
  constructor
  · intro h i t w h1 h2
    have h0 : ‖w‖ ≠ 0 := by linarith
    obtain ⟨θ, hθ, -, s, hs, hm⟩ := h ‖w‖ h0 h1 h2
    have hw : ‖w / (‖w‖ : ℂ)‖ = 1 := by simp [h0]
    have he : T.scale ‖w‖ h0 i (t, w / ‖w‖) = T i (t, w) := by
      rw [T.scale_apply, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0)]
    have hx : T i (t, w) ∈ (T.scale ‖w‖ h0).exterior := by
      rw [← he, Knot.Tube.apply_mem_exterior_iff, hw]
    have := hm ⟨_, hx⟩ i t _ he (by rwa [hw])
    rw [hθ, hw, Complex.ofReal_one, one_mul] at this
    exact this.symm
  · intro h r h0 h1 h2
    have hr : 0 < r := by linarith
    have hn' : ∀ x ∈ (T.scale r h0).exterior, ‖φ x‖ = 1 := fun x hx => by
      by_cases hx' : x ∈ T.exterior
      · exact hn x hx'
      · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (not_not.1 hx')
        have h3 := (mem_exterior_scale_iff T h0 hr).1 hx i t w rfl
        rw [mem_ball_zero_iff] at hw
        have h4 : ‖w‖ ≠ 0 := by linarith
        rw [h i t w (by linarith) (by linarith), norm_div, Complex.norm_real, norm_norm,
          div_self h4]
    refine ⟨fun x => ⟨φ x, mem_sphere_zero_iff_norm.2 (hn' x x.2)⟩, fun _ => rfl,
      (hφ.comp continuous_subtype_val).subtype_mk _, 2 / r, (one_lt_div hr).2 h2,
      fun x i t w hx hw => ?_⟩
    have h3 : 1 ≤ ‖w‖ := (Knot.Tube.apply_mem_exterior_iff _).1 (hx ▸ x.2)
    have h4 : ‖(r : ℂ) * w‖ = r * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have h5 := h i t (r * w) (by rw [h4]; nlinarith) (by rwa [h4, mul_comm, ← lt_div_iff₀ hr])
    show w = ‖w‖ * φ x
    rw [← hx, T.scale_apply, h5, h4, Complex.ofReal_mul,
      mul_div_mul_left _ _ (by exact_mod_cast h0),
      mul_div_cancel₀ _ (by exact_mod_cast (by linarith : ‖w‖ ≠ 0))]

end Angle

/-- The open solid tori of a tube are the same on the circle and on the line. -/
private theorem image_circleTube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L)
    (i : Fin n) (A : Set ℂ) : T.circleTube i '' (univ ×ˢ A) = T i '' (univ ×ˢ A) := by
  rw [← T.circleTube_comp_exp i, image_comp, prodMap_image_prod, image_id, image_univ,
    Circle.exp_surjective.range_eq]

/-- The exteriors of links in the proofs, in official terms.  The tubes `τ` are the solid tori of a
tube `T` of a link with the same components, the side of `E` is the official exterior of `T`, and on
the exteriors of the tubes of the radii between one half and two the map `φ` is the official
meridional angle.  The other conditions fix the functions that describe `E`. -/
theorem isLinkExterior_iff {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {τ : Fin n → Circle × ℂ → Canon.SphereThree} {E : Canon.Sutured.Piece Canon.SphereThree}
    {φ : Canon.SphereThree → ℂ} :
    FloerLinks.Detection.IsLinkExterior L τ E φ ↔
      ∃ (K : Knot.Link (𝓡 3) Canon.SphereThree n) (T : Knot.Tube K),
        (∀ i, range (K i) = range (L i)) ∧ T.circleTube = τ ∧ E.side = T.exterior ∧
        (∀ i t, ∀ w : ℂ, ‖w‖ < 2 → E.height (T i (t, w)) = ‖w‖ ^ 2 - 1) ∧
        (∀ x ∈ (T.scale 2 two_ne_zero).exterior, 1 ≤ E.height x) ∧ (∀ x, E.sign x = 2) ∧
        E.filled = ∅ ∧ E.IsSheet φ ∧
        ∀ r (h0 : r ≠ 0), 1 / 2 < r → r < 2 → ∃ θ : (T.scale r h0).exterior → Circle,
          (∀ x, (θ x : ℂ) = φ x) ∧ Published2.LinkExterior.IsMeridionalAngle _ θ := by
  have key : ∀ {K : Knot.Link (𝓡 3) Canon.SphereThree n} (T : Knot.Tube K),
      (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ = T.exterior := fun T => by
    simp only [image_circleTube]
    rfl
  constructor
  · intro h
    have hf : CircleTubes.IsSmoothTubeFamily τ :=
      ⟨h.isLocalDiffeomorph, fun i => (h.isOpenEmbedding i).injective, fun hij => h.disjoint hij⟩
    have hs : E.side = hf.tube.exterior := by
      rw [h.side_eq, ← key]
      simp only [hf.circleTube_tube]
    refine ⟨hf.coreLink, hf.tube, fun i => ?_, funext hf.circleTube_tube, hs,
      fun i t w hw => h.height_tube i _ w hw, fun x hx => h.one_le_height x fun i hi => ?_,
      h.sign_eq, h.filled_eq, h.isSheet, ?_⟩
    · rw [← hf.tube.range_circleTube_core i, hf.circleTube_tube, h.range_core]
    · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hi
      exact (mem_ball_zero_iff.1 hw).not_ge <| (mem_exterior_scale_iff _ _ two_pos).1 hx i
        (Complex.arg z) w (congrArg (fun u => τ i (u, w)) (Circle.exp_arg z))
    · refine (forall_isMeridionalAngle_iff _ h.isSheet.contMDiff.continuous fun x hx =>
        h.isSheet.norm_eq_one x (hs.symm.subset hx)).2 fun i t w => h.angle_tube i _ w
  · rintro ⟨K, T, hK, rfl, hs, h1, h2, h3, h4, h5, h6⟩
    rw [forall_isMeridionalAngle_iff _ h5.contMDiff.continuous fun x hx =>
        h5.norm_eq_one x (hs.symm.subset hx)] at h6
    exact ⟨T.isOpenEmbedding_circleTube, T.isLocalDiffeomorph_circleTube,
      fun i j => T.disjoint_range_circleTube, fun i => (T.range_circleTube_core i).trans (hK i),
      hs.trans (key T).symm, fun i z w => h1 i _ w,
      fun x hx => h2 x <| (mem_exterior_scale_iff _ _ two_pos).2 fun i t w hw => not_lt.1 fun hlt =>
        hx i ⟨(Circle.exp t, w), ⟨mem_univ _, mem_ball_zero_iff.2 hlt⟩,
          (T.circleTube_exp i t w).trans hw⟩,
      h3, h4, h5, fun i z w => h6 i _ w⟩

end Published2.Links.LinkExterior
