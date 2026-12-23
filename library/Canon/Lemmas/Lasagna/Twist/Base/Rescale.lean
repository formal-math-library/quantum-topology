/-
Cylinders of different radii.
-/
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.RadialChange
import Canon.Lemmas.Lasagna.Twist.Basic
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Cylinders of different radii

A radial diffeomorphism of `ℝ⁴`, the identity near and outside the unit sphere, carries the ball
of radius `r` to that of radius `r'` and every segment over a point of the sphere to itself.  So
it carries a cylinder of radius `r` over a framed link to one of radius `r'` with the same value,
and a property of the values of all cylinders need be checked at one radius only.

## Main results

* `Lasagna.Diagram.exists_carried_radialChange`: diagrams carried along changes of the radius.
* `Lasagna.Diagram.exists_carried_radius`: the cylinder of the other radius.
* `Lasagna.Theory.exists_cylinder_radius`: it has the same values.
* `Lasagna.Theory.actsBySigns_of_radius`: one radius suffices for signs.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The identity of the sphere maps a link to itself. -/
private theorem isMappedTo_id (K : SphereLink) :
    K.IsMappedTo (Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞) K := by
  simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]

/-- A radial change maps the radii from `a` on onto those from `b` on. -/
private theorem image_Icc_eq {a b : ℝ} {Θ Θ' : ℝ → E4 → E4} {κ κ' : ℝ → ℝ}
    (h : IsRadialChange a b Θ κ) (h' : IsRadialChange b a Θ' κ')
    (hκ : ∀ η ∈ Icc b 1, κ (κ' η) = η) : κ '' Icc a 1 = Icc b 1 :=
  Subset.antisymm h.mapsTo.image_subset fun η hη => ⟨κ' η, h'.mapsTo hη, hκ η hη⟩

/-- **Diagrams are carried along changes of the radius.**  A change of the radius from `a` to `b`
carries a diagram with a centred ball of radius `r` at most `a` to one with a centred ball of
radius `b / a * r`, between the same links. -/
theorem Diagram.exists_carried_radialChange {K M : SphereLink} (E : Diagram (fun _ : Unit => K) M)
    {r a b : ℝ} {Θ : ℝ → E4 → E4} {κ : ℝ → ℝ} (h : IsRadialChange a b Θ κ) (hr : r ∈ Icc 0 a)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p) :
    ∃ (E' : Diagram (fun _ : Unit => K) M) (Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4),
      (∀ x, Φ x = Θ 1 x) ∧ (∀ p ∈ closedBall (0 : E4) 1, (E'.ball ()).toFun p = (b / a * r) • p) ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ ∧
      Φ '' closedBall 0 1 = closedBall 0 1 ∧
      (∀ p : sphere (0 : E4) 1, Φ p = Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞ p) ∧
      IsCarriedTo Φ (Equiv.refl Unit) (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞)
        E.ball (fun _ : Unit => K) E.surface E'.ball (fun _ : Unit => K) E'.surface := by
  obtain ⟨Θ', hΘ', hinv⟩ := h.supported.exists_inverse
  have hiso := isBallIsotopy_of_supportedFamily h.supported
  obtain ⟨E', ⟨hball, hcar, hfr, hn⟩, -⟩ := hiso.exists_image_diagram 1 E
  let Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun x => (hinv 1 x).1
      right_inv := fun x => (hinv 1 x).2
      contMDiff_toFun := (h.supported.contDiff 1).contMDiff
      contMDiff_invFun := (hΘ'.contDiff 1).contMDiff }
  refine ⟨E', Φ, fun _ => rfl, fun p hp => ?_, fun x => ?_, (hiso.bijOn 1).image_eq,
    fun p => hiso.fix_sphere 1 _ p.2, hcar, hfr, hn, fun u => ?_, fun u p => ?_,
    fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => isMappedTo_id K⟩
  · rw [hball () p hp, hb p hp, h.apply_of_le _ (by
      rw [norm_smul, Real.norm_of_nonneg hr.1]
      exact (mul_le_of_le_one_right hr.1 (mem_closedBall_zero_iff.1 hp)).trans hr.2), smul_smul]
  · exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (show mfderiv (𝓡 4) (𝓡 4) Φ x = fderiv ℝ (Θ 1) x from mfderiv_eq_fderiv)
      (h.supported.det_fderiv_pos 1 x)
  · show Θ 1 '' (E.ball u).image = (E'.ball u).image
    rw [Ball.image, Ball.image, image_image]
    exact (image_congr fun p hp => hball u p hp).symm
  · exact (hball u p (sphere_subset_closedBall p.2)).symm

/-- **The cylinder of another radius.**  A positive diffeomorphism which fixes the unit sphere
carries a cylinder of radius `r` to a cylinder of radius `r'`, linearly on the ball and along
the rays outside it. -/
theorem Diagram.exists_carried_radius {K : SphereLink} (E : Diagram (fun _ : Unit => K) K)
    {r r' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p)
    (hc : E.surface.carrier = K.cone r) :
    ∃ (E' : Diagram (fun _ : Unit => K) K) (Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4),
      (∀ p ∈ closedBall (0 : E4) 1, (E'.ball ()).toFun p = r' • p) ∧
      E'.surface.carrier = K.cone r' ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ ∧
      Φ '' closedBall 0 1 = closedBall 0 1 ∧ (∀ p : sphere (0 : E4) 1, Φ p = p) ∧
      (∀ p ∈ closedBall (0 : E4) 1, Φ (r • p) = r' • p) ∧
      (∃ φ : ℝ → ℝ, φ '' Icc r 1 = Icc r' 1 ∧
        ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc r 1, Φ (t • (p : E4)) = φ t • (p : E4)) ∧
      IsCarriedTo Φ (Equiv.refl Unit) (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞)
        E.ball (fun _ : Unit => K) E.surface E'.ball (fun _ : Unit => K) E'.surface := by
  obtain ⟨Θ, Θ', κ, κ', h, h', -, -, hκ⟩ := exists_isRadialChange hr hr'
  obtain ⟨E', Φ, hΦ, hb', hΦo, hball, hsph, hG⟩ :=
    E.exists_carried_radialChange h (right_mem_Icc.2 hr.1.le) hb
  refine ⟨E', Φ, fun p hp => by rw [hb' p hp, div_mul_cancel₀ _ hr.1.ne'], ?_, hΦo, hball,
    fun p => hsph p, fun p hp => ?_,
    ⟨κ, image_Icc_eq h h' hκ, fun p t ht => by
      rw [hΦ]; exact h.apply_smul t (hr.1.le.trans ht.1) _ (norm_eq_of_mem_sphere p)⟩, hG⟩
  · rw [← hG.1, hc, image_congr fun x _ => hΦ x]
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, t, ht, rfl⟩, rfl⟩
      exact ⟨p, hp, κ t, h.mapsTo ht,
        h.apply_smul t (hr.1.le.trans ht.1) _ (norm_eq_of_mem_sphere p)⟩
    · rintro ⟨p, hp, s, hs, rfl⟩
      obtain ⟨t, ht, rfl⟩ := (image_Icc_eq h h' hκ).symm.subset hs
      exact ⟨_, ⟨p, hp, t, ht, rfl⟩,
        h.apply_smul t (hr.1.le.trans ht.1) _ (norm_eq_of_mem_sphere p)⟩
  · rw [hΦ, h.apply_of_le _ (by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le]
      exact mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hp)),
      smul_smul, div_mul_cancel₀ _ hr.1.ne']

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {K : SphereLink}

/-- **Cylinders of every radius have the same values.** -/
theorem exists_cylinder_radius (E : Diagram (fun _ : Unit => K) K) (hE : E.IsCylinder) {r' : ℝ}
    (hr' : r' ∈ Ioo (0 : ℝ) 1) :
    ∃ E' : Diagram (fun _ : Unit => K) K,
      (∀ p ∈ closedBall (0 : E4) 1, (E'.ball ()).toFun p = r' • p) ∧
      E'.surface.carrier = K.cone r' ∧
      ∀ (d : ℤ × ℤ) (x : A.space K d),
        DirectSum.of (fun q => A.space K q) (E'.surface.degree N fun _ => d)
            (A.evaluate E' (fun _ => d) fun _ => x) =
          DirectSum.of (fun q => A.space K q) (E.surface.degree N fun _ => d)
            (A.evaluate E (fun _ => d) fun _ => x) := by
  obtain ⟨r, h0, h1, hb, hc⟩ := hE
  obtain ⟨E', Φ, hb', hc', hΦo, hball, hΦ, -, -, hG⟩ :=
    E.exists_carried_radius ⟨h0, h1⟩ hr' hb hc
  refine ⟨E', hb', hc', fun d x => ?_⟩
  have key := A.evaluate_natural' E E' Φ (Equiv.refl Unit) _ (Diffeomorph.refl _ _ ∞) hG hΦo hball
    hΦ
    (Manifold.Orientation.preserves_diffeomorph_refl _) (isMappedTo_id K) (fun _ => d) (fun _ => d)
    (fun _ => x) (fun _ => x) fun _ => congrArg _ (A.transport_refl' _ _ _ _ _).symm
  rw [koszulSign_of_subsingleton, Units.val_one, one_smul] at key
  exact key.trans (congrArg _ (A.transport_refl' _ _ _ _ _))

/-- **One radius suffices for signs.**  If the cylinders of one radius act by signs, so do
all. -/
theorem actsBySigns_of_radius {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : ∀ E : Diagram (fun _ : Unit => K) K,
      (∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p) → E.surface.carrier = K.cone r →
      ∃ s : R, (s = 1 ∨ s = -1) ∧ ∀ (p : ℤ × ℤ) (x : A.space K p),
        DirectSum.of (fun q => A.space K q) (E.surface.degree N fun _ => p)
            (A.evaluate E (fun _ => p) fun _ => x) =
          s • DirectSum.of (fun q => A.space K q) p x) :
    A.ActsBySigns K := by
  intro E hE
  obtain ⟨E', hb, hc, he⟩ := A.exists_cylinder_radius E hE ⟨hr0, hr1⟩
  obtain ⟨s, hs, h'⟩ := h E' hb hc
  exact ⟨s, hs, fun p x => (he p x).symm.trans (h' p x)⟩

end Theory

end Lasagna

end
