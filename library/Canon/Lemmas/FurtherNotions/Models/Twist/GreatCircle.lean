/-
Every framing of a great circle, and the standard framings of two orthogonal ones, are ignored.
-/
import Canon.Lemmas.Lasagna.Twist.Base.FlatCylinder
import Canon.Lemmas.Lasagna.UnitBall.StraightFrames
import Canon.Models.LasagnaBall.Radial

/-!
# Twisted cylinders over great circles

Over a link in two orthogonal great circles the framing of a cylinder differs from the radial one
by a number of turns along each circle.  Turning each coordinate plane over the radii between `r`
and `1` is a diffeomorphism of the shell that fixes both spheres and keeps the cylinder; where it
turns the radial framing by these numbers, the cylinder acts as the radial one, by the identity.
This is so for one great circle with any framing, and for both with the framings by constant
vectors of the planes.

## Main results

* `Lasagna.Theory.ignoresFraming_of_turns`: the criterion.
* `Lasagna.Theory.ignoresFraming_of_carrier_eq_greatCircle`: one great circle.
* `Lasagna.Theory.ignoresFraming_of_carrier_eq_greatCircles`: the Hopf link of two great circles.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Metric Set Bundle Filter Module

noncomputable section

namespace Lasagna

universe v w

open TurnedPlane

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The angle with `m` turns along the first circle and `k` along the second. -/
def flatAngle (r : ℝ) (m k : ℤ) (x : E4) : ℝ :=
  open scoped Classical in if x 2 = 0 ∧ x 3 = 0 then angle r m x else angle r k x

/-- The great circle of the first two coordinates is connected. -/
theorem isPreconnected_greatCircle :
    IsPreconnected {p : sphere (0 : E4) 1 | (p : E4) 2 = 0 ∧ (p : E4) 3 = 0} := by
  let γ : ℝ → sphere (0 : E4) 1 := fun t =>
    ⟨Real.cos t • EuclideanSpace.single 0 1 + Real.sin t • EuclideanSpace.single 1 1, by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      simp⟩
  have hγ : {p : sphere (0 : E4) 1 | (p : E4) 2 = 0 ∧ (p : E4) 3 = 0} = range γ := by
    ext p
    constructor
    · rintro ⟨h2, h3⟩
      have hn := EuclideanSpace.real_norm_sq_eq (p : E4)
      rw [Fin.sum_univ_four, norm_eq_of_mem_sphere] at hn
      simp [h2, h3] at hn
      let z : ℂ := ⟨(p : E4) 0, (p : E4) 1⟩
      have hz : ‖z‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp only [z]
        linarith
      have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero)
      refine ⟨z.arg, Subtype.ext ?_⟩
      ext i
      fin_cases i <;> simp [γ, Complex.cos_arg hz0, Complex.sin_arg, hz, h2, h3, z]
    · rintro ⟨t, rfl⟩
      simp [γ]
  rw [hγ]
  exact isPreconnected_range (by fun_prop)

/-- The great circle of the last two coordinates is connected. -/
theorem isPreconnected_secondGreatCircle :
    IsPreconnected {p : sphere (0 : E4) 1 | (p : E4) 0 = 0 ∧ (p : E4) 1 = 0} := by
  let σ : sphere (0 : E4) 1 → sphere (0 : E4) 1 := fun p =>
    ⟨swap (p : E4), by rw [mem_sphere_zero_iff_norm, norm_swap, norm_eq_of_mem_sphere]⟩
  have e : {p : sphere (0 : E4) 1 | (p : E4) 0 = 0 ∧ (p : E4) 1 = 0} =
      σ '' {p : sphere (0 : E4) 1 | (p : E4) 2 = 0 ∧ (p : E4) 3 = 0} := by
    ext p
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨σ p, ⟨(swap_apply _).2.2.1.trans h0, (swap_apply _).2.2.2.trans h1⟩,
        Subtype.ext (swap_swap _)⟩
    · rintro ⟨q, ⟨h2, h3⟩, rfl⟩
      exact ⟨(swap_apply _).1.trans h2, (swap_apply _).2.1.trans h3⟩
  rw [e]
  exact isPreconnected_greatCircle.image σ (by fun_prop : Continuous σ).continuousOn

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ}

/-- **The criterion.**  Over a link in the two great circles, connected in each, all cylinders
act by the identity if for all numbers of turns a diffeomorphism fixed on both spheres keeps the
cone and turns the radial framing by them. -/
theorem ignoresFraming_of_turns (A : Theory.{v} R N) {K : SphereLink} (hK : K.IsFlat)
    (h01 : IsPreconnected
      (K.carrier ∩ {p : sphere (0 : E4) 1 | (p : E4) 2 = 0 ∧ (p : E4) 3 = 0}))
    (h23 : IsPreconnected
      (K.carrier ∩ {p : sphere (0 : E4) 1 | (p : E4) 0 = 0 ∧ (p : E4) 1 = 0}))
    (hturn : ∀ r : ℝ, 0 < r → r < 1 → ∀ (m k : ℤ) (n₀ : E4 → E4),
      (∀ x ∈ K.cone r, (⟨x, n₀ x⟩ : TangentBundle (𝓡 4) E4) ∈ K.coneFraming r) →
      ∃ f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
        (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f ∧
        (∀ x, ‖x‖ ≤ r ∨ 1 ≤ ‖x‖ → f x = x) ∧ f '' K.cone r = K.cone r ∧
        ∀ x ∈ K.cone r, flatCode (f x) (fderiv ℝ f x (n₀ x)) =
          flatCode (f x) (n₀ (f x)) *
            Complex.exp ((flatAngle r m k (f x) : ℝ) * Complex.I)) :
    A.IgnoresFraming K := by
  classical
  intro E hE d z
  obtain ⟨r, h0, h1, hbE, hcE⟩ := hE
  change E.surface.carrier = K.cone r at hcE
  obtain ⟨E0, hE0, hb0⟩ := Diagram.exists_isRadial K h0 h1
  obtain ⟨r', hst, hb'⟩ := hE0.exists_isStraight
  obtain rfl : r = r' := by
    have he : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ closedBall (0 : E4) 1 := by simp
    have h := congrArg (fun x : E4 => x 0) ((hb' _ he).symm.trans (hb0 _ he))
    simpa using h.symm
  have hc0 : E0.surface.carrier = K.cone r := by
    obtain ⟨r'', -, -, hb'', hc'', -⟩ := hE0
    have he : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ closedBall (0 : E4) 1 := by simp
    have h := congrArg (fun x : E4 => x 0) ((hb'' _ he).symm.trans (hb0 _ he))
    obtain rfl : r = r'' := by simpa using h.symm
    exact hc''
  have hfr0 : E0.surface.frames = K.coneFrames r := by
    rw [← hst.frames_inter, eq_comm, inter_eq_left]
    exact fun q hq =>
      (hK.mem_cone h0 (hc0 ▸ (E0.surface.proj_mem_carrier_of_mem_frames hq).1)).2.1
  obtain ⟨n, hnc, hnn, hnt⟩ := E.surface.exists_framingField
  obtain ⟨n₀, hn₀c, hn₀n, hn₀t⟩ := E0.surface.exists_framingField
  rw [hcE] at hnc
  rw [hc0] at hn₀c
  have hframe : ∀ D : Diagram (fun _ : Unit => K) K, D.surface.carrier = K.cone r →
      D.surface.frames = K.coneFrames r := fun D hD =>
    (D.frames_eq_of_cone h1.le E0 hD hc0).trans hfr0
  have hne := fun x hx => hK.flatCode_ne_zero (n := n) (S := E.surface) h0 (hframe E hcE) hnt
    (x := x) hx
  have hne₀ := fun x hx => hK.flatCode_ne_zero (n := n₀) (S := E0.surface) h0 hfr0 hn₀t
    (x := x) hx
  have hn₀cone : ∀ x ∈ K.cone r, (⟨x, n₀ x⟩ : TangentBundle (𝓡 4) E4) ∈ K.coneFraming r :=
    fun x hx => hst.normal_inter.subset ⟨hn₀n.symm.subset ⟨x, hc0 ▸ hx, rfl⟩,
      (hK.mem_cone h0 hx).2.1⟩
  have hsph : (E.ball ()).sphereMap = (E0.ball ()).sphereMap := funext fun p =>
    (hbE _ (sphere_subset_closedBall p.2)).trans (hb0 _ (sphere_subset_closedBall p.2)).symm
  have hends : ∀ p ∈ K.carrier, (p : E4) ∈ E.surface.boundary ∧
      r • (p : E4) ∈ E.surface.boundary := fun p hp => by
    rw [E.boundary_eq']
    exact ⟨.inl ⟨p, hp, rfl⟩,
      .inr (mem_iUnion.2 ⟨(), p, hp, hbE _ (sphere_subset_closedBall p.2)⟩)⟩
  have hbd := fun x hx => E.vectorField_eq_of_mem_boundary E0 hsph hnn hn₀n (x := x) hx
  let q : E4 → ℂ := fun x => flatCode x (n x) / flatCode x (n₀ x)
  have hclosed : IsClosed (K.cone r) := hcE ▸ E.surface.isClosed_carrier_and_boundary_subset.1
  have hcode : ∀ {u : E4 → E4}, ContinuousOn u (K.cone r) →
      ContinuousOn (fun x => flatCode x (u x)) (K.cone r) := fun hu =>
    hK.continuousOn_ite h0 continuous_id hclosed (fun x hx => hx)
      (continuous_code.comp_continuousOn hu)
      ((continuous_code.comp swap.continuous).comp_continuousOn hu)
  obtain ⟨t, ℓ, htc, hℓc, hℓexp, hℓb⟩ := SphereLink.exists_cone_log h0 h1 (q := q)
    ((hcode hnc).div (hcode hn₀c) hne₀)
    (fun x hx => div_ne_zero (hne x hx) (hne₀ x hx))
    (fun p hp => by
      simp only [q, hbd _ (hends p hp).1]
      exact div_self (hne₀ _ ⟨p, hp, 1, ⟨h1.le, le_rfl⟩, (one_smul ℝ _).symm⟩))
    (fun p hp => by
      simp only [q, hbd _ (hends p hp).2]
      exact div_self (hne₀ _ ⟨p, hp, r, ⟨le_rfl, h1.le⟩, rfl⟩))
  have hconst : ∀ S : Set (sphere (0 : E4) 1), IsPreconnected (K.carrier ∩ S) →
      ∃ m : ℤ, ∀ p : K.carrier, (p : sphere (0 : E4) 1) ∈ S → t p = m := by
    intro S hS
    have hS' : IsPreconnected {p : K.carrier | (p : sphere (0 : E4) 1) ∈ S} := by
      show IsPreconnected (Subtype.val ⁻¹' S : Set K.carrier)
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
      exact hS
    by_cases hne : ∃ p : K.carrier, (p : sphere (0 : E4) 1) ∈ S
    · obtain ⟨p₀, hp₀⟩ := hne
      exact ⟨t p₀, fun p hp => hS'.constant htc.continuousOn hp hp₀⟩
    · exact ⟨0, fun p hp => absurd ⟨p, hp⟩ hne⟩
  obtain ⟨m, hm⟩ := hconst _ h01
  obtain ⟨k, hk⟩ := hconst _ h23
  obtain ⟨f, hfo, hfix, hcone, hfcode⟩ := hturn r h0 h1 m k n₀ hn₀cone
  obtain ⟨E1, hb1, hc1, hn1, hval⟩ := A.exists_pushed_cylinder h0 h1 hE0 hb0 hc0 f hfo hfix hcone
  obtain ⟨n₁, hn₁c, hn₁n, hn₁t⟩ := E1.surface.exists_framingField
  rw [hc1] at hn₁c
  have hn₁ : ∀ y ∈ K.cone r, flatCode y (n₁ y) =
      flatCode y (n₀ y) * Complex.exp ((flatAngle r m k y : ℝ) * Complex.I) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hcone.symm.subset hy
    rw [← hfcode x hx]
    refine congrArg _ ?_
    have hmem : tangentMap (𝓡 4) (𝓡 4) f ⟨x, n₀ x⟩ ∈ E1.surface.normal :=
      hn1.symm.subset (mem_image_of_mem _ (hn₀n.symm.subset ⟨x, hc0 ▸ hx, rfl⟩))
    rw [hn₁n, tangentMap_euclidean_apply] at hmem
    obtain ⟨w, -, hw⟩ := hmem
    obtain rfl : w = f x := congrArg TotalSpace.proj hw
    exact eq_of_heq ((TotalSpace.mk.injEq _ _ _ _).mp hw).2
  refine Eq.trans ?_ (hval d z)
  have hangle : ContinuousOn (flatAngle r m k) (K.cone r) :=
    hK.continuousOn_ite h0 continuous_id hclosed (fun x hx => hx)
      (contDiff_angle h0 h1 m).continuous.continuousOn
      (contDiff_angle h0 h1 k).continuous.continuousOn
  have hiso := E.isIsotopicRel_of_flatCode hK h0 E1 hbE hb1 hcE hc1 (hframe E hcE)
    (hframe E1 hc1) hnc hn₁c hnn hn₁n hn₁t
    (ℓ := fun x => ℓ x - (flatAngle r m k x : ℝ) * Complex.I)
    (hℓc.sub ((Complex.continuous_ofReal.comp_continuousOn hangle).mul continuousOn_const))
    (fun x hx => by
      rw [hn₁ x hx, mul_assoc, ← Complex.exp_add, add_sub_cancel, hℓexp x hx]
      exact (mul_div_cancel₀ _ (hne₀ x hx)).symm)
    fun p hp => ?_
  · exact (A.evaluate_isotopic' E E1 hiso _ _).symm
  · obtain ⟨e1, er⟩ := hℓb ⟨p, hp⟩
    have hn : ‖r • (p : E4)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h0.le]
    constructor
    · show ℓ (p : E4) - _ = 0
      rw [e1, flatAngle]
      simp [angle_of_one_le h1 _ (norm_eq_of_mem_sphere p).ge]
    · show ℓ (r • (p : E4)) - (flatAngle r m k (r • (p : E4)) : ℂ) * Complex.I = 0
      rw [er, flatAngle]
      by_cases h : (p : E4) 2 = 0 ∧ (p : E4) 3 = 0
      · rw [if_pos ⟨by simp [h.1], by simp [h.2]⟩, angle_of_le h1 _ hn.le, hm ⟨p, hp⟩ h]
        push_cast
        ring
      · rw [if_neg fun h' => h ⟨by simpa [h0.ne'] using h'.1, by simpa [h0.ne'] using h'.2⟩,
          angle_of_le h1 _ hn.le, hk ⟨p, hp⟩ ((hK p hp).resolve_left h)]
        push_cast
        ring

/-- **A great circle with any framing.**  All cylinders over it act by the identity. -/
theorem ignoresFraming_of_carrier_eq_greatCircle (A : Theory.{v} R N) {K : SphereLink}
    (hK : K.carrier = {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (p : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (p : EuclideanSpace ℝ (Fin 4)) 3 = 0}) :
    A.IgnoresFraming K := by
  have hflat : K.IsFlat := fun p hp => .inl (hK.subset hp)
  have hplane : ∀ (r : ℝ), ∀ x ∈ K.cone r, x 2 = 0 ∧ x 3 = 0 := by
    rintro r _ ⟨p, hp, t, -, rfl⟩
    rw [hK] at hp
    exact ⟨by simp [hp.1], by simp [hp.2]⟩
  refine A.ignoresFraming_of_turns hflat ?_ ?_ fun r h0 h1 m k n₀ _ => ?_
  · rw [hK, inter_self]
    exact isPreconnected_greatCircle
  · convert isPreconnected_empty
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    exact SphereLink.not_both_planes (ne_zero_of_mem_unit_sphere p) (hK.subset hp.1) hp.2
  · obtain ⟨f, hfo, hf, hfix, hfd, -⟩ := exists_turn h0 h1 m
    have hfx : ∀ x ∈ K.cone r, f x = x := fun x hx => by
      rw [hf, turn_of_first (hplane r x hx).1 (hplane r x hx).2]
    refine ⟨f, hfo, hfix, (image_congr hfx).trans (image_id _), fun x hx => ?_⟩
    obtain ⟨h2, h3⟩ := hplane r x hx
    rw [hfx x hx, hfd x h2 h3, flatCode, if_pos ⟨h2, h3⟩, flatCode, if_pos ⟨h2, h3⟩, flatAngle,
      if_pos ⟨h2, h3⟩, code_turn]

/-- **The Hopf link of two great circles, framed by constant vectors.**  On each circle the
framing is a vector of the plane of the other circle, and all cylinders act by the identity. -/
theorem ignoresFraming_of_carrier_eq_greatCircles (A : Theory.{v} R N) {K : SphereLink}
    (hK : K.carrier = {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ((p : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (p : EuclideanSpace ℝ (Fin 4)) 3 = 0) ∨
        ((p : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (p : EuclideanSpace ℝ (Fin 4)) 1 = 0)})
    {a b : EuclideanSpace ℝ (Fin 4)} (ha0 : a 0 = 0) (ha1 : a 1 = 0) (hb2 : b 2 = 0)
    (hb3 : b 3 = 0)
    (hfa : ∀ v ∈ K.framing, (v.proj : EuclideanSpace ℝ (Fin 4)) 2 = 0 →
      (v.proj : EuclideanSpace ℝ (Fin 4)) 3 = 0 → sphereVec v = a)
    (hfb : ∀ v ∈ K.framing, (v.proj : EuclideanSpace ℝ (Fin 4)) 0 = 0 →
      (v.proj : EuclideanSpace ℝ (Fin 4)) 1 = 0 → sphereVec v = b) : A.IgnoresFraming K := by
  classical
  have hflat : K.IsFlat := fun p hp => hK.subset hp
  refine A.ignoresFraming_of_turns hflat ?_ ?_ fun r h0 h1 m k n₀ hn₀ => ?_
  · rw [hK, inter_eq_right.2 fun p hp => .inl hp]
    exact isPreconnected_greatCircle
  · rw [hK, inter_eq_right.2 fun p hp => .inr hp]
    exact isPreconnected_secondGreatCircle
  obtain ⟨f, hfo, hn, hfix, hpl, hf1, hf2⟩ := exists_turn_both h0 h1 m k
  have hmem : ∀ x : E4, x ∈ K.cone r ↔
      ‖x‖ ∈ Icc r 1 ∧ ((x 2 = 0 ∧ x 3 = 0) ∨ (x 0 = 0 ∧ x 1 = 0)) := by
    refine fun x => ⟨fun hx => ?_, fun ⟨hx, hp⟩ => ?_⟩
    · refine ⟨?_, (hflat.mem_cone h0 hx).2.2⟩
      obtain ⟨p, -, t, ht, rfl⟩ := hx
      rwa [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (h0.le.trans ht.1)]
    · have hne : ‖x‖ ≠ 0 := (h0.trans_le hx.1).ne'
      refine ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, hne]⟩, ?_, ‖x‖, hx, by simp [smul_smul, hne]⟩
      rw [hK]
      rcases hp with h | h
      · exact .inl ⟨by simp [h.1], by simp [h.2]⟩
      · exact .inr ⟨by simp [h.1], by simp [h.2]⟩
  have hn₀v : ∀ x ∈ K.cone r, ((x 2 = 0 ∧ x 3 = 0) → n₀ x = ‖x‖ • a) ∧
      ((x 0 = 0 ∧ x 1 = 0) → n₀ x = ‖x‖ • b) := by
    intro x hx
    obtain ⟨v, hv, t, ht, e⟩ := hn₀ x hx
    have ht0 : t ≠ 0 := (h0.trans_le ht.1).ne'
    have ep : x = t • (v.proj : E4) := congrArg TotalSpace.proj e
    have ev : n₀ x = t • sphereVec v := eq_of_heq (TotalSpace.ext_iff.1 e).2
    have hnt : ‖x‖ = t := by
      rw [ep, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (h0.le.trans ht.1)]
    constructor <;> intro h <;> rw [ev, hnt]
    · rw [ep] at h
      rw [hfa v hv (by simpa [ht0] using h.1) (by simpa [ht0] using h.2)]
    · rw [ep] at h
      rw [hfb v hv (by simpa [ht0] using h.1) (by simpa [ht0] using h.2)]
  have hmaps : ∀ x, f x ∈ K.cone r ↔ x ∈ K.cone r := fun x => by
    rw [hmem, hmem, hn, (hpl x).1, (hpl x).2]
  refine ⟨f, hfo, hfix, Subset.antisymm (image_subset_iff.2 fun x hx => (hmaps x).2 hx)
    fun y hy => ⟨f.symm y, (hmaps _).1 (by rwa [f.apply_symm_apply]), f.apply_symm_apply y⟩,
    fun x hx => ?_⟩
  obtain ⟨hne, -, hp⟩ := hflat.mem_cone h0 hx
  obtain ⟨hfe, hxe⟩ := hn₀v x hx
  obtain ⟨hfe', hxe'⟩ := hn₀v (f x) ((hmaps x).2 hx)
  rcases hp with hp | hp
  · have hfp := (hpl x).1.2 hp
    rw [hfe hp, hf1 x _ hp.1 hp.2 (by simp [ha0]) (by simp [ha1]) hne, hfe' hfp, hn, flatCode,
      if_pos hfp, flatCode, if_pos hfp, flatAngle, if_pos hfp, code_turn,
      angle_eq_of_norm_eq (hn x).symm]
  · have hfp := (hpl x).2.2 hp
    have hnot : ¬(f x 2 = 0 ∧ f x 3 = 0) := fun h =>
      SphereLink.not_both_planes (hflat.mem_cone h0 ((hmaps x).2 hx)).1 h hfp
    rw [hxe hp, hf2 x _ hp.1 hp.2 (by simp [hb2]) (by simp [hb3]) hne, hxe' hfp, hn, flatCode,
      if_neg hnot, flatCode, if_neg hnot, flatAngle, if_neg hnot, swap_swap, code_turn,
      angle_eq_of_norm_eq (hn x).symm]

end Theory

end Lasagna

end
