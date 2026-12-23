/-
Tubes of knots of three-space and of their mirror images.
-/
import Canon.Knot.Peripheral
import Canon.Knot.SolidTorusOrientation
import Canon.Knot.Standard
import Canon.Knot.Stereographic
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.SphereDegree
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Tubes of mirror images

The reflection of three-space carries a tube of a knot, with one of its two factors reversed, to a
tube of the mirror image that has the same orientation.  The isomorphism of the knot groups that the
reflection induces inverts the meridian and keeps the longitude, or inverts the longitude and keeps
the meridian.

## Main results

* `FurtherProofs.ConormalTorus.exists_tube_mirror_longitude`
* `FurtherProofs.ConormalTorus.exists_tube_mirror_meridian`
-/

open Knot Metric Set Topology

namespace FurtherProofs.ConormalTorus

section Group

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism induces an isomorphism of the fundamental groups at corresponding points. -/
theorem exists_mulEquiv_of_homeomorph (H : X ≃ₜ Y) {x : X} {y : Y} (h : H x = y) :
    ∃ E : FundamentalGroup X x ≃* FundamentalGroup Y y, ∀ γ : Path x x,
      E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((γ.map H.continuous).cast h.symm h.symm)) := by
  subst h
  exact ⟨MulEquiv.ofBijective (FundamentalGroup.map (H : C(X, Y)) x)
    ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv
      H.toHomotopyEquiv).fullyFaithfulFunctor.map_bijective _ _), fun γ => rfl⟩

/-- The parallel and the meridian of a tube commute. -/
theorem commute_parallel_meridian {K : Set X} {ν : Circle × closedBall (0 : ℂ) 1 → X}
    (h : IsTube K ν) (p : Circle × Circle) : Commute (h.parallel p) (h.meridian p) :=
  FundamentalGroup.torus_commute (f := h.boundaryTorus) h.boundaryTorus.continuous p.1 p.2
    ((torusParallelLoop p).map h.boundaryTorus.continuous)
    ((torusMeridianLoop p).map h.boundaryTorus.continuous) (fun _ => rfl) fun _ => rfl

/-- An isomorphism of knot groups that carries meridian and parallel to meridian and parallel up to
signs carries the longitude to the longitude with the sign of the parallel. -/
theorem map_longitude_of_zpow {K : Set X} {L : Set Y} {ν : Circle × closedBall (0 : ℂ) 1 → X}
    {ρ : Circle × closedBall (0 : ℂ) 1 → Y} (h : IsTube K ν) (h' : IsTube L ρ)
    {p q : Circle × Circle}
    (e : FundamentalGroup ↥Kᶜ (h.boundaryTorus p) ≃* FundamentalGroup ↥Lᶜ (h'.boundaryTorus q))
    (σ τ : ℤˣ) (hm : e (h.meridian p) = h'.meridian q ^ (σ : ℤ))
    (hp : e (h.parallel p) = h'.parallel q ^ (τ : ℤ)) :
    e (h.longitude p) = h'.longitude q ^ (τ : ℤ) := by
  have hσ : (σ : ℤ) * σ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hτ : (τ : ℤ) * τ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hE : ∀ n : ℤ, e (h.parallel p * h.meridian p ^ n) =
      (h'.parallel q * h'.meridian q ^ (τ * σ * n : ℤ)) ^ (τ : ℤ) := fun n => by
    rw [((commute_parallel_meridian h' q).zpow_right _).mul_zpow, map_mul, map_zpow, hm, hp,
      ← zpow_mul, ← zpow_mul]
    congr 2
    linear_combination -(σ * n : ℤ) * hτ
  have hP : ∀ n : ℤ, Abelianization.of (h.parallel p * h.meridian p ^ n) = 1 ↔
      Abelianization.of (h'.parallel q * h'.meridian q ^ (τ * σ * n : ℤ)) = 1 := fun n => by
    rw [← map_eq_one_iff _ e.abelianizationCongr.injective, abelianizationCongr_of, hE, map_zpow]
    refine ⟨fun h1 => ?_, fun h1 => by rw [h1, one_zpow]⟩
    rw [← zpow_one (Abelianization.of _), ← hτ, zpow_mul, h1, one_zpow]
  have hinv : ∀ n : ℤ, (τ * σ * (τ * σ * n) : ℤ) = n := fun n => by
    linear_combination (σ * σ * n : ℤ) * hτ + n * hσ
  unfold IsTube.longitude
  by_cases hn : ∃! n : ℤ, Abelianization.of (h.parallel p * h.meridian p ^ n) = 1
  · have hn' : ∃! n : ℤ, Abelianization.of (h'.parallel q * h'.meridian q ^ n) = 1 := by
      obtain ⟨n, h1, h2⟩ := hn
      refine ⟨τ * σ * n, (hP n).1 h1, fun m hm => ?_⟩
      have := h2 (τ * σ * m) ((hP _).2 (by rwa [hinv]))
      rw [← this, hinv]
    rw [dif_pos hn, dif_pos hn', hE,
      hn'.unique ((hP _).1 (Classical.choose_spec hn.exists)) (Classical.choose_spec hn'.exists)]
  · have hn' : ¬ ∃! n : ℤ, Abelianization.of (h'.parallel q * h'.meridian q ^ n) = 1 := by
      rintro ⟨n, h1, h2⟩
      refine hn ⟨τ * σ * n, (hP _).2 (by rwa [hinv]), fun m hm => ?_⟩
      rw [← h2 _ ((hP m).1 hm), hinv]
    rw [dif_neg hn, dif_neg hn', map_one, one_zpow]

end Group

variable {K : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : Circle × closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)}
  {e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1}

/-- The reflected tube, after an involution of the solid torus that keeps the core, is a tube of the
mirror image. -/
theorem isTube_mirror (h : IsTube K ν) (hc : Continuous e) (hinv : Function.Involutive e)
    (hcore : ∀ p : Circle × closedBall (0 : ℂ) 1, (p.2 : ℂ) = 0 → ((e p).2 : ℂ) = 0) :
    IsTube (mirrorMap '' K) (mirrorMap ∘ ν ∘ e) := by
  refine ⟨mirrorMap.toHomeomorph.isEmbedding.comp
    (h.1.comp (hc.isClosedEmbedding hinv.injective).isEmbedding), ?_, ?_⟩
  · have he : e '' {p | (p.2 : ℂ) = 0} = {p | (p.2 : ℂ) = 0} := by
      ext q
      exact ⟨fun ⟨p, hp, hq⟩ => hq ▸ hcore p hp, fun hq => ⟨e q, hcore q hq, hinv q⟩⟩
    rw [image_comp, image_comp, he, h.2.1]
  · obtain ⟨O, hO, hKO, hOr⟩ := mem_nhdsSet_iff_exists.1 h.2.2
    refine mem_nhdsSet_iff_exists.2
      ⟨_, mirrorMap.toHomeomorph.isOpenMap O hO, image_mono hKO, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := hOr hx
    exact ⟨e y, congrArg (fun z => mirrorMap (ν z)) (hinv y)⟩

/-- The reflection of three-space goes to a coordinate reflection of the three-sphere. -/
theorem stereoInv_mirrorMap (x : EuclideanSpace ℝ (Fin 3)) :
    (stereoInv (mirrorMap x) : EuclideanSpace ℝ (Fin 4)) =
      SphereDegree.coordReflection 2 (stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
  have hn : ‖mirrorMap x‖ = ‖x‖ := by
    rw [mirrorMap_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hv : stereoVec (mirrorMap x) = SphereDegree.coordReflection 2 (stereoVec x) := by
    ext i
    rw [SphereDegree.coordReflection_apply]
    fin_cases i <;> simp [stereoVec, hn]
    all_goals simp [mirrorMap_apply]
  show ‖stereoVec (mirrorMap x)‖⁻¹ • stereoVec (mirrorMap x) = _
  rw [hv, LinearIsometryEquiv.norm_map, ← map_smul]
  rfl

/-- The reflected tube, after an involution of the solid torus that reverses one factor, has the
orientation of the tube. -/
theorem preservesOrientation_mirror (h : PreservesOrientation (stereoInv ∘ ν)) {i : Fin 4}
    (hi : i ≠ 0) (he : ∀ v : EuclideanSpace ℝ (Fin 4),
      e (Circle.exp (v 1), discPoint ⟨v 2, v 3⟩) =
        (Circle.exp (SphereDegree.coordReflection i v 1),
          discPoint ⟨SphereDegree.coordReflection i v 2, SphereDegree.coordReflection i v 3⟩)) :
    PreservesOrientation (stereoInv ∘ mirrorMap ∘ ν ∘ e) := by
  intro u h0 hu
  set B : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    SphereDegree.coordReflection i with hB
  set A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    SphereDegree.coordReflection 2 with hA
  have hB0 : ∀ v, B v 0 = v 0 := fun v => by
    rw [hB, SphereDegree.coordReflection_apply, if_neg hi.symm]
  have hBB : ∀ v, B (B v) = v := fun v => by
    ext j
    rw [hB, SphereDegree.coordReflection_apply, SphereDegree.coordReflection_apply]
    split_ifs <;> simp
  have hsq : ∀ v : EuclideanSpace ℝ (Fin 4), B v 2 ^ 2 + B v 3 ^ 2 = v 2 ^ 2 + v 3 ^ 2 := by
    intro v
    rw [hB, SphereDegree.coordReflection_apply, SphereDegree.coordReflection_apply]
    split_ifs <;> ring
  have h1 := (h (B u) (by rwa [hB0]) (by rwa [hsq])).conj B.toContinuousLinearEquiv
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      (B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
  have hdet : L.det = 1 := by
    show LinearMap.det ((A.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      (B.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) = 1
    rw [LinearMap.det_comp, SphereDegree.det_coordReflection, SphereDegree.det_coordReflection]
    norm_num
  have h2 := (L.isOrientationPreservingAt_of_det_pos (by rw [hdet]; norm_num) _).comp h1
  have hBu : B.toContinuousLinearEquiv (B u) = u := hBB u
  rw [hBu] at h2
  convert h2 using 1
  funext v
  have hsymm : B.toContinuousLinearEquiv.symm v = B v := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact (hBB v).symm
  show v 0 • (stereoInv (mirrorMap (ν (e (Circle.exp (v 1), discPoint ⟨v 2, v 3⟩)))) :
    EuclideanSpace ℝ (Fin 4)) = A (B (B (B.toContinuousLinearEquiv.symm v 0 •
      (stereoInv (ν (Circle.exp (B.toContinuousLinearEquiv.symm v 1),
        discPoint ⟨B.toContinuousLinearEquiv.symm v 2, B.toContinuousLinearEquiv.symm v 3⟩)) :
          EuclideanSpace ℝ (Fin 4)))))
  rw [hsymm, hBB, hB0, he, stereoInv_mirrorMap, map_smul]

/-- The complement of a knot and that of its mirror image. -/
theorem exists_mulEquiv_mirror (h : IsTube K ν) (h' : IsTube (mirrorMap '' K) (mirrorMap ∘ ν ∘ e))
    {p q : Circle × Circle} (hpq : e (torusInclusion q) = torusInclusion p) :
    ∃ E : FundamentalGroup ↥Kᶜ (h.boundaryTorus p) ≃*
        FundamentalGroup ↥(mirrorMap '' K)ᶜ (h'.boundaryTorus q),
      ∀ (a : Path p p) (b : Path q q), (∀ t, e (torusInclusion (b t)) = torusInclusion (a t)) →
        E (FundamentalGroup.map h.boundaryTorus p
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))) =
        FundamentalGroup.map h'.boundaryTorus q
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b)) := by
  let H : ↥Kᶜ ≃ₜ ↥(mirrorMap '' K)ᶜ := mirrorMap.toHomeomorph.subtype fun x =>
    not_congr (mirrorMap.injective.mem_set_image).symm
  have hH : H (h.boundaryTorus p) = h'.boundaryTorus q :=
    Subtype.ext (congrArg (fun z => mirrorMap (ν z)) hpq.symm)
  obtain ⟨E, hE⟩ := exists_mulEquiv_of_homeomorph H hH
  refine ⟨E, fun a b hab => (hE (a.map h.boundaryTorus.continuous)).trans ?_⟩
  refine congrArg (fun c => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))
    (Path.ext (funext fun t => Subtype.ext ?_) : _ = b.map h'.boundaryTorus.continuous)
  exact congrArg (fun z => mirrorMap (ν z)) (hab t).symm

/-- A loop that runs around the circle in the other direction. -/
theorem exp_symm (t : unitInterval) :
    Circle.exp (2 * Real.pi * (unitInterval.symm t : ℝ)) = (Circle.exp (2 * Real.pi * t))⁻¹ := by
  rw [unitInterval.coe_symm_eq, mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div]

/-- A tube of the mirror image with the orientation of the given tube: the isomorphism of the knot
groups keeps the meridian and inverts the longitude. -/
theorem exists_tube_mirror_longitude (h : IsTube K ν) (hor : PreservesOrientation (stereoInv ∘ ν))
    (p : Circle × Circle) :
    ∃ (ρ : Circle × closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3))
      (h' : IsTube (mirrorMap '' K) ρ) (q : Circle × Circle),
      PreservesOrientation (stereoInv ∘ ρ) ∧
      ∃ E : FundamentalGroup ↥Kᶜ (h.boundaryTorus p) ≃*
          FundamentalGroup ↥(mirrorMap '' K)ᶜ (h'.boundaryTorus q),
        E (h.meridian p) = h'.meridian q ∧ E (h.longitude p) = (h'.longitude q)⁻¹ := by
  let e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1 := fun x => (x.1⁻¹, x.2)
  have h' : IsTube (mirrorMap '' K) (mirrorMap ∘ ν ∘ e) :=
    isTube_mirror h (by fun_prop) (fun x => Prod.ext (inv_inv _) rfl) fun _ hx => hx
  obtain ⟨E, hE⟩ := exists_mulEquiv_mirror h h' (p := p) (q := (p.1⁻¹, p.2))
    (Prod.ext (inv_inv _) rfl)
  have hm : E (h.meridian p) = h'.meridian (p.1⁻¹, p.2) ^ ((1 : ℤˣ) : ℤ) := by
    rw [Units.val_one, zpow_one]
    exact hE _ (torusMeridianLoop _) fun t => Prod.ext (inv_inv _) rfl
  have hl : E (h.parallel p) = h'.parallel (p.1⁻¹, p.2) ^ ((-1 : ℤˣ) : ℤ) := by
    rw [Units.val_neg, Units.val_one, zpow_neg_one]
    refine (hE _ (torusParallelLoop _).symm fun t => Prod.ext ?_ rfl).trans
      (map_inv (FundamentalGroup.map h'.boundaryTorus _)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusParallelLoop _))))
    show (p.1⁻¹ * Circle.exp (2 * Real.pi * (unitInterval.symm t : ℝ)))⁻¹ =
      p.1 * Circle.exp (2 * Real.pi * t)
    rw [exp_symm, ← mul_inv, inv_inv]
  refine ⟨_, h', _, preservesOrientation_mirror hor (i := 1) (by decide) fun v => ?_, E, ?_, ?_⟩
  · simp [e, SphereDegree.coordReflection_apply]
  · rw [hm, Units.val_one, zpow_one]
  · rw [map_longitude_of_zpow h h' E _ _ hm hl, Units.val_neg, Units.val_one, zpow_neg_one]

/-- A tube of the mirror image with the orientation of the given tube: the isomorphism of the knot
groups inverts the meridian and keeps the longitude. -/
theorem exists_tube_mirror_meridian (h : IsTube K ν) (hor : PreservesOrientation (stereoInv ∘ ν))
    (p : Circle × Circle) :
    ∃ (ρ : Circle × closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3))
      (h' : IsTube (mirrorMap '' K) ρ) (q : Circle × Circle),
      PreservesOrientation (stereoInv ∘ ρ) ∧
      ∃ E : FundamentalGroup ↥Kᶜ (h.boundaryTorus p) ≃*
          FundamentalGroup ↥(mirrorMap '' K)ᶜ (h'.boundaryTorus q),
        E (h.meridian p) = (h'.meridian q)⁻¹ ∧ E (h.longitude p) = h'.longitude q := by
  let e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1 := fun x =>
    (x.1, ⟨(starRingEnd ℂ) (x.2 : ℂ), by
      rw [mem_closedBall_zero_iff, RCLike.norm_conj]
      exact mem_closedBall_zero_iff.1 x.2.2⟩)
  have he : Function.Involutive e := fun x => Prod.ext rfl (Subtype.ext (Complex.conj_conj _))
  have hc : Continuous e := continuous_fst.prodMk
    ((Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have h' : IsTube (mirrorMap '' K) (mirrorMap ∘ ν ∘ e) :=
    isTube_mirror h hc he fun x hx => by
      show (starRingEnd ℂ) (x.2 : ℂ) = 0
      rw [hx, map_zero]
  have htor : ∀ z w : Circle, e (torusInclusion (z, w)) = torusInclusion (z, w⁻¹) := fun z w =>
    Prod.ext rfl (Subtype.ext (Circle.coe_inv_eq_conj w).symm)
  obtain ⟨E, hE⟩ := exists_mulEquiv_mirror h h' (p := p) (q := (p.1, p.2⁻¹))
    (by rw [htor, inv_inv])
  have hm : E (h.meridian p) = h'.meridian (p.1, p.2⁻¹) ^ ((-1 : ℤˣ) : ℤ) := by
    rw [Units.val_neg, Units.val_one, zpow_neg_one]
    refine (hE _ (torusMeridianLoop _).symm fun t => (htor _ _).trans
      (congrArg torusInclusion (Prod.ext rfl ?_))).trans
      (map_inv (FundamentalGroup.map h'.boundaryTorus _)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop _))))
    show (p.2⁻¹ * Circle.exp (2 * Real.pi * (unitInterval.symm t : ℝ)))⁻¹ =
      p.2 * Circle.exp (2 * Real.pi * t)
    rw [exp_symm, ← mul_inv, inv_inv]
  have hl : E (h.parallel p) = h'.parallel (p.1, p.2⁻¹) ^ ((1 : ℤˣ) : ℤ) := by
    rw [Units.val_one, zpow_one]
    exact hE _ (torusParallelLoop _) fun t => (htor _ _).trans (by rw [inv_inv]; rfl)
  refine ⟨_, h', _, preservesOrientation_mirror hor (i := 3) (by decide) fun v => ?_, E, ?_, ?_⟩
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [e, SphereDegree.coordReflection_apply]
    · have hw : (⟨v 2, -v 3⟩ : ℂ) = (starRingEnd ℂ) ⟨v 2, v 3⟩ := rfl
      simp only [SphereDegree.coordReflection_apply]
      simp [e, discPoint, hw]
  · rw [hm, Units.val_neg, Units.val_one, zpow_neg_one]
  · rw [map_longitude_of_zpow h h' E _ _ hm hl, Units.val_one, zpow_one]

end FurtherProofs.ConormalTorus
