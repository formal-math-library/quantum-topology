/-
The periodic annulus of the standard diagram of `S² × S¹` and its pairing with the Chern class.
-/
import Canon.HeegaardFloer.SpinAdmissible
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.EulerStructure.FrameField
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.HeegaardFloer.ChernPairingNeg
import Canon.Lemmas.HeegaardFloer.ChernPairingUnique
import Canon.Lemmas.HeegaardFloer.SphereCircleModel
import Canon.Lemmas.HeegaardFloer.SphereCircles
import Canon.Lemmas.Manifold3.PointedSphereCircle
import Canon.Lemmas.Manifold3.SphereCircleEquator

/-!
# The pairing on the standard diagram of `S² × S¹`

The equators over `1` and `-1` cut the Heegaard torus of `S² × S¹` into two annuli.  The annulus
away from the basepoint is a periodic domain with corners nowhere; the projection to the circle
is dual to it, the hemispheres over `1` and `-1` being the discs.  It pairs to zero with the
class of a field of the global frame, so the diagram is neither weakly nor strongly admissible
for that class.  Whatever discs, frame, field and dual map are used, a domain of this diagram has
at most one pairing with each class.

## Main results

* `HeegaardFloer.SphereCircleModel.isPeriodicDomain_annulus`.
* `HeegaardFloer.SphereCircleModel.hasChernPairing_annulus_frame`.
* `HeegaardFloer.SphereCircleModel.hasChernPairing_unique`.
* `HeegaardFloer.SphereCircleModel.not_isWeaklyAdmissible_frame`.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Module Manifold3.SphereCircle

noncomputable section

namespace HeegaardFloer

namespace SphereCircleModel

attribute [local instance] fact_finrank chartedSpace isManifold

/-- The lower circle: the equator over `1`. -/
abbrev lowerCircles : Fin 1 → Circle → Space := fun _ => equator 1

/-- The upper circle: the equator over `-1`. -/
abbrev upperCircles : Fin 1 → Circle → Space := fun _ => equator (Circle.exp π)

/-- The basepoint: a point of the torus over `i`. -/
abbrev basepoint : Space := equator (Circle.exp (π / 2)) 1

/-- The annulus of the torus over the lower half of the circle. -/
abbrev annulus (p : Space) : ℤ := if (p.2 : ℂ).im < 0 then 1 else 0

/-- The class of the first field of the frame. -/
abbrev frameClass : Manifold.VectorFieldClass (𝓡 3) Space :=
  Manifold.VectorFieldClass.mk (frame 0)
    (SmoothEulerStructure.isRelativeVectorField_frame isLocalFrameOn_frame 0)

/-- The point over `1/2` of a turn is `-1`. -/
theorem coe_exp_pi : ((Circle.exp π : Circle) : ℂ) = -1 := by
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- Off the two circles the points of the torus lie over the open half circles. -/
theorem im_ne_zero_of_mem {p : Space} (hp : p ∈ (lower ∩ upper) \
    (Manifold3.circleSet lowerCircles ∪ Manifold3.circleSet upperCircles)) :
    (p.2 : ℂ).im ≠ 0 := by
  intro him
  have h20 : (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := le_antisymm hp.1.1 hp.1.2
  have h := Circle.normSq_coe p.2
  rw [Complex.normSq_apply, him, mul_zero, add_zero] at h
  rcases mul_self_eq_one_iff.1 h with hre | hre
  · exact hp.2 (Or.inl ((Manifold3.mem_circleSet_sphereCircle (a := 1) (fun _ _ => rfl)
      (fun _ _ => rfl) p).2 ⟨h20, Circle.ext (Complex.ext (by simpa using hre) (by simpa using
          him))⟩))
  · exact hp.2 (Or.inr ((Manifold3.mem_circleSet_sphereCircle (a := Circle.exp π)
      (fun _ _ => rfl) (fun _ _ => rfl) p).2 ⟨h20, Circle.ext (by
        rw [coe_exp_pi]
        exact Complex.ext (by simpa using hre) (by simpa using him))⟩))

/-- The annulus is a periodic domain; the circles do not meet, so it has no corner. -/
theorem isPeriodicDomain_annulus :
    Manifold3.IsPeriodicDomain (lower ∩ upper) (Manifold3.circleSet lowerCircles)
      (Manifold3.circleSet upperCircles) {basepoint} annulus := by
  refine ⟨fun x hx y hy => ?_, ?_, fun p hp => ?_⟩
  · have hne : ∀ q ∈ connectedComponentIn ((lower ∩ upper) \
        (Manifold3.circleSet lowerCircles ∪ Manifold3.circleSet upperCircles)) x,
        -(q.2 : ℂ).im ≠ 0 :=
      fun q hq => neg_ne_zero.2 (im_ne_zero_of_mem (connectedComponentIn_subset _ _ hq))
    have hc : Continuous fun q : Space => -(q.2 : ℂ).im := by fun_prop
    have hiff : ((y.2 : ℂ).im < 0) ↔ ((x.2 : ℂ).im < 0) :=
      ⟨fun h => neg_pos.1 (pos_of_isPreconnected_of_ne_zero isPreconnected_connectedComponentIn
          hc.continuousOn hne hy (mem_connectedComponentIn hx) (neg_pos.2 h)),
        fun h => neg_pos.1 (pos_of_isPreconnected_of_ne_zero isPreconnected_connectedComponentIn
          hc.continuousOn hne (mem_connectedComponentIn hx) hy (neg_pos.2 h))⟩
    simp only [annulus, hiff]
  · rintro y rfl
    simp [annulus, Circle.coe_exp, equator_snd]
  · obtain ⟨_, u, rfl⟩ := Manifold3.mem_circleSet.1 hp.1
    obtain ⟨_, v, hv⟩ := Manifold3.mem_circleSet.1 hp.2
    have h := congrArg (fun q : Space => (q.2 : ℂ)) hv
    simp [equator_snd, Circle.coe_exp] at h
    norm_num at h

/-- The hemisphere of the side `σ` over a point of the circle is a disc. -/
theorem exists_isDiscSystem {σ : ℝ} (hσ : σ ^ 2 = 1) {H H' : Set Space}
    (hH : ∀ p : Space, p ∈ H ↔ 0 ≤ σ * (p.1 : EuclideanSpace ℝ (Fin 3)) 2)
    (hH' : ∀ p : Space, p ∈ H' ↔ σ * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0) (a : Circle) :
    ∃ F : Fin 1 → closedBall (0 : ℂ) 1 → Space,
      HasChernPairing.IsDiscSystem H H' (fun _ => equator a) F ∧
        ∀ p : Space, p ∈ H → (p ∈ ⋃ i, range (F i) ↔ p.2 = a) := by
  have hn : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  let F : closedBall (0 : ℂ) 1 → Space := fun z =>
    (⟨_, Manifold3.capPoint_mem_sphere hσ (hn z)⟩, a)
  have hthird : ∀ z, σ * ((F z).1 : EuclideanSpace ℝ (Fin 3)) 2 = √(1 - ‖(z : ℂ)‖ ^ 2) :=
    fun z => by
      show σ * (σ * √(1 - ‖(z : ℂ)‖ ^ 2)) = _
      rw [← mul_assoc, ← sq, hσ, one_mul]
  have hF : Continuous F := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_const
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> (simp; fun_prop)
  have hinj : Function.Injective F := by
    intro z w h
    have h0 := congrArg (fun q : Space => (q.1 : EuclideanSpace ℝ (Fin 3)) 0) h
    have h1 := congrArg (fun q : Space => (q.1 : EuclideanSpace ℝ (Fin 3)) 1) h
    exact Subtype.ext (Complex.ext (by simpa [F] using h0) (by simpa [F] using h1))
  have hmem : ∀ z, F z ∈ H := fun z => (hH _).2 (by rw [hthird]; positivity)
  refine ⟨fun _ => F, ⟨fun i => ⟨(hF.isClosedEmbedding hinj).isEmbedding,
    range_subset_iff.2 hmem, fun z => ?_, fun z u hz => ?_⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩, fun p hp => ⟨?_, fun h => ?_⟩⟩
  · rw [hH', hthird]
    constructor
    · intro h
      have h2 : 1 - ‖(z : ℂ)‖ ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 (le_antisymm h (Real.sqrt_nonneg _))
      nlinarith [hn z, norm_nonneg (z : ℂ)]
    · intro h
      simp [h]
  · refine Prod.ext (Subtype.ext ?_) rfl
    ext i
    fin_cases i <;> simp [F, equator, hz, Circle.norm_coe]
  · rintro ⟨_, ⟨i, rfl⟩, z, rfl⟩
    rfl
  · refine mem_iUnion.2 ⟨0, ?_⟩
    have hsq := Manifold3.sphere_fin_three_sq p.1
    set v := (p.1 : EuclideanSpace ℝ (Fin 3))
    have hz : ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2 = 1 - v 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [hsq]
    refine ⟨⟨⟨v 0, v 1⟩, mem_closedBall_zero_iff.2 ((sq_le_one_iff₀ (norm_nonneg _)).1 (by
      nlinarith [hz]))⟩, Prod.ext (Subtype.ext ?_) h.symm⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · show σ * √(1 - ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2) = v 2
      rw [hz, sub_sub_cancel, show v 2 ^ 2 = (σ * v 2) ^ 2 by rw [mul_pow, hσ, one_mul],
        Real.sqrt_sq ((hH p).1 hp), ← mul_assoc, ← sq, hσ, one_mul]

/-- The projection to the circle is dual to the annulus. -/
theorem isDual_annulus : HasChernPairing.IsDual lower upper lowerCircles upperCircles annulus
    (fun p => (p.2 : ℂ)) := by
  obtain ⟨F₁, hF₁, hF₁m⟩ := exists_isDiscSystem (σ := -1) (by norm_num) (H := lower)
    (H' := upper) (fun p => by simp [lower]) (fun p => by simp [upper]) 1
  obtain ⟨F₂, hF₂, hF₂m⟩ := exists_isDiscSystem (σ := 1) (by norm_num) (H := upper)
    (H' := lower) (fun p => by simp [upper]) (fun p => by simp [lower]) (Circle.exp π)
  let f₁ : Space → ℝ := fun p => (π + Complex.arg (-(p.2 : ℂ))) / (2 * π)
  let f₂ : Space → ℝ := fun p => Complex.arg (p.2 : ℂ) / (2 * π)
  have hslit : ∀ u : Circle, u ≠ Circle.exp π → (u : ℂ) ∈ Complex.slitPlane := fun u hu => by
    refine Complex.mem_slitPlane_iff.2 ?_
    by_contra! h
    apply hu
    have h' := Circle.normSq_coe u
    rw [Complex.normSq_apply, h.2, mul_zero, add_zero] at h'
    refine Circle.ext (coe_exp_pi.symm ▸ Complex.ext ?_ (by simpa using h.2))
    simp only [Complex.neg_re, Complex.one_re]
    rcases mul_self_eq_one_iff.1 h' with h'' | h''
    · linarith [h.1]
    · exact h''
  have hsnd : Continuous fun p : Space => (p.2 : ℂ) := by fun_prop
  refine ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, fun p hp => ?_, fun p hp => ?_, fun p _ => ?_,
    fun p _ => ?_, fun p hp => ?_⟩
  · have hp1 : p.2 ≠ 1 := fun h => hp.2 ((hF₁m p hp.1).2 h)
    have hsl : -(p.2 : ℂ) ∈ Complex.slitPlane := by
      have := hslit (p.2 * Circle.exp π) fun h => hp1 (by
        simpa using mul_right_cancel (h.trans (one_mul _).symm))
      rwa [Circle.coe_mul, coe_exp_pi, mul_neg_one] at this
    exact ((continuousAt_const.add ((Complex.continuousAt_arg hsl).comp
      (f := fun q : Space => -(q.2 : ℂ)) hsnd.neg.continuousAt)).div_const _).continuousWithinAt
  · have hp1 : p.2 ≠ Circle.exp π := fun h => hp.2 ((hF₂m p hp.1).2 h)
    exact (((Complex.continuousAt_arg (hslit _ hp1)).comp
      (f := fun q : Space => (q.2 : ℂ)) hsnd.continuousAt).div_const _).continuousWithinAt
  · show (p.2 : ℂ) = _
    rw [show 2 * π * f₁ p = π + Complex.arg (-(p.2 : ℂ)) from
      mul_div_cancel₀ _ (by positivity), Circle.exp_add, Circle.coe_mul, coe_exp_pi,
      Circle.coe_exp]
    have h := Complex.norm_mul_exp_arg_mul_I (-(p.2 : ℂ))
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    rw [h, neg_one_mul, neg_neg]
  · show (p.2 : ℂ) = _
    rw [show 2 * π * f₂ p = Complex.arg (p.2 : ℂ) from mul_div_cancel₀ _ (by positivity),
      Circle.exp_arg]
  · show (π + Complex.arg (-(p.2 : ℂ))) / (2 * π) - Complex.arg (p.2 : ℂ) / (2 * π) = _
    rcases (im_ne_zero_of_mem hp).lt_or_gt with him | him
    · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
      simp only [annulus, if_pos him]
      field_simp
      push_cast
      ring
    · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
      simp only [annulus, if_neg him.not_gt]
      field_simp
      push_cast
      ring

/-- The annulus pairs to zero with the class of a field of the global frame, whose orthogonal
plane bundle is trivial. -/
theorem hasChernPairing_annulus_frame : HasChernPairing orientation lower upper lowerCircles
    upperCircles annulus frameClass 0 := by
  borelize Space
  refine ⟨frame, isLocalFrameOn_frame, frame 0, _, _, fun _ => rfl, rfl, contMDiff_frame 0,
    contMDiff_coe_snd, fun p => Circle.norm_coe p.2, isDual_annulus, ?_⟩
  unfold SeibergWitten.IsTuraevClass.degree
  rw [SeibergWitten.integral_wedgeOne_halfChernForm_of_direction_const orientation
    isLocalFrameOn_frame _ (frame 0) (Pi.single 0 1)
    fun y => congrFun (SeibergWitten.direction_frame_eq isLocalFrameOn_frame 0) y]
  simp

/-- A continuous map to the circle with a real lift along the circle factor over one point of
the sphere has a real lift. -/
theorem exists_lift_of_periodic_lift {G : Space → Circle} (hG : Continuous G)
    (q₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {d : ℝ → ℝ} (hd : Continuous d)
    (hper : ∀ t, d (t + 2 * π) = d t) (hGd : ∀ t, G (q₀, Circle.exp t) = Circle.exp (d t)) :
    ∃ f : Space → ℝ, Continuous f ∧ ∀ p, G p = Circle.exp (f p) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
    SimplyConnectedSpace.prod
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  let P : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → Space := Prod.map id Circle.exp
  have hP : Continuous P := continuous_id.prodMap Circle.exp.continuous
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨G ∘ P, hG.comp hP⟩ : C(_, Circle)) (q₀, 0) (d 0) (hGd 0).symm
  have hL' : ∀ z, Circle.exp (L z) = G (P z) := fun z => congrFun hL z
  have hLd : ∀ t, L (q₀, t) = d t := fun t => by
    have := Circle.isCoveringMap_exp.const_of_comp (g := fun t => L (q₀, t) - d t)
      ((L.continuous.comp (Continuous.prodMk_right q₀)).sub hd) (fun s s' => by
        simp only [Circle.exp_sub, hL', P, Prod.map_apply, id, hGd, div_self']) t 0
    simp only [hL0, sub_self] at this
    linarith
  have hLper : Function.Periodic (fun t z => L (z, t)) (2 * π) := fun t => funext fun q => by
    have := Circle.isCoveringMap_exp.const_of_comp
      (g := fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
        L (z.1, z.2 + 2 * π) - L z)
      ((L.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
        L.continuous) (fun s s' => by
        simp only [Circle.exp_sub, hL', P, Prod.map, id, Circle.exp_add, Circle.exp_two_pi,
          mul_one, div_self']) (q, t) (q₀, t)
    simp only [hLd, hper, sub_self] at this
    exact sub_eq_zero.1 this
  let f : Space → ℝ := fun p => L (p.1, Complex.arg (p.2 : ℂ))
  have hfP : ∀ z, f (P z) = L z := fun z => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp z.2))
    show L (z.1, Complex.arg ((Circle.exp z.2 : Circle) : ℂ)) = L z
    rw [hm]
    exact congrFun (hLper.int_mul m z.2) z.1
  refine ⟨f, ?_, fun p => ?_⟩
  · have hcov : IsCoveringMap P := IsCoveringMap.id.prodMap Circle.isCoveringMap_exp
    have hsurj : Function.Surjective P := fun p =>
      ⟨(p.1, Complex.arg (p.2 : ℂ)), Prod.ext rfl (Circle.exp_arg p.2)⟩
    rw [(hcov.isQuotientMap hsurj).continuous_iff, show f ∘ P = L from funext hfP]
    exact L.continuous
  · rw [hL', show P (p.1, Complex.arg (p.2 : ℂ)) = p from Prod.ext rfl (Circle.exp_arg p.2)]

/-- On the standard diagram of `S² × S¹` two maps dual to one domain differ by a real
exponential, whatever the discs. -/
theorem exists_lift_of_isDual {φ : Space → ℤ} {θ θ' : Space → ℂ} (hθ : Continuous θ)
    (hθ' : Continuous θ') (hθ1 : ∀ p, ‖θ p‖ = 1) (hθ'1 : ∀ p, ‖θ' p‖ = 1)
    (h : HasChernPairing.IsDual lower upper lowerCircles upperCircles φ θ)
    (h' : HasChernPairing.IsDual lower upper lowerCircles upperCircles φ θ') :
    ∃ f : Space → ℝ, Continuous f ∧
      ∀ p, θ p = θ' p * Complex.exp (2 * π * f p * Complex.I) := by
  obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, e₁, e₂, ej⟩ := h
  obtain ⟨F₁', F₂', f₁', f₂', hF₁', hF₂', hc₁', hc₂', e₁', e₂', ej'⟩ := h'
  let c : C(Space, Circle) := ⟨fun p => ⟨θ p, mem_sphere_zero_iff_norm.2 (hθ1 p)⟩,
    hθ.subtype_mk _⟩
  let c' : C(Space, Circle) := ⟨fun p => ⟨θ' p, mem_sphere_zero_iff_norm.2 (hθ'1 p)⟩,
    hθ'.subtype_mk _⟩
  let γ : ℝ → Space := fun t => equator (Circle.exp t) 1
  have hγ : Continuous γ := continuous_equator.comp (Circle.exp.continuous.prodMk continuous_const)
  have hγS : ∀ t, γ t ∈ lower ∩ upper := fun t => equator_mem _ _
  -- a disc meets the torus in its circle only
  have hdisc : ∀ (H H' : Set Space) (a : Circle) (F : Fin 1 → closedBall (0 : ℂ) 1 → Space),
      HasChernPairing.IsDiscSystem H H' (fun _ => equator a) F → ∀ p ∈ H', p.2 ≠ a →
        p ∉ ⋃ i, range (F i) := by
    intro H H' a F hF p hp hpa hmem
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hmem
    have hz := ((hF.1 i).2.2.1 z).1 hp
    exact hpa (congrArg Prod.snd ((hF.1 i).2.2.2 z ⟨_, mem_sphere_zero_iff_norm.2 hz⟩ rfl))
  let d₁ : ℝ → ℝ := fun t => f₁ (γ t) - f₁' (γ t)
  let d₂ : ℝ → ℝ := fun t => f₂ (γ t) - f₂' (γ t)
  have hm₁ : ∀ t, Circle.exp t ≠ 1 → γ t ∈ (lower \ ⋃ i, range (F₁ i)) ∧
      γ t ∈ (lower \ ⋃ i, range (F₁' i)) := fun t ht =>
    ⟨⟨(hγS t).1, hdisc _ _ _ _ hF₁ _ (hγS t).2 ht⟩, (hγS t).1, hdisc _ _ _ _ hF₁' _ (hγS t).2 ht⟩
  have hm₂ : ∀ t, Circle.exp t ≠ Circle.exp π → γ t ∈ (upper \ ⋃ i, range (F₂ i)) ∧
      γ t ∈ (upper \ ⋃ i, range (F₂' i)) := fun t ht =>
    ⟨⟨(hγS t).2, hdisc _ _ _ _ hF₂ _ (hγS t).1 ht⟩, (hγS t).2, hdisc _ _ _ _ hF₂' _ (hγS t).1 ht⟩
  have hagree : ∀ t, Circle.exp t ≠ 1 → Circle.exp t ≠ Circle.exp π → d₁ t = d₂ t := by
    intro t h1 hpi
    have hmem : γ t ∈ (lower ∩ upper) \
        (Manifold3.circleSet lowerCircles ∪ Manifold3.circleSet upperCircles) := by
      refine ⟨hγS t, ?_⟩
      rintro (hm | hm) <;> obtain ⟨_, u, hu⟩ := Manifold3.mem_circleSet.1 hm
      · exact h1 (congrArg Prod.snd hu).symm
      · exact hpi (congrArg Prod.snd hu).symm
    have := ej _ hmem
    have := ej' _ hmem
    simp only [d₁, d₂]
    linarith
  classical
  let d : ℝ → ℝ := fun t => 2 * π * if Circle.exp t = 1 then d₂ t else d₁ t
  have hopen : ∀ a : Circle, IsOpen {t : ℝ | Circle.exp t ≠ a} := fun a =>
    isOpen_ne.preimage Circle.exp.continuous
  have h1pi : (1 : Circle) ≠ Circle.exp π := fun h => by
    have := congrArg (fun u : Circle => (u : ℂ)) h
    simp at this
    norm_num at this
  have hd : Continuous d := by
    refine continuous_const.mul (continuous_iff_continuousAt.2 fun t => ?_)
    by_cases ht : Circle.exp t = 1
    · have htpi : Circle.exp t ≠ Circle.exp π := ht ▸ h1pi
      have hw : ContinuousOn d₂ {t | Circle.exp t ≠ Circle.exp π} :=
        (hc₂.comp hγ.continuousOn fun s hs => (hm₂ s hs).1).sub
          (hc₂'.comp hγ.continuousOn fun s hs => (hm₂ s hs).2)
      refine (hw.continuousAt ((hopen _).mem_nhds htpi)).congr ?_
      filter_upwards [(hopen _).mem_nhds htpi] with s hs
      split_ifs with h
      · rfl
      · exact (hagree s h hs).symm
    · have hw : ContinuousOn d₁ {t | Circle.exp t ≠ 1} :=
        (hc₁.comp hγ.continuousOn fun s hs => (hm₁ s hs).1).sub
          (hc₁'.comp hγ.continuousOn fun s hs => (hm₁ s hs).2)
      refine (hw.continuousAt ((hopen _).mem_nhds ht)).congr ?_
      filter_upwards [(hopen _).mem_nhds ht] with s hs
      rw [if_neg hs]
  have hper : ∀ t, d (t + 2 * π) = d t := fun t => by
    simp [d, d₁, d₂, γ, Circle.exp_add]
  have hGd : ∀ t, (c * c'⁻¹ : C(Space, Circle)) (γ t) = Circle.exp (d t) := fun t => by
    apply Circle.ext
    simp only [ContinuousMap.mul_apply, ContinuousMap.inv_apply, d]
    split_ifs with h
    · have hm := hm₂ t (h ▸ h1pi)
      simp only [d₂, mul_sub, Circle.exp_sub, div_eq_mul_inv]
      show θ (γ t) * (θ' (γ t))⁻¹ = _
      rw [e₂ _ hm.1, e₂' _ hm.2, Circle.coe_mul, Circle.coe_inv]
    · have hm := hm₁ t h
      simp only [d₁, mul_sub, Circle.exp_sub, div_eq_mul_inv]
      show θ (γ t) * (θ' (γ t))⁻¹ = _
      rw [e₁ _ hm.1, e₁' _ hm.2, Circle.coe_mul, Circle.coe_inv]
  obtain ⟨f, hf, hfG⟩ := exists_lift_of_periodic_lift (G := (c * c'⁻¹ : C(Space, Circle)))
    (map_continuous _) (equator 1 1).1 hd hper hGd
  refine ⟨fun p => f p / (2 * π), hf.div_const _, fun p => ?_⟩
  have hp : c p = c' p * Circle.exp (f p) := by
    rw [← hfG p, ContinuousMap.mul_apply, ContinuousMap.inv_apply, mul_comm (c p),
      mul_inv_cancel_left]
  have h2 : (2 * π * (f p / (2 * π) : ℝ) * Complex.I : ℂ) = (f p : ℂ) * Complex.I := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  rw [h2, ← Circle.coe_exp]
  exact congrArg (fun u : Circle => (u : ℂ)) hp

/-- On the standard diagram of `S² × S¹` the pairing of a domain with a class is unique,
whatever discs, frame, field and dual map. -/
theorem hasChernPairing_unique {o : Manifold.Orientation (𝓡 3) Space}
    {s : Manifold.VectorFieldClass (𝓡 3) Space} {φ : Space → ℤ} {k k' : ℤ}
    (h : HasChernPairing o lower upper lowerCircles upperCircles φ s k)
    (h' : HasChernPairing o lower upper lowerCircles upperCircles φ s k') : k = k' :=
  h.eq_of_lift h' fun _ _ hθ hθ' hθ1 hθ'1 hd hd' =>
    exists_lift_of_isDual hθ hθ' hθ1 hθ'1 hd hd'

/-- The annulus is not the zero domain. -/
theorem exists_annulus_ne_zero : ∃ y ∈ (lower ∩ upper) \
    (Manifold3.circleSet lowerCircles ∪ Manifold3.circleSet upperCircles), annulus y ≠ 0 := by
  refine ⟨equator (Circle.exp (-(π / 2))) 1, ⟨equator_mem _ _, ?_⟩,
    by simp [annulus, equator_snd, Circle.coe_exp]⟩
  rintro (hm | hm) <;> obtain ⟨_, u, hu⟩ := Manifold3.mem_circleSet.1 hm
  all_goals
    have := congrArg (fun q : Space => (q.2 : ℂ).im) hu
    simp [equator_snd, Circle.coe_exp] at this

/-- The diagram is not weakly admissible for the class of the frame. -/
theorem not_isWeaklyAdmissible_frame : ¬ IsWeaklyAdmissible orientation lower upper lowerCircles
    upperCircles basepoint frameClass := by
  intro h
  obtain ⟨y, -, hy⟩ := (h annulus isPeriodicDomain_annulus exists_annulus_ne_zero
    hasChernPairing_annulus_frame).2
  simp only [annulus] at hy
  split_ifs at hy <;> simp at hy

/-- The diagram is not strongly admissible for the class of the frame: the opposite of the
annulus has pairing zero and no positive multiplicity. -/
theorem not_isStronglyAdmissible_frame : ¬ IsStronglyAdmissible orientation lower upper
    lowerCircles upperCircles basepoint frameClass := by
  intro h
  obtain ⟨y, hy, hne⟩ := exists_annulus_ne_zero
  obtain ⟨y', -, hy'⟩ := h _ (isPeriodicDomain_neg isPeriodicDomain_annulus)
    ⟨y, hy, neg_ne_zero.2 hne⟩ 0 (by simpa using hasChernPairing_annulus_frame.neg)
  simp only [annulus] at hy'
  split_ifs at hy' <;> simp at hy'

end SphereCircleModel

end HeegaardFloer
