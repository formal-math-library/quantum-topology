/-
The meridians and the longitude of the link of Borromean type in the Heisenberg group, for all
topological tubes and paths.
-/
import Canon.Knot.PositiveTube
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Knot.CommutatorLinkCocycle
import Canon.Lemmas.Knot.GreatCircleTopTube
import Canon.Lemmas.Knot.MilnorSecondOrder
import Canon.Lemmas.Knot.PositiveTubeIsotopic
import Canon.Lemmas.Manifold.SphereBoost

/-!
# The link of Borromean type in the Heisenberg group

The cocycle of the first two components of `Knot.CommutatorLink.link` gives a homomorphism of the
group of the link to the integral Heisenberg group.  For all positive tubes and all paths the
meridian of the component `0` has a non-zero first coordinate other than `1` and no second
one, that of the component `1` likewise with the coordinates exchanged, and for the component `2`
the meridian goes to the unit and the parallel to `(0, 0, -1)`.

## Main results

* `Knot.CommutatorLink.boost`: a boost that carries the component `1` to the great circle.
* `Knot.CommutatorLink.exists_monoidHom_values`: the homomorphism and these values.
* `Knot.CommutatorLink.wordCoeff_of_lift_eq`: what this says about the word of the longitude.
-/

open Metric Set Real VanKampen FundamentalGroup
open scoped Real unitInterval RealInnerProductSpace

noncomputable section

namespace Knot.CommutatorLink

/-- The direction of the boost. -/
theorem norm_axis : ‖(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp

/-- The boost with the parameters `3/4 * s`, `√(1 + 9/16 * s²)`. -/
def boostStage (s : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold.sphereBoost norm_axis (a := 3 / 4 * s) (b := √(1 + (3 / 4 * s) ^ 2))
    (by rw [sq_sqrt (by positivity)]; ring) (sqrt_pos.2 (by positivity))

/-- The stages of the boost are continuous in the parameter and the point. -/
theorem continuous_boostStage :
    Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => boostStage p.1 p.2 := by
  refine continuous_induced_rng.2 ?_
  show Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    Manifold.boostVec (EuclideanSpace.single 2 1) (3 / 4 * p.1) (√(1 + (3 / 4 * p.1) ^ 2)) p.2.1
  unfold Manifold.boostVec
  apply Continuous.fun_smul
  swap
  · fun_prop
  refine Continuous.inv₀ ?_ fun p => ?_
  · fun_prop
  exact (Manifold.boost_denom_pos norm_axis (by rw [sq_sqrt (by positivity)]; ring)
    (sqrt_pos.2 (by positivity)) p.2).ne'

/-- Opposite stages are inverse to each other. -/
theorem boostStage_neg (s : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    boostStage s (boostStage (-s) y) = y := by
  have e : √(1 + (3 / 4 * -s) ^ 2) = √(1 + (3 / 4 * s) ^ 2) := by ring_nf
  unfold boostStage
  simp only [e]
  exact Manifold.sphereBoost_sphereBoost_of_neg norm_axis _ _ _ (by ring) y

/-- A stage of the boost as a homeomorphism. -/
def boostHomeomorph (s : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := boostStage s
  invFun := boostStage (-s)
  left_inv y := by simpa using boostStage_neg (-s) y
  right_inv y := boostStage_neg s y
  continuous_toFun := continuous_boostStage.comp (Continuous.prodMk continuous_const continuous_id)
  continuous_invFun := continuous_boostStage.comp (Continuous.prodMk continuous_const continuous_id)

/-- The boost that carries the component `1` to the great circle. -/
abbrev boost := boostHomeomorph 1

/-- The last two coordinates of a boosted point, and its first two. -/
theorem coe_boost (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    0 < 5 / 4 + 3 / 4 * y.1 2 ∧ (boost y).1 2 = (3 / 4 + 5 / 4 * y.1 2) / (5 / 4 + 3 / 4 * y.1 2) ∧
      ∀ j : Fin 4, j ≠ 2 → (boost y).1 j = y.1 j / (5 / 4 + 3 / 4 * y.1 2) := by
  have hb : √(1 + (3 / 4 * (1 : ℝ)) ^ 2) = 5 / 4 := by
    rw [show (1 + (3 / 4 * (1 : ℝ)) ^ 2) = (5 / 4) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hab : (5 / 4 : ℝ) ^ 2 - (3 / 4) ^ 2 = 1 := by norm_num
  have hd := Manifold.boost_denom_pos norm_axis hab (by norm_num) y
  have hi : ⟪(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 4)), y.1⟫ = y.1 2 := by
    simp [EuclideanSpace.inner_single_left]
  rw [hi] at hd
  have hval : ∀ j, (boost y).1 j = (5 / 4 + 3 / 4 * y.1 2)⁻¹ *
      (y.1 j + (3 / 4 + (5 / 4 - 1) * y.1 2) * if j = 2 then 1 else 0) := by
    intro j
    show Manifold.boostVec _ _ _ y.1 j = _
    rw [Manifold.boostVec, hb, mul_one, hi]
    simp [PiLp.single_apply]
    split_ifs <;> ring
  refine ⟨hd, ?_, fun j hj => ?_⟩
  · rw [hval, if_pos rfl]; ring
  · rw [hval, if_neg hj]; ring

/-- The boost is isotopic to the identity. -/
theorem isotopicB_boost : (Homeomorph.refl _).IsotopicB boost :=
  ⟨{ toFun := fun p => boostHomeomorph p.1 p.2
     continuous_toFun := continuous_boostStage.comp
      (Continuous.prodMk (continuous_subtype_val.comp continuous_fst) continuous_snd)
     map_zero_left := fun y => Subtype.ext (by
       show Manifold.boostVec _ _ _ y.1 = y.1
       simp [Manifold.boostVec])
     map_one_left := fun y => rfl
     prop' := fun t => (boostHomeomorph t).isHomeomorph }⟩

/-- The component `0` is the great circle. -/
theorem range_link_zero : range (link 0) = Sphere3.greatCircle := by
  refine Subset.antisymm ?_ fun x hx => mem_range_link (Or.inl rfl) hx.2 hx.1
  rintro _ ⟨t, rfl⟩
  exact ⟨rfl, rfl⟩

/-- The coordinates of the components `0` and `1`. -/
theorem link_zero_one (t : ℝ) : (link 0 t).1 = !₂[cos t, sin t, 0, 0] ∧
    (boost (link 1 t)).1 = !₂[cos t, sin t, 0, 0] := by
  constructor
  · rw [coe_link]
    simp [curve, planeRadius, height, depth]
  · obtain ⟨-, h2, hj⟩ := coe_boost (link 1 t)
    have e2 : (link 1 t).1 2 = -3 / 5 := rfl
    have hr : planeRadius 1 t = 4 / 5 := by
      rw [planeRadius, show height 1 t = -3 / 5 from rfl, show depth 1 t = 0 from rfl,
        show (1 : ℝ) - (-3 / 5) ^ 2 - 0 ^ 2 = (4 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]
    ext j
    fin_cases j
    · show (boost (link 1 t)).1 0 = cos t
      rw [hj 0 (by decide), e2, show (link 1 t).1 0 = planeRadius 1 t * cos t from rfl, hr]
      ring
    · show (boost (link 1 t)).1 1 = sin t
      rw [hj 1 (by decide), e2, show (link 1 t).1 1 = planeRadius 1 t * sin t from rfl, hr]
      ring
    · show (boost (link 1 t)).1 2 = 0
      rw [h2, e2]
      norm_num
    · show (boost (link 1 t)).1 3 = 0
      rw [hj 3 (by decide), show (link 1 t).1 3 = 0 from rfl, zero_div]

/-- The boost carries the component `1` onto the great circle. -/
theorem image_boost_range_link_one : boost '' range (link 1) = Sphere3.greatCircle := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [Sphere3.greatCircle, mem_ofPred_eq, (link_zero_one t).2]
    simp
  · rw [← range_link_zero] at hx
    obtain ⟨t, rfl⟩ := hx
    exact ⟨link 1 t, ⟨t, rfl⟩,
      Subtype.ext ((link_zero_one t).2.trans (link_zero_one t).1.symm)⟩

/-- A point on neither of the first two components is off them. -/
theorem mem_offCircles {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : ∀ i : Fin 3, i ≠ 2 → x ∉ range (link i)) : x ∈ offCircles := by
  by_contra hx
  simp only [offCircles, mem_ofPred_eq, not_or, not_and_or, not_not] at hx
  rcases hx.2 with h2 | h2
  · exact h 0 (by decide) (mem_range_link (Or.inl rfl) hx.1 h2)
  · exact h 1 (by decide) (mem_range_link (Or.inr rfl) hx.1 h2)

/-- The angle of the last two coordinates has degree `0` on a circle that bounds a disc off the
great circle. -/
theorem degree_eq_zero_of_disc (D : C(closedBall (0 : ℂ) 1, ↥(Sphere3.greatCircleᶜ)))
    (G : C(Circle, ↥(Sphere3.greatCircleᶜ)))
    (hG : ∀ z : Circle, G z = D ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩) :
    Circle.degree (Sphere3.toCircle.comp G) = 0 := by
  rw [Circle.degree_eq_zero_iff_nullhomotopic]
  let shrink : C(I × Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun p => ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith [p.1.2.1, p.1.2.2]⟩, by fun_prop⟩
  refine ⟨Sphere3.toCircle (D (shrink (1, 1))), ⟨{
    toFun := fun p => Sphere3.toCircle (D (shrink p))
    continuous_toFun := by fun_prop
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩⟩
  · show Sphere3.toCircle (D (shrink (0, z))) = Sphere3.toCircle (G z)
    rw [hG]
    congr 2
    apply Subtype.ext
    simp [shrink]
  · show Sphere3.toCircle (D (shrink (1, z))) = Sphere3.toCircle (D (shrink (1, 1)))
    congr 2
    apply Subtype.ext
    simp [shrink]

/-- The meridian of a positive tube of the great circle, with its core running along it, has an
angle whose degree is neither `-1` nor `0`. -/
theorem degree_ne_of_isPositiveTube
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsPositiveTube Sphere3.greatCircle ν) (θ : ℝ ≃o ℝ)
    (hcore : ∀ t, (ν (Circle.exp (θ t), ⟨0, mem_closedBall_self zero_le_one⟩) :
      EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (G : C(Circle, ↥(Sphere3.greatCircleᶜ)))
    (hG : ∀ z, (G z).1 = ν (torusInclusion (1, z))) :
    Circle.degree (Sphere3.toCircle.comp G) ≠ -1 ∧
      Circle.degree (Sphere3.toCircle.comp G) ≠ 0 := by
  have key : ∀ k : ℤ, (k = -1 ∨ k = 0) → Circle.degree (Sphere3.toCircle.comp G) ≠ k := by
    intro k hk
    refine degree_meridian_ne hk h θ.symm θ.symm.continuous θ.symm.strictMono (fun s => ?_) G
      fun z => (hG z).trans (congrArg (fun d => ν ((1 : Circle), d)) (Subtype.ext ?_))
    · simpa using hcore (θ.symm s)
    · show (z : ℂ) = (z : ℂ) / ((max 1 ‖(z : ℂ)‖ : ℝ) : ℂ)
      rw [Circle.norm_coe, max_self, Complex.ofReal_one, div_one]
  exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

/-- **The values of the group of the link in the Heisenberg group**, for all tubes and paths. -/
theorem exists_monoidHom_values (x : ↥(⋃ j, range (link j))ᶜ) :
    ∃ ψ : FundamentalGroup ↥(⋃ j, range (link j))ᶜ x →* HeisenbergInt, ∀ (i : Fin 3)
      (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (_ : IsPositiveTube (range (link i)) ν)
      (_ : ∀ j, j ≠ i → Disjoint (range ν) (range (link j))) (θ : ℝ ≃o ℝ)
      (_ : ∀ t, θ (t + 2 * π) = θ t + 2 * π)
      (_ : ∀ t, link i t = ν (Circle.exp (θ t), ⟨0, mem_closedBall_self zero_le_one⟩))
      (f : C(Circle × Circle, ↥(⋃ j, range (link j))ᶜ))
      (_ : ∀ p, (f p).1 = ν (torusInclusion p)) (γ : Path (f (1, 1)) x)
      (mer lon : FundamentalGroup ↥(⋃ j, range (link j))ᶜ x)
      (_ : fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map f (1, 1)
        (fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop (1, 1))))) = mer)
      (_ : fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map f (1, 1)
        (fromPath (Path.Homotopic.Quotient.mk (torusParallelLoop (1, 1))))) = lon),
      (i = 0 → (ψ mer).a ≠ 0 ∧ (ψ mer).a ≠ 1 ∧ (ψ mer).b = 0) ∧
      (i = 1 → (ψ mer).a = 0 ∧ (ψ mer).b ≠ 0 ∧ (ψ mer).b ≠ 1) ∧
      (i = 2 → ψ mer = 1 ∧ ψ lon = ⟨0, 0, -1⟩) := by
  obtain ⟨Ψ, hΨ, hΨi⟩ := exists_isCocycleOn_offCircles
  have hsub := compl_subset_offCircles
  obtain ⟨ψ, hψ, -⟩ := (hΨ.mono hsub).exists_monoidHom_killsLoop x
  refine ⟨ψ, fun i ν h hd θ hθ hcore f hf γ mer lon hm hl => ?_⟩
  -- a loop of the torus carried to the base point has a conjugate of its value on a period
  have hval : ∀ (l : Path ((1, 1) : Circle × Circle) (1, 1))
      (F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Continuous F →
      (∀ s : I, ν (torusInclusion (l s)) = F (2 * π * s)) → ∀ g,
      fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map f (1, 1)
        (fromPath (Path.Homotopic.Quotient.mk l))) = g →
      ∃ u, ψ g = (u⁻¹ * segOn Ψ F 0 (2 * π) * u)⁻¹ := by
    intro l F hF hl g hg
    have hU : ∀ {a b : ↥(⋃ j, range (link j))ᶜ} (p : Path a b) (t : I),
        (p.map continuous_subtype_val) t ∈ offCircles := fun p t => hsub (p t).2
    refine ⟨Ψ _ _ (γ.map continuous_subtype_val), ?_⟩
    have e : ψ g = (Ψ _ _ ((γ.symm.trans ((l.map f.continuous).trans γ)).map
        continuous_subtype_val))⁻¹ := by
      rw [← hg, ← hψ]
      rfl
    have e2 : Ψ _ _ ((l.map f.continuous).map continuous_subtype_val) =
        segOn Ψ F 0 (2 * π) := by
      rw [segOn_eq Ψ hF.continuousOn]
      refine congr_of_forall_eq Ψ _ _ fun t => ?_
      show (f (l t)).1 = F (0 + (t : ℝ) * (2 * π - 0))
      rw [hf, hl, zero_add, sub_zero, mul_comm]
    rw [e, Path.map_trans, Path.map_trans, hΨ.1 _ _ (hU _) (Path.trans_mem (hU _) (hU _)),
      hΨ.1 _ _ (hU _) (hU _), ← Path.map_symm, hΨ.apply_symm _ (hU γ), e2, mul_assoc]
  -- the meridian
  have hνc : Continuous ν := h.isTube.1.continuous
  let Fm : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t =>
    ν (torusInclusion (1, Circle.exp t))
  have hFm : Continuous Fm := by fun_prop
  obtain ⟨u, hu⟩ := hval _ Fm hFm (fun s => by
    show ν (torusInclusion (1, 1 * Circle.exp (2 * π * s))) = _
    rw [one_mul]) mer hm
  have hab := HeisenbergInt.inv_mul_mul_a_b u (segOn Ψ Fm 0 (2 * π))
  have hmem : ∀ p, (∀ j : Fin 3, j ≠ 2 → j = i → ν p ∉ range (link j)) → ν p ∈ offCircles :=
    fun p hp => mem_offCircles fun j hj hmem => by
      by_cases hji : j = i
      · exact hp j hj hji hmem
      · exact Set.disjoint_left.1 (hd j hji) ⟨p, rfl⟩ hmem
  have hFmU : ∀ t, Fm t ∈ offCircles := fun t =>
    hmem _ fun j _ hj => by rw [hj]; exact h.isTube.torus_notMem _
  let inner : C(Circle, Circle × closedBall (0 : ℂ) 1) :=
    torusInclusion.comp ⟨fun z => (1, z), by fun_prop⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hν : IsPositiveTube Sphere3.greatCircle ν := range_link_zero ▸ h
    let G : C(Circle, ↥(Sphere3.greatCircleᶜ)) :=
      ⟨fun z => ⟨ν (inner z), hν.isTube.torus_notMem _⟩,
        (hνc.comp inner.continuous).subtype_mk _⟩
    have hd1 : ∀ p, boost (ν p) ∉ Sphere3.greatCircle := fun p hp => by
      rw [← image_boost_range_link_one, boost.injective.mem_set_image] at hp
      exact Set.disjoint_left.1 (hd 1 (by decide)) ⟨p, rfl⟩ hp
    let D : C(closedBall (0 : ℂ) 1, ↥(Sphere3.greatCircleᶜ)) :=
      ⟨fun w => ⟨boost (ν (1, w)), hd1 _⟩,
        (boost.continuous.comp (hνc.comp (by fun_prop))).subtype_mk _⟩
    let G' : C(Circle, ↥(Sphere3.greatCircleᶜ)) :=
      ⟨fun z => ⟨boost (ν (inner z)), hd1 _⟩,
        (boost.continuous.comp (hνc.comp inner.continuous)).subtype_mk _⟩
    obtain ⟨k1, k0⟩ := degree_ne_of_isPositiveTube hν θ
      (fun t => by rw [← hcore, (link_zero_one t).1]) G fun z => rfl
    have ea := segOn_fst_eq_degree hΨ hΨi hFm hFmU G fun t =>
      ⟨1, one_pos, (one_mul _).symm, (one_mul _).symm⟩
    have eb := segOn_snd_eq_degree hΨ hΨi hFm hFmU G' fun t => by
      obtain ⟨hp, h2, hj⟩ := coe_boost (Fm t)
      refine ⟨5 / 4 + 3 / 4 * (Fm t).1 2, hp, ?_, ?_⟩
      · show _ = _ * (boost (Fm t)).1 2
        rw [h2, mul_div_cancel₀ _ hp.ne']
      · show _ = _ * (boost (Fm t)).1 3
        rw [hj 3 (by decide), mul_div_cancel₀ _ hp.ne']
    rw [degree_eq_zero_of_disc D G' fun z => rfl] at eb
    rw [hu, HeisenbergInt.inv_a, HeisenbergInt.inv_b, hab.1, hab.2, ea, eb]
    exact ⟨by omega, by omega, neg_zero⟩
  · rintro rfl
    have hν : IsPositiveTube Sphere3.greatCircle (boost ∘ ν) :=
      image_boost_range_link_one ▸ h.comp_isotopic isotopicB_boost
    have hd0 : ∀ p, ν p ∉ Sphere3.greatCircle := fun p hp => by
      rw [← range_link_zero] at hp
      exact Set.disjoint_left.1 (hd 0 (by decide)) ⟨p, rfl⟩ hp
    let D : C(closedBall (0 : ℂ) 1, ↥(Sphere3.greatCircleᶜ)) :=
      ⟨fun w => ⟨ν (1, w), hd0 _⟩, (hνc.comp (by fun_prop)).subtype_mk _⟩
    let G : C(Circle, ↥(Sphere3.greatCircleᶜ)) :=
      ⟨fun z => ⟨ν (inner z), hd0 _⟩, (hνc.comp inner.continuous).subtype_mk _⟩
    let G' : C(Circle, ↥(Sphere3.greatCircleᶜ)) :=
      ⟨fun z => ⟨boost (ν (inner z)), hν.isTube.torus_notMem _⟩,
        (boost.continuous.comp (hνc.comp inner.continuous)).subtype_mk _⟩
    obtain ⟨k1, k0⟩ := degree_ne_of_isPositiveTube hν θ
      (fun t => by
        show (boost (ν _)).1 = _
        rw [← hcore]
        exact (link_zero_one t).2) G' fun z => rfl
    have ea := segOn_fst_eq_degree hΨ hΨi hFm hFmU G fun t =>
      ⟨1, one_pos, (one_mul _).symm, (one_mul _).symm⟩
    have eb := segOn_snd_eq_degree hΨ hΨi hFm hFmU G' fun t => by
      obtain ⟨hp, h2, hj⟩ := coe_boost (Fm t)
      refine ⟨5 / 4 + 3 / 4 * (Fm t).1 2, hp, ?_, ?_⟩
      · show _ = _ * (boost (Fm t)).1 2
        rw [h2, mul_div_cancel₀ _ hp.ne']
      · show _ = _ * (boost (Fm t)).1 3
        rw [hj 3 (by decide), mul_div_cancel₀ _ hp.ne']
    rw [degree_eq_zero_of_disc D G fun z => rfl] at ea
    rw [hu, HeisenbergInt.inv_a, HeisenbergInt.inv_b, hab.1, hab.2, ea, eb]
    exact ⟨neg_zero, by omega, by omega⟩
  · rintro rfl
    have hoff : ∀ p, ν p ∈ offCircles := fun p =>
      hmem p fun j hj hj' => absurd hj' hj
    have hdisc : Continuous discPoint := by
      refine Continuous.subtype_mk (Continuous.div continuous_id (by fun_prop) fun w => ?_) _
      exact_mod_cast (lt_max_of_lt_left one_pos).ne'
    have hz : ∀ z : Circle, discPoint z = ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩ :=
      fun z => Subtype.ext (by
        show (z : ℂ) / ((max 1 ‖(z : ℂ)‖ : ℝ) : ℂ) = z
        rw [Circle.norm_coe, max_self, Complex.ofReal_one, div_one])
    -- the meridian bounds a disc off the first two components
    have hm0 : segOn Ψ Fm 0 (2 * π) = 1 := by
      have e : segOn Ψ Fm 0 (2 * π) =
          segOn Ψ (fun t => ν (1, discPoint (Circle.exp t))) 0 (2 * π) :=
        segOn_congr Ψ fun t _ => by rw [hz]; rfl
      rw [e, hΨ.segOn_comp_eq_of_convex (g := fun w : ℂ => ν (1, discPoint w))
        (c₁ := fun t => (Circle.exp t : ℂ)) (c₂ := fun t => (Circle.exp t : ℂ)) (a' := 0) (b' := 0)
        convex_univ (by fun_prop) (fun _ _ => hoff _) (by fun_prop) (by fun_prop)
        (fun _ _ => trivial) (fun _ _ => trivial) rfl
        (by rw [Circle.exp_two_pi, Circle.exp_zero])]
      exact hΨ.segOn_self (hoff _)
    -- the parallel is freely homotopic to the component
    let Fp : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t =>
      ν (torusInclusion (Circle.exp t, 1))
    have hFp : Continuous Fp := by fun_prop
    obtain ⟨v, hv⟩ := hval _ Fp hFp (fun s => by
      show ν (torusInclusion (1 * Circle.exp (2 * π * s), 1)) = _
      rw [one_mul]) lon hl
    have hcentre := HeisenbergInt.commute_center 1
    have hφ : ∀ t, θ.symm (t + 2 * π) = θ.symm t + 2 * π := fun t => by
      rw [OrderIso.symm_apply_eq, hθ, θ.apply_symm_apply]
    have hper : Function.Periodic (link 2) (2 * π) := fun t =>
      Subtype.ext (periodic_curve 2 t)
    have hcl : Continuous (link 2) :=
      ((contDiff_curve 2).continuous.subtype_mk (curve_mem_sphere 2) :)
    have hch : ∀ a b c, segOn Ψ (link 2) a b * segOn Ψ (link 2) b c = segOn Ψ (link 2) a c :=
      fun a b c => hΨ.segOn_mul_segOn ordConnected_univ hcl.continuousOn
        (fun t _ => link_two_mem_offCircles t) trivial trivial trivial
    have hshift : ∀ a, segOn Ψ (link 2) a (a + 2 * π) = ⟨0, 0, 1⟩ := by
      intro a
      have e : segOn Ψ (link 2) (2 * π) (a + 2 * π) = segOn Ψ (link 2) 0 a := by
        rw [segOn_eq Ψ hcl.continuousOn, segOn_eq Ψ hcl.continuousOn]
        refine congr_of_forall_eq Ψ _ _ fun t => ?_
        show link 2 (2 * π + (t : ℝ) * (a + 2 * π - 2 * π)) = link 2 (0 + (t : ℝ) * (a - 0))
        rw [← hper (0 + (t : ℝ) * (a - 0))]
        congr 1
        ring
      have e' := (hch 0 a (a + 2 * π)).trans (hch 0 (2 * π) (a + 2 * π)).symm
      rw [segOn_link_two hΨ hΨi, e, (hcentre _).eq] at e'
      exact mul_left_cancel e'
    have h0 : segOn Ψ (fun t => ν (Circle.exp t, discPoint ((0 : ℝ) : ℂ))) 0 (2 * π) =
        ⟨0, 0, 1⟩ := by
      have e : segOn Ψ (fun t => ν (Circle.exp t, discPoint ((0 : ℝ) : ℂ))) 0 (2 * π) =
          segOn Ψ (fun t => link 2 (θ.symm t)) 0 (2 * π) :=
        segOn_congr Ψ fun t _ => by
          rw [hcore, θ.apply_symm_apply]
          congr 2
          exact Subtype.ext (by simp [discPoint])
      rw [e, hΨ.segOn_comp ordConnected_univ hcl.continuousOn
        (fun t _ => link_two_mem_offCircles t) θ.symm.continuous.continuousOn fun _ _ => trivial]
      have := hφ 0
      rw [zero_add] at this
      rw [this]
      exact hshift _
    have h1 : segOn Ψ Fp 0 (2 * π) = ⟨0, 0, 1⟩ := by
      have := hΨ.segOn_eq_of_family
        (G := fun p : ℝ × ℝ => ν (Circle.exp p.2, discPoint (p.1 : ℂ)))
        (by fun_prop) (fun u t => by simp only [Circle.exp_add_two_pi]) (fun p => hoff _)
        hcentre h0
      refine Eq.trans (segOn_congr Ψ fun t _ => ?_) this
      show ν (Circle.exp t, _) = ν (Circle.exp t, discPoint ((1 : ℝ) : ℂ))
      congr 2
      rw [Complex.ofReal_one, ← Circle.coe_one, hz]
    rw [hu, hv, hm0, h1]
    refine ⟨by group, ?_⟩
    rw [mul_assoc, (hcentre v).eq, ← mul_assoc, inv_mul_cancel, one_mul]
    ext <;> simp [HeisenbergInt.inv_a, HeisenbergInt.inv_b, HeisenbergInt.inv_c]

/-- **The word of the longitude in the Heisenberg group.**  If the images of the letters are
`(k, 0, *)`, `(0, k', *)` and `1`, with `k` and `k'` non-zero, and a word goes to `(0, 0, c)`, then
its coefficients of `X₀` and `X₁` vanish and `k k'` times that of `X₀ X₁` is `c`. -/
theorem wordCoeff_of_lift_eq (h : Fin 3 → HeisenbergInt) (h0 : (h 0).a ≠ 0 ∧ (h 0).b = 0)
    (h1 : (h 1).a = 0 ∧ (h 1).b ≠ 0) (h2 : h 2 = 1) (w : FreeGroup (Fin 3)) {c : ℤ}
    (hw : FreeGroup.lift h w = ⟨0, 0, c⟩) :
    FreeAlgebra.wordCoeff ℤ [0] (FreeGroup.magnus ℤ (Fin 3) w :
        GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin 3))) = 0 ∧
      FreeAlgebra.wordCoeff ℤ [1] (FreeGroup.magnus ℤ (Fin 3) w :
        GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin 3))) = 0 ∧
      (h 0).a * (h 1).b * FreeAlgebra.wordCoeff ℤ [0, 1] (FreeGroup.magnus ℤ (Fin 3) w :
        GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin 3))) = c := by
  let e : Fin 3 → HeisenbergInt := ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩, 1]
  let τ : HeisenbergInt →* HeisenbergInt := MonoidHom.mk'
    (fun g => ⟨(h 0).a * g.a, (h 1).b * g.b,
      (h 0).a * (h 1).b * g.c + (h 0).c * g.a + (h 1).c * g.b⟩)
    fun g g' => by ext <;> simp only [HeisenbergInt.mul_a, HeisenbergInt.mul_b,
      HeisenbergInt.mul_c] <;> ring
  have hτ : τ.comp (FreeGroup.lift e) = FreeGroup.lift h := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, τ, MonoidHom.mk'_apply]
    fin_cases i <;> ext <;> simp [e, h0.2, h1.1, h2, HeisenbergInt.one_a, HeisenbergInt.one_b,
      HeisenbergInt.one_c]
  have hl := FreeGroup.lift_heisenberg 0 1 e (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl) w
  rw [← hτ, MonoidHom.comp_apply, hl] at hw
  obtain ⟨ea, eb, ec⟩ := HeisenbergInt.ext_iff.1 hw
  simp only [τ, MonoidHom.mk'_apply] at ea eb ec
  have za := (mul_eq_zero.1 ea).resolve_left h0.1
  have zb := (mul_eq_zero.1 eb).resolve_left h1.2
  refine ⟨za, zb, ?_⟩
  rw [za, zb, mul_zero, mul_zero, add_zero, add_zero] at ec
  exact ec

end Knot.CommutatorLink
