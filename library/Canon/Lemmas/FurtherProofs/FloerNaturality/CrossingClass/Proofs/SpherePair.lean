/-
Pairs of circles with discs in the sides of a splitting of the sphere of genus one are matched.
-/
import Canon.Bridge.Proofs.Export.Surgery.SideExtension
import Canon.Bridge.Proofs.Waldhausen.OpenSides
import Canon.Lemmas.Manifold3.IrreduciblePrime
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.DiscPair
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.Proofs.CarryPair

/-!
# Pairs of circles on a torus in the three-sphere

Let a splitting of the three-sphere have genus one, and let two pairs of circles on its surface
meet once and bound discs in the two sides.  A diffeomorphism of the surface carries one pair to
the other and is the identity near a given point off the circles.  It extends over both sides,
because it carries circles with discs to circles with discs.  The extension is the identity near
the point.

## Main results

* `FurtherProofs.CrossingClass.circleCurve`: a circle run through with period one.
* `FurtherProofs.CrossingClass.exists_diffeomorph_of_isDiscPair`.
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Chartwise WaldhausenSphere
open scoped Manifold ContDiff Real

namespace FurtherProofs.CrossingClass

section Curve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- The velocity of a circle run through with period one. -/
theorem mfderiv_turn {a : Circle → X} (ha : ContMDiff (𝓡 1) (𝓡 3) ∞ a) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => a (Circle.exp (2 * π * u))) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) = (2 * π) • direction a (Circle.exp (2 * π * t)) := by
  set s := Circle.exp (2 * π * t)
  have hin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => 2 * π * (u - t)) t
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * π)) := by
    have := ((hasDerivAt_id' t).sub_const t).const_mul (2 * π)
    rw [mul_one] at this
    exact this.hasFDerivAt.hasMFDerivAt
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun θ : ℝ => a (s * Circle.exp θ)) 0
  have hout : ∀ θ : ℝ, θ = 0 →
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun θ : ℝ => a (s * Circle.exp θ)) θ D := by
    rintro _ rfl
    exact ((ha.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiable
      (by simp) 0).hasMFDerivAt
  have h1 := (hout (2 * π * (t - t)) (by ring)).comp t hin
  have h2 : (fun θ : ℝ => a (s * Circle.exp θ)) ∘ (fun u : ℝ => 2 * π * (u - t)) =
      fun u : ℝ => a (Circle.exp (2 * π * u)) := funext fun u => by
    simp only [s, comp_apply]
    rw [← Circle.exp_add]
    ring_nf
  rw [h2] at h1
  have h3 : D (2 * π) = (2 * π) • D 1 := by rw [← D.map_smul, smul_eq_mul, mul_one]
  exact (DFunLike.congr_fun h1.mfderiv (1 : ℝ)).trans ((congrArg D (one_smul ℝ (2 * π))).trans h3)

variable [IsManifold (𝓡 3) ∞ X]

/-- A smooth circle of a three-manifold, run through with period one. -/
def circleCurve (a : Circle → X) (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ a) :
    SimpleClosedCurve (𝓡 3) X where
  toFun t := a (Circle.exp (2 * π * t))
  contMDiff_toFun := (ha.contMDiff.comp contMDiff_circleExp).comp
    (contDiff_const.mul contDiff_id).contMDiff
  periodic t := by simp [mul_add]
  injective_mod s t e := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ha.isEmbedding.injective e)
    refine ⟨-m, ?_⟩
    have h2 : (2 * π : ℝ) ≠ 0 := by positivity
    have : s = t + m := mul_left_cancel₀ h2 (by rw [hm]; ring)
    rw [this]
    push_cast
    ring
  immersion t h0 := by
    have hL := Manifold.mfderiv_comp_circleExp_ne_zero (t := 2 * π * t)
      (ha.contMDiff.mdifferentiable (by simp) _) (ha.isImmersion.injective_mfderiv (by simp) _)
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (a ∘ Circle.exp) (2 * π * t)
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => 2 * π * u) t
        (ContinuousLinearMap.toSpanSingleton ℝ (2 * π)) := by
      have := (hasDerivAt_id' t).const_mul (2 * π)
      rw [mul_one] at this
      exact this.hasFDerivAt.hasMFDerivAt
    have h1 := (((ha.contMDiff.comp contMDiff_circleExp).mdifferentiable (by simp)
      (2 * π * t)).hasMFDerivAt).comp t hd
    have h2 : L (2 * π) = 0 := (congrArg L (one_smul ℝ (2 * π)).symm).trans
      ((DFunLike.congr_fun h1.mfderiv (1 : ℝ)).symm.trans h0)
    refine hL (ContinuousLinearMap.ext fun r : ℝ => ?_)
    have h3 : (2 * π : ℝ) ≠ 0 := by positivity
    have h4 : L r = (r / (2 * π)) • L (2 * π) := by
      rw [← L.map_smul, smul_eq_mul, div_mul_cancel₀ _ h3]
    exact h4.trans (by rw [h2, smul_zero]; rfl)

/-- The curve runs through the circle. -/
theorem range_circleCurve {a : Circle → X} (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ a) :
    (circleCurve a ha).range = range a := by
  refine subset_antisymm (range_subset_iff.2 fun t => mem_range_self _) ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  exact ⟨s / (2 * π), congrArg a (congrArg Circle.exp (by field_simp))⟩

end Curve

/-- A disc in a set as a map of the plane. -/
theorem BoundsIn.exists_disc {X : Type*} [TopologicalSpace X] {a : Circle → X} (ha : Continuous a)
    {A : Set X} (h : BoundsIn a A) :
    ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, D z ∈ A) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = a (Circle.exp (2 * π * t)) := by
  obtain ⟨F, hF, hFA, hFa⟩ := h
  have hA : ∀ u, a u ∈ A := fun u =>
    hFa ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ u rfl ▸ hFA (mem_range_self _)
  exact Export.SideExtension.exists_disc (f := ⟨fun u => ⟨a u, hA u⟩, ha.subtype_mk hA⟩)
    ((Circle.nullhomotopic_iff_exists_extension_closedBall _).2
      ⟨⟨fun z => ⟨F z, hFA (mem_range_self z)⟩, hF.subtype_mk _⟩, fun u =>
        Subtype.ext (hFa _ u rfl)⟩)

/-- A map of surfaces which carries a circle with a disc in a side to one extends over the side. -/
theorem exists_extension_of_bounds {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
    {C : S.carrier × ℝ → SphereThree} {V : Set SphereThree} (hC : IsSideCollar C V)
    (α : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.carrier) {x y x' : SimpleClosedCurve (𝓡 2) S.carrier}
    (hxy : x.MeetsOnce y) (hχ : HasEulerChar S.carrier 0) (hα : α '' x.range = x'.range)
    {a a' : Circle → SphereThree} (ha : Continuous a) (ha' : Continuous a')
    (hx : ∀ t, C (x t, 0) = a (Circle.exp (2 * π * t)))
    (hx' : ∀ t, C (x' t, 0) = a' (Circle.exp (2 * π * t))) (hV : BoundsIn a (closure V))
    (hV' : BoundsIn a' (closure V)) :
    ∃ (Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) SphereThree SphereThree ∞) (δ : ℝ), 0 < δ ∧
      closure V ⊆ Ψ.source ∧ Ψ '' closure V = closure V ∧
      ∀ p t, |t| < δ → C (p, t) ∈ Ψ.source ∧ Ψ (C (p, t)) = C (α p, t) := by
  have hcut : IsCutSystem fun _ : Fin 1 => x :=
    isCutSystem_of_triangular S.orientation (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ => 0) (y := fun _ => y) (fun _ _ _ => hxy.1)
      (fun _ _ _ => finite_of_ncard_ne_zero (by rw [hxy.2]; exact one_ne_zero))
      (fun _ => by rw [hxy.2]; exact odd_one) fun i j hij => absurd (Subsingleton.elim i j) hij
  have hc : Continuous fun p : S.carrier => C (p, (0 : ℝ)) :=
    hC.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨D, hD, hDV, hDa⟩ := hV.exists_disc ha
  obtain ⟨D', hD', hDV', hDa'⟩ := hV'.exists_disc ha'
  refine hC.exists_extension_sphere hC α ⟨fun _ => x, hcut, fun γ hγ =>
    hcut.not_isPreconnected_compl_sdiff (by simpa using hχ) γ hγ⟩
    (fun _ => ⟨D, hD, hDV, fun t => (hDa t).trans (hx t).symm⟩) fun _ => ?_
  exact x'.exists_disc_of_mem_range (f := fun p => C (p, 0)) hD' hDV'
    (fun t => (hDa' t).trans (hx' t).symm) (α.continuous.comp x.contMDiff_toFun.continuous)
    (fun t => congrArg α (x.periodic t)) fun t => hα ▸ mem_image_of_mem α (mem_range_self t)

section Level

variable {h : SphereThree → ℝ} (hc : IsCompactSide h)
include hc

/-- The closure of the negative side of a regular function. -/
theorem closure_neg_eq : closure {x | h x < 0} = {x | h x ≤ 0} := by
  have h1 : {x | h x < 0} = {x | 0 ≤ h x}ᶜ := by
    ext x
    simp
  rw [h1, closure_compl, hc.interior_eq]
  ext x
  simp

variable {o : ManifoldOrientation (𝓡 3) SphereThree} (m : LevelModel o h)

/-- The collar of the zeros of a regular function is one of the negative side. -/
theorem isSideCollar_levelModel : IsSideCollar m.collar {x | h x < 0} := by
  have ho : IsOpen {x | h x < 0} := isOpen_lt hc.contMDiff.continuous continuous_const
  refine ⟨m.isLocalDiffeomorph, m.injective, fun p t => ?_, ho, ?_⟩
  · have h1 := m.pos_iff p t
    have h2 := m.zero_iff p t
    rw [mem_ofPred_eq, ← not_le, ← not_le, le_iff_lt_or_eq, h1, eq_comm, h2, le_iff_lt_or_eq,
      eq_comm (a := (0 : ℝ)) (b := t)]
  · rw [ho.frontier_eq, closure_neg_eq hc, prod_singleton, image_univ, ← range_comp]
    refine Eq.trans ?_ m.range_zero.symm
    ext x
    simp [le_antisymm_iff]

/-- A pair on the zeros of the function as a pair of curves of the surface. -/
theorem exists_curves {a b : Circle → SphereThree}
    (H : IsDiscPair {x | h x ≤ 0} {x | 0 ≤ h x} a b) :
    ∃ x y : SimpleClosedCurve (𝓡 2) m.surface.carrier, x.MeetsOnce y ∧
      (∀ t, m.collar (x t, 0) = a (Circle.exp (2 * π * t))) ∧
      ∀ t, m.collar (y t, 0) = b (Circle.exp (2 * π * t)) := by
  have hC := isSideCollar_levelModel hc m
  have hfr : frontier {x | h x < 0} = {x | h x ≤ 0} ∩ {x | 0 ≤ h x} := by
    rw [hC.isOpen.frontier_eq, closure_neg_eq hc]
    ext x
    simp
  have ha := range_circleCurve H.left_isSmoothEmbedding
  have hb := range_circleCurve H.right_isSmoothEmbedding
  obtain ⟨⟨q, -⟩, -⟩ := (hC.frontier_eq ▸ hfr ▸ H.left_subset (mem_range_self 1) :
    a 1 ∈ m.collar '' (univ ×ˢ {0}))
  have : Nonempty m.surface.carrier := ⟨q⟩
  obtain ⟨x, hx⟩ := hC.exists_curve (circleCurve a H.left_isSmoothEmbedding)
    (ha ▸ hfr ▸ H.left_subset)
  obtain ⟨y, hy⟩ := hC.exists_curve (circleCurve b H.right_isSmoothEmbedding)
    (hb ▸ hfr ▸ H.right_subset)
  have hsurj : ∀ u : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = u := fun u => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    exact ⟨s / (2 * π), congrArg Circle.exp (by field_simp)⟩
  obtain ⟨s, t, hst, hone, hli⟩ := H.exists_crossing
  obtain ⟨s, rfl⟩ := hsurj s
  obtain ⟨t, rfl⟩ := hsurj t
  refine ⟨x, y, hC.meetsOnce hx hy (s := s) (t := t) hst (by rw [ha, hb, hone]; rfl) ?_, hx, hy⟩
  rw [show (circleCurve a H.left_isSmoothEmbedding).velocity s = _ from
      mfderiv_turn H.left_isSmoothEmbedding.contMDiff s,
    show (circleCurve b H.right_isSmoothEmbedding).velocity t = _ from
      mfderiv_turn H.right_isSmoothEmbedding.contMDiff t]
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  convert hli.units_smul fun _ => Units.mk0 (2 * π : ℝ) h2π using 1
  funext k
  fin_cases k <;> simp [Units.smul_def]

/-- **Pairs with discs on a torus in the sphere** are matched by a diffeomorphism which keeps the
sides and is the identity near a given point off the circles. -/
theorem exists_diffeomorph_of_isDiscPair (hg : HasGenus h 1) {p : SphereThree} (hp : h p = 0)
    {a b a' b' : Circle → SphereThree} (H : IsDiscPair {x | h x ≤ 0} {x | 0 ≤ h x} a b)
    (H' : IsDiscPair {x | h x ≤ 0} {x | 0 ≤ h x} a' b') (hpa : p ∉ range a ∪ range b)
    (hpa' : p ∉ range a' ∪ range b') :
    ∃ Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree, (∀ᶠ x in 𝓝 p, Φ x = x) ∧
      (∀ x, (h (Φ x) ≤ 0 ↔ h x ≤ 0) ∧ (0 ≤ h (Φ x) ↔ 0 ≤ h x)) ∧
      Φ '' range a = range a' ∧ Φ '' range b = range b' := by
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨m⟩ := nonempty_levelModel (ManifoldOrientation.sphere 3) hc.contMDiff hc.regular
  have hC := isSideCollar_levelModel hc m
  have hle := closure_neg_eq hc
  have hcc : closure (closure {x | h x < 0})ᶜ = {x | h x < 0}ᶜ :=
    IsSideCollar.closure_compl_closure (N := orientedSphereThree) hC
  have hge : {x | h x < 0}ᶜ = {x | 0 ≤ h x} := by
    ext x
    simp
  have hz : ConnectedSpace {x | h x = 0} := hg.isSurfaceOfType.connectedSpace
  have hconn : ConnectedSpace m.surface.carrier :=
    m.zeroHomeomorph.symm.surjective.connectedSpace m.zeroHomeomorph.symm.continuous
  have hχ : HasEulerChar m.surface.carrier 0 := by
    simpa using hg.hasEulerChar.of_homeomorph m.zeroHomeomorph.symm
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_curves hc m H
  obtain ⟨x', y', hxy', hx', hy'⟩ := exists_curves hc m H'
  obtain ⟨q, rfl⟩ := m.range_zero.ge hp
  -- a disc about the point off the curves
  have hoff : ∀ {z : SimpleClosedCurve (𝓡 2) m.surface.carrier} {c : Circle → SphereThree},
      (∀ t, m.collar (z t, 0) = c (Circle.exp (2 * π * t))) → m.collar (q, 0) ∉ range c →
        q ∉ z.range := by
    rintro z c hz hc ⟨t, rfl⟩
    exact hc ⟨_, (hz t).symm⟩
  obtain ⟨W, hWo, hW, hqW⟩ : ∃ W : Set m.surface.carrier, IsOpen W ∧
      W ⊆ (x.range ∪ y.range ∪ (x'.range ∪ y'.range))ᶜ ∧ q ∈ W := by
    refine ⟨_, (((x.isCompact_range.union y.isCompact_range).union
      (x'.isCompact_range.union y'.isCompact_range)).isClosed).isOpen_compl, subset_rfl, ?_⟩
    rintro ((h1 | h1) | h1 | h1)
    exacts [hoff hx (fun h => hpa (.inl h)) h1, hoff hy (fun h => hpa (.inr h)) h1,
      hoff hx' (fun h => hpa' (.inl h)) h1, hoff hy' (fun h => hpa' (.inr h)) h1]
  obtain ⟨i, hi, hii, rfl⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) q
  have hio : IsOpenEmbedding i := .of_continuous_injective_isOpenMap hi.contMDiff.continuous hii
    hi.isOpenMap
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 (hWo.preimage hio.continuous) 0 hqW
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Homeomorph.smulOfNeZero (r / 2) (half_pos hr).ne'
  have hie : IsOpenEmbedding (i ∘ e) := hio.comp e.isOpenEmbedding
  have hKW : (i ∘ e) '' closedBall 0 1 ⊆ W := by
    rintro _ ⟨v, hv, rfl⟩
    refine hrW (mem_ball_zero_iff.2 ?_)
    show ‖(r / 2) • v‖ < r
    rw [norm_smul, Real.norm_of_nonneg (half_pos hr).le]
    nlinarith [mem_closedBall_zero_iff.1 hv]
  have hsub : ∀ {S : Set m.surface.carrier}, S ⊆ x.range ∪ y.range ∪ (x'.range ∪ y'.range) →
      S ⊆ ((i ∘ e) '' closedBall 0 1)ᶜ := fun hS v hv hvK => hW (hKW hvK) (hS hv)
  obtain ⟨α, hα, hαx, hαy⟩ := exists_diffeomorph_carry_pair m.surface.orientation
    (((isCompact_closedBall 0 1).image hie.continuous).isClosed.isOpen_compl)
    (Manifold3.isPreconnected_compl_image_closedBall (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hie) hxy hxy'
    (hsub fun v hv => .inl (.inl hv)) (hsub fun v hv => .inl (.inr hv))
    (hsub fun v hv => .inr (.inl hv)) (hsub fun v hv => .inr (.inr hv))
  -- the extensions over the two sides
  obtain ⟨Ψ₁, δ₁, hδ₁, hs₁, hi₁, hg₁⟩ := exists_extension_of_bounds hC α hxy hχ hαx
    H.left_isSmoothEmbedding.contMDiff.continuous H'.left_isSmoothEmbedding.contMDiff.continuous
    hx hx' (hle ▸ H.left_bounds) (hle ▸ H'.left_bounds)
  obtain ⟨Ψ₂, δ₂, hδ₂, hs₂, hi₂, hg₂⟩ := exists_extension_of_bounds hC.turn α hxy.symm hχ hαy
    H.right_isSmoothEmbedding.contMDiff.continuous H'.right_isSmoothEmbedding.contMDiff.continuous
    (by simpa using hy) (by simpa using hy') (hcc ▸ hge ▸ H.right_bounds)
    (hcc ▸ hge ▸ H'.right_bounds)
  rw [hcc] at hs₂ hi₂
  obtain ⟨Φ, hΦ₁, hΦ₂, hΦ⟩ := hC.exists_diffeomorph_of_sides hC α.bijective hs₁ hi₁ hs₂ hi₂
    (lt_min hδ₁ hδ₂) (fun p t ht => hg₁ p t (ht.trans_le (min_le_left _ _))) fun p t ht => by
      simpa using hg₂ p (-t) (by rw [abs_neg]; exact ht.trans_le (min_le_right _ _))
  have hδ := lt_min hδ₁ hδ₂
  have hcirc : ∀ {z z' : SimpleClosedCurve (𝓡 2) m.surface.carrier} {c c' : Circle → SphereThree}
      (hc : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c)
      (hc' : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c'),
      (∀ t, m.collar (z t, 0) = c (Circle.exp (2 * π * t))) →
      (∀ t, m.collar (z' t, 0) = c' (Circle.exp (2 * π * t))) → α '' z.range = z'.range →
        Φ '' range c = range c' := by
    intro z z' c c' hc hc' hz hz' hα
    have key : ∀ {z : SimpleClosedCurve (𝓡 2) m.surface.carrier} {c : Circle → SphereThree}
        (hc : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c),
        (∀ t, m.collar (z t, 0) = c (Circle.exp (2 * π * t))) →
          range c = (fun v => m.collar (v, (0 : ℝ))) '' z.range := fun {z c} hc hz => by
      rw [← range_circleCurve hc, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext fun t => (hz t).symm)
    rw [key hc hz, key hc' hz', ← hα, image_image, image_image]
    exact image_congr fun v _ => hΦ v 0 (by simpa using hδ)
  refine ⟨Φ, ?_, fun x => ⟨?_, ?_⟩,
    hcirc H.left_isSmoothEmbedding H'.left_isSmoothEmbedding hx hx' hαx,
    hcirc H.right_isSmoothEmbedding H'.right_isSmoothEmbedding hy hy' hαy⟩
  · have ho : IsOpen (m.collar '' (((i ∘ e) '' ball 0 1) ×ˢ Ioo (-min δ₁ δ₂) (min δ₁ δ₂))) :=
      m.isOpenEmbedding.isOpenMap _ ((hie.isOpenMap _ isOpen_ball).prod isOpen_Ioo)
    filter_upwards [ho.mem_nhds ⟨(i 0, 0), ⟨⟨0, mem_ball_self one_pos, by simp [e]⟩,
      neg_lt_zero.2 hδ, hδ⟩, rfl⟩]
    rintro _ ⟨⟨v, t⟩, ⟨⟨w, hw, rfl⟩, ht⟩, rfl⟩
    exact (hΦ _ t (abs_lt.2 ht)).trans (congrArg (fun v => m.collar (v, t))
      (hα (not_not.2 ⟨w, ball_subset_closedBall hw, rfl⟩)))
  · have himg : Φ '' {x | h x ≤ 0} = {x | h x ≤ 0} := by
      rw [← hle, hΦ₁.image_eq, hi₁]
    have hmem : Φ x ∈ Φ '' {x | h x ≤ 0} ↔ x ∈ {x | h x ≤ 0} := Φ.injective.mem_set_image
    rwa [himg] at hmem
  · have himg : Φ '' {x | 0 ≤ h x} = {x | 0 ≤ h x} := by
      rw [← hge, hΦ₂.image_eq, hi₂]
    have hmem : Φ x ∈ Φ '' {x | 0 ≤ h x} ↔ x ∈ {x | 0 ≤ h x} := Φ.injective.mem_set_image
    rwa [himg] at hmem

end Level

end FurtherProofs.CrossingClass

end
