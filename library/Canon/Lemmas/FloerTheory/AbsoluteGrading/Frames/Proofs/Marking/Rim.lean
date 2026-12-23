/-
The rim of a small chart disc and the rim of an embedded disc with the same centre.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Topology.PlanarSign
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Small rims around a point

Let `D` embed the plane in a Riemann surface with centre `z`.  Inside the closed disc and off `z`
the small circles of the preferred chart at `z` are homotopic to the rim of `D`, all run in one of
the two directions.  A homotopy of circles moves the class of the first to the class of the second
along its track.

## Main results

* `FloerTheory.AbsoluteGrading.exists_homotopy_chartRim`: the homotopies.
* `FloerTheory.AbsoluteGrading.mulEquivOfPath_circleClass`,
  `FloerTheory.AbsoluteGrading.exists_mulEquivOfPath_circleClass_inv`: the change of base point.
-/

open Set Function Metric Topology CategoryTheory FundamentalGroup
open scoped unitInterval

noncomputable section

namespace FloerTheory.AbsoluteGrading

section Track

variable {X : Type*} [TopologicalSpace X]

/-- A homotopy of circles moves the class of the first to that of the second along its track. -/
theorem mulEquivOfPath_circleClass {γ γ' : C(Circle, X)} (F : γ.Homotopy γ') :
    fundamentalGroupMulEquivOfPath (F.evalAt 1) (circleClass γ) = circleClass γ' := by
  rw [fundamentalGroupMulEquivOfPath_eq_comp]
  show _ ≫ toArrow (circleClass γ) ≫ _ = toArrow (circleClass γ')
  rw [circleClass_comp_evalAt F]
  simp

/-- A homotopy onto the reversed circle moves the class of the first to the inverse class, along a
path with the points of the track. -/
theorem exists_mulEquivOfPath_circleClass_inv {γ γ' δ : C(Circle, X)} (F : δ.Homotopy γ')
    (hγ' : ∀ u, γ' u = γ u⁻¹) :
    ∃ q : Path (δ 1) (γ 1), (∀ t, q t = F (t, 1)) ∧
      fundamentalGroupMulEquivOfPath q (circleClass δ) = (circleClass γ)⁻¹ := by
  have key : ∀ (y : X) (c' : Path y y) (e : y = γ 1), (∀ t, c' t = (circleLoop γ).symm t) →
      ∀ q : Path (δ 1) y, fundamentalGroupMulEquivOfPath q (circleClass δ) =
        fromPath (Path.Homotopic.Quotient.mk c') →
      ∃ q' : Path (δ 1) (γ 1), (∀ t, q' t = q t) ∧
        fundamentalGroupMulEquivOfPath q' (circleClass δ) = (circleClass γ)⁻¹ := by
    intro y c' e hc' q hq
    subst e
    refine ⟨q, fun t => rfl, hq.trans ?_⟩
    rw [show c' = (circleLoop γ).symm from Path.ext (funext hc')]
    rfl
  refine key (γ' 1) (circleLoop γ') (by rw [hγ', inv_one]) (fun t => ?_) (F.evalAt 1)
    (mulEquivOfPath_circleClass F)
  show γ' (Circle.exp (2 * Real.pi * t)) = γ (Circle.exp (2 * Real.pi * (σ t : I)))
  rw [hγ', unitInterval.coe_symm_eq, mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div]

end Track

/-- **Small rims are homotopic to the rim of the disc**, inside the closed disc and off its
centre, in one of the two directions for all small radii. -/
theorem exists_homotopy_chartRim {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {z : S} {D : EuclideanSpace ℝ (Fin 2) → S} (hD : IsOpenEmbedding D)
    (h0 : D 0 = z) :
    ∃ (η : C(Circle, Circle)) (δ : ℝ), (η = ContinuousMap.id Circle ∨ η = Circle.invMap) ∧ 0 < δ ∧
      closedBall (chartAt ℂ z z) δ ⊆ (chartAt ℂ z).target ∧
      (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) δ ⊆ D '' closedBall 0 1 ∧
      ∀ (r : ℝ), 0 < r → r ≤ δ → ∀ rimD rim : C(Circle, ↥({z}ᶜ : Set S)),
        (∀ u, (rimD u : S) = D (Surface.circlePlane u)) →
        (∀ u, (rim u : S) = (chartAt ℂ z).symm (chartAt ℂ z z + r * u)) →
        ∃ F : rim.Homotopy (rimD.comp η), ∀ p, (F p : S) ∈ D '' closedBall 0 1 := by
  set κ := chartAt ℂ z
  set w₀ := κ z
  set L := Complex.orthonormalBasisOneI.repr
  have hw₀ : κ.symm w₀ = z := κ.left_inv (mem_chart_source ℂ z)
  have hcp : ∀ u : Circle, Surface.circlePlane u = L (u : ℂ) := fun u => by
    ext i
    fin_cases i <;> simp [Surface.circlePlane, L]
  -- a closed chart disc inside the disc
  obtain ⟨ε, hε, hεsub⟩ : ∃ ε, 0 < ε ∧
      ∀ y ∈ closedBall w₀ ε, y ∈ κ.target ∧ κ.symm y ∈ D '' ball 0 1 := by
    have ho : IsOpen (κ.target ∩ κ.symm ⁻¹' (D '' ball 0 1)) :=
      κ.isOpen_inter_preimage_symm (hD.isOpenMap _ isOpen_ball)
    obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds (x := w₀)
      ⟨κ.map_source (mem_chart_source ℂ z), by
        show κ.symm w₀ ∈ D '' ball 0 1
        rw [hw₀]
        exact ⟨0, mem_ball_self one_pos, h0⟩⟩)
    exact ⟨ε, hε, fun y hy => h hy⟩
  let G : ℂ → ℂ := fun y => L.symm (invFun D (κ.symm y))
  have hGD : ∀ y ∈ closedBall w₀ ε, D (L (G y)) = κ.symm y ∧ ‖G y‖ < 1 := fun y hy => by
    obtain ⟨v, hv, e⟩ := (hεsub y hy).2
    simp only [G, ← e, leftInverse_invFun hD.injective v, LinearIsometryEquiv.norm_map,
      L.apply_symm_apply, true_and]
    exact mem_ball_zero_iff.1 hv
  have hGc : ContinuousOn G (closedBall w₀ ε) := by
    have hcont : ContinuousOn (invFun D) (range D) := by
      rw [hD.isEmbedding.isInducing.continuousOn_iff]
      exact continuousOn_id.congr fun x hx => invFun_eq hx
    exact L.symm.continuous.comp_continuousOn (hcont.comp
      (κ.continuousOn_symm.mono fun y hy => (hεsub y hy).1)
      fun y hy => image_subset_range _ _ (hεsub y hy).2)
  have hGi : InjOn G (closedBall w₀ ε) := fun a ha b hb e => by
    have h := (hGD a ha).1
    rw [e, (hGD b hb).1] at h
    exact (κ.symm.injOn (hεsub b hb).1 (hεsub a ha).1 h).symm
  have hG0 : G w₀ = 0 := by
    simp only [G, hw₀, ← h0, leftInverse_invFun hD.injective 0, map_zero]
  obtain ⟨r₀, hr₀, hr₀ε, f, hf, hdeg⟩ :=
    Complex.exists_degree_circle_eq_one_or_neg_one hε hGc hGi
  simp only [hG0, sub_zero] at hf
  obtain ⟨η, hη, hfη⟩ : ∃ η, (η = ContinuousMap.id Circle ∨ η = Circle.invMap) ∧
      f.Homotopic η := by
    rcases hdeg with h | h
    · exact ⟨_, .inl rfl, Circle.homotopic_of_degree_eq (by rw [h, Circle.degree_id])⟩
    · refine ⟨_, .inr rfl, Circle.homotopic_of_degree_eq ?_⟩
      have e : Circle.invMap.comp (ContinuousMap.id Circle) = Circle.invMap := rfl
      rw [h, ← e, Circle.degree_invMap_comp, Circle.degree_id]
  obtain ⟨H⟩ := hfη
  refine ⟨η, r₀, hη, hr₀, fun y hy => (hεsub y (closedBall_subset_closedBall hr₀ε.le hy)).1,
    ?_, fun r hr hrδ rimD rim hrimD hrim => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact image_mono ball_subset_closedBall (hεsub y (closedBall_subset_closedBall hr₀ε.le hy)).2
  -- the circle of radius `r₀`
  have hR : ∀ (t : I) (u : Circle),
      w₀ + (((1 - (t : ℝ)) * r + t * r₀ : ℝ) : ℂ) * u ∈ closedBall w₀ ε ∧
        0 < (1 - (t : ℝ)) * r + t * r₀ := fun t u => by
    have hpos : 0 < (1 - (t : ℝ)) * r + t * r₀ := by nlinarith [t.2.1, t.2.2]
    refine ⟨?_, hpos⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, Circle.norm_coe, mul_one]
    nlinarith [t.2.1, t.2.2]
  have hz : ∀ y ∈ closedBall w₀ ε, y ≠ w₀ → κ.symm y ∈ ({z}ᶜ : Set S) := fun y hy hne e => by
    rw [mem_singleton_iff, ← hw₀] at e
    exact hne (κ.symm.injOn (hεsub y hy).1 (hεsub w₀ (mem_closedBall_self hε.le)).1 e)
  have hne : ∀ (t : I) (u : Circle), w₀ + (((1 - (t : ℝ)) * r + t * r₀ : ℝ) : ℂ) * u ≠ w₀ :=
    fun t u e => by
      rw [add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero] at e
      exact e.elim (hR t u).2.ne' (Circle.coe_ne_zero u)
  have hF₁z : ∀ p : I × Circle,
      κ.symm (w₀ + (((1 - (p.1 : ℝ)) * r + p.1 * r₀ : ℝ) : ℂ) * p.2) ∈ ({z}ᶜ : Set S) :=
    fun p => hz _ (hR p.1 p.2).1 (hne p.1 p.2)
  let F₁ : I × Circle → ↥({z}ᶜ : Set S) := fun p =>
    ⟨κ.symm (w₀ + (((1 - (p.1 : ℝ)) * r + p.1 * r₀ : ℝ) : ℂ) * p.2), hF₁z p⟩
  have hcirc : Continuous fun p : I × Circle =>
      w₀ + (((1 - (p.1 : ℝ)) * r + p.1 * r₀ : ℝ) : ℂ) * (p.2 : ℂ) := by fun_prop
  have hF₁ : Continuous F₁ := by
    have h := (κ.continuousOn_symm.mono fun y hy => (hεsub y hy).1 :
      ContinuousOn κ.symm (closedBall w₀ ε)).comp_continuous hcirc fun p => (hR p.1 p.2).1
    exact h.subtype_mk hF₁z
  have hmemr₀ : ∀ u : Circle, w₀ + (r₀ : ℂ) * u ∈ closedBall w₀ ε ∧ w₀ + (r₀ : ℂ) * u ≠ w₀ :=
    fun u => by simpa using And.intro (hR 1 u).1 (hne 1 u)
  set N : Circle → ℝ := fun u => ‖G (w₀ + r₀ * u)‖
  have hN : ∀ u, 0 < N u := fun u => norm_pos_iff.2 fun e => (hmemr₀ u).2
    (hGi (hmemr₀ u).1 (mem_closedBall_self hε.le) (e.trans hG0.symm))
  have hNc : Continuous N := (hGc.comp_continuous (by fun_prop) fun u => (hmemr₀ u).1).norm
  have hNle : ∀ u, N u ≤ 1 := fun u => (hGD _ (hmemr₀ u).1).2.le
  have hpos : ∀ (t : I) u, 0 < (1 - (t : ℝ)) * N u + t ∧ (1 - (t : ℝ)) * N u + t ≤ 1 := fun t u =>
    ⟨by nlinarith [mul_nonneg t.2.1 (sub_nonneg.2 (hNle u)), hN u],
      by nlinarith [mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 (hNle u))]⟩
  let F₂ : I × Circle → S := fun p =>
    D (L ((((1 - (p.1 : ℝ)) * N p.2 + p.1 : ℝ) : ℂ) * (H p : ℂ)))
  have hF₂z : ∀ p, F₂ p ∈ ({z}ᶜ : Set S) := fun p e => by
    rw [mem_singleton_iff, ← h0] at e
    have h := hD.injective e
    rw [LinearIsometryEquiv.map_eq_zero_iff, mul_eq_zero, Complex.ofReal_eq_zero] at h
    exact h.elim (hpos p.1 p.2).1.ne' (Circle.coe_ne_zero _)
  have hF₂ : Continuous F₂ :=
    hD.continuous.comp (L.continuous.comp (by fun_prop))
  let mid : C(Circle, ↥({z}ᶜ : Set S)) :=
    ⟨fun u => F₁ (1, u), hF₁.comp (by fun_prop)⟩
  let A : rim.Homotopy mid :=
    { toFun := F₁
      continuous_toFun := hF₁
      map_zero_left := fun u => Subtype.ext (by simp [F₁, hrim u, κ, w₀])
      map_one_left := fun u => rfl }
  let B : mid.Homotopy (rimD.comp η) :=
    { toFun := fun p => ⟨F₂ p, hF₂z p⟩
      continuous_toFun := hF₂.subtype_mk _
      map_zero_left := fun u => Subtype.ext (by
        show F₂ (0, u) = κ.symm (w₀ + (((1 - ((1 : I) : ℝ)) * r + ((1 : I) : ℝ) * r₀ : ℝ) : ℂ) * u)
        simp only [F₂, H.apply_zero, Icc.coe_zero, Icc.coe_one, sub_zero, one_mul, add_zero,
          sub_self, zero_mul, zero_add]
        rw [← hf u]
        exact (hGD _ (hmemr₀ u).1).1)
      map_one_left := fun u => Subtype.ext (by
        show F₂ (1, u) = _
        simp [F₂, hrimD, hcp]) }
  refine ⟨A.trans B, fun p => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs with hp
  · exact image_mono ball_subset_closedBall (hεsub _ (hR _ _).1).2
  · refine ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rw [LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hpos _ _).1.le, Circle.norm_coe, mul_one]
    exact (hpos _ _).2

end FloerTheory.AbsoluteGrading
