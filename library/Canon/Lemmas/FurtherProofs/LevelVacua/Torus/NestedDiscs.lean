/-
A disc inside a disc of a marked surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CappedCuts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Inverse
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.InnerPoints

/-!
# A disc inside a disc

A disc inside another one is a disc of the sphere which caps the larger one.

## Main results

* `FarTopology.ConformalBlocks.CapChart.exists_nested`: the two collapses commute.
* `FarTopology.ConformalBlocks.CapChart.exists_nested_glueing`: the same with marked points inside
  the two discs.
-/

open Set Function Metric BordismB BordismB.MarkedSurface Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.CapChart

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- **A disc inside a disc** is one of the sphere which caps the larger disc, and the two collapses
commute. -/
theorem exists_nested {X : MarkedSurface} (φ ψ : CapChart X) (κ : CapModel) {P : Finset E2}
    (h : ψ.toFun '' ball 0 4 ⊆ φ.toFun '' ball 0 1)
    (hP : ∀ x ∈ P, ‖x‖ < 1 ∧ φ.toFun x ∉ ψ.toFun '' ball 0 4) :
    ∃ χ : CapChart (κ.sphere P), (∀ x ∈ ball (0 : E2) 4, ∀ z ∈ ball (0 : E2) 1,
        φ.toFun z = ψ.toFun x → χ.toFun x = κ.opening z) ∧
      ∀ y ∉ φ.toFun '' Metric.sphere 0 1,
        Equiv.sumAssoc _ _ _ (Sum.map (φ.collapse κ) id (ψ.collapse κ y)) =
          Sum.map id (χ.collapse κ) (φ.collapse κ y) := by
  have h14 : ball (0 : E2) 1 ⊆ ball 0 4 := ball_subset_ball (by norm_num)
  have hinj : InjOn φ.toFun (ball 0 1) := φ.injOn.mono h14
  set g : X.surface.carrier → (standardSphere 1).surface.carrier :=
    κ.opening ∘ invFunOn φ.toFun (ball 0 1)
  have hg : ∀ {z : E2}, z ∈ ball (0 : E2) 1 → g (φ.toFun z) = κ.opening z := fun hz =>
    congrArg κ.opening (hinj.leftInvOn_invFunOn hz)
  have hgi : InjOn g (φ.toFun '' ball 0 1) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [hg hz, hg hw] at e
    exact congrArg φ.toFun (κ.bijOn_opening.injOn hz hw e)
  let χ : CapChart (κ.sphere P) := ψ.carry g (fun x hx => by
      obtain ⟨z, hz, hzx⟩ := h ⟨x, hx, rfl⟩
      have hφ := φ.isLocalDiffeomorphAt z (h14 hz)
      have hi := Manifold.isLocalDiffeomorphAt_invFunOn isOpen_ball hinj hz hφ
      have hz' : invFunOn φ.toFun (ball 0 1) (φ.toFun z) = z := hinj.leftInvOn_invFunOn hz
      have ho := κ.isLocalDiffeomorphAt_opening _ (hz'.symm ▸ hz)
      rw [← hzx]
      exact ⟨hi.comp (𝓡 2) _ ho, (κ.preservesAt_opening _ (hz'.symm ▸ hz)).comp
        (CurveGlueing.preservesAt_invFunOn isOpen_ball hinj hz hφ (φ.preservesAt z (h14 hz)))
        (ho.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))⟩)
    (hgi.mono h) fun x hx hp => by
      obtain ⟨z, hz, hzx⟩ := h ⟨x, hx, rfl⟩
      rw [← hzx, hg hz] at hp
      rcases κ.mem_points_sphere.1 hp with e | ⟨w, hw, e⟩
      · exact κ.bijOn_opening.mapsTo hz e
      · have hw' := mem_ball_zero_iff.2 (hP w hw).1
        obtain rfl := κ.bijOn_opening.injOn hw' hz e
        exact (hP w hw).2 ⟨x, hx, hzx.symm⟩
  refine ⟨χ, fun x hx z hz e => (congrArg g e.symm).trans (hg hz), fun y hy => ?_⟩
  by_cases hyφ : y ∈ φ.toFun '' ball 0 1
  · have hc := ψ.collapse_carry κ (ψ := χ) rfl h hgi hyφ
    obtain ⟨z, hz, rfl⟩ := hyφ
    have hw : ∀ {w}, ψ.collapse κ (φ.toFun z) = Sum.inl w → w ∈ φ.toFun '' ball 0 1 := by
      intro w e
      by_cases hx : φ.toFun z ∈ ψ.toFun '' ball 0 4
      · obtain ⟨x, hx, hxz⟩ := hx
        refine h ?_
        rw [← hxz] at e
        rcases lt_trichotomy ‖x‖ 1 with h1 | h1 | h1
        · rw [ψ.collapse_of_lt_one κ h1] at e
          exact (Sum.inr_ne_inl e).elim
        · rw [ψ.collapse_of_eq_one κ h1] at e
          exact ⟨0, mem_ball_self (by norm_num), Sum.inl_injective e⟩
        · have hx4 := mem_ball_zero_iff.1 hx
          rw [ψ.collapse_of_one_lt κ hx4 h1] at e
          exact ⟨_, mem_ball_zero_iff.2 (κ.norm_squash_lt x h1 hx4), Sum.inl_injective e⟩
      · rw [ψ.collapse_of_notMem κ hx] at e
        exact Sum.inl_injective e ▸ ⟨z, hz, rfl⟩
    rw [φ.collapse_of_lt_one κ (mem_ball_zero_iff.1 hz)]
    rw [hg hz] at hc
    refine Eq.trans ?_ (congrArg Sum.inr hc).symm
    rcases e : ψ.collapse κ (φ.toFun z) with w | w
    · obtain ⟨v, hv, rfl⟩ := hw e
      refine (congrArg (fun u => Equiv.sumAssoc _ _ _ (Sum.inl u))
        (φ.collapse_of_lt_one κ (mem_ball_zero_iff.1 hv))).trans ?_
      exact congrArg (fun u => Sum.inr (Sum.inl u)) (hg hv).symm
    · rfl
  · have e : ∃ w, φ.collapse κ y = Sum.inl w := by
      by_cases hx : y ∈ φ.toFun '' ball 0 4
      · obtain ⟨x, hx, rfl⟩ := hx
        have h1 : 1 < ‖x‖ := lt_of_le_of_ne
          (not_lt.1 fun h1 => hyφ ⟨x, mem_ball_zero_iff.2 h1, rfl⟩)
          fun h1 => hy ⟨x, mem_sphere_zero_iff_norm.2 h1.symm, rfl⟩
        exact ⟨_, φ.collapse_of_one_lt κ (mem_ball_zero_iff.1 hx) h1⟩
      · exact ⟨_, φ.collapse_of_notMem κ hx⟩
    obtain ⟨w, e⟩ := e
    rw [ψ.collapse_of_notMem κ fun hx => hyφ (h hx), e]
    exact congrArg (fun u => Equiv.sumAssoc _ _ _ (Sum.inl u)) e

/-- **A disc with marked points inside a disc**: the sphere which caps the larger disc is glued from
itself and the sphere which caps the smaller one, and the two collapses commute. -/
theorem exists_nested_glueing {X : MarkedSurface} (φ ψ : CapChart X) (κ : CapModel)
    {P₀ P P₃ Q : Finset E2} {z₀ : E2} (h : ψ.toFun '' ball 0 4 ⊆ φ.toFun '' ball 0 1)
    (hP₀ : ∀ x ∈ P₀, ‖x‖ < 1 ∧ φ.toFun x ∉ ψ.toFun '' ball 0 4)
    (hz₀ : ‖z₀‖ < 1) (hφψ : φ.toFun z₀ = ψ.toFun 0)
    (hQ : ∀ x ∈ Q, ‖x‖ < 1) (hP : ∀ x, x ∈ P ↔ x = z₀ ∨ x ∈ P₀)
    (hP₃ : ∀ x, x ∈ P₃ ↔ (‖x‖ < 1 ∧ ∃ y ∈ Q, φ.toFun x = ψ.toFun y) ∨ x ∈ P₀)
    (hd : ∀ x z : E2, ‖x‖ < 1 → ‖z‖ < 1 → φ.toFun z = ψ.toFun x → ∃ r : ℝ, 0 < r ∧
      (mfderiv (𝓡 2) (𝓡 2) ψ.toFun x (polar 1 0) : E2) =
        r • (mfderiv (𝓡 2) (𝓡 2) φ.toFun z (polar 1 0) : E2))
    {b : (κ.sphere P).points} (hb : b.1 = κ.opening z₀) :
    ∃ (c : _) (H : ((κ.sphere P).union (κ.sphere Q)).Glueing (sumInl _ _ b)
        (sumInr _ _ (κ.point Q)) c (κ.sphere P₃)),
      H.collapse (standardPoint 1 0) = Sum.inl (standardPoint 1 0) ∧
      ∀ y ∉ φ.toFun '' Metric.sphere 0 1,
        Equiv.sumAssoc _ _ _ (Sum.map (φ.collapse κ) id (ψ.collapse κ y)) =
          Sum.map id H.collapse (φ.collapse κ y) := by
  have h14 : ball (0 : E2) 1 ⊆ ball 0 4 := ball_subset_ball (by norm_num)
  have hinj : InjOn φ.toFun (ball 0 1) := φ.injOn.mono h14
  obtain ⟨χ, hχ, hc⟩ := φ.exists_nested ψ κ h hP₀
  have hz₀' := mem_ball_zero_iff.2 hz₀
  have hχ₀ : χ.toFun 0 = κ.opening z₀ := hχ 0 (mem_ball_self (by norm_num)) z₀ hz₀' hφψ
  have hψ : ∀ x : E2, ‖x‖ < 1 → ∃ z ∈ ball (0 : E2) 1, φ.toFun z = ψ.toFun x := fun x hx =>
    h ⟨x, h14 (mem_ball_zero_iff.2 hx), rfl⟩
  have hB : ∀ y, y ∈ (κ.sphere P).points ↔ y = χ.toFun 0 ∨ y ∈ (κ.sphere P₀).points := fun y => by
    rw [hχ₀]
    refine κ.mem_points_sphere.trans (Iff.trans ?_ (or_congr Iff.rfl κ.mem_points_sphere).symm)
    constructor
    · rintro (e | ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inl e)
      · exact ((hP x).1 hx).imp (congrArg κ.opening) fun h => Or.inr ⟨x, h, rfl⟩
    · rintro (rfl | e | ⟨x, hx, rfl⟩)
      exacts [Or.inr ⟨z₀, (hP _).2 (Or.inl rfl), rfl⟩, Or.inl e,
        Or.inr ⟨x, (hP x).2 (Or.inr hx), rfl⟩]
  have hY : ∀ y, y ∈ (κ.sphere P₃).points ↔
      (∃ x ∈ Q, χ.toFun x = y) ∨ y ∈ (κ.sphere P₀).points := fun y => by
    refine κ.mem_points_sphere.trans (Iff.trans ?_ (or_congr Iff.rfl κ.mem_points_sphere).symm)
    constructor
    · rintro (e | ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inl e)
      · rcases (hP₃ x).1 hx with ⟨hx, w, hw, e⟩ | hx
        · exact Or.inl ⟨w, hw, hχ w (h14 (mem_ball_zero_iff.2 (hQ w hw))) x
            (mem_ball_zero_iff.2 hx) e⟩
        · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
    · rintro (⟨x, hx, rfl⟩ | e | ⟨x, hx, rfl⟩)
      · obtain ⟨z, hz, e⟩ := hψ x (hQ x hx)
        exact Or.inr ⟨z, (hP₃ z).2 (Or.inl ⟨mem_ball_zero_iff.1 hz, x, hx, e⟩),
          (hχ x (h14 (mem_ball_zero_iff.2 (hQ x hx))) z hz e).symm⟩
      · exact Or.inl e
      · exact Or.inr ⟨x, (hP₃ x).2 (Or.inr hx), rfl⟩
  have hr : ∀ x : E2, ‖x‖ < 1 → ∃ A : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (χ.toFun x),
      (∀ v, A v = mfderiv (𝓡 2) (𝓡 2) χ.toFun x v) ∧
        Module.Ray.map A (planeRay 0) = κ.innerRay (χ.toFun x) := fun x hx => by
    obtain ⟨z, hz, e⟩ := hψ x hx
    have hx4 := h14 (mem_ball_zero_iff.2 hx)
    set u : E2 → E2 := invFunOn φ.toFun (ball 0 1) ∘ ψ.toFun
    have hu (y : E2) (hy : y ∈ ball (0 : E2) 4) :
        u y ∈ ball (0 : E2) 1 ∧ φ.toFun (u y) = ψ.toFun y :=
      have hy' := h ⟨y, hy, rfl⟩
      ⟨invFunOn_mem hy', invFunOn_eq hy'⟩
    obtain rfl : u x = z := hinj (hu x hx4).1 hz ((hu x hx4).2.trans e.symm)
    have hφ := φ.isLocalDiffeomorphAt _ (h14 hz)
    have hud : MDifferentiableAt (𝓡 2) (𝓡 2) u x := by
      have hi := Manifold.isLocalDiffeomorphAt_invFunOn isOpen_ball hinj hz hφ
      rw [e] at hi
      exact (hi.mdifferentiableAt (by simp)).comp x
        ((ψ.isLocalDiffeomorphAt x hx4).mdifferentiableAt (by simp))
    have hnhds := isOpen_ball.mem_nhds hx4
    have h1 : ∀ v : E2, (mfderiv (𝓡 2) (𝓡 2) ψ.toFun x v : E2) =
        (mfderiv (𝓡 2) (𝓡 2) φ.toFun (u x) (mfderiv (𝓡 2) (𝓡 2) u x v) : E2) := fun v => by
      have hev : ψ.toFun =ᶠ[𝓝 x] φ.toFun ∘ u := by
        filter_upwards [hnhds] with y hy using (hu y hy).2.symm
      exact (DFunLike.congr_fun hev.mfderiv_eq v).trans
        (mfderiv_comp_apply x (hφ.mdifferentiableAt (by simp)) hud v)
    have h2 : ∀ v : E2, (mfderiv (𝓡 2) (𝓡 2) χ.toFun x v : E2) =
        (mfderiv (𝓡 2) (𝓡 2) κ.opening (u x) (mfderiv (𝓡 2) (𝓡 2) u x v) : E2) := fun v => by
      have hev : χ.toFun =ᶠ[𝓝 x] κ.opening ∘ u := by
        filter_upwards [hnhds] with y hy using hχ y hy _ (hu y hy).1 (hu y hy).2
      exact (DFunLike.congr_fun hev.mfderiv_eq v).trans (mfderiv_comp_apply x
        ((κ.isLocalDiffeomorphAt_opening _ hz).mdifferentiableAt (by simp)) hud v)
    obtain ⟨r, hr, hd⟩ := hd x _ hx (mem_ball_zero_iff.1 hz) e
    have h3 : (mfderiv (𝓡 2) (𝓡 2) u x (polar 1 0) : E2) = r • polar 1 0 := by
      refine (hφ.mfderivToContinuousLinearEquiv (by simp)).injective ?_
      refine (h1 _).symm.trans (hd.trans ?_)
      exact (map_smul (mfderiv (𝓡 2) (𝓡 2) φ.toFun (u x)) r (polar 1 0 : E2)).symm
    let A' : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (κ.opening (u x)) :=
      ((κ.isLocalDiffeomorphAt_opening _ hz).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    have h4 : (mfderiv (𝓡 2) (𝓡 2) χ.toFun x (polar 1 0) : E2) = r • (A' (polar 1 0) : E2) := by
      refine (h2 _).trans ((congrArg (mfderiv (𝓡 2) (𝓡 2) κ.opening (u x)) h3).trans ?_)
      exact map_smul A' r (polar 1 0 : E2)
    have h5 : (κ.innerRay (χ.toFun x) : Module.RaySpace E2) = Module.Ray.map A' (planeRay 0) := by
      rw [hχ x hx4 _ hz e]
      exact κ.innerRay_opening (mem_ball_zero_iff.1 hz) A' fun v => rfl
    refine ⟨((χ.isLocalDiffeomorphAt x hx4).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv,
      fun v => rfl, Eq.trans ?_ h5.symm⟩
    refine (Module.Ray.map_apply _ _ _).trans (Eq.trans ?_ (Module.Ray.map_apply _ _ _).symm)
    refine (ray_eq_iff _ _).2 ?_
    change SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) χ.toFun x (polar 1 0) : E2) (A' (polar 1 0) : E2)
    rw [h4]
    exact SameRay.sameRay_pos_smul_left _ hr
  obtain ⟨c, H, hH, -⟩ := χ.exists_glueing_withPoints κ hQ (r := κ.innerRay) (fun _ => rfl) hr hB hY
    b (hb.trans hχ₀.symm)
  refine ⟨c, H, (congrFun hH _).trans (χ.collapse_of_notMem κ ?_), fun y hy => ?_⟩
  · rintro ⟨x, hx, e⟩
    exact χ.notMem_points x hx (κ.mem_points_sphere.2 (Or.inl e))
  · rw [hH]
    exact hc y hy

end FarTopology.ConformalBlocks.CapChart

end
