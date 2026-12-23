/-
A field moved inwards on the boundary, joined inside the ball with a field of the whole of space.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Turn
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.BallPair

/-!
# Fields joined along the radii

A field on a part of the boundary of the ball that an almost complex structure moves inwards is joined
along the radii with a field near the boundary that is defined on the whole of space, together with
independent second fields.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_radialPairs`
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Function Module FloerAnalysis FloerAnalysis.LoopSurgery FurtherNotions.SpinSurface
  Canon

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : E4 → W}
  {η : Fin m → ℂ × ℂ → W} {F : E3 → sphere (0 : E4) 1}

/-- Near the boundary of the ball there are no punctures. -/
theorem exists_radius_forall_notMem_punctures (S : AlmostComplexPair oW)
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ t, ρ ≤ t → t < 1 → ∀ p : sphere (0 : E4) 1, b (t • (p : E4)) ∉ S.punctures := by
  have hK : {q ∈ ball (0 : E4) 1 | b q ∈ S.punctures}.Finite :=
    Finite.of_injOn (f := b) (t := S.punctures) (fun q hq => hq.2)
      ((isHandleMaps hW).injOn_ball.mono fun q hq => ball_subset_closedBall hq.1)
      S.punctures.finite_toSet
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ∀ q ∈ {q ∈ ball (0 : E4) 1 | b q ∈ S.punctures}, ‖q‖ < ρ :=
    (eventually_all_finite hK).2 fun q hq => by
      filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.1 hq.1)] with ρ hρ using hρ.1
  obtain ⟨ρ, hρ, hρ0, hρ1⟩ := (h1.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  refine ⟨ρ, hρ0, hρ1, fun t ht ht1 p hp => ?_⟩
  have hn : ‖t • (p : E4)‖ = t := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hρ0.le.trans ht)]
  exact (hρ _ ⟨mem_ball_zero_iff.2 (hn.trans_lt ht1), hp⟩).not_ge (ht.trans_eq hn.symm)

variable {X : Type} [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X]

/-- **Fields joined along the radii.** -/
theorem exists_radialPairs (S : AlmostComplexPair oW) (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F)
    (hFo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) F)
    (e : C(X, E3)) (he : ∀ x, F (e x) ∉ T.closedTube) (top : C(X, RadialPoint T b F S))
    (htop : ∀ x, (top x).1 = (1, e x)) (v : C(X, E3))
    (hv : ∀ x, 0 < upwards (ballFrame T b F (top x)) (S.J (b ((top x).1.1 • (F (top x).1.2 : E4))))
      (v x)) :
    ∃ (g : C(E3, RadialPair T b F S)) (f : C(X, RadialPair T b F S)), (g.comp e).Homotopic f ∧
      ∀ x, (f x).1.1 = top x ∧ (f x).1.2.1 = v x := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius_forall_notMem_punctures S hW
  have hR : IsTubeReading oW (fun p : RadialPoint T b F S => b (p.1.1 • (F p.1.2 : E4)))
      fun p => ballFrame T b F p :=
    (isTubeReading_ballFrame hW hF hFo).comp (g := fun p : RadialPoint T b F S => ⟨p.1, p.2.1⟩)
      (by fun_prop)
  let up : C(RadialPoint T b F S, E3) :=
    ⟨fun p => upright (tubeRead (ballFrame T b F p) (S.J (b (p.1.1 • (F p.1.2 : E4))))),
      ((continuous_fst.comp ((continuous_tubeRead hR fun p => p.2.2).clm_apply continuous_const)).neg)⟩
  have hup : ∀ p : RadialPoint T b F S,
      0 < upwards (ballFrame T b F p) (S.J (b (p.1.1 • (F p.1.2 : E4)))) (up p) :=
    fun p => snd_apply_upright_pos (tubeRead_pair_sq hR p.2.2)
  have hne : ∀ (p : RadialPoint T b F S) {w : E3},
      0 < upwards (ballFrame T b F p) (S.J (b (p.1.1 • (F p.1.2 : E4)))) w → w ≠ 0 := by
    rintro p _ hw rfl
    have h0 : upwards (ballFrame T b F p) (S.J (b (p.1.1 • (F p.1.2 : E4)))) 0 = 0 :=
      congrArg Prod.snd (map_zero (tubeRead (ballFrame T b F p) _))
    exact hw.ne' h0
  have hlin : ∀ (p : RadialPoint T b F S) (s t : ℝ) (w w' : E3),
      upwards (ballFrame T b F p) (S.J (b (p.1.1 • (F p.1.2 : E4)))) (s • w + t • w') =
        s * upwards (ballFrame T b F p) (S.J (b (p.1.1 • (F p.1.2 : E4)))) w +
          t * upwards (ballFrame T b F p) (S.J (b (p.1.1 • (F p.1.2 : E4)))) w' := by
    intro p s t w w'
    have h0 : ((s • w + t • w', (0 : ℝ)) : TubeVector) = s • (w, 0) + t • (w', 0) := by simp
    rw [upwards, h0, map_add, map_smul, map_smul]
    rfl
  -- the field near the boundary
  have hmem : ∀ x, ρ • (F x : E4) ∈ smoothBall T := fun x => ball_subset_smoothBall T (by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ0.le]
    exact hρ1)
  let κ : C(E3, RadialPoint T b F S) := ⟨fun x => ⟨(ρ, x), hmem x, hρ ρ le_rfl hρ1 (F x)⟩, by fun_prop⟩
  obtain ⟨w₀, hw₀⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (show 1 < finrank ℝ E3 by rw [finrank_euclideanSpace_fin]; norm_num) (hne _ (hup (κ 0)))
  obtain ⟨B₀, hB₀, -⟩ := exists_independent_family
    (⟨fun q => up (κ ((q.1 : ℝ) • q.2)), by fun_prop⟩ : C(unitInterval × E3, E3))
    (fun q => hne _ (hup _)) (ContinuousMap.const E3 w₀) fun x => by
      simpa using hw₀
  have hB₀1 : ∀ x, LinearIndependent ℝ ![up (κ x), B₀ (1, x)] := fun x => by
    simpa using hB₀ (1, x)
  let g : C(E3, RadialPair T b F S) :=
    ⟨fun x => ⟨(κ x, up (κ x), B₀ (1, x)), hup _, hB₀1 x⟩, by fun_prop⟩
  -- along the radii
  let t : C(unitInterval, ℝ) := ⟨fun s => ρ + s * (1 - ρ), by fun_prop⟩
  have ht : ∀ s, t s ∈ Icc ρ 1 := fun s =>
    ⟨by simp only [t, ContinuousMap.coe_mk]; nlinarith [s.2.1],
      by simp only [t, ContinuousMap.coe_mk]; nlinarith [s.2.2]⟩
  have hpun : ∀ (s : unitInterval) x, b (t s • (F (e x) : E4)) ∉ S.punctures := fun s x => by
    rcases (ht s).2.lt_or_eq with h | h
    · exact hρ _ (ht s).1 h _
    · have := (top x).2.2
      rw [htop] at this
      rw [h]
      exact this
  let κ₁ : C(unitInterval × X, RadialPoint T b F S) := ⟨fun q => ⟨(t q.1, e q.2),
    smul_mem_smoothBall (he _) ⟨hρ0.le.trans (ht _).1, (ht _).2⟩, hpun _ _⟩, by fun_prop⟩
  have hκ0 : ∀ x, κ₁ (0, x) = κ (e x) := fun x => Subtype.ext (Prod.ext (by simp [κ₁, t, κ]) rfl)
  have hκ1 : ∀ x, κ₁ (1, x) = top x := fun x => Subtype.ext (by rw [htop]; simp [κ₁, t])
  obtain ⟨B₁, hB₁, hB₁0⟩ := exists_independent_family (up.comp κ₁) (fun q => hne _ (hup _))
    (⟨fun x => B₀ (1, e x), by fun_prop⟩ : C(X, E3)) fun x => by
      rw [ContinuousMap.comp_apply, hκ0]
      exact hB₀1 _
  let f₁ : C(X, RadialPair T b F S) := ⟨fun x => ⟨(top x, up (top x), B₁ (1, x)), hup _, by
    rw [← hκ1]
    exact hB₁ (1, x)⟩, by fun_prop⟩
  have hom₁ : (g.comp e).Homotopic f₁ :=
    ⟨{ toFun := fun q => ⟨(κ₁ q, up (κ₁ q), B₁ q), hup _, hB₁ q⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun x => Subtype.ext (by
        show (κ₁ (0, x), up (κ₁ (0, x)), B₁ (0, x)) = (κ (e x), up (κ (e x)), B₀ (1, e x))
        rw [hκ0, hB₁0]
        rfl)
       map_one_left := fun x => Subtype.ext (by
        show (κ₁ (1, x), up (κ₁ (1, x)), B₁ (1, x)) = (top x, up (top x), B₁ (1, x))
        rw [hκ1]) }⟩
  -- at the boundary
  let a : C(unitInterval × X, E3) :=
    ⟨fun q => (1 - (q.1 : ℝ)) • up (top q.2) + (q.1 : ℝ) • v q.2, by fun_prop⟩
  have ha : ∀ q, 0 < upwards (ballFrame T b F (top q.2))
      (S.J (b ((top q.2).1.1 • (F (top q.2).1.2 : E4)))) (a q) := fun q => by
    rw [show a q = (1 - (q.1 : ℝ)) • up (top q.2) + (q.1 : ℝ) • v q.2 from rfl, hlin]
    rcases q.1.2.1.eq_or_lt with h | h
    · rw [← h]
      simpa using hup (top q.2)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 q.1.2.2) (hup _).le)
        (mul_pos h (hv _))
  obtain ⟨B₂, hB₂, hB₂0⟩ := exists_independent_family a (fun q => hne _ (ha q))
    (⟨fun x => B₁ (1, x), by fun_prop⟩ : C(X, E3)) fun x => by
      have := hB₁ (1, x)
      rw [ContinuousMap.comp_apply, hκ1] at this
      simpa [a] using this
  let f₂ : C(X, RadialPair T b F S) := ⟨fun x => ⟨(top x, v x, B₂ (1, x)), hv x, by
    simpa [a] using hB₂ (1, x)⟩, by fun_prop⟩
  have hom₂ : f₁.Homotopic f₂ :=
    ⟨{ toFun := fun q => ⟨(top q.2, a q, B₂ q), ha q, hB₂ q⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun x => Subtype.ext (by
        show (top x, a (0, x), B₂ (0, x)) = (top x, up (top x), B₁ (1, x))
        rw [hB₂0]
        simp [a])
       map_one_left := fun x => Subtype.ext (by
        show (top x, a (1, x), B₂ (1, x)) = (top x, v x, B₂ (1, x))
        simp [a]) }⟩
  exact ⟨g, f₂, hom₁.trans hom₂, fun x => ⟨rfl, rfl⟩⟩

end FurtherNotions.QuadraticCorrection

end
