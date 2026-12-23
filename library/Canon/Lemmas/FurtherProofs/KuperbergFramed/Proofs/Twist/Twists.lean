/-
Changes of the framings of a Heegaard diagram with arbitrary jumps.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.ChartExists
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Crossing
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Reading
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Spiral

/-!
# Changes of framings with arbitrary jumps

A framing which is presented by a Heegaard diagram can be twisted along the discs of the circles,
and spirals can be put at their base points. So it has changes with arbitrary jumps along the
circles and at the base points. Each of them changes the element of the diagram and the number of
the framing by the same power.

## Main results

* `FurtherProofs.KuperbergFramed.IsTwistPlace.hasTwists`: the twist along a lower disc.
* `FurtherProofs.KuperbergFramed.exists_twists`: arbitrary jumps.
-/

open CategoryTheory MonoidalCategory Set Filter Kuperberg Manifold Manifold3.KKT
open AdditionalLemmas.Hennings (qUnit)
open scoped Manifold ContDiff Topology Quaternion Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : VecThree → M} {i₀ : Fin g} {E : VecThree → M} {c : Circle → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {a b : Fin g → M → ℝ}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C}
  [HopfObj H] {P : TypedIntegrals H L} {w : End (𝟙_ C)}

omit [T2Space M] in
/-- **On the surface the twist is a turn about the normal**, by the amount on the left of the
circle. -/
theorem IsTwistChart.twistQuat_eq_screw (hE : IsTwistChart o h c E)
    (hN : IsRimField fun x => unitNormal F h (E x)) (r : ℤ) {p : M} (hp : h p = 0) :
    twistQuat E (fun x => unitNormal F h (E x)) (-r) 0 p =
      screw (π * (r * rimAmount E p)) (unitNormal F h p) := by
  by_cases h1 : p ∈ range E
  · obtain ⟨x, rfl⟩ := h1
    have hx := (hE.apply_eq_zero_iff x).1 hp
    rw [hE.twistQuat_apply, hE.rimAmount_apply, twistTurn]
    by_cases hx2 : |x 2| ≤ 1
    · have h2 : -2 < x 2 := by linarith [neg_le_of_abs_le hx2]
      rw [hN.twistAxis_eq hx hx2, heightAmount, if_pos h2, ← screw_add_int_mul_pi _ r]
      congr 1
      push_cast
      field_simp
      ring
    · have h2 : Real.sin ((-r : ℤ) * rampAngle (x 2)) = 0 ∧
          Real.sin (π * (r * heightAmount (x 2))) = 0 := by
        rcases lt_abs.1 (not_le.1 hx2) with h3 | h3
        · rw [rampAngle_of_ge h3.le, heightAmount_of_ge h3.le, mul_zero, mul_zero, Real.sin_zero]
          exact ⟨Real.sin_int_mul_pi _, rfl⟩
        · rw [rampAngle_of_le (by linarith), mul_zero, Real.sin_zero]
          refine ⟨rfl, ?_⟩
          rcases le_or_gt (x 2) (-2) with h4 | h4
          · rw [heightAmount_of_le h4, mul_zero, mul_zero, Real.sin_zero]
          · rw [heightAmount_of_mem ⟨h4, by linarith⟩, mul_one, mul_comm, Real.sin_int_mul_pi]
      rw [screw_of_sin_eq_zero h2.1, screw_of_sin_eq_zero h2.2]
  · rw [rimAmount_of_notMem h1, mul_zero, mul_zero, screw_of_sin_eq_zero Real.sin_zero]
    exact Function.extend_apply' _ _ _ h1

variable [CompactSpace M]

/-- **A twist along the disc of a lower circle** changes every framing with the jump `r` along this
circle. -/
theorem IsTwistPlace.hasTwists (hE : IsTwistPlace o h α β χ i₀ E) (ha : a i₀ = rimAmount E) {r : ℤ}
    (hr : r = 1 ∨ r = -1) : HasTwists P o h α β χ a b (Pi.single i₀ r) 0 0 0 := by
  intro F w p hF hp
  obtain ⟨hL, θl, ϑl, ψl, θu, ϑu, ψu, hC, hw⟩ := id hF
  have hD := hC.isHeegaardDiagram
  have hreg := hF.gradVec_ne_zero
  have hN := hE.isRimField hL hC.contMDiff hreg
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have h0' : |(0 : ℝ)| ≤ 3 / 2 := by norm_num
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) - 1 / 2 = θl i₀ := by
    obtain ⟨_, -, -, ⟨m, hm⟩, -⟩ := hC.lower i₀
    exact ⟨m + 1, by push_cast; linarith⟩
  have hT := fun p hp => hE.chart.twistQuat_eq_screw hN r (p := p) hp
  have hG := hE.isLooselyPresented hL hC.contMDiff hreg
    (fun i => (hD.lower_isEmbedding i).continuous) (fun j => (hD.upper_isEmbedding j).continuous)
    (-r)
  have hα : ∀ i z, rimAmount E (α i z) = 0 := fun i z => by
    by_cases hi : i = i₀
    · rw [hi, hE.chart.rimAmount_circle]
    · exact rimAmount_of_notMem (hE.lower i hi z)
  have hβ0 : ∀ j z, h (β j z) = 0 := fun j z =>
    le_antisymm (hD.upper_subset j ⟨z, rfl⟩).1 (hD.upper_subset j ⟨z, rfl⟩).2
  have hT1 := hE.chart.normSq_twistQuat hN h0' (σ := -r)
  have hGF := fun p v => frameMul_apply F
    (fun p => rotor (twistQuat E (fun x => unitNormal F h (E x)) (-r) 0 p)) (x := p)
    (bijective_of_det_pos (by rw [det_rotor, hT1]; norm_num)) v
  obtain ⟨θu', ϑu', ψu', hC', hw'⟩ := hC.exists_twist hw hm (c := rimAmount E) (σ := r)
    hE.chart.isJump.continuousOn hα (fun j => hE.chart.eventually_rimAmount_eq_zero (hE.upper j))
    (fun i => hE.eventually_rimAmount (.inl ⟨i, rfl⟩)) (fun j τ hτ u hu hx => by
      obtain ⟨_, -, h1, -⟩ := hC.lower i₀
      obtain ⟨_, -, h2, -⟩ := hC.upper j
      exact hE.chart.side hC.isFraming hC.contMDiff (hD.lower_isEmbedding i₀) (hβ0 j) h1 h2 hτ hu
        hx)
    hG.exists_isSidePinned.1 fun p hp v => by rw [hGF, hT p hp]
  refine ⟨twistQuat E (fun x => unitNormal F h (E x)) (-r) 0, _, r * m,
    hE.chart.continuous_twistQuat_of_abs_le hN h0 _, hT1, fun p hp => ?_, hGF,
    ⟨0, 0, hasPhaseAngles_of_screw hreg hT continuousOn_const (fun p _ => ?_) fun p => by simp,
      fun _ _ _ => ⟨rfl, rfl⟩, fun i => by simp, fun j => by simp⟩,
    ⟨hG, θl, ϑl, ψl, θu', ϑu', ψu', hC', by rwa [AdditionalLemmas.Hennings.endUnit_left_comm]⟩, ?_⟩
  · refine hE.chart.twistQuat_eq_one h0' ?_
    rcases (image_union χ (startBall 1) (startBall (-1))).le hp with h1 | h1
    exacts [hE.notMem_twistCore (.inl rfl) (.inr rfl) (.inr h1),
      hE.notMem_twistCore (.inr rfl) (.inl rfl) (.inr h1)]
  · rw [Pi.zero_apply, zero_add, Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _) fun i _ hi => by
      rw [Pi.single_eq_of_ne hi, Int.cast_zero, zero_mul], Pi.single_eq_same, ha]
  · have h1 := hp.twist hE.chart hN (σ := -r) (by omega) (hE.hasWinding hL hC hm)
    convert h1 using 1
    push_cast
    ring

/-- There is room for twists along the disc of every lower circle. -/
theorem IsLooseElement.exists_isTwistPlace (hF : IsLooseElement P o F h α β χ w) (i : Fin g) :
    ∃ E, IsTwistPlace o h α β χ i E := by
  obtain ⟨hL, _, _, _, _, _, _, hC, -⟩ := id hF
  obtain ⟨E, h1, h2, h3, h4⟩ := hL.exists_isTwistChart hC.contMDiff (fun p hp h0 =>
    hF.gradVec_ne_zero p hp (by
      ext i
      rw [gradVec_apply, frameGradient, h0]
      rfl)) hC.isHeegaardDiagram i fun j z => hC.upper_base_ne j i z
  exact ⟨E, h1, h2, h3, h4⟩

attribute [local instance] opHopfObj

/-- **Every framing has changes with arbitrary jumps.** -/
theorem exists_twists (hF : IsLooseElement P o F h α β χ w) :
    ∃ a b : Fin g → M → ℝ, IsJumpSystem h α β χ a b ∧
      ∀ s r l u : Fin g → ℤ, HasTwists P o h α β χ a b s r l u := by
  choose E hE using hF.exists_isTwistPlace
  choose E' hE' using (isLooseElement_op_iff.2 hF).exists_isTwistPlace
  refine ⟨_, _, isJumpSystem_rimAmount hE hE', HasTwists.of_single
    (fun i σ hσ => (hE i).hasTwists rfl hσ) (fun i σ hσ => .exchange ?_)
    (fun i σ hσ => .exchange ?_) fun i σ hσ => hasTwists_spiral i hσ⟩
  · rw [neg_zero]
    exact (hE' i).hasTwists rfl hσ
  · rw [neg_zero, ← Pi.single_neg]
    exact hasTwists_spiral i (by omega)

end FurtherProofs.KuperbergFramed
