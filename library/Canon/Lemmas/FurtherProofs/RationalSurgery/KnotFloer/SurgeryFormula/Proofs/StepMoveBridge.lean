/-
The injective moves of the bridges.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepChain
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepFar
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepMove
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepRows
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepSideKinds

/-!
# The moves of the bridges

In a step of a bridge neither strand leaves the slots left of the descent, so the far basepoint is
joined off both families to a level just past a pair, along a radius above that of the longitude.
With a slight side the step therefore has an injective move at the far basepoint, in either
direction; both kinds of steps of the bridges of a chain are of this sort.

## Main definitions

* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsFarSide`: the sort of step.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsFarSide.symm`: it is symmetric.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsFarSide.exists_injectiveMove`: the injective move.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.isFarSide_bridge`, `isFarSide_bridge_last`: the steps
  of the bridges.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer
open FloerAnalysis.Isotopy (abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

open FurtherProofs.RationalSurgery

variable {q : ℕ} {n : ℤ} {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K₀} (G : SurgeryGeometry T q n)

/-- *A step at the far basepoint*: a slight side, strands apart, bases near the radius of the
longitude, and both rows in their slots at the height `-3 / 4`. -/
structure IsFarSide (b' b : ℝ) (L' L : ℤ → ℝ → ℝ) (r₀ : ℤ) (l₁ δ : ℝ) (r : Bool) : Prop where
  side : IsStepSide L' L 0 r₀ l₁ δ r
  gap' : ∀ k θ, 3 / 4 * G.ε ≤ L' (k + 1) θ - L' k θ
  gap : ∀ k θ, 3 / 4 * G.ε ≤ L (k + 1) θ - L k θ
  near' : |b' - G.F.s₀| + G.ε * q ≤ G.η / 2
  near : |b - G.F.s₀| + G.ε * q ≤ G.η / 2
  row : ∃ B, IsStepRow q G.ε G.η G.F.s₀ L' L 0 0 G.F.s₀ B (-(3 / 4))

variable {G}

/-- **The sort is symmetric.** -/
theorem IsFarSide.symm {b' b : ℝ} {L' L : ℤ → ℝ → ℝ} {r₀ : ℤ} {l₁ δ : ℝ} {r : Bool}
    (H : G.IsFarSide b' b L' L r₀ l₁ δ r) : G.IsFarSide b b' L L' r₀ l₁ δ (!r) where
  side := by simpa using H.side.symm
  gap' := H.gap
  gap := H.gap'
  near' := H.near
  near := H.near'
  row := H.row.imp fun _ R => { R with cell' := R.cell, cell := R.cell' }

variable {γ₀ ρ δ : ℝ} {m : ℕ} {b' b : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ}
  {γ' γ : Circle → G.S} {r₀ : ℤ} {l₁ h₁ l₂ h₂ : ℝ} {r : Bool}
  (D : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε b' b G.η
    L' L v' v γ' γ 0 r₀ l₁ h₁ l₂ h₂)

include D

/-- **The far basepoint is joined to a level just past a pair.** -/
theorem IsFarSide.exists_reach {δ₁ : ℝ} (H : G.IsFarSide b' b L' L r₀ l₁ δ₁ r) :
    ∃ s θ k, |θ| ≤ 3 / 4 ∧ IsPastPair L' L 0 r k s θ ∧
      G.F.band G.F.μ (s, θ) ∈ connectedComponentIn
        (circleSet (waveFamily G.F v' γ') ∪ circleSet (waveFamily G.F v γ))ᶜ G.p := by
  obtain ⟨B, R⟩ := H.row
  obtain ⟨r', hr', k, h1, h2, hoff⟩ := G.picture.exists_reach_above G.gap D.upper.frame
  set s := r' + k * (2 * π) with hs
  have hq := G.q_pos
  have hqz : (1 : ℤ) ≤ q := by exact_mod_cast hq
  refine ⟨s, -(3 / 4), cond r ((q : ℤ) - 1 + 1) ((q : ℤ) - 1), by norm_num,
    isPastPair_of_gap ?_ ?_ ?_ ?_ r, ?_⟩
  · have h := ((slot_cases hq R.width (R.cell' ((q : ℤ) - 1))).2.2.2 (by omega) (by omega)).2
    simp only [add_zero] at h ⊢
    push_cast at h
    nlinarith [R.lt_gap, R.width]
  · have h := ((slot_cases hq R.width (R.cell ((q : ℤ) - 1))).2.2.2 (by omega) (by omega)).2
    simp only [add_zero] at h ⊢
    push_cast at h
    nlinarith [R.lt_gap, R.width]
  · have h := (slot_cases hq R.width (R.cell' ((q : ℤ) - 1 + 1))).2.1 (by omega)
    simp only [add_zero] at h ⊢
    linarith [R.lt]
  · have h := (slot_cases hq R.width (R.cell ((q : ℤ) - 1 + 1))).2.1 (by omega)
    simp only [add_zero] at h ⊢
    linarith [R.lt]
  set U := circleSet (waveFamily G.F v' γ') ∪ circleSet (waveFamily G.F v γ)
  set Z := (fun y => G.F.band G.F.μ (s, y)) '' Icc (-(15 / 16)) (-(3 / 4))
  have hwave : ∀ {u : ℝ × ℝ} {g : Circle → G.S} {b₀ : ℝ} {M : ℤ → ℝ → ℝ} {y : ℝ},
      IsFractionalSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε b₀ G.η
        M g → |u.1| + |u.2| ≤ 1 / 4 → y ∈ Icc (-(15 / 16) : ℝ) (-(3 / 4)) →
      G.F.band G.F.μ (s, y) ∉ circleSet (waveFamily G.F u g) := by
    intro u g b₀ M y E hu hy hm
    have h1' : |y| < 1 := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨j, o, ho⟩ := mem_iUnion.1 hm
    rcases eq_or_ne j G.F.μ with rfl | hj
    · rw [waveFamily_self] at ho
      exact E.band_radius_notMem G.gap hr' k
        (by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]) h1' ⟨o, ho⟩
    · obtain ⟨o', rfl⟩ := Circle.exp_surjective o
      rw [waveFamily_exp u g hj] at ho
      exact hj (G.F.band_disjoint j G.F.μ _ _
        (((abs_wave_le u o').trans hu).trans_lt (by norm_num)) h1' ho)
  have hZU : Z ⊆ Uᶜ := by
    rintro _ ⟨y, hy, rfl⟩ (hm | hm)
    exacts [hwave D.upper D.waves.small' hy hm, hwave D.lower D.waves.small hy hm]
  have hfar : G.F.band G.F.μ (s, -(15 / 16)) ∈ G.Q := by
    rw [hs, (G.F.isBand G.F.μ).periodic_int]
    exact (G.picture.radii_far r' hr').1
  have hdisj : Disjoint U G.far := disjoint_union_left.2
    ⟨(D.disjoint_compact G.picture G.gap (i := 1) (by decide)).mono_right subset_union_left,
      (D.disjoint_compact G.picture G.gap (i := 2) (by decide)).mono_right subset_union_left⟩
  have hj := G.picture.far.join U hdisj G.p G.picture.base_mem _ hfar
    (G.picture.far_mem_component G.quadrant (by linarith [G.gap.pos]) hoff)
  have hj' : G.F.band G.F.μ (s, -(15 / 16)) ∈ connectedComponentIn Uᶜ G.p :=
    connectedComponentIn_mono G.p (fun y hy => hy.2) hj
  rw [connectedComponentIn_eq hj']
  refine IsPreconnected.subset_connectedComponentIn (s := Z) ?_
    ⟨_, left_mem_Icc.2 (by norm_num), rfl⟩ hZU ⟨_, right_mem_Icc.2 (by norm_num), rfl⟩
  exact isPreconnected_Icc.image _
    (((G.F.isBand G.F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)

/-- **The injective move at the far basepoint.** -/
theorem IsFarSide.exists_injectiveMove {δ₁ : ℝ} (H : G.IsFarSide b' b L' L r₀ l₁ δ₁ r)
    (hW : IsBandWidth G.σ γ₀ ρ δ) (hγ : γ₀ ≤ G.ε / 2) (hρ : 8 * ρ ≤ G.η) (hδ : δ ≤ ρ / 2)
    (hδε : δ ≤ G.ε / 8) (hδ₁ : δ₁ ≤ δ) (I : BP.MoveInputs)
    (hadm : (D.quadruple G.p (D.far_notMem G.picture G.gap G.picture.base_mem)).IsAdmissible)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      T (fun _ => n + q * m) (fun _ => (q : ℤ)) oM)
    {Z : Set G.S} (hZ : Z.Finite) (hz : Disjoint Z (circleSet (waveFamily G.F v' γ'))) :
    let T₀ := subfamilies (D.quadruple G.p (D.far_notMem G.picture G.gap G.picture.base_mem))
      (by norm_num : 2 ≤ 3) (f := ![0, 1, 2]) (by decide)
    ∃ (Ω₄ : Fin (G.t + 1) → Circle → G.S) (hΩ : T₀.IsFurtherFamily Ω₄),
      (T₀.addFamily hΩ).IsAdmissible ∧ Disjoint Z (circleSet Ω₄) ∧
      ∃ θ₁ ∈ Ioo l₁ h₁, ∃ θ₂ ∈ Ioo l₂ h₂,
        L r₀ θ₁ = L' (r₀ + 0) θ₁ ∧ L r₀ θ₂ = L' (r₀ + 0) θ₂ ∧
        ∃ θ : (T₀.addFamily hΩ).Generator 1 2,
          θ.1 = SymmetricProductSpace.mk
            (stepCorner G.F L' v' v (r₀ + 0) (cond r θ₁ θ₂)) ∧
          ∀ Δ : MultiAnalyticData (T₀.addFamily hΩ), IsGenericallyInjective Δ θ := by
  have hgap' : ∀ k θ, γ₀ ≤ L' (k + 1) θ - L' k θ := fun k θ => by
    linarith [H.gap' k θ, G.width_pos]
  have hb := G.exists_slot_near H.near' hρ
  obtain ⟨G₀, hG₀⟩ := hW.exists_isCurveBand G.isCollar G.isTunnel D.upper.frame D.upper.strands
    D.upper.gap.toIsSlotGap hgap' hb
  have hp : G.p ∈ G.far ∪ G.short := Or.inl (G.picture.far.subset G.picture.base_mem)
  exact G.exists_injectiveMove D hW hδ H.side hδ₁ hgap'
    (fun k θ => by linarith [H.gap k θ, G.width_pos]) hb
    (D.far_notMem G.picture G.gap G.picture.base_mem)
    (fun j _ p hp' e => G.picture.strip j p (hp'.trans (by norm_num)) (e ▸ hp))
    (fun y w hw => hG₀.torusPoint_ne D.upper.injective G.q_pos (fun y w hw =>
      hG₀.ne_far G.picture G.gap D.upper.frame D.upper.injective D.upper.strands
        (fun j => (hb j).imp fun _ hl => by linarith [hW.pos]) hp hw) hw)
    (H.exists_reach D) I hadm hM hZ hz

omit D

variable (G) {P p a : ℕ} {c ξ : ℝ} {ρ' : ℤ}
  (hc : c < 0) (hξ : 0 < ξ) (hcξ : 8 * ((P + 1) * ξ) ≤ G.ε / 2 + c) (hm : |n| < q * m)
  (hδ : 8 * ((P + 1) * ξ) ≤ δ) (hδε : δ ≤ G.ε / 8)

include hc hξ hcξ hm hδ hδε

/-- **The steps of a bridge.** -/
theorem isFarSide_bridge (hp : p < P) :
    G.IsFarSide (G.b + c - (p + 1 : ℕ) * ξ) (G.b + c - p * ξ)
      (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q ρ' (4 * ξ) 0) (p + 1))
      (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q ρ' (4 * ξ) 0) p)
      ρ' (-(11 / 16)) δ true := by
  obtain ⟨hεq, -, hlo, hhi, hεπ, hπ⟩ := G.bounds m hm
  have hq := G.q_pos
  have hε := G.width_pos
  have hp' : ((p : ℝ) + 1) * ξ ≤ P * ξ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hξ.le
  have hp0 : 0 ≤ (p : ℝ) * ξ := mul_nonneg (Nat.cast_nonneg p) hξ.le
  have hεq0 : 0 ≤ G.ε * q := mul_nonneg hε.le (Nat.cast_nonneg q)
  have he : ∀ _i : ℤ, |2 * ξ| ≤ 2 * ξ := fun _ => (abs_of_pos (by linarith)).le
  have hκ : ∀ i, residueShift q ρ' (4 * ξ) 0 i ∈ Icc 0 (4 * ξ) := fun i =>
    residueShift_mem ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ i
  refine ⟨(isStepSide_bridge hq hε hεq hξ (by linarith) (by linarith) (by linarith)
    (by linarith)).mono (by linarith), fun k θ => ?_, fun k θ => ?_, ?_, ?_,
    ⟨_, isStepRow_steps_left hε hξ.le hκ (by linarith) (by linarith) (by linarith [G.gap.pos])
      (by linarith [Real.pi_pos]) (by norm_num)⟩⟩
  · refine le_trans ?_ (stepLevel_gap hq hε hεq he hκ k)
    push_cast
    linarith
  · exact le_trans (by linarith) (stepLevel_gap hq hε hεq he hκ k)
  · push_cast
    rw [abs_of_pos (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

omit hc in
/-- **The last steps of the bridges.** -/
theorem isFarSide_bridge_last (hc' : c + 2 * ((a * q : ℕ) * ξ) < 0) (ha : 0 < a)
    (haP : a * q ≤ P) :
    G.IsFarSide (G.b + (c + 2 * ((a * q : ℕ) * ξ))) (G.b + c - (a * q : ℕ) * ξ)
      (twistLevel q n m a G.ε (G.b + (c + 2 * ((a * q : ℕ) * ξ))))
      (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q ρ' (4 * ξ) 0) (a * q))
      ρ' (-(11 / 16)) δ false := by
  obtain ⟨hεq, -, hlo, hhi, hεπ, hπ⟩ := G.bounds m hm
  have hq := G.q_pos
  have hε := G.width_pos
  have h1 : (1 : ℝ) ≤ (a * q : ℕ) := by exact_mod_cast Nat.mul_pos ha hq
  have h1' := mul_le_mul_of_nonneg_right h1 hξ.le
  have hp' : ((a * q : ℕ) : ℝ) * ξ ≤ P * ξ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast haP) hξ.le
  have hεq0 : 0 ≤ G.ε * q := mul_nonneg hε.le (Nat.cast_nonneg q)
  have he : ∀ _i : ℤ, |2 * ξ| ≤ 2 * ξ := fun _ => (abs_of_pos (by linarith)).le
  have hκ : ∀ i, residueShift q ρ' (4 * ξ) 0 i ∈ Icc 0 (4 * ξ) := fun i =>
    residueShift_mem ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ i
  refine ⟨?_, fun k θ => ?_, fun k θ => ?_, ?_, ?_, ⟨_, isStepRow_last_left hε hκ
    (B := G.b + c - (a * q : ℕ) * ξ) ⟨by linarith, by linarith⟩ le_rfl (by linarith)
    (by linarith) (by linarith [G.gap.pos]) (by linarith [Real.pi_pos]) (by norm_num)⟩⟩
  · rw [show G.b + (c + 2 * ((a * q : ℕ) * ξ)) =
      G.b + c - (a * q : ℕ) * ξ + 3 * ((a * q : ℕ) * ξ) by ring]
    exact (isStepSide_bridge_last hq hε hεq hξ (ζ := 2 * ξ) (K := 4 * ξ) (by linarith)
      (by linarith) rfl (τ := 3 * ((a * q : ℕ) * ξ)) (by linarith) (by linarith)).mono
      (by linarith)
  · exact le_trans (by linarith) (twistLevel_gap hq hε hεq k)
  · exact le_trans (by linarith) (stepLevel_gap hq hε hεq he hκ k)
  · rw [abs_of_pos (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
