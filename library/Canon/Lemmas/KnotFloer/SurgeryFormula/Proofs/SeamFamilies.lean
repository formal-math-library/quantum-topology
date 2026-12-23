/-
The diagrams of one seam with one indexing.
-/
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.StepChainAdmissible
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.StepCounts
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.StepDiagram
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.StepSymm

/-!
# The families of a seam

The seam steps of a chain and the last step onto the twisted curve with `a` left turns are read
with one indexing: curves, waves, bases and profiles `0`, …, `a q + 1`, each two neighbours a step
system, of shift `1` except the last.  Both basepoints and the segment between them miss the
families, every step is admissible at `w` in both directions, and finitely many seams have, with
any further diagrams on the surface, common marked points, open set and metric.

## Main definitions

* `KnotFloer.SurgeryFormula.seamShift`: the shifts.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsSeamChain`: the indexed families of one seam.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.isSeamChain_of_stepChain`: a chain of steps gives them.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsSeamChain.crosses_families`: the crossings.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_stepData`, `exists_seamData`: the common data.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer

noncomputable section

namespace KnotFloer.SurgeryFormula

/-- The shift of the strands at the step `p` of a seam of `a` turns: one, and none at the last. -/
def seamShift (q a p : ℕ) : ℤ :=
  if p < a * q then 1 else 0

/-- The shifts of a seam add up to `q a`. -/
theorem sum_seamShift (q a : ℕ) :
    ∑ i ∈ Finset.range (a * q + 1), seamShift q a i = (q : ℤ) * a := by
  have h : ∀ i ∈ Finset.range (a * q), seamShift q a i = 1 := fun i hi =>
    if_pos (Finset.mem_range.1 hi)
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h, seamShift, if_neg (lt_irrefl _)]
  simp [mul_comm]

variable {q : ℕ} {n : ℤ}

namespace SurgeryGeometry

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  (G : SurgeryGeometry T q n)

/-- *The families of one seam*: from the twisted curve without left turns to the one with `a`,
with curves `γ`, waves `v`, bases `b` and profiles `L`, the residue `r + p` at the step `p`. -/
structure IsSeamChain (m a : ℕ) (c ξ : ℝ) (r : ℤ) (v : ℕ → ℝ × ℝ) (γ : ℕ → Circle → G.S)
    (b : ℕ → ℝ) (L : ℕ → ℤ → ℝ → ℝ) : Prop where
  /-- The bottom curve. -/
  curve_zero : γ 0 = G.δ c m 0
  /-- Its waves are the translates. -/
  wave_zero : v 0 = (1 / 4, 0)
  /-- Its base. -/
  base_zero : b 0 = G.b + c
  /-- Its profiles. -/
  level_zero : L 0 = twistLevel q n m 0 G.ε (G.b + c)
  /-- The top curve. -/
  curve_top : γ (a * q + 1) = G.δ (c - (a * q : ℕ) * ξ - ξ) m a
  /-- Its waves are the translates. -/
  wave_top : v (a * q + 1) = (1 / 4, 0)
  /-- Its base. -/
  base_top : b (a * q + 1) = G.b + (c - (a * q : ℕ) * ξ - ξ)
  /-- Its profiles. -/
  level_top : L (a * q + 1) = twistLevel q n m a G.ε (G.b + (c - (a * q : ℕ) * ξ - ξ))
  /-- The profiles before the last. -/
  level_eq : ∀ p ≤ a * q,
    L p = stepLevel q n m G.ε (G.b + c) ξ (residueShift q r (-(2 * ξ)) (2 * ξ)) (fun _ => 0) p
  /-- The steps. -/
  step : ∀ p ≤ a * q, IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m)
    G.ε (b (p + 1)) (b p) G.η (L (p + 1)) (L p) (v (p + 1)) (v p) (γ (p + 1)) (γ p)
    (seamShift q a p) (r + p) (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2)
  /-- In the middle no profile meets the radius of the longitude. -/
  radius_ne : ∀ p ≤ a * q + 1, ∀ j (x : ℝ), |x| ≤ 1 / 4 → G.F.s₀ ≠ L p j x
  /-- At `w` it is in no gap of two consecutive strands. -/
  gap : ∀ p ≤ a * q, ∀ i k : ℤ, G.F.s₀ + k * (2 * π) ∉
    uIcc (L (p + 1) (i + seamShift q a p) (-(1 / 4))) (L p i (-(1 / 4)))
  /-- The bases are near the radius. -/
  near : ∀ p ≤ a * q + 1, |b p - G.F.s₀| + G.ε * q ≤ G.η / 2
  /-- Every step is admissible at `w`. -/
  admissible : ∀ p (hp : p ≤ a * q), ((step p hp).quadruple G.F.wPoint ((step p hp).wPoint_notMem
    (radius_ne (p + 1) (Nat.succ_le_succ hp))
    (radius_ne p (hp.trans (Nat.le_succ _))))).IsAdmissible

/-- **A chain of steps gives the families of a seam.** -/
theorem isSeamChain_of_stepChain {m a P : ℕ} {c ξ : ℝ} {r : ℤ} {v : ℕ → ℝ × ℝ}
    {γ : ℕ → Circle → G.S} (hc : c < 0) (hξ : 0 < ξ) (hξP : 16 * ((P + 1) * ξ) ≤ G.ε)
    (hcξ : 8 * ((P + 1) * ξ) ≤ G.ε / 2 + c) (hm : |n| < q * m) (hPm : P + q ≤ q * m)
    (haP : a * q ≤ P) (hv : v 0 = (1 / 4, 0)) (hγ : γ 0 = G.δ c m 0)
    (hstep : ∀ p < P, IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m)
      G.ε (G.b + c - (p + 1 : ℕ) * ξ) (G.b + c - p * ξ) G.η
      (stepLevel q n m G.ε (G.b + c) ξ (residueShift q r (-(2 * ξ)) (2 * ξ)) (fun _ => 0) (p + 1))
      (stepLevel q n m G.ε (G.b + c) ξ (residueShift q r (-(2 * ξ)) (2 * ξ)) (fun _ => 0) p)
      (v (p + 1)) (v p) (γ (p + 1)) (γ p) 1 (r + p) (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2))
    (hlast : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
      (G.b + (c - (a * q : ℕ) * ξ - ξ)) (G.b + c - (a * q : ℕ) * ξ) G.η
      (twistLevel q n m a G.ε (G.b + (c - (a * q : ℕ) * ξ - ξ)))
      (stepLevel q n m G.ε (G.b + c) ξ (residueShift q r (-(2 * ξ)) (2 * ξ)) (fun _ => 0) (a * q))
      (1 / 4, 0) (v (a * q)) (G.δ (c - (a * q : ℕ) * ξ - ξ) m a) (γ (a * q)) 0 (r + (a * q : ℕ))
      (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2)) :
    G.IsSeamChain m a c ξ r (fun p => if p ≤ a * q then v p else (1 / 4, 0))
      (fun p => if p ≤ a * q then γ p else G.δ (c - (a * q : ℕ) * ξ - ξ) m a)
      (fun p => if p ≤ a * q then G.b + c - p * ξ else G.b + (c - (a * q : ℕ) * ξ - ξ))
      (fun p => if p ≤ a * q then
        stepLevel q n m G.ε (G.b + c) ξ (residueShift q r (-(2 * ξ)) (2 * ξ)) (fun _ => 0) p
        else twistLevel q n m a G.ε (G.b + (c - (a * q : ℕ) * ξ - ξ))) := by
  obtain ⟨-, -, hlo, hη, -, hπ⟩ := G.bounds m hm
  have hεq : (0 : ℝ) ≤ G.ε * q := mul_nonneg G.width_pos.le (Nat.cast_nonneg q)
  have hbase : ∀ p : ℕ, p ≤ P →
      0 ≤ (p : ℝ) * ξ ∧ G.F.s₀ < G.b + c - p * ξ - ξ := fun p hp => by
    have h1 := mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ P by exact_mod_cast hp) hξ.le
    have h2 : 0 ≤ (p : ℝ) * ξ := mul_nonneg (Nat.cast_nonneg p) hξ.le
    exact ⟨h2, by nlinarith⟩
  have he : ∀ i, |residueShift q r (-(2 * ξ)) (2 * ξ) i| ≤ 2 * ξ := fun i => abs_le.2
    (residueShift_mem ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ i)
  have hκ : ∀ i : ℤ, (fun _ : ℤ => (0 : ℝ)) i ∈ Icc 0 (4 * ξ) := fun _ => ⟨le_rfl, by linarith⟩
  have hlt : ∀ p : ℕ, p < a * q + 1 → p ≤ a * q := fun p hp => Nat.lt_succ_iff.1 hp
  have htop : ¬ a * q + 1 ≤ a * q := (Nat.lt_succ_self _).not_ge
  refine
    { curve_zero := by rw [if_pos (Nat.zero_le _), hγ]
      wave_zero := by rw [if_pos (Nat.zero_le _), hv]
      base_zero := by rw [if_pos (Nat.zero_le _)]; simp
      level_zero := by
        rw [if_pos (Nat.zero_le _)]
        exact funext fun j => stepLevel_zero j
      curve_top := if_neg htop
      wave_top := if_neg htop
      base_top := if_neg htop
      level_top := if_neg htop
      level_eq := fun p hp => if_pos hp
      step := fun p hp => ?_, radius_ne := fun p hp => ?_, gap := fun p hp => ?_
      near := fun p hp => ?_
      admissible := fun p hp => ?_ }
  · rcases hp.lt_or_eq with h | h
    · simp only [if_pos hp, if_pos (Nat.succ_le_of_lt h), seamShift, if_pos h]
      exact hstep p (h.trans_le haP)
    · subst h
      simp only [if_pos le_rfl, if_neg htop, seamShift, if_neg (lt_irrefl (a * q))]
      exact hlast
  · intro j x hx
    rcases (Nat.lt_or_eq_of_le hp) with h | h
    · simp only [if_pos (hlt p h)]
      exact (G.step_ne_radius hc hξ hξP hcξ hm he ((hlt p h).trans haP) x (abs_le.1 hx) j).symm
    · subst h
      simp only [if_neg htop]
      have := hbase _ haP
      exact (twistLevel_middle_ne_radius G.q_pos G.width_pos (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (abs_le.1 hx) j).symm
  · rcases hp.lt_or_eq with h | h
    · simp only [if_pos hp, if_pos (Nat.succ_le_of_lt h), seamShift, if_pos h]
      exact G.seam_gap hc hξ hξP hcξ hm he (h.trans_le haP)
    · subst h
      simp only [if_pos le_rfl, if_neg htop, seamShift, if_neg (lt_irrefl (a * q))]
      exact G.seam_last_gap hc hξ hξP hcξ hm he haP
  · rcases (Nat.lt_or_eq_of_le hp) with h | h
    · simp only [if_pos (hlt p h)]
      have := hbase p ((hlt p h).trans haP)
      rw [abs_of_pos (by linarith)]
      linarith
    · subst h
      simp only [if_neg htop]
      have := hbase _ haP
      rw [abs_of_pos (by linarith)]
      linarith
  · rcases hp.lt_or_eq with h | h
    · simp only [if_pos hp, if_pos (Nat.succ_le_of_lt h)]
      exact (G.seam_step hc hξ hξP hcξ hm hPm he hκ (h.trans_le haP)
        (hstep p (h.trans_le haP))).2 _
    · subst h
      simp only [if_pos le_rfl, if_neg htop]
      exact (G.seam_last hc hξ hξP hcξ hm hPm he hκ haP hlast).2 _

section Steps

variable {G} {N : ℤ} {P : ℕ} {v : ℕ → ℝ × ℝ} {γ : ℕ → Circle → G.S} {b : ℕ → ℝ}
  {L : ℕ → ℤ → ℝ → ℝ} {d r : ℕ → ℤ} {l₁ h₁ l₂ h₂ : ℝ}
  (hstep : ∀ p ≤ P, IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q N G.ε
    (b (p + 1)) (b p) G.η (L (p + 1)) (L p) (v (p + 1)) (v p) (γ (p + 1)) (γ p) (d p) (r p)
    l₁ h₁ l₂ h₂)

include hstep

/-- Every curve of successive steps is one of the curves of a step. -/
theorem steps_system {p : ℕ} (hp : p ≤ P + 1) :
    IsFractionalSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q N G.ε (b p) G.η (L p)
      (γ p) := by
  rcases Nat.lt_or_eq_of_le hp with hlt | rfl
  · exact (hstep p (Nat.lt_succ_iff.1 hlt)).lower
  · exact (hstep _ le_rfl).upper

/-- The families of successive steps are curve families. -/
theorem steps_isCurveFamily {p : ℕ} (hp : p ≤ P + 1) :
    CurveFamily.IsCurveFamily (waveFamily G.F (v p) (γ p)) := by
  rcases Nat.lt_or_eq_of_le hp with hlt | rfl
  · exact (hstep p (Nat.lt_succ_iff.1 hlt)).isCurveFamily 2
  · exact (hstep _ le_rfl).isCurveFamily 1

/-- **The families of successive steps cross** the lower circles and the cores, and each next one
the one before. -/
theorem steps_crosses :
    (∀ p ≤ P + 1, CurveFamily.Crosses G.F.lower (waveFamily G.F (v p) (γ p))) ∧
      (∀ p ≤ P + 1, CurveFamily.Crosses (waveFamily G.F (v p) (γ p)) G.F.core) ∧
      ∀ p < P + 1, CurveFamily.Crosses (waveFamily G.F (v (p + 1)) (γ (p + 1)))
        (waveFamily G.F (v p) (γ p)) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_,
    fun p hp => (hstep p (Nat.lt_succ_iff.1 hp)).crosses 1 2 (by decide)⟩ <;>
      rcases Nat.lt_or_eq_of_le hp with hlt | rfl
  · exact (hstep p (Nat.lt_succ_iff.1 hlt)).crosses 0 2 (by decide)
  · exact (hstep _ le_rfl).crosses 0 1 (by decide)
  · exact (hstep p (Nat.lt_succ_iff.1 hlt)).crosses 2 3 (by decide)
  · exact (hstep _ le_rfl).crosses 1 3 (by decide)

omit hstep in
/-- A point off the families of every step is off every family. -/
theorem steps_notMem_range {x : G.S}
    (hx : ∀ p ≤ P, ∀ i, x ∉ circleSet (stepFamilies G.F (v (p + 1)) (v p) (γ (p + 1)) (γ p) i))
    (k : Fin (G.t + 1)) :
    x ∉ range (G.F.lower k) ∧ x ∉ range (G.F.core k) ∧
      ∀ p ≤ P + 1, x ∉ range (waveFamily G.F (v p) (γ p) k) := by
  refine ⟨fun hm => hx 0 (Nat.zero_le _) 0 (mem_iUnion.2 ⟨k, hm⟩),
    fun hm => hx 0 (Nat.zero_le _) 3 (mem_iUnion.2 ⟨k, hm⟩), fun p hp hm => ?_⟩
  rcases Nat.lt_or_eq_of_le hp with hlt | rfl
  · exact hx p (Nat.lt_succ_iff.1 hlt) 2 (mem_iUnion.2 ⟨k, hm⟩)
  · exact hx _ le_rfl 1 (mem_iUnion.2 ⟨k, hm⟩)

variable (hne : ∀ p ≤ P + 1, ∀ j (x : ℝ), |x| ≤ 1 / 4 → G.F.s₀ ≠ L p j x)

include hne

/-- Both basepoints are off the four families of every step. -/
theorem steps_points_notMem {p : ℕ} (hp : p ≤ P) (i : Fin 4) :
    G.F.wPoint ∉ circleSet (stepFamilies G.F (v (p + 1)) (v p) (γ (p + 1)) (γ p) i) ∧
      G.F.zPoint ∉ circleSet (stepFamilies G.F (v (p + 1)) (v p) (γ (p + 1)) (γ p) i) :=
  ⟨(hstep p hp).wPoint_notMem (hne _ (Nat.succ_le_succ hp)) (hne p (hp.trans (Nat.le_succ _))) i,
    (hstep p hp).zPoint_notMem (hne _ (Nat.succ_le_succ hp)) (hne p (hp.trans (Nat.le_succ _))) i⟩

/-- **The segment between the basepoints** misses the first three families of every step, in
either order. -/
theorem steps_exists_segment : ∃ S : Set G.S, IsPreconnected S ∧ G.F.wPoint ∈ S ∧ G.F.zPoint ∈ S ∧
    ∀ p (_ : p ≤ P) (i : Fin 4), i ≠ 3 →
      Disjoint S (circleSet (stepFamilies G.F (v (p + 1)) (v p) (γ (p + 1)) (γ p) i)) ∧
      Disjoint S (circleSet (stepFamilies G.F (v p) (v (p + 1)) (γ p) (γ (p + 1)) i)) := by
  refine ⟨(fun x => G.F.band G.F.μ (G.F.s₀, x)) '' Icc (-(1 / 4)) (1 / 4),
    isPreconnected_Icc.image _ ((G.F.isBand G.F.μ).contMDiff.continuous.comp
      (by fun_prop)).continuousOn,
    ⟨_, ⟨le_rfl, by norm_num⟩, rfl⟩, ⟨_, ⟨by norm_num, le_rfl⟩, rfl⟩, fun p hp i hi => ?_⟩
  have hseg := fun (x : ℝ) hx i' => (hstep p hp).radius_notMem G.radius_notMem_level
    (fun θ hθ j => (hne _ (Nat.succ_le_succ hp) j θ (abs_le.2 hθ)).symm)
    (fun θ hθ j => (hne p (hp.trans (Nat.le_succ _)) j θ (abs_le.2 hθ)).symm) x hx i'
  refine ⟨disjoint_left.2 ?_, disjoint_left.2 ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hseg x hx i (Or.inr hi)
  · rintro _ ⟨x, hx, rfl⟩
    rw [IsStepSystem.stepFamilies_symm]
    refine hseg x hx _ (Or.inr fun e => hi ?_)
    exact (Equiv.swap (1 : Fin 4) 2).injective (e.trans (by decide))

end Steps

namespace IsSeamChain

variable {G} {m a : ℕ} {c ξ : ℝ} {r : ℤ} {v : ℕ → ℝ × ℝ} {γ : ℕ → Circle → G.S} {b : ℕ → ℝ}
  {L : ℕ → ℤ → ℝ → ℝ} (h : G.IsSeamChain m a c ξ r v γ b L)

include h

/-- Every curve of a seam is one of the curves of a step. -/
theorem system {p : ℕ} (hp : p ≤ a * q + 1) :
    IsFractionalSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε (b p)
      G.η (L p) (γ p) :=
  steps_system h.step hp

/-- The bottom family is that of the twisted curve without left turns. -/
theorem waveFamily_zero :
    waveFamily G.F (v 0) (γ 0) = fractionalFamily G.F (G.δ c m 0) := by
  rw [h.wave_zero, h.curve_zero, waveFamily_translate]

/-- The top family is that of the twisted curve with `a` left turns. -/
theorem waveFamily_top : waveFamily G.F (v (a * q + 1)) (γ (a * q + 1)) =
    fractionalFamily G.F (G.δ (c - (a * q : ℕ) * ξ - ξ) m a) := by
  rw [h.wave_top, h.curve_top, waveFamily_translate]

/-- The families are curve families. -/
theorem isCurveFamily {p : ℕ} (hp : p ≤ a * q + 1) :
    CurveFamily.IsCurveFamily (waveFamily G.F (v p) (γ p)) :=
  steps_isCurveFamily h.step hp

/-- **The families cross** the lower circles and the cores, and each next one the one before. -/
theorem crosses_families :
    (∀ p ≤ a * q + 1, CurveFamily.Crosses G.F.lower (waveFamily G.F (v p) (γ p))) ∧
      (∀ p ≤ a * q + 1, CurveFamily.Crosses (waveFamily G.F (v p) (γ p)) G.F.core) ∧
      ∀ p < a * q + 1, CurveFamily.Crosses (waveFamily G.F (v (p + 1)) (γ (p + 1)))
        (waveFamily G.F (v p) (γ p)) :=
  steps_crosses h.step

/-- Both basepoints are off the four families of a step. -/
theorem points_notMem {p : ℕ} (hp : p ≤ a * q) (i : Fin 4) :
    G.F.wPoint ∉ circleSet (stepFamilies G.F (v (p + 1)) (v p) (γ (p + 1)) (γ p) i) ∧
      G.F.zPoint ∉ circleSet (stepFamilies G.F (v (p + 1)) (v p) (γ (p + 1)) (γ p) i) :=
  steps_points_notMem h.step h.radius_ne hp i

/-- Both basepoints are off the lower circles, the cores and every family of the seam. -/
theorem points_notMem_range :
    (∀ k, G.F.wPoint ∉ range (G.F.lower k) ∧ G.F.wPoint ∉ range (G.F.core k) ∧
        ∀ p ≤ a * q + 1, G.F.wPoint ∉ range (waveFamily G.F (v p) (γ p) k)) ∧
      ∀ k, G.F.zPoint ∉ range (G.F.lower k) ∧ G.F.zPoint ∉ range (G.F.core k) ∧
        ∀ p ≤ a * q + 1, G.F.zPoint ∉ range (waveFamily G.F (v p) (γ p) k) :=
  ⟨steps_notMem_range fun _ hp i => (h.points_notMem hp i).1,
    steps_notMem_range fun _ hp i => (h.points_notMem hp i).2⟩

/-- **The segment between the basepoints** misses the first three families of every step, in
either order. -/
theorem exists_segment : ∃ S : Set G.S, IsPreconnected S ∧ G.F.wPoint ∈ S ∧ G.F.zPoint ∈ S ∧
    ∀ p (_ : p ≤ a * q) (i : Fin 4), i ≠ 3 →
      Disjoint S (circleSet (stepFamilies G.F (v (p + 1)) (v p) (γ (p + 1)) (γ p) i)) ∧
      Disjoint S (circleSet (stepFamilies G.F (v p) (v (p + 1)) (γ p) (γ (p + 1)) i)) :=
  steps_exists_segment h.step h.radius_ne

/-- Every step is admissible at `w` in the other direction too. -/
theorem admissible_symm {p : ℕ} (hp : p ≤ a * q) :
    ((h.step p hp).symm.quadruple G.F.wPoint ((h.step p hp).symm.wPoint_notMem
      (h.radius_ne p (hp.trans (Nat.le_succ _)))
      (h.radius_ne (p + 1) (Nat.succ_le_succ hp)))).IsAdmissible :=
  (h.step p hp).isAdmissible_symm _ (h.admissible p hp)

/-- The far point is off the four families of a step. -/
theorem base_notMem {p : ℕ} (hp : p ≤ a * q) (i : Fin 4) :
    G.p ∉ circleSet (stepFamilies G.F (v (p + 1)) (v p) (γ (p + 1)) (γ p) i) :=
  (h.step p hp).far_notMem G.picture G.gap G.picture.base_mem i

end IsSeamChain

/-- **Common data of finitely many steps and further diagrams.**  Given points off all of them
are marked; one choice of marked points, open set and metric gives one nearly symmetric structure
for all pairs of families and data of each step in both directions. -/
theorem exists_stepData {σ : Type*} [Finite σ] {N : σ → ℤ} {b' b : σ → ℝ}
    {L' L : σ → ℤ → ℝ → ℝ} {v' v : σ → ℝ × ℝ} {γ' γ : σ → Circle → G.S} {d r : σ → ℤ}
    {l₁ h₁ l₂ h₂ : σ → ℝ}
    (D : ∀ e, IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (N e) G.ε (b' e)
      (b e) G.η (L' e) (L e) (v' e) (v e) (γ' e) (γ e) (d e) (r e) (l₁ e) (h₁ e) (l₂ e) (h₂ e))
    {κ : Type*} [Finite κ] {nκ : κ → ℕ} (cκ : ∀ k, Fin (nκ k) → Fin (G.t + 1) → Circle → G.S)
    (hcκ : ∀ k i, CurveFamily.IsCurveFamily (cκ k i))
    (hcover : ∀ k (p : G.S), ∃ U ∈ 𝓝 p, ∃ P : Bool × Bool → Set G.S,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (⋃ i, ⋃ j, range (cκ k i j))ᶜ) ∧
        U \ (⋃ i, ⋃ j, range (cκ k i j)) ⊆ ⋃ σ, P σ)
    {W : Set G.S} (hW : W.Finite) (hWκ : ∀ x ∈ W, ∀ k i, x ∉ circleSet (cκ k i))
    (hWσ : ∀ x ∈ W, ∀ e i, x ∉ circleSet (stepFamilies G.F (v' e) (v e) (γ' e) (γ e) i))
    (hwσ : ∀ e i, G.F.wPoint ∉ circleSet (stepFamilies G.F (v' e) (v e) (γ' e) (γ e) i)) :
    ∃ (B : Set G.S) (V : Set (SymmetricProductSpace G.S (G.t + 1)))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p),
      W ⊆ B ∧
      (∀ e x (hx : ∀ i, x ∉ circleSet (stepFamilies G.F (v' e) (v e) (γ' e) (γ e) i)), x ∈ B →
        ∃ Δ : MultiAnalyticData ((D e).quadruple x hx),
          Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g) ∧
      (∀ e x (hx : ∀ i, x ∉ circleSet (stepFamilies G.F (v e) (v' e) (γ e) (γ' e) i)), x ∈ B →
        ∃ Δ : MultiAnalyticData ((D e).symm.quadruple x hx),
          Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g) ∧
      (∀ k, ∀ p ∉ ⋃ i, ⋃ j, range (cκ k i j),
        ∃ z ∈ B, z ∈ connectedComponentIn (⋃ i, ⋃ j, range (cκ k i j))ᶜ p) ∧
      (∀ k i, Disjoint (closure V) (torus (range ∘ cκ k i))) ∧
      ∃ J, (∀ e i e' i', IsNearlySymmetric
          (range ∘ stepFamilies G.F (v' e) (v e) (γ' e) (γ e) i)
          (range ∘ stepFamilies G.F (v' e') (v e') (γ' e') (γ e') i') B V g J) ∧
        ∀ k i k' i', IsNearlySymmetric (range ∘ cκ k i) (range ∘ cκ k' i') B V g J := by
  let n' : σ ⊕ κ → ℕ := Sum.elim (fun _ => 4) nκ
  let cc : ∀ x : σ ⊕ κ, Fin (n' x) → Fin (G.t + 1) → Circle → G.S := fun x =>
    match x with
    | .inl e => stepFamilies G.F (v' e) (v e) (γ' e) (γ e)
    | .inr k => cκ k
  obtain ⟨B, V, g, hWB, hmeet, hcl, J, hJ⟩ :=
    MultiDiagram.exists_common_data (κ := σ ⊕ κ) (n := n') cc
      (fun x => match x with
        | .inl e => (D e).isCurveFamily
        | .inr k => hcκ k)
      (fun x => match x with
        | .inl e => ((D e).quadruple G.F.wPoint (hwσ e)).exists_preconnected_cover
        | .inr k => hcover k)
      (W := W) hW (by
        refine disjoint_left.2 fun x hx hm => ?_
        obtain ⟨e | k, hm⟩ := mem_iUnion.1 hm <;> obtain ⟨i, hm⟩ := mem_iUnion.1 hm
        exacts [hWσ x hx e i hm, hWκ x hx k i hm])
  refine ⟨B, V, g, hWB, fun e x hx hxB => ?_, fun e x hx hxB => ?_, fun k => hmeet (.inr k),
    fun k => hcl (.inr k), J, fun e i e' i' => hJ (.inl e) i (.inl e') i',
    fun k i k' i' => hJ (.inr k) i (.inr k') i'⟩
  · exact ⟨⟨B, V, g, ⟨J, fun i j => hJ (.inl e) i (.inl e) j⟩, hmeet (.inl e), fun _ => hxB,
      hcl (.inl e)⟩, rfl, rfl, rfl⟩
  · have es := IsStepSystem.stepFamilies_symm (F := G.F) (v' := v' e) (v := v e) (γ' := γ' e)
      (γ := γ e)
    have eU : (⋃ i, ⋃ j, range (stepFamilies G.F (v e) (v' e) (γ e) (γ' e) i j)) =
        ⋃ i, ⋃ j, range (stepFamilies G.F (v' e) (v e) (γ' e) (γ e) i j) := by
      simp only [es]
      exact (Equiv.swap (1 : Fin 4) 2).surjective.iUnion_comp fun i =>
        ⋃ j, range (stepFamilies G.F (v' e) (v e) (γ' e) (γ e) i j)
    refine ⟨⟨B, V, g, ⟨J, fun i j => ?_⟩, fun y hy => ?_, fun _ => hxB, fun i => ?_⟩, rfl, rfl, rfl⟩
    · change IsNearlySymmetric (range ∘ stepFamilies G.F (v e) (v' e) (γ e) (γ' e) i)
        (range ∘ stepFamilies G.F (v e) (v' e) (γ e) (γ' e) j) B V g J
      rw [es, es]
      exact hJ (.inl e) _ (.inl e) _
    · change y ∉ ⋃ i, ⋃ j, range (stepFamilies G.F (v e) (v' e) (γ e) (γ' e) i j) at hy
      change ∃ z ∈ B, z ∈ connectedComponentIn
        (⋃ i, ⋃ j, range (stepFamilies G.F (v e) (v' e) (γ e) (γ' e) i j))ᶜ y
      rw [eU] at hy ⊢
      exact hmeet (.inl e) y hy
    · change Disjoint (closure V) (torus (range ∘ stepFamilies G.F (v e) (v' e) (γ e) (γ' e) i))
      rw [es]
      exact hcl (.inl e) _

/-- **Common data of finitely many seams and further diagrams.**  Given points off all of them are
marked; one choice of marked points, open set and metric gives nearly symmetric structures for the
pairs of each seam and data of each step in both directions, and serves the further diagrams. -/
theorem exists_seamData {m : ℕ} {c ξ : ℝ} {ι : Type*} [Finite ι] {a : ι → ℕ} {r : ι → ℤ}
    {v : ι → ℕ → ℝ × ℝ} {γ : ι → ℕ → Circle → G.S} {b : ι → ℕ → ℝ}
    {L : ι → ℕ → ℤ → ℝ → ℝ} (h : ∀ s, G.IsSeamChain m (a s) c ξ (r s) (v s) (γ s) (b s) (L s))
    {κ : Type*} [Finite κ] {nκ : κ → ℕ} (cκ : ∀ k, Fin (nκ k) → Fin (G.t + 1) → Circle → G.S)
    (hcκ : ∀ k i, CurveFamily.IsCurveFamily (cκ k i))
    (hcover : ∀ k (p : G.S), ∃ U ∈ 𝓝 p, ∃ P : Bool × Bool → Set G.S,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (⋃ i, ⋃ j, range (cκ k i j))ᶜ) ∧
        U \ (⋃ i, ⋃ j, range (cκ k i j)) ⊆ ⋃ σ, P σ)
    {W : Set G.S} (hW : W.Finite) (hWκ : ∀ x ∈ W, ∀ k i, x ∉ circleSet (cκ k i))
    (hWseam : ∀ x ∈ W, ∀ s p, p ≤ a s * q → ∀ i,
      x ∉ circleSet (stepFamilies G.F (v s (p + 1)) (v s p) (γ s (p + 1)) (γ s p) i))
    (hwκ : ∀ k i, G.F.wPoint ∉ circleSet (cκ k i) ∧ G.F.zPoint ∉ circleSet (cκ k i)) :
    ∃ (B : Set G.S) (V : Set (SymmetricProductSpace G.S (G.t + 1)))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p),
      W ⊆ B ∧ G.F.wPoint ∈ B ∧ G.F.zPoint ∈ B ∧
      (∀ s, ∀ p ≤ a s * q + 1, ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v s p) (γ s p)) B V g J) ∧
      (∀ s, ∀ p ≤ a s * q + 1, ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v s p) (γ s p))
        (range ∘ G.F.core) B V g J) ∧
      (Nonempty ι → ∃ J, IsNearlySymmetric (range ∘ G.F.lower) (range ∘ G.F.core) B V g J) ∧
      (∀ s p (hp : p ≤ a s * q) (x : G.S) (hx : ∀ i,
          x ∉ circleSet (stepFamilies G.F (v s (p + 1)) (v s p) (γ s (p + 1)) (γ s p) i)),
        x ∈ B → ∃ Δ : MultiAnalyticData (((h s).step p hp).quadruple x hx),
          Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g) ∧
      (∀ s p (hp : p ≤ a s * q) (x : G.S) (hx : ∀ i,
          x ∉ circleSet (stepFamilies G.F (v s p) (v s (p + 1)) (γ s p) (γ s (p + 1)) i)),
        x ∈ B → ∃ Δ : MultiAnalyticData (((h s).step p hp).symm.quadruple x hx),
          Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g) ∧
      (∀ k, ∀ p ∉ ⋃ i, ⋃ j, range (cκ k i j),
        ∃ z ∈ B, z ∈ connectedComponentIn (⋃ i, ⋃ j, range (cκ k i j))ᶜ p) ∧
      (∀ k i, Disjoint (closure V) (torus (range ∘ cκ k i))) ∧
      ∃ J, ∀ k i k' i', IsNearlySymmetric (range ∘ cκ k i) (range ∘ cκ k' i') B V g J := by
  let σ := Σ s : ι, Fin (a s * q + 1)
  have hle : ∀ e : σ, (e.2 : ℕ) ≤ a e.1 * q := fun e => Nat.lt_succ_iff.1 e.2.2
  obtain ⟨B, V, g, hWB, hΔ, hΔs, hmeet, hcl, J, hJ, hJκ⟩ :=
    G.exists_stepData (fun e : σ => (h e.1).step _ (hle e)) cκ hcκ hcover
      (W := W ∪ {G.F.wPoint, G.F.zPoint}) (hW.union (toFinite _))
      (fun x hx k i => by
        rcases hx with hx | rfl | rfl
        exacts [hWκ x hx k i, (hwκ k i).1, (hwκ k i).2])
      (fun x hx e i => by
        rcases hx with hx | rfl | rfl
        exacts [hWseam x hx e.1 _ (hle e) i, ((h e.1).points_notMem (hle e) i).1,
          ((h e.1).points_notMem (hle e) i).2])
      fun e i => ((h e.1).points_notMem (hle e) i).1
  refine ⟨B, V, g, fun x hx => hWB (Or.inl hx), hWB (Or.inr (Or.inl rfl)),
    hWB (Or.inr (Or.inr rfl)), fun s p hp => ?_, fun s p hp => ?_,
    fun ⟨s⟩ => ⟨J, hJ ⟨s, 0⟩ 0 ⟨s, 0⟩ 3⟩,
    fun s p hp => hΔ ⟨s, p, Nat.lt_succ_iff.2 hp⟩,
    fun s p hp => hΔs ⟨s, p, Nat.lt_succ_iff.2 hp⟩, hmeet, hcl, J, hJκ⟩
  · rcases Nat.lt_or_eq_of_le hp with hlt | rfl
    · exact ⟨J, hJ ⟨s, p, hlt⟩ 0 ⟨s, p, hlt⟩ 2⟩
    · exact ⟨J, hJ ⟨s, Fin.last _⟩ 0 ⟨s, Fin.last _⟩ 1⟩
  · rcases Nat.lt_or_eq_of_le hp with hlt | rfl
    · exact ⟨J, hJ ⟨s, p, hlt⟩ 2 ⟨s, p, hlt⟩ 3⟩
    · exact ⟨J, hJ ⟨s, Fin.last _⟩ 1 ⟨s, Fin.last _⟩ 3⟩

end SurgeryGeometry

end KnotFloer.SurgeryFormula

end
