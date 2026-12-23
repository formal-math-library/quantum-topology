/-
The dot of the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.BigonTime
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotCondition
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedPath

/-!
# The dot of the total space

The dots over the corners of the bigon are conditions on the slopes of lines.  In the total space of
the discs with poles the slope turns to infinity over the middle of the bigon.  So there the dot
says that the first row is zero, and it is closed off the poles.

## Main definitions

* `SymplecticKhovanov.dotAngle`: the angle by which the slope turns.
* `SymplecticKhovanov.totalDot`: the dot.

## Main results

* `SymplecticKhovanov.mem_fibre_totalDot_of_mem_closure`: it is closed off the poles.
* `SymplecticKhovanov.eventually_mem_fibre_totalDot_iff`: over the middle of the bigon it says that
  the first row is zero.
* `SymplecticKhovanov.exists_form_totalDot_eq`: its derivative is surjective.
* `SymplecticKhovanov.toFun_totalDot`: over the corners it is the condition on the slope.
-/

open Set Filter FloerAnalysis HeegaardFloer SeidelSmith
open Manifold (IsChartExtension)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-! ### The angle -/

/-- The angle by which the slope turns: a right angle over the middle of the bigon. -/
def dotAngle (ζ : PlanePair) : ℝ :=
  Real.pi / 2 * Real.smoothTransition (2 * bigonFunction
    (fun z => Real.smoothTransition ((4 - 64 * z.im ^ 2) / 3)) ζ)

theorem contDiff_dotHeight :
    ContDiff ℝ ∞ fun z : ℂ => Real.smoothTransition ((4 - 64 * z.im ^ 2) / 3) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_const.mul
    (Complex.imCLM.contDiff.pow 2))).div_const 3)

theorem contMDiff_dotAngle : ContMDiff 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, ℝ) ∞ dotAngle :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul
    contDiff_id))).contMDiff.comp (contMDiff_bigonFunction contDiff_dotHeight)

/-- Near the corners the slope does not turn. -/
theorem eventually_dotAngle_eq_zero (b : Bool × Bool) : ∀ᶠ ζ in 𝓝 (corners b), dotAngle ζ = 0 := by
  have h : 1 / 4 < |position (corners b).2| := by
    rw [show position (corners b).2 = _ from position_corner b.2]
    cases b.2 <;> norm_num
  filter_upwards [(contMDiff_position.continuous.comp continuous_snd).abs.continuousAt.eventually
    (lt_mem_nhds h)] with ζ hζ
  rw [dotAngle, bigonFunction_eq_zero (.inr (.inl hζ.le)), mul_zero, Real.smoothTransition.zero,
    mul_zero]

/-- Over the middle of the bigon the angle is the right angle. -/
theorem eventually_dotAngle_eq {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) (hq' : |q.2| ≤ 1 / 8) :
    ∀ᶠ ζ in 𝓝 (rightCorner, stripForm planeBigon q), dotAngle ζ = Real.pi / 2 := by
  have h1 : bigonFunction (fun z => Real.smoothTransition ((4 - 64 * z.im ^ 2) / 3))
      (rightCorner, stripForm planeBigon q) = 1 := by
    rw [bigonFunction_planeBigon (fun z hz => ?_) hq]
    · refine Real.smoothTransition.one_of_one_le ?_
      have := sq_abs q.2 ▸ pow_le_pow_left₀ (abs_nonneg q.2) hq' 2
      simp
      linarith
    · by_contra h
      refine hz (Real.smoothTransition.zero_of_nonpos ?_)
      have := sq_abs z.im ▸ pow_le_pow_left₀ (by norm_num) (not_le.1 h).le 2
      linarith
  filter_upwards [(contMDiff_bigonFunction contDiff_dotHeight).continuous.continuousAt.eventually
    (lt_mem_nhds (show (1 / 2 : ℝ) < _ by rw [h1]; norm_num))] with ζ hζ
  rw [dotAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-! ### The dot -/

variable {d N : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  {v : M → Matrix (Fin 2) (Fin 2) ℂ}
  (hv : ∀ a b, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x a b)

include hv in
theorem contMDiff_comp_fst (a b : Fin 2) : ContMDiff 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, ℂ) ∞
    fun p : M × (Fin N → ℂ) => v p.1 a b :=
  (hv a b).comp (contMDiff_fst.comp contMDiff_ofJoined)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X} (hj : IsChartExtension (Fin d → ℂ) j)

/-- **The dot of the total space**: the line at the point of the manifold has the slope `c`, but the
slope turns to infinity over the middle of the bigon. -/
def totalDot (N : ℕ) (c : ℂ) : PointCondition (d + N + (1 + 1)) ((X × (Fin N → ℂ)) × PlanePair) :=
  (turningLine (fun p : M × (Fin N → ℂ) => v p.1) (contMDiff_comp_fst hv) c
    contMDiff_dotAngle).extend (isChartExtension_prodMap (isChartExtension_prodMap hj))

variable {c : ℂ}

/-- The points that satisfy the condition lie in the manifold. -/
theorem mem_fibre_totalDot_iff {p : (X × (Fin N → ℂ)) × PlanePair} :
    p ∈ (totalDot hv hj N c).fibre 0 ↔ ∃ m, j m = p.1.1 ∧ ((m, p.1.2), p.2) ∈
      (turningLine (fun p : M × (Fin N → ℂ) => v p.1) (contMDiff_comp_fst hv) c
        contMDiff_dotAngle).fibre 0 := by
  rw [totalDot, PointCondition.fibre_extend]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1.1, rfl, hq⟩
  · rintro ⟨m, hm, hq⟩
    exact ⟨_, hq, Prod.ext (Prod.ext hm rfl) rfl⟩

/-- They are closed in the part of the total space over the manifold. -/
theorem mem_fibre_totalDot_of_mem_closure (hS : ∀ x, v x ∈ singularMatrices)
    {p : (X × (Fin N → ℂ)) × PlanePair} (hp : p ∈ closure ((totalDot hv hj N c).fibre 0))
    (hpj : p.1.1 ∈ range j) : p ∈ (totalDot hv hj N c).fibre 0 := by
  obtain ⟨m, hm⟩ := hpj
  rw [totalDot, PointCondition.fibre_extend] at hp ⊢
  refine ⟨((m, p.1.2), p.2), ?_, Prod.ext (Prod.ext hm rfl) rfl⟩
  rw [← (isClosed_fibre_turningLine (v := fun p : M × (Fin N → ℂ) => v p.1) _
    fun p => hS p.1).closure_eq, (isChartExtension_prodMap (n := 1 + 1) (isChartExtension_prodMap
      (n := N) hj)).isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
  rwa [mem_preimage, show Prod.map (Prod.map j id) id ((m, p.1.2), p.2) = p from
    Prod.ext (Prod.ext hm rfl) rfl]

/-- Over the middle of the bigon they are the points where the first row is zero. -/
theorem eventually_mem_fibre_totalDot_iff (hS : ∀ x, v x ∈ singularMatrices) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) (hq' : |q.2| ≤ 1 / 8) :
    ∀ᶠ ζ in 𝓝 (rightCorner, stripForm planeBigon q), ∀ (m : M) (z : Fin N → ℂ),
      ((j m, z), ζ) ∈ (totalDot hv hj N c).fibre 0 ↔ v m 0 = 0 := by
  filter_upwards [eventually_dotAngle_eq hq hq'] with ζ hζ m z
  have key := fun m' : M => mem_fibre_turningLine_iff_of_eq (v := fun p : M × (Fin N → ℂ) => v p.1)
    (c := c) (hk := contMDiff_dotAngle) (p := ((m', z), ζ)) (contMDiff_comp_fst hv) (hS m') hζ
  rw [mem_fibre_totalDot_iff]
  constructor
  · rintro ⟨m', hm, h⟩
    obtain rfl := hj.isOpenEmbedding.injective hm
    exact (key m').1 h
  · exact fun h => ⟨m, rfl, (key m).2 h⟩

/-- The derivative of the condition takes all values on the vectors of the manifold. -/
theorem exists_form_totalDot_eq (hS : ∀ x, v x ∈ singularMatrices)
    (hconj : ∀ (x : M) (T : Matrix (Fin 2) (Fin 2) ℂ), ∃ w : Fin d → ℂ, ∀ a b,
      derivAt (E := Fin d → ℂ) (fun x => v x a b) x w = (T * v x - v x * T) a b)
    {p : (X × (Fin N → ℂ)) × PlanePair} (hp : p ∈ (totalDot hv hj N c).fibre 0) (z : ℂ) :
    ∃ w : Fin (d + N) → ℂ,
      (totalDot hv hj N c).form p (joinEquiv (d + N) (1 + 1) (w, 0)) = z := by
  rw [totalDot, PointCondition.fibre_extend] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [totalDot, PointCondition.form_extend _ _ hq.1]
  refine exists_form_turningLine_eq (v := fun p : M × (Fin N → ℂ) => v p.1) _ (fun p => hS p.1) hq
    (fun T => ?_) z
  obtain ⟨w, hw⟩ := hconj q.1.1 T
  exact ⟨joinEquiv d N (w, 0), fun a b => (derivAt_comp_fst w 0
    ((hv a b _).mdifferentiableAt (by simp))).trans (hw a b)⟩

/-- Over the corners the condition is defined where the slope is. -/
theorem mem_source_totalDot_iff (m : M × (Fin N → ℂ)) (b : Bool × Bool) :
    (Prod.map j id m, corners b) ∈ (totalDot hv hj N c).source ↔
      m.1 ∈ (lineCondition v hv).source :=
  ((isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) (isChartExtension_prodMap (n := N)
    (B := Fin N → ℂ) hj)).isOpenEmbedding.injective.mem_set_image (a := (m, corners b))).trans
      (mem_source_turningLine_iff (v := fun p : M × (Fin N → ℂ) => v p.1) _
        (eventually_dotAngle_eq_zero b).self_of_nhds)

/-- Over the corners it is the condition on the slope. -/
theorem toFun_totalDot (m : M × (Fin N → ℂ)) (b : Bool × Bool)
    (hm : m.1 ∈ (lineCondition v hv).source) :
    (totalDot hv hj N c).toFun (Prod.map j id m, corners b) = (lineCondition v hv).toFun m.1 - c :=
  ((isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) (isChartExtension_prodMap (n := N)
    (B := Fin N → ℂ) hj)).isOpenEmbedding.injective.extend_apply _ _ (m, corners b)).trans
      (toFun_turningLine (v := fun p : M × (Fin N → ℂ) => v p.1) _
        (eventually_dotAngle_eq_zero b).self_of_nhds hm)

end SymplecticKhovanov
