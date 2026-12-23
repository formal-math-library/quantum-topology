/-
Diagrams whose basepoints lie in polygons with corners at the short crossings.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.CommonPoints
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Domains

/-!
# Rims

On the diagram of a flow with discs the region of a basepoint is a polygon, with its corners at the
short crossings, the feet of the orbits along the rim of the disc.  Every lower circle passes
through two of them, the first and the second one.  To a set of basepoints belongs the generator of
the second short crossings in their rims and the first ones in the other rims; the region of a
basepoint leads to the generator with this basepoint added.

## Main definitions

* `FurtherProofs.TautFoliation.Rims`: the short crossings of a diagram.
* `FurtherProofs.TautFoliation.Rims.state`: the generator of a set of basepoints.

## Main results

* `FurtherProofs.TautFoliation.Rims.hasDomain_state`: the domain of one step.
-/

open Set Function Topology HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.TautFoliation

/-- The side of the upper circle on which the region of the basepoint lies at a first (`false`) and
at a second (`true`) short crossing. -/
def side (b : Bool) : ℝ := cond b 1 (-1)

/-- The short crossings of a diagram: the region of every basepoint is an open disc, with its
corners at the short crossings.  The saddles of index one are numbered by `L`. -/
structure Rims (D : PointedDiagram) (L : Type*) where
  /-- The lower circle of a saddle. -/
  low : L ≃ Fin D.d
  /-- The upper circle through the first (`false`) and the second (`true`) short crossing. -/
  high : Bool → L ≃ Fin D.d
  /-- The basepoint in the rim of a saddle. -/
  disc : L → Fin D.k
  surjective_disc : Surjective disc
  disc_eq : ∀ l l', high false l = high true l' → disc l = disc l'
  /-- The first (`false`) and the second (`true`) short crossing. -/
  point : Bool → L → D.Surface
  point_mem : ∀ b l, point b l ∈ range (D.lower (low l)) ∩ range (D.upper (high b l))
  point_ne : ∀ l, point false l ≠ point true l
  /-- Positive coordinates at a short crossing. -/
  chart : Bool → L → OpenPartialHomeomorph D.Surface ℂ
  isStraightening : ∀ b l, IsStraightening 1 (point b l) (chart b l)
  mem_lower_iff : ∀ b l, ∀ z ∈ (chart b l).source,
    z ∈ ⋃ i, range (D.lower i) ↔ (chart b l z).im = 0
  mem_upper_iff : ∀ b l, ∀ z ∈ (chart b l).source,
    z ∈ ⋃ i, range (D.upper i) ↔ (chart b l z).re = 0
  mem_baseRegion_iff : ∀ b l, ∀ z ∈ (chart b l).source,
    z ∈ baseRegion D (disc l) ↔ (chart b l z).im < 0 ∧ 0 < side b * (chart b l z).re
  nonempty_homeomorph : ∀ m, Nonempty (baseRegion D m ≃ₜ Metric.ball (0 : ℂ) 1)
  exists_eq_point : ∀ m, ∀ p ∈ closure (baseRegion D m),
    p ∈ (⋃ i, range (D.lower i)) ∩ ⋃ i, range (D.upper i) → ∃ b l, disc l = m ∧ point b l = p

namespace Rims

variable {D : PointedDiagram} {L : Type*} (R : Rims D L)

/-- The points of a generator, one for every lower circle. -/
def statePoint (A : Finset (Fin D.k)) (i : Fin D.d) : D.Surface :=
  R.point (decide (R.disc (R.low.symm i) ∈ A)) (R.low.symm i)

theorem statePoint_mem (A : Finset (Fin D.k)) (i : Fin D.d) :
    R.statePoint A i ∈ range (D.lower i) := by
  have h := (R.point_mem (decide (R.disc (R.low.symm i) ∈ A)) (R.low.symm i)).1
  rwa [R.low.apply_symm_apply] at h

/-- The generator of a set of basepoints: the second short crossings in their rims and the first
ones in the other rims. -/
def state (A : Finset (Fin D.k)) : D.Generator :=
  ⟨SymmetricProductSpace.mk (R.statePoint A), ⟨_, R.statePoint_mem A, rfl⟩, by
    have hinj : Injective fun i =>
        R.high (decide (R.disc (R.low.symm i) ∈ A)) (R.low.symm i) := fun i j h => by
      by_cases hi : R.disc (R.low.symm i) ∈ A <;> by_cases hj : R.disc (R.low.symm j) ∈ A <;>
        simp only [hi, hj, decide_true, decide_false, EmbeddingLike.apply_eq_iff_eq] at h
      exacts [h, absurd (R.disc_eq _ _ h.symm ▸ hi) hj, absurd (R.disc_eq _ _ h ▸ hj) hi, h]
    set σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
    refine ⟨R.statePoint A ∘ σ.symm, fun j => ?_,
      ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ.symm, rfl⟩).symm⟩
    obtain ⟨i, rfl⟩ := σ.surjective j
    change R.statePoint A (σ.symm (σ i)) ∈ _
    rw [σ.symm_apply_apply]
    exact (R.point_mem _ _).2⟩

/-- Only its lower circle passes through a short crossing. -/
theorem statePoint_eq_iff {A : Finset (Fin D.k)} {i : Fin D.d} {b : Bool} {l : L} :
    R.statePoint A i = R.point b l ↔ i = R.low l ∧ (b = true ↔ R.disc l ∈ A) := by
  refine ⟨fun h => ?_, fun ⟨hi, hb⟩ => ?_⟩
  · have hi : i = R.low l := by
      by_contra hne
      exact disjoint_left.1 (D.lower_disjoint hne) (R.statePoint_mem A i) (h ▸ (R.point_mem b l).1)
    subst hi
    refine ⟨rfl, ?_⟩
    rw [statePoint, R.low.symm_apply_apply] at h
    have := R.point_ne l
    by_cases hA : R.disc l ∈ A <;> cases b <;> simp_all [eq_comm]
  · subst hi
    rw [statePoint, R.low.symm_apply_apply]
    congr 1
    cases b <;> simp_all

/-- The states of the empty and of the full set have no common point. -/
theorem common_state : common (R.state ∅).1 (R.state Finset.univ).1 = 0 := by
  classical
  have h := common_mk D.lower_disjoint (R.statePoint_mem ∅) (R.statePoint_mem Finset.univ)
  refine h.trans (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ h => ?_))
  have h' := (R.statePoint_eq_iff (A := ∅) (b := true) (l := R.low.symm i)).1
    (h.trans (by rw [statePoint, decide_eq_true (Finset.mem_univ _)]))
  simpa using h'.2

/-- The quarters of a short crossing in the region of the basepoint. -/
theorem indicator_quadrantPoint (b : Bool) (l : L) (j : ZMod 4) :
    (baseRegion D (R.disc l)).indicator (1 : D.Surface → ℤ)
      (quadrantPoint (CornerChart.onUniv (R.chart b l)) j) = if j = cond b 3 2 then 1 else 0 := by
  classical
  obtain ⟨hw, hre, him⟩ := (Manifold3.mem_sector_iff j _).1 (CornerChart.middle_mem_sector j)
  have ht := (R.isStraightening b l).target_eq ▸ mem_ball_zero_iff.2 hw
  rw [indicator_apply]
  refine if_congr ?_ rfl rfl
  rw [quadrantPoint, CornerChart.onUniv_symm_apply,
    R.mem_baseRegion_iff b l _ ((R.chart b l).map_target ht), (R.chart b l).right_inv ht]
  generalize (1 + Complex.I) / 2 * Complex.I ^ j.val = w at *
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;> cases b <;>
    simp [side, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl] at hre him ⊢
  all_goals
    first
      | exact ⟨him, hre⟩
      | exact iff_of_false (fun h => by linarith [h.1, h.2]) (by decide)

open Classical in
/-- **The domain of one step**: the region of a basepoint leads from a state to the one with this
basepoint added. -/
theorem hasDomain_state (hd : 2 ≤ D.d) {A : Finset (Fin D.k)} {m : Fin D.k} (hm : m ∉ A) :
    HasDomain D (R.state A) (R.state (insert m A)) ((baseRegion D m).indicator 1) := by
  refine PointedDiagram.exists_isDomain_of_hasCorners hd _ _ (isRegionConstant_indicator m)
    fun p hp => ?_
  by_cases hex : ∃ b l, R.disc l = m ∧ R.point b l = p
  · obtain ⟨b, l, rfl, rfl⟩ := hex
    refine ⟨R.chart b l, R.isStraightening b l,
      fun z hz => ⟨R.mem_lower_iff b l z hz, R.mem_upper_iff b l z hz⟩, ?_⟩
    simp only [state, DomainBoundary.count_points_mk, R.statePoint_eq_iff,
      CornerChart.alternatingSum, R.indicator_quadrantPoint]
    cases b <;> simp +decide [hm, Finset.filter_eq']
  · have hcl : p ∉ closure (baseRegion D m) := fun h => hex (R.exists_eq_point m p h hp)
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp.1
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨j, v, hjv⟩ := mem_iUnion.1 hp.2
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
    obtain ⟨r, -, Ψ, -, -, -, -, hΨ, hsub, -, -, hax⟩ := exists_straightening_crossing
      (n := 1) one_ne_zero D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      D.isCurveFamily_lower.contMDiff D.isCurveFamily_upper.contMDiff hjv.symm
      (isClosed_closure.isOpen_compl.mem_nhds hcl)
    refine ⟨Ψ, hΨ, hax, ?_⟩
    have h0 : ∀ j, (baseRegion D m).indicator (1 : D.Surface → ℤ)
        (quadrantPoint (CornerChart.onUniv Ψ) j) = 0 := fun j => by
      refine indicator_of_notMem (fun h => ?_) _
      have ht := hΨ.target_eq ▸ mem_ball_zero_iff.2
        ((Manifold3.mem_sector_iff j _).1 (CornerChart.middle_mem_sector j)).1
      exact hsub (Ψ.map_target ht) (subset_closure h)
    simp only [CornerChart.alternatingSum, h0, state, DomainBoundary.count_points_mk]
    refine (sub_eq_zero.2 (congrArg _ (congrArg _ (Finset.filter_congr fun k _ => ?_)))).symm
    by_cases hk : R.disc (R.low.symm k) = m
    · exact iff_of_false (fun h => hex ⟨_, _, hk, h⟩) fun h => hex ⟨_, _, hk, h⟩
    · simp only [statePoint, Finset.mem_insert, hk, false_or]

end Rims

end FurtherProofs.TautFoliation

end
