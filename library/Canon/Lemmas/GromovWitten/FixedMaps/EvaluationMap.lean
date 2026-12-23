/-
The evaluation maps of the fixed maps with boundary.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.LocusGlue

/-!
# Evaluation at the marked points

A stable map `u : (Σ, ∂Σ) → (X, L)` to the resolved conifold that the circle fixes sends its marked
points to fixed points of the circle on `X`.  So the space of these maps has evaluation maps to the
set `X^T` of the fixed points.  We show that the classes of the localisation formula that come from
`X` are the pullbacks along them.

## Main definitions

* `GromovWitten.FixedMaps.conifoldFixedPoints`: the fixed points of the circle on `X`.
* `GromovWitten.FixedMaps.evaluation`: the evaluation maps.

## Main results

* `GromovWitten.FixedMaps.mem_conifoldFixedPoints`: there are two fixed points.
* `GromovWitten.FixedMaps.pullback_evaluation`: the classes `locusEv` are pullbacks along the
  evaluation maps.
-/

open GromovWitten.TorusKnotBrane Set StableMappingClass.Moduli Topology
open ComplexCohomology (degreeZero valueAt)
open scoped OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q g d h n : ℕ} {μ : Fin h → ℕ} {ε : ℝ}

/-- The **fixed points of the circle** on the resolved conifold `X = {xs = wt, ys = zt}`, in the
coordinates `x`, `y`, `z`, `w` and `s / t`. -/
def conifoldFixedPoints (P Q : ℕ) : Set ((Fin 4 → ℂ) × OnePoint ℂ) :=
  {p | ((p.2 = ∞ → p.1 0 = 0 ∧ p.1 1 = 0) ∧
      ∀ ζ : ℂ, p.2 = ζ → p.1 2 = p.1 1 * ζ ∧ p.1 3 = p.1 0 * ζ) ∧
    ∀ c : Circle, turnCoord P Q c p.1 = p.1 ∧ turn (c ^ (-(P + Q) : ℤ)) p.2 = p.2}

/-- The circle fixes the points of the base line over `0` and `∞`. -/
theorem mk_endPoint_mem (P Q : ℕ) (s : Bool) : (0, endPoint s) ∈ conifoldFixedPoints P Q :=
  ⟨⟨fun _ => ⟨rfl, rfl⟩, fun ζ _ => ⟨(zero_mul ζ).symm, (zero_mul ζ).symm⟩⟩, fun _ =>
    ⟨funext fun _ => smul_zero _, turn_endPoint _ s⟩⟩

/-- The image of a marked point by an isomorphism class of stable maps. -/
def BorderedMap.Moduli.evaluate (k : Fin n) :
    BorderedMap.Moduli P Q ε g n d μ → (Fin 4 → ℂ) × OnePoint ℂ :=
  Quotient.lift (fun u => (u.coord (u.curve.mark k), u.base (u.curve.mark k))) (by
    rintro u u' ⟨e, e', -, -, h1, -, h2⟩
    rw [← h1]
    exact Prod.ext (h2 _).1.symm (h2 _).2.symm)

/-- The **evaluation** of the fixed maps with boundary at a marked point. -/
def evaluationPoint (k : Fin n) (y : BorderedMap.fixedLocus P Q ε g n d μ) :
    conifoldFixedPoints P Q :=
  ⟨y.1.evaluate k, by
    obtain ⟨y, hy⟩ := y
    obtain ⟨u, rfl⟩ : ∃ u : BorderedMap P Q ε g n d μ, u.toModuli = y := Quotient.exists_rep y
    refine ⟨u.mem_conifold _, fun c => ?_⟩
    obtain ⟨e, e', -, -, h1, -, h2⟩ := BorderedMap.toModuli_mem_fixedLocus.1 hy c
    obtain ⟨h3, h4⟩ := h2 (u.curve.mark k)
    rw [h1] at h3 h4
    exact ⟨h3.symm, h4.symm⟩⟩

variable (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) (hμ : ∀ j, 0 < μ j)

/-- The images of the marked points of the maps with one graph. -/
theorem evaluationPoint_glueLocus (hgd : 0 < d ∨ 2 < 2 * g + (h + n)) (G : NumberedGraph g h n d)
    (k : Fin n) (y : G.Space) : evaluationPoint k (G.glueLocus (μ := μ) ε hP hQ hPQ hμ hgd y) =
      ⟨_, mk_endPoint_mem P Q (G.mark k).isRight⟩ := by
  obtain ⟨f, i, j, hA⟩ := exists_isAssembly (N := numPoints G.graph G.mark)
    (fun _ hv => (if_neg hv).symm) G.exists_slot fun v => (y v).out
  have h1 := G.coe_glueLocus (μ := μ) ε hP hQ hPQ hμ hgd ⟨_, f, i, j, hA⟩
  have h2 : (fun v => .mk (y v).out) = y := funext fun v => Quot.out_eq (y v)
  refine Subtype.ext ((congrArg (fun y => (G.glueLocus ε hP hQ hPQ hμ hgd y).1.evaluate k)
    h2.symm).trans ((congrArg (BorderedMap.Moduli.evaluate k) h1).trans (Prod.ext rfl ?_)))
  exact (hA.toFun_mark _).trans (by simp [slotVertex])

include hP hQ hPQ hμ in
/-- The images of the marked points of the maps without a closed part. -/
theorem evaluationPoint_eq_of_not (hgd : ¬(0 < d ∨ 2 < 2 * g + (h + n))) (h0 : 0 < h) (k : Fin n)
    (y : BorderedMap.fixedLocus P Q ε g n d μ) :
    evaluationPoint k y = ⟨_, mk_endPoint_mem P Q false⟩ := by
  push Not at hgd
  obtain ⟨hd, hg⟩ := hgd
  obtain rfl : d = 0 := by omega
  obtain rfl : g = 0 := by omega
  have h1 := (fixedLocus_eq_discs (ε := ε) (hP := hP) (hQ := hQ) (hμ := hμ) hPQ h0 (n := n)
    (by omega)).le y.2
  refine Subtype.ext ((congrArg (BorderedMap.Moduli.evaluate k) h1).trans (Prod.ext ?_ rfl))
  exact discCoord_discCentre hP hQ hμ _

include hP hQ hPQ hμ in
theorem continuous_evaluationPoint (k : Fin n) : Continuous
    (evaluationPoint k : BorderedMap.fixedLocus P Q ε g n d μ → conifoldFixedPoints P Q) := by
  refine continuous_def.2 fun U _ => (isOpen_borderedFixedLocus_iff hP hQ hPQ hμ).2
    (isOpen_fixedSpace_iff.2 fun G => ?_)
  by_cases hgd : 0 < d ∨ 2 < 2 * g + (h + n)
  · have h1 (y : G.Space) := evaluationPoint_glueLocus (ε := ε) hP hQ hPQ hμ hgd G k y
    have h2 : G.glue ⁻¹' (joinFixed ε hP hQ hPQ hμ ⁻¹' (evaluationPoint k ⁻¹' U)) =
        {_y | ⟨_, mk_endPoint_mem P Q (G.mark k).isRight⟩ ∈ U} :=
      Set.ext fun y => iff_of_eq (congrArg (· ∈ U) (h1 y))
    exact h2 ▸ isOpen_const
  · push Not at hgd
    obtain rfl : d = 0 := by omega
    exact ((isEmpty_fixedSpace hgd.2).false (G.glue (Classical.arbitrary _))).elim

/-- The **evaluation map** at a marked point, from the space of the fixed maps with boundary to the
fixed points of the circle on `X`. -/
def evaluation (k : Fin n) :
    C(BorderedMap.fixedLocus P Q ε g n d μ, ULift.{1} (conifoldFixedPoints P Q)) :=
  ⟨fun y => ⟨evaluationPoint k y⟩,
    continuous_uliftUp.comp (continuous_evaluationPoint hP hQ hPQ hμ k)⟩

/-! ### Classes of the fixed points -/

/-- The circle has elements whose power is not one. -/
theorem exists_circle_zpow_ne_one {m : ℤ} (hm : m ≠ 0) : ∃ c : Circle, c ^ m ≠ 1 := by
  obtain ⟨c, hc⟩ := exists_circle_pow_eq (Int.natAbs_pos.2 hm) (Circle.exp Real.pi)
  refine ⟨c, fun h => ?_⟩
  have h1 : c ^ m.natAbs = 1 := by
    obtain h2 | h2 := Int.natAbs_eq m
    · rwa [h2, zpow_natCast] at h
    · rwa [h2, zpow_neg, inv_eq_one, zpow_natCast] at h
  have h2 := congrArg (fun z : Circle => (z : ℂ)) (h1.symm.trans hc)
  norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at h2

include hP hQ in
/-- **The fixed points of the circle** are the two points of the base line over `0` and `∞`. -/
theorem mem_conifoldFixedPoints {p : (Fin 4 → ℂ) × OnePoint ℂ} :
    p ∈ conifoldFixedPoints P Q ↔ ∃ s, p = (0, endPoint s) := by
  refine ⟨fun hp => ?_, ?_⟩
  · have h1 {m : ℤ} (hm : m ≠ 0) {z : ℂ} (hz : ∀ c : Circle, c ^ m • z = z) : z = 0 := by
      obtain ⟨c, hc⟩ := exists_circle_zpow_ne_one hm
      by_contra h0
      refine hc (Circle.ext ((mul_left_inj' h0).1 ?_))
      exact (hz c).trans (one_mul z).symm
    have h2 : p.1 = 0 := funext fun i => h1 (m := (![Q, P, -Q, -P] : Fin 4 → ℤ) i)
      (by fin_cases i <;> simp <;> omega) fun c => congrFun (hp.2 c).1 i
    induction h3 : p.2 using OnePoint.rec with
    | infty => exact ⟨true, Prod.ext h2 h3⟩
    | coe z =>
      have h4 : z = 0 := h1 (m := -(P + Q)) (by omega) fun c => by
        have h5 := (hp.2 c).2
        rw [h3, turn_coe] at h5
        exact OnePoint.coe_injective h5
      exact ⟨false, Prod.ext h2 (h3.trans (congrArg _ h4))⟩
  · rintro ⟨s, rfl⟩
    exact mk_endPoint_mem P Q s

include hP hQ in
theorem discreteTopology_conifoldFixedPoints :
    DiscreteTopology (ULift.{1} (conifoldFixedPoints P Q)) := by
  have h1 : (conifoldFixedPoints P Q).Finite := (finite_range fun s => (0, endPoint s)).subset
    fun p hp => ((mem_conifoldFixedPoints hP hQ).1 hp).imp fun _ h => h.symm
  have := h1.to_subtype
  infer_instance

/-- The classes of a totally disconnected space have degree zero. -/
theorem degreeZero_eq_self {X : Type*} [TopologicalSpace X] [TotallyDisconnectedSpace X]
    (x : ComplexCohomology X) : degreeZero X x = x := by
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy]
  | of k x =>
    refine (ComplexCohomology.degreeZero_of k x).trans ?_
    split_ifs with hk
    · rfl
    · have := AlgebraicTopology.subsingleton_singularCohomology_of_totallyDisconnectedSpace ℂ X ℂ hk
      rw [Subsingleton.elim x 0, map_zero]

/-- A class of degree zero is constant if its values are. -/
theorem eq_algebraMap_of_valueAt_eq {X : Type*} [TopologicalSpace X] {x : ComplexCohomology X}
    (hx : degreeZero X x = x) {a : ℂ} (ha : ∀ y, valueAt y x = a) : x = algebraMap ℂ _ a := by
  rw [Algebra.algebraMap_eq_smul_one]
  refine eq_of_valueAt_eq hx ?_ fun y => ?_
  · rw [map_smul, ComplexCohomology.degreeZero_one]
  · rw [map_smul, valueAt_unit, ha, smul_eq_mul, mul_one]

/-- A class on a discrete space is given by its values, which are arbitrary. -/
theorem existsUnique_valueAt_eq {X : Type*} [TopologicalSpace X] [TotallyDisconnectedSpace X]
    (f : X → ℂ) : ∃! x : ComplexCohomology X, ∀ p, valueAt p x = f p := by
  have h1 (p q : X) (hpq : Joined p q) : p = q := by
    obtain ⟨γ⟩ := hpq
    exact (isPreconnected_range γ.continuous).subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩
  let E := AlgebraicTopology.singularCohomologyZeroEquiv ℂ X ℂ
  have h2 (a p) : valueAt p (ComplexCohomology.of 0 a) = E a (ZerothHomotopy.mk p) :=
    congrArg (fun b => E b (ZerothHomotopy.mk p)) (DirectSum.component.lof_self ℂ 0 a)
  have h3 (p) : valueAt p (ComplexCohomology.of 0 (E.symm (Quotient.lift f fun p q h =>
      congrArg f (h1 p q h)))) = f p :=
    (h2 _ p).trans (congrFun (E.apply_symm_apply _) _)
  exact ⟨_, h3, fun y hy => eq_of_valueAt_eq (degreeZero_eq_self y) (degreeZero_eq_self _)
    fun p => (hy p).trans (h3 p).symm⟩

/-- **The classes of the localisation formula that come from `X`** are the pullbacks of classes on
the fixed points of `X` along the evaluation maps.  An equivariant class on `X` is given by its
restrictions `c 0` and `c 1` to these points. -/
theorem pullback_evaluation (h0 : 0 < h) (k : Fin n) {c : Fin 2 → ℂ}
    {x : ComplexCohomology (ULift.{1} (conifoldFixedPoints P Q))}
    (hx : ∀ s, valueAt ⟨⟨_, mk_endPoint_mem P Q s⟩⟩ x = c (if s then 1 else 0)) :
    ComplexCohomology.pullback (evaluation hP hQ hPQ hμ k) x =
      (locusEv ε hP hQ hPQ hμ k c : ComplexCohomology (BorderedMap.fixedLocus P Q ε g n d μ)) := by
  have := discreteTopology_conifoldFixedPoints hP hQ
  have h1 : degreeZero _ (ComplexCohomology.pullback
      (evaluation (ε := ε) (g := g) (d := d) hP hQ hPQ hμ k) x) = _ :=
    (ComplexCohomology.degreeZero_pullback _ x).trans (congrArg _ (degreeZero_eq_self x))
  by_cases hgd : 0 < d ∨ 2 < 2 * g + (h + n)
  · refine ext_pullback_glueLocus ε hP hQ hPQ hμ hgd fun G => ?_
    rw [G.pullback_glueLocus_locusEv, FixedSpace.pullback_glue_ev]
    refine eq_algebraMap_of_valueAt_eq
      ((ComplexCohomology.degreeZero_pullback _ _).trans (congrArg _ h1)) fun y => ?_
    rw [valueAt_pullback, valueAt_pullback]
    have h2 := evaluationPoint_glueLocus (ε := ε) hP hQ hPQ hμ hgd G k y
    refine (congrArg (fun p => valueAt (ULift.up p) x) h2).trans ((hx _).trans (congrArg c ?_))
    rcases G.mark k with v | v <;> rfl
  · rw [locusEv, dif_neg hgd]
    refine eq_algebraMap_of_valueAt_eq h1 fun y => ?_
    rw [valueAt_pullback]
    exact (congrArg (fun p => valueAt (ULift.up p) x)
      (evaluationPoint_eq_of_not hP hQ hPQ hμ hgd h0 k y)).trans (hx false)

end GromovWitten.FixedMaps
