/-
The complex orientations along trajectories over a bifold are those of `∂̄ + ∂̄*`.
-/
import Canon.Lemmas.FurtherProofs.Excision.MatchingSigns
import Canon.Lemmas.FurtherProofs.Excision.ReadComplex
import Canon.Lemmas.FurtherProofs.Orbifold.Official.DolbeaultPath
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultSigns

/-!
# Complex orientations along trajectories over a bifold

A trajectory `B` on a bifold has a sign, because the linearised operator along `B` is moved to a
complex linear one.  In `FarTopology.Excision.TwistedFloerData.IsTrajectorySign` this is the complex
linear part of the linearised operator, which is `FarTopology.Excision.pathOperator` with `s = 1`.
In the source it is `∂̄_B + ∂̄_B*`.  Both orient the linearised operator alike, if the framings of
the limits stand for the same orientations.

The limits of a trajectory are non-degenerate, so the operators along it have determinant lines.
But on the straight path between the two complex linear operators those of a limit need not stay
invertible.  So the orientations of a limit are compared by operators which change in time:
`FarTopology.Excision.TwistedFloerData.Matches`.

## Main definition

* `FarTopology.Excision.CarriesWithSign`: the sign of framings of the two ends of a homotopy.

## Main results

* `FarTopology.Excision.TwistedFloerData.exists_isComplexFraming_pathOperator`: complex framings.
* `FarTopology.Excision.TwistedFloerData.carriesWithSign_pathOperator_iff`: **the complex
  orientations agree.**
* `FarTopology.Excision.TwistedFloerData.isTrajectorySign_iff_isDolbeaultSign`: **the signs of
  trajectories.**
-/

open scoped Manifold Quaternion
open InstantonWeb Manifold Set
open InstantonWeb.Dolbeault (cylinderOperator)
open FurtherProofs.InstantonKnot (switchTime withEnds)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open SingularInstanton (Border TransportSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.Excision

open TwistedFloerData (slideTime)

section Operators

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K}
  {P : BifoldBundle A}

variable (P) in
/-- Along a path `B` of connections the operators `D B s` lead from the linearised one, where `s` is
zero, to a complex linear one, where `s` is one.  They carry the framing `e` of the first operator
to the framing `c` of the last one with the sign `σ`, where `b` and `b'` frame the operators of the
limits of `B`: `e` is placed before `b`, and `c` before `b'`. -/
def CarriesWithSign (D : (ℝ → FrameOneForm A) → (ℝ → ℝ) → PairPaths A → PairPaths A)
    (B : ℝ → FrameOneForm A) (e b c b' : Border (PairPaths A) (PairPaths A)) (σ : ℤ) : Prop :=
  ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign
    (fun r => D (fun t => B (slideTime T r t)) fun t => Real.smoothTransition (-slideTime (-T) r t))
    (orientingSections P) (orientingSections P) (pointEvaluations A)
    ((e.transport (translate T) (translate (-T))).append
      (b.transport (translate (-T)) (translate T)))
    ((c.transport (translate (-T)) (translate T)).append
      (b'.transport (translate T) (translate (-T)))) σ

variable {g : BifoldMetric A} (ξ : OrbifoldField g) (π : Perturbation A univ w)
  (L : SpinLift P (univ \ (K ∪ w))) (B : ℝ → FrameOneForm A)

/-- The first operator of the homotopy is the linearised one. -/
private theorem dolbeaultHomotopy_eq (χ : ℝ → ℝ) :
    dolbeaultHomotopy ξ π L B (fun _ => 0) χ = pathOperator ξ π L B fun _ => 0 := by
  have h {V : Type _} [AddCommGroup V] [Module ℝ V] (x y : V) :
      (1 - (0 : ℝ)) • x + (0 : ℝ) • y = x := by
    simp
  exact funext fun u => funext fun t => h (V := FramePair A) _ _

/-- The last operator of the homotopy is `∂̄_B + ∂̄_B*`. -/
private theorem dolbeaultHomotopy_one : dolbeaultHomotopy ξ π L B (fun _ => 1) (fun _ => 1) =
    fun u t => restrictToCharts (cylinderOperator g ξ.toFun B u t) := by
  have h {V : Type _} [AddCommGroup V] [Module ℝ V] (x y z : V) :
      (1 - (1 : ℝ)) • x + (1 : ℝ) • ((1 - (1 : ℝ)) • y + (1 : ℝ) • z) = z := by
    simp
  exact funext fun u => funext fun t => h (V := FramePair A) _ _ _

end Operators

section Slice

variable {N : BifoldSlice} (ξ : OrbifoldField N.metric) {w : Set N.Space}
  {π : Perturbation N.atlas univ w} {L : SpinLift N.bundle (univ \ (N.singular ∪ w))}

/-- Operators which are moved at all times. -/
private theorem dolbeaultPath_bot {B : ℝ → FrameOneForm N.atlas}
    (hB : ∀ t, N.bundle.IsConnection (B t)) (Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    BifoldSlice.dolbeaultPath ξ π L Y Z (fun t => BifoldSlice.read (B t)) ⊥ 0 =
      fun u t => restrictToCharts (cylinderOperator N.metric ξ.toFun B u t) := by
  refine .trans ?_ (dolbeaultHomotopy_one ξ π L B)
  exact congrArg₂ (dolbeaultHomotopy ξ π L · · _)
    (funext fun t => (congrArg (fun s => N.form + ofForm N.metric N.convex_domain N.bundle
      (withEnds Y Z (fun t => BifoldSlice.read (B t)) s)) (add_zero (t : EReal))).trans
        (BifoldSlice.form_add_ofForm_read (hB t)))
    (funext fun t => congrArg switchTime (EReal.add_bot (t : EReal)))

variable {S : SliceTerm N.quaternions}
  (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)
  {α β : FrameOneForm N.atlas} {B : ℝ → FrameOneForm N.atlas}

private theorem operator_eq (hB : ∀ t, N.bundle.IsConnection (B t)) (s : ℝ → ℝ) :
    (BifoldSlice.slowOperators ξ hS).operator (fun t => BifoldSlice.read (B t)) s =
      pathOperator ξ π L B s := by
  unfold BifoldSlice.slowOperators
  simp only [BifoldSlice.form_add_ofForm_read (hB _)]

variable (hα : N.bundle.IsConnection α) (hβ : N.bundle.IsConnection β)
  (hB : IsFlowLine N.metric π L α β B) {A A' : {B // S.IsCritical B}}
  (hA : A.1 = BifoldSlice.read α) (hA' : A'.1 = BifoldSlice.read β)
include hS hα hβ hB hA hA'

/-- Complex framings along a trajectory over the orbifold. -/
private theorem exists_isComplexFraming :
    (∃ c : Border (PairPaths N.atlas) (PairPaths N.atlas), c.IsComplexFraming
      (pathOperator ξ π L B fun _ => 1) (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t))
      (orientingSections N.bundle) (orientingSections N.bundle) (pointEvaluations N.atlas)) ∧
    ∃ c : Border (PairPaths N.atlas) (PairPaths N.atlas), c.IsComplexFraming
      (fun u t => restrictToCharts (cylinderOperator N.metric ξ.toFun B u t))
      (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t)) (orientingSections N.bundle)
      (orientingSections N.bundle) (pointEvaluations N.atlas) := by
  obtain ⟨_, h1⟩ := A
  obtain ⟨_, h2⟩ := A'
  subst hA hA'
  have ha := BifoldSlice.isTrajectory_read hS hα hβ hB
  refine (BifoldSlice.exists_isFamily_dolbeaultPath ξ hS ha).elim fun k h => h.elim fun K h => ?_
  have h3 := SlowOperators.exists_isComplexFraming_dolbeault (N := N.datum S)
    (𝒮 := BifoldSlice.slowOperators ξ hS) (A := ⟨_, h1⟩) (B := ⟨_, h2⟩) ha h.1.isPathOperator
  rw [operator_eq ξ hS hB.1, dolbeaultPath_bot ξ hB.1] at h3
  exact h3

/-- The orientations along a trajectory over the orbifold. -/
private theorem carriesWithSign_iff (hr : S.IsRegular)
    {b b' f f' e c c' : Border (PairPaths N.atlas) (PairPaths N.atlas)}
    (hb : (BifoldSlice.slowOperators ξ hS).AgreeAt A b f)
    (hb' : (BifoldSlice.slowOperators ξ hS).AgreeAt A' b' f')
    (qb : ∀ k, (fun u => b.Q u k) ∈ pointEvaluations N.atlas)
    (qb' : ∀ k, (fun u => b'.Q u k) ∈ pointEvaluations N.atlas)
    (qf : ∀ k, (fun u => f.Q u k) ∈ pointEvaluations N.atlas)
    (qf' : ∀ k, (fun u => f'.Q u k) ∈ pointEvaluations N.atlas)
    (he : e.IsFraming (pathOperator ξ π L B fun _ => 0) (orientingSections N.bundle)
      (orientingSections N.bundle) (pointEvaluations N.atlas)) (hm : e.m = 0)
    (hc : c.IsComplexFraming (pathOperator ξ π L B fun _ => 1) (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections N.bundle) (orientingSections N.bundle)
      (pointEvaluations N.atlas))
    (hc' : c'.IsComplexFraming
      (fun u t => restrictToCharts (cylinderOperator N.metric ξ.toFun B u t))
      (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t)) (orientingSections N.bundle)
      (orientingSections N.bundle) (pointEvaluations N.atlas)) {σ : ℤ} :
    CarriesWithSign N.bundle (pathOperator ξ π L) B e b c b' σ ↔ CarriesWithSign N.bundle
      (fun B s => dolbeaultHomotopy ξ π L B s fun _ => 1) B e f c' f' σ := by
  obtain ⟨_, h1⟩ := A
  obtain ⟨_, h2⟩ := A'
  subst hA hA'
  have ha := BifoldSlice.isTrajectory_read hS hα hβ hB
  refine (BifoldSlice.exists_isFamily_dolbeaultPath ξ hS ha).elim fun k h => h.elim fun K h => ?_
  have hO (T r : ℝ) (u : PairPaths N.atlas) := BifoldSlice.dolbeaultPath_translate ξ π L
    (BifoldSlice.read α) (BifoldSlice.read β) (fun t => BifoldSlice.read (B t)) T r u
  simp only [BifoldSlice.form_add_ofForm_read (hB.1 _)] at hO
  rw [← operator_eq ξ hS hB.1] at he hc
  rw [← dolbeaultPath_bot ξ (π := π) (L := L) hB.1 (BifoldSlice.read α) (BifoldSlice.read β)] at hc'
  have h3 := SlowOperators.transportSign_iff_dolbeault (N := N.datum S)
    (𝒮 := BifoldSlice.slowOperators ξ hS) (τ := σ)
    (O := fun T r => dolbeaultHomotopy ξ π L (fun t => B (slideTime T r t))
      (fun t => Real.smoothTransition (-slideTime (-T) r t)) fun _ => 1)
    hr (A := ⟨_, h1⟩) (B := ⟨_, h2⟩) ha h.1.isPathOperator hO hb hb' qb qb' qf qf' he hm hc hc'
  simp only [operator_eq ξ hS fun t => hB.1 (slideTime _ _ t)] at h3
  exact h3

end Slice

namespace TwistedFloerData

variable {X : TwistedLink} [Nonempty X.Y] {φ : AddSubgroup (signClasses X.Y)}
  {a : TwistedFloerData X φ} {f f' : Border (PairPaths a.atlas) (PairPaths a.atlas)}

/-- Framings which match have the same coherent signs. -/
private theorem Matches.agreeAt {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
    {c : MarkedConnection a.atlas univ X.curve} {S : SliceTerm (a.bundleSlice hA c).quaternions}
    (hS : IsTerm S) (hr : S.IsRegular) {A : {B // S.IsCritical B}} {p : a.OrientedPoint}
    (hp : p.point = ofCritical (a := a.webData) hS A) (h : Matches f p) :
    (BifoldSlice.slowOperators a.field hS).AgreeAt A p.framing f := fun _ hd =>
  h.eventually_exists_hasWeightedSign hS hp (SliceTerm.limitTerm_zero A.2.1) hd hr

variable {p q : a.OrientedPoint} (hβ : p.connection.bundle.IsConnection q.connection.form)
  (hq : q.connection = ⟨p.connection.bundle, q.connection.form, hβ, p.connection.spin,
    p.connection.isMarking⟩) {B : ℝ → FrameOneForm a.atlas}
  (hB : IsFlowLine a.metric a.perturbation p.connection.spin p.connection.form q.connection.form B)
include hβ hq hB

/-- Along a trajectory `B` the complex linear part of the linearised operator has complex framings,
and so has `∂̄_B + ∂̄_B*`. -/
theorem exists_isComplexFraming_pathOperator :
    (∃ c : Border (PairPaths a.atlas) (PairPaths a.atlas), c.IsComplexFraming
      (pathOperator a.field a.perturbation p.connection.spin B fun _ => 1)
      (fun u t => a.field.pairI (u t)) (fun u t => a.field.pairI (u t))
      (orientingSections p.connection.bundle) (orientingSections p.connection.bundle)
      (pointEvaluations a.atlas)) ∧
    ∃ c : Border (PairPaths a.atlas) (PairPaths a.atlas), c.IsComplexFraming
      (fun u t => restrictToCharts (cylinderOperator a.metric a.field.toFun B u t))
      (fun u t => a.field.pairI (u t)) (fun u t => a.field.pairI (u t))
      (orientingSections p.connection.bundle) (orientingSections p.connection.bundle)
      (pointEvaluations a.atlas) := by
  obtain ⟨S, hS, -, -, hr, -⟩ := a.exists_isTerm a.isConvex p.connection
  obtain ⟨A, -, hA'⟩ := exists_eq_ofCritical hS (x := p.point) p.connection.isConnection rfl
  obtain ⟨C, -, hC'⟩ := exists_eq_ofCritical hS (x := q.point) hβ hq
  exact Excision.exists_isComplexFraming (N := a.bundleSlice a.isConvex p.connection) a.field hS
    p.connection.isConnection hβ hB hA' hC'

/-- **The complex orientations agree.**  Let `B` be a trajectory from `p` to `q`.  Let `c` and `c'`
be complex framings of the complex linear part of the linearised operator along `B`, which is
`FarTopology.Excision.pathOperator` with `s = 1`, and of `∂̄_B + ∂̄_B*`.  They give each framing `e`
of the linearised operator the same sign, if `f` and `f'` stand for the orientations of `p` and
`q`. -/
theorem carriesWithSign_pathOperator_iff (hf : Matches f p) (hf' : Matches f' q)
    {e c c' : Border (PairPaths a.atlas) (PairPaths a.atlas)}
    (he : e.IsFraming (pathOperator a.field a.perturbation p.connection.spin B fun _ => 0)
      (orientingSections p.connection.bundle) (orientingSections p.connection.bundle)
      (pointEvaluations a.atlas)) (hm : e.m = 0)
    (hc : c.IsComplexFraming (pathOperator a.field a.perturbation p.connection.spin B fun _ => 1)
      (fun u t => a.field.pairI (u t)) (fun u t => a.field.pairI (u t))
      (orientingSections p.connection.bundle) (orientingSections p.connection.bundle)
      (pointEvaluations a.atlas))
    (hc' : c'.IsComplexFraming
      (fun u t => restrictToCharts (cylinderOperator a.metric a.field.toFun B u t))
      (fun u t => a.field.pairI (u t)) (fun u t => a.field.pairI (u t))
      (orientingSections p.connection.bundle) (orientingSections p.connection.bundle)
      (pointEvaluations a.atlas)) {σ : ℤ} :
    CarriesWithSign p.connection.bundle (pathOperator a.field a.perturbation p.connection.spin) B
        e p.framing c q.framing σ ↔
      CarriesWithSign p.connection.bundle (fun B s => dolbeaultHomotopy a.field a.perturbation
        p.connection.spin B s fun _ => 1) B e f c' f' σ := by
  obtain ⟨S, hS, -, -, hr, -⟩ := a.exists_isTerm a.isConvex p.connection
  obtain ⟨A, hA, hA'⟩ := exists_eq_ofCritical hS (x := p.point) p.connection.isConnection rfl
  obtain ⟨C, hC, hC'⟩ := exists_eq_ofCritical hS (x := q.point) hβ hq
  exact carriesWithSign_iff (N := a.bundleSlice a.isConvex p.connection) a.field hS
    p.connection.isConnection hβ hB hA' hC' hr (hf.agreeAt hS hr hA)
      (hf'.agreeAt hS hr hC) p.isFraming.2.1 q.isFraming.2.1 hf.1.2.1 hf'.1.2.1 he hm hc hc'

/-- **The signs of trajectories are those of the source.**  Let `q` be a connection on the marked
bundle of `p`, and let the framings `f` and `f'` stand for the orientations of `p` and `q`.  Each
orientation has such a framing: `FarTopology.Excision.TwistedFloerData.exists_matches`.  Then every
trajectory from `p` to `q` has the same sign by `∂̄ + ∂̄*` as by the complex linear part of the
linearised operator. -/
theorem isTrajectorySign_iff_isDolbeaultSign (hf : Matches f p) (hf' : Matches f' q) {σ : ℤ} :
    IsTrajectorySign p q B σ ↔ IsDolbeaultSign p f f' B σ := by
  have h1 := exists_isComplexFraming_pathOperator hβ hq hB
  have h2 {e c c'} (he) (hm) (hc) (hc') := carriesWithSign_pathOperator_iff (e := e) (c := c)
    (c' := c') hβ hq hB hf hf' he hm hc hc' (σ := σ)
  unfold IsDolbeaultSign
  simp only [dolbeaultHomotopy_eq, dolbeaultHomotopy_one]
  exact ⟨fun ⟨e, _, he, hc, h⟩ => h1.2.elim fun c' hc' =>
      ⟨e, c', he, hc', (h2 he.2.2.1 he.1 hc hc').1 h⟩,
    fun ⟨e, _, he, hc', h⟩ => h1.1.elim fun c hc =>
      ⟨e, c, he, hc, (h2 he.2.2.1 he.1 hc hc').2 h⟩⟩

end TwistedFloerData

end FarTopology.Excision
