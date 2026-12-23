/-
Bifold connections as bundles with connection over the regular part.
-/
import Canon.Lemmas.GaugeAnalysis.WebRegularChart
import Canon.Lemmas.InstantonFloer.OrbifoldConnection.FrameChange
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange
import Canon.Lemmas.FurtherTheorems.DottedFoams.RegularPart

/-!
# Bifold connections

A bifold connection is an oriented Euclidean bundle of rank three with an `SO(3)` connection on the
regular part of a bifold, whose pull-backs by the charts extend smoothly to the domains, so that the
stabilisers of order two act non-trivially on the fibres.  Here these are defined, and what it means
that a bifold bundle `InstantonWeb.BifoldBundle` and a connection on it are the changes of frames
and the components of such a bundle.

## Main definitions

* `InstantonWeb.SO3Connection.IsBifoldConnection`: bifold connections.
* `InstantonWeb.SO3Connection.IsFramed`: frames with given changes of frames and components.
-/

open scoped Manifold ContDiff Topology
open Bundle Set TopologicalSpace

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

namespace BifoldAtlas

variable (A : BifoldAtlas n I M S) (i : A.Index)

/-- The bifold without its singular set. -/
def regularPart : Opens M :=
  ⟨Sᶜ, compl_eq_univ_sdiff S ▸ FurtherTheorems.DottedFoams.isOpen_sdiff_singular A isOpen_univ⟩

/-- The domain of a chart as an open set. -/
def chartDomain : Opens (Coord n) := ⟨A.domain i, A.isOpen_domain i⟩

/-- The free points of the domain of a chart. -/
def freePart : Opens (Coord n) :=
  ⟨{x | A.IsRegularPoint i x}, GaugeAnalysis.isOpen_isRegularPoint A i⟩

/-- The free points lie in the domain. -/
def freeInclusion (x : A.freePart i) : A.chartDomain i := ⟨x, x.2.1⟩

/-- The chart at its free points. -/
def regularChart (x : A.freePart i) : A.regularPart :=
  ⟨A.chart i x, (GaugeAnalysis.isRegularPoint_iff x.2.1).1 x.2⟩

variable {i} {s : Fin n → ℤˣ} (hs : s ∈ signGroup (A.axes i))

/-- The action of the local group of a chart on its domain. -/
def domainTurn (x : A.chartDomain i) : A.chartDomain i := ⟨signAct s x, A.stable_domain i s hs x.2⟩

/-- The action of the local group of a chart on the free points. -/
def freeTurn (x : A.freePart i) : A.freePart i :=
  ⟨signAct s x, GaugeAnalysis.isRegularPoint_of_chart_eq x.2 (A.stable_domain i s hs x.2.1)
    ((A.chart_eq_iff i _ x.2.1 _ (A.stable_domain i s hs x.2.1)).2 ⟨s, hs, rfl⟩)⟩

end BifoldAtlas

namespace SO3Connection

variable [IsManifold I ∞ M] {A : BifoldAtlas n I M S} (V : SO3Connection I A.regularPart)

/-- The pull-back of `V` by the chart `i` extends to the bundle `W` with connection over the domain
of the chart: through the isometries `Θ` the pull-back is the restriction of `W`. -/
def IsExtension {i : A.Index} (W : SO3Connection 𝓘(ℝ, Coord n) (A.chartDomain i))
    (Θ : ∀ x, W.Fibre (A.freeInclusion i x) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x)) : Prop :=
  ∃ (X : SO3Connection 𝓘(ℝ, Coord n) (A.freePart i))
    (Ψ : ∀ x, X.Fibre x ≃ₗᵢ[ℝ] W.Fibre (A.freeInclusion i x)),
    X.IsPullback W (A.freeInclusion i) Ψ ∧
      X.IsPullback V (A.regularChart i) fun x => (Ψ x).trans (Θ x)

/-- The maps `T` are the action of the element `s` of the local group on the extension `W`: they are
continuous, and at the free points, where the fibres of `W` at a point and at its image are the same
fibre of `V`, they are the identity. -/
structure IsAction {i : A.Index} {W : SO3Connection 𝓘(ℝ, Coord n) (A.chartDomain i)}
    (Θ : ∀ x, W.Fibre (A.freeInclusion i x) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x))
    {s : Fin n → ℤˣ} (hs : s ∈ signGroup (A.axes i))
    (T : ∀ x, W.Fibre x → W.Fibre (A.domainTurn hs x)) : Prop where
  /-- The action is continuous. -/
  continuous : Continuous fun z : TotalSpace (EuclideanSpace ℝ (Fin 3)) W.Fibre =>
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.domainTurn hs z.proj) (T z.proj z.2)
  /-- At the free points it does not move the vectors of `V`. -/
  apply_eq : ∀ (x : A.freePart i) w,
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.regularChart i (A.freeTurn hs x))
      (Θ (A.freeTurn hs x) (T (A.freeInclusion i x) w)) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.regularChart i x) (Θ x w)

/-- A bundle with connection on the regular part is a bifold connection: its pull-back by each chart
extends to the domain of the chart, and a stabiliser of order two acts non-trivially on the fibre of
the extension. -/
def IsBifoldConnection : Prop :=
  ∀ i, ∃ (W : SO3Connection 𝓘(ℝ, Coord n) (A.chartDomain i))
    (Θ : ∀ x, W.Fibre (A.freeInclusion i x) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x)),
    V.IsExtension W Θ ∧ ∀ (x : A.chartDomain i) (s : Fin n → ℤˣ) (hs : s ∈ signGroup (A.axes i)),
      s ≠ 1 → (∀ t ∈ signGroup (A.axes i), signAct t x = x ↔ t = 1 ∨ t = s) →
        ∃ T, V.IsAction Θ hs T ∧ ∃ w : W.Fibre x,
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.domainTurn hs x) (T x w) ≠
            TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) x w

omit [IsManifold I ∞ M] in
/-- The inclusion of the free points is smooth. -/
theorem contMDiff_freeInclusion (i : A.Index) :
    ContMDiff 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (A.freeInclusion i) := fun _ =>
  contMDiffAt_opens (ψ := id) (fun _ => rfl) contDiffAt_id

omit [IsManifold I ∞ M] in
/-- The charts are smooth at the free points. -/
theorem contMDiff_regularChart (i : A.Index) :
    ContMDiff 𝓘(ℝ, Coord n) I ∞ (A.regularChart i) := fun x =>
  (ContMDiffAt.subtypeVal_comp_iff A.regularPart (A.regularChart i) x).1
    ((A.contMDiffAt_chart i x x.2.1 x.2.2).comp x (contMDiff_subtype_val x))

variable {V} {i : A.Index} {W : SO3Connection 𝓘(ℝ, Coord n) (A.chartDomain i)}
  {Θ : ∀ x, W.Fibre (A.freeInclusion i x) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x)}

/-- A frame of the extension over a chart is a frame of the bundle at the free points. -/
theorem IsExtension.isPullback (h : V.IsExtension W Θ) {B : Coord n → Fin n → End3}
    {hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B x μ) (A.chartDomain i)}
    {hs : ∀ x μ, star (B x μ) = -B x μ} {T : ∀ x, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] W.Fibre x}
    (hT : (chartProduct (A.chartDomain i) B hB hs).IsPullback W id T) :
    (chartProduct (A.freePart i) B (fun μ => (hB μ).mono fun _ hx => hx.1) hs).IsPullback V
      (A.regularChart i) fun x => (T (A.freeInclusion i x)).trans (Θ x) := by
  obtain ⟨X, Ψ, hX, hX'⟩ := h
  have hi := contMDiff_freeInclusion i
  have h1 (x : A.freePart i) : (chartProduct (A.freePart i) B
      (fun μ => (hB μ).mono fun _ hx => hx.1) hs).PullsBackAt
        (chartProduct (A.chartDomain i) B hB hs) (A.freeInclusion i)
          (fun _ => LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    pullsBackAt_chartProduct_refl (a := A.freeInclusion i) (x := x) fun _ => rfl
  have h2 (x : A.freePart i) : (chartProduct (A.freePart i) B
      (fun μ => (hB μ).mono fun _ hx => hx.1) hs).PullsBackAt W (A.freeInclusion i)
        (fun x => T (A.freeInclusion i x)) x :=
    PullsBackAt.comp (hT.pullsBackAt (A.freeInclusion i x)) (h1 x) contMDiffAt_id (hi x)
      fun _ _ => rfl
  have h3 (x : A.freePart i) : (chartProduct (A.freePart i) B
      (fun μ => (hB μ).mono fun _ hx => hx.1) hs).PullsBackAt X id
        (fun x => (T (A.freeInclusion i x)).trans (Ψ x).symm) x :=
    PullsBackAt.factor (hX.pullsBackAt x) (h2 x) (hi x) contMDiffAt_id
      fun z u => congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _) ((Ψ z).apply_symm_apply _)
  refine ⟨contMDiff_regularChart i, fun x => map_trans_eq
    (o' := W.orientation (A.freeInclusion i x)) (hT.map_orientation _) ?_, fun x =>
    PullsBackAt.comp (hX'.pullsBackAt x) (h3 x) (contMDiff_regularChart i x) contMDiffAt_id
      fun y u => congrArg (fun w => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _ (Θ y w))
        ((Ψ y).apply_symm_apply _)⟩
  rw [← hX'.map_orientation x, ← hX.map_orientation x]
  exact (map_trans_eq rfl rfl).symm

/-- The bundle `P` with the connection `B` over the free part of a chart. -/
def frameProduct {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B) (i : A.Index) :
    SO3Connection 𝓘(ℝ, Coord n) (A.freePart i) :=
  chartProduct (A.freePart i) (B i) (fun μ => (hB.1 i μ).mono fun _ hx => hx.1) (hB.2.2.1 i)

/-- In the frames `Ψ` over the charts the bundle `V` with its connection is the bundle `P` with the
connection `B`: `B` has the components of the connection in the frames, and `P` the changes of
frames. -/
structure IsFramed {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    (Ψ : ∀ i (x : A.freePart i), EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x)) :
    Prop where
  /-- In the frames the connection has the components `B`. -/
  isPullback : ∀ i, (frameProduct hB i).IsPullback V (A.regularChart i) (Ψ i)
  /-- The changes of frames are those of `P`. -/
  transition_eq : ∀ i j (x : A.freePart i) (y : A.freePart j), A.chart i x = A.chart j y →
    ∀ u, TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.regularChart j y)
      (Ψ j y (P.transition i j x y u)) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.regularChart i x) (Ψ i x u)

end SO3Connection

end InstantonWeb

end
