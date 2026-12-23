/-
Irreducible connections and the gauge transformations fixing a connection.
-/
import Canon.Gauge.Irreducible
import Canon.Lemmas.Gauge.ParallelStabilizer

/-!
# Irreducible connections and the stabiliser

In a complete algebra the locally constant gauge transformations with central values fix every
connection, so that a connection is irreducible as soon as every gauge transformation fixing it
is locally constant with central values.  On a connected manifold the locally constant maps are
the constants, and a connection is irreducible exactly when the gauge transformations fixing it
are the constant maps with a central value.  For `SU(2)`, a connection is irreducible exactly
when the gauge transformations fixing it have their values in the centre `{1, -1}`, and exactly
when its cohomology of degree zero vanishes, on a connected manifold or not.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- In a complete algebra, a connection is irreducible exactly when every gauge transformation
fixing it is locally constant with central values: such maps fix every connection. -/
theorem Connection.isIrreducible_iff [CompleteSpace 𝔸] (A : Connection I M G) :
    A.IsIrreducible ↔ ∀ g : GaugeTransformation I M G, g.Carries A A →
      IsLocallyConstant g.toFun ∧ ∀ x : M, ∀ h ∈ G, g x * h = h * g x :=
  ⟨fun hA g => (hA g).mp, fun hA g =>
    ⟨hA g, fun ⟨hloc, hc⟩ => g.carries_self_of_isLocallyConstant A hloc hc⟩⟩

/-- On a connected manifold, a connection is irreducible exactly when the gauge transformations
fixing it are the constant maps with a value in the centre of `G`. -/
theorem Connection.isIrreducible_iff_exists_const [PreconnectedSpace M] (A : Connection I M G) :
    A.IsIrreducible ↔ ∀ g : GaugeTransformation I M G, g.Carries A A ↔
      ∃ c ∈ G, (∀ h ∈ G, c * h = h * c) ∧ ∀ x : M, g x = c :=
  forall_congr' fun g => by rw [g.isLocallyConstant_and_central_iff]

/-- On a connected manifold, in a complete algebra, a connection is irreducible exactly when every
gauge transformation fixing it is a constant map with a central value. -/
theorem Connection.isIrreducible_iff_forall_exists_const [CompleteSpace 𝔸] [PreconnectedSpace M]
    (A : Connection I M G) :
    A.IsIrreducible ↔ ∀ g : GaugeTransformation I M G, g.Carries A A →
      ∃ c ∈ G, (∀ h ∈ G, c * h = h * c) ∧ ∀ x : M, g x = c := by
  rw [Connection.isIrreducible_iff]
  exact forall₂_congr fun g _ => g.isLocallyConstant_and_central_iff

/-- An `SU(2)`-connection is irreducible exactly when every gauge transformation fixing it has its
values in the centre of `SU(2)`: a gauge transformation with values in the centre `{1, -1}` is
locally constant. -/
theorem Connection.isIrreducible_su2_iff_forall_commute
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    A.IsIrreducible ↔
      ∀ g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ), g.Carries A A →
        ∀ x : M, ∀ h ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, g x * h = h * g x := by
  rw [Connection.isIrreducible_iff]
  refine forall₂_congr fun g _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact isLocallyConstant_of_eq_one_or_neg_one g.smooth'.continuous fun x =>
    (forall_commute_specialUnitaryGroup_iff (g.mem' x)).mp (h x)

/-- An `SU(2)`-connection `A` is irreducible exactly when the cohomology of degree zero of `A`
vanishes.  The manifold need not be connected. -/
theorem Connection.isIrreducible_su2_iff_subsingleton
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    A.IsIrreducible ↔ Subsingleton (A.twistedCohomology 0) :=
  (Connection.isIrreducible_su2_iff_forall_commute A).trans
    (GaugeTransformation.forall_carries_self_central_iff_subsingleton A)

end Gauge
