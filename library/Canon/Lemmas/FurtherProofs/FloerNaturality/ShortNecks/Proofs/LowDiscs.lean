/-
Discs of index at most zero.
-/
import Canon.FloerAnalysis.PositivityEnergy.Proofs
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.MarkedDiagram
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.PositiveLimits

/-!
# Discs of index at most zero

A path whose discs of index at most zero are constant is positive.  A disc on a marked surface is
one of the diagram itself, read with the marking.  Its domain is nowhere negative, and zero only if
the disc is constant.

## Main definitions

* `FurtherProofs.FloerNaturality.LowDisc`: a disc of index at most zero.
* `FurtherProofs.FloerNaturality.LowDisc.read`: the disc of the diagram.

## Main results

* `FurtherProofs.FloerNaturality.isPositivePath_of_lowDisc`: positive paths.
* `FurtherProofs.FloerNaturality.LowDisc.exists_domain_nonneg`: the domain.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.SymFamily HeegaardFloer
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram}

/-- A disc of index at most zero for the path `J`, from `x` to `y`. -/
structure LowDisc (J : D.target.Path D.d) (x y : D.Generator) where
  /-- The disc. -/
  disc : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
  /-- Its class. -/
  whitneyClass : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1
  mem : disc ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    x.1 y.1 whitneyClass
  /-- Its index. -/
  index : ℤ
  isMaslovIndex : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) whitneyClass index
  index_le : index ≤ 0

/-- **A path is positive** when its discs of index at most zero are constant. -/
theorem isPositivePath_of_lowDisc {S : Set D.Generator} {J : D.target.Path D.d}
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Degeneration.Cls D.lower D.upper x y) → y ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ X : LowDisc J x y, ∀ z, X.disc z = x.1) : IsPositivePath S J := by
  refine ⟨hS, fun x hx y hy φ μ hμ u hu ⟨z, z', hne⟩ => ?_⟩
  by_contra hlt
  have h1 := h x hx y hy ⟨u, φ, hu, μ, hμ, by omega⟩
  exact hne ((h1 z).trans (h1 z').symm)

namespace LowDisc

variable {c : MarkedSurface D.Surface} {J : (markedDiagram D c).target.Path (markedDiagram D c).d}
  {x y : D.Generator} (X : LowDisc J (markedGenerator D c x) (markedGenerator D c y))

/-- The disc of the diagram that a disc on a marked surface is. -/
def read : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
  ((symmetricHomeomorph (d := D.d) c.map).symm : C(_, SymmetricProductSpace D.Surface D.d)).comp
    X.disc

/-- It joins the same generators. -/
theorem isWhitneyDisk_read :
    IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 X.read := by
  obtain ⟨-, hW, -, -⟩ := id X.mem
  exact MaslovTransport.isWhitneyDisk_comp _ (D.mapsTo_push_symm c.map D.lower)
    (D.mapsTo_push_symm c.map D.upper) ((symmetricHomeomorph c.map).symm_apply_apply _)
    ((symmetricHomeomorph c.map).symm_apply_apply _) hW

/-- Its class becomes that of the disc on the marked surface. -/
theorem pushClass_read : D.pushClass c.map c.isOrientationPreservingOn x.1 y.1
    (Quot.mk _ ⟨X.read, X.isWhitneyDisk_read⟩) = X.whitneyClass := by
  obtain ⟨-, hW, hcls, -⟩ := id X.mem
  rw [← hcls]
  exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z =>
    (symmetricHomeomorph (d := D.d) c.map).apply_symm_apply _))

/-- It has the same index. -/
theorem isMaslovIndex_read : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper)
    (Quot.mk _ ⟨X.read, X.isWhitneyDisk_read⟩) X.index :=
  (D.isMaslovIndex_pushClass_iff c.map c.isOrientationPreservingOn x y _ X.index).1
    (X.pushClass_read ▸ X.isMaslovIndex)

/-- It has the same domain. -/
theorem isDomain_read {h : c.Carrier → ℤ}
    (hh : IsDomain (range ∘ (markedDiagram D c).lower) (range ∘ (markedDiagram D c).upper)
      X.whitneyClass h) : IsDomain (range ∘ D.lower) (range ∘ D.upper)
        (Quot.mk _ ⟨X.read, X.isWhitneyDisk_read⟩) (h ∘ c.map) :=
  isDomain_marked c (x := x) (y := y) (X.pushClass_read ▸ hh)

/-- **The domain** of a low disc on a marked surface is nowhere negative, and zero only if the disc
is constant. -/
theorem exists_domain_nonneg {A : AnalyticData D} (hJ : (markedData c A).IsPath J) :
    ∃ h : c.Carrier → ℤ,
      IsDomain (range ∘ (markedDiagram D c).lower) (range ∘ (markedDiagram D c).upper)
        X.whitneyClass h ∧
      (∀ q ∈ offCurves (range ∘ (markedDiagram D c).lower) (range ∘ (markedDiagram D c).upper),
        0 ≤ h q) ∧
      ((∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), h (c.map q) = 0) →
        ∀ z, X.disc z = (markedGenerator D c x).1) := by
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le_proved (markedDiagram D c)
  obtain ⟨h, hh, hh0, hconst⟩ := (hG (markedData c A) J hJ (markedGenerator D c x)
    (markedGenerator D c y) X.whitneyClass).1 X.disc X.mem
  refine ⟨h, hh, hh0, fun h0 => hconst fun q hq => ?_⟩
  obtain ⟨p, hp, rfl⟩ := (offCurves_marked (D := D) c).subset (show q ∈ offCurves _ _ from hq)
  exact h0 p hp

end LowDisc

end FurtherProofs.FloerNaturality
