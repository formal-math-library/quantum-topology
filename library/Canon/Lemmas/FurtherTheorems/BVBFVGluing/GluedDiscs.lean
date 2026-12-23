/-
A sphere glued from two discs, as a gluing of polarised manifolds.
-/
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.FieldTheory.BVBFV.IntervalGaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.StatementNotions.SeamAgreement.BordismGluing

/-!
# A sphere glued from two discs

The boundary of the first disc is in the `B`-representation, that of the second one in the
`A`-representation.  The constant one is a residual field of the first disc.

## Main results

* `FurtherTheorems.BVBFVGluing.exists_gluedDiscs`
-/

open scoped Manifold ContDiff
open BVBFV Manifold Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ}

/-- A closed function on a connected manifold that vanishes on a part of the boundary is zero. -/
theorem subsingleton_cohomologyA_zero (P : PolarisedManifold n) [PreconnectedSpace P.M]
    (h : P.aPart.Nonempty) : Subsingleton (P.cohomologyA 0) := by
  obtain ⟨y, hy⟩ := h
  have h0 : ∀ α : P.closedA 0, α = 0 := fun α => Subtype.ext (Subtype.ext (funext fun x => by
    ext v
    have hc := eq_of_extDeriv_eq_zero α.1.2.1 (LinearMap.mem_ker.1 α.2) x (P.incl y)
    rw [Subsingleton.elim v ![]]
    exact hc.trans (IntervalModel.apply_incl_eq_zero P α.1 hy)))
  refine ⟨fun a b => ?_⟩
  obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨β, rfl⟩ := Submodule.mkQ_surjective _ b
  rw [h0 α, h0 β]

/-- Without `A`-part the constant one is a closed form for the `A`-fields. -/
theorem exists_closedA_one {P : PolarisedManifold n} (h : P.aPart = ∅) :
    ∃ one : P.closedA 0, ∀ y, one.1.1 y ![] = 1 :=
  ⟨⟨⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ (n + 1)) x) (Fin 0)
      (1 : ℝ), isSmoothForm_constOfIsEmpty_const 1, fun _ hy => absurd hy (h ▸ notMem_empty _)⟩,
    LinearMap.mem_ker.2 (extDeriv_constOfIsEmpty_const 1)⟩, fun _ => rfl⟩

/-- Without `A`-part the constant one represents a residual field, for every gauge fixing. -/
theorem exists_repA_eq_one {P : PolarisedManifold n} (h : P.aPart = ∅) (g : GaugeFixing P) :
    ∃ a : P.cohomologyA 0, ∀ y, (g.repA 0 a).1.1 y ![] = 1 := by
  obtain ⟨one, hone⟩ := exists_closedA_one h
  refine ⟨P.classA 0 one, fun y => ?_⟩
  have h0 := (Submodule.Quotient.eq _).1 (g.classA_repA 0 (P.classA 0 one))
  rw [Submodule.mem_comap] at h0
  have h1 : (g.repA 0 (P.classA 0 one)).1.1 - one.1.1 = 0 := h0
  rw [sub_eq_zero.1 h1, hone]

/-- **Two discs are glued to a sphere.** -/
theorem exists_gluedDiscs : ∃ (P₁ P₂ P : PolarisedManifold 1) (G : BoundaryGluing P₁ P₂ P),
    P₁.aPart = ∅ ∧ P₂.aPart ⊆ range G.seam₂ ∧ Subsingleton (P₂.cohomologyA 0) ∧
      ∃ x : P₂.M, (𝓡∂ (1 + 1)).IsInteriorPoint x := by
  obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing BordismB.disc BordismB.cap
  have := BordismB.connectedSpace_cap
  refine ⟨_, _, _, ofIsGluing h, range_eq_empty_iff.2 inferInstance, Subset.rfl, ?_, ?_⟩
  · have : PreconnectedSpace (ofBordism BordismB.cap).M :=
      inferInstanceAs (PreconnectedSpace BordismB.cap.carrier)
    exact subsingleton_cohomologyA_zero _ ⟨_, (1 : Circle), rfl⟩
  · obtain ⟨x, hx⟩ := ((𝓡∂ (1 + 1)).dense_interior (M := BordismB.cap.carrier)).nonempty
    exact ⟨x, hx⟩

end FurtherTheorems.BVBFVGluing

end
