/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Change
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Value

/-!
# The state sum of a plexus is the state sum of the exterior of its graph

The state sum of a plexus is that of the exterior of the thickened graph, with rows of triangles on
the sheets and the weight of the graph.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.exists_sum_eq`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum RibbonGraphB
open FurtherTheorems.GraphHQFT (Region)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.PlexusPresentation

open RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x₀ : X} {P : GGraph X x₀} (Q : PlexusPresentation P)
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}

/-- **The state sum of a plexus** is that of the exterior of its graph, with the triangles of any
rows with the marks of the plexus.  At the corners of the strips, the paths to the base point are
the given ones. -/
theorem exists_sum_eq (hΓ : ∀ c, ∃ top, P.graph.legs c top ≠ []) {η : ∀ q, Path (Q.map.1.1 q) x₀}
    (hη : ∀ v, (η ⟨Q.T.vertex v, Q.vertex_mem v⟩).Homotopic
      ((Path.refl x₀).cast (Q.map_vertex v) rfl))
    (hγ : γ.IsGFusion k) {n : G → ℕ} {I : ∀ a, Fin (n a) → C}
    (hI : ∀ a, γ.IsRepresentativeSimples k a (I a)) [Nonempty (Reps.ofFamily hγ n I hI).Label]
    (hc : PivotalCategoryB.categoryDim k (I 1) ≠ 0) [RightRigidCategory γ.GCentre]
    [PivotalCategoryB γ.GCentre] {B : BraidedGCrossed k G γ.GCentre}
    (hB : IsGCentreConstruction γ B) {U : P.graph.Leg → γ.GCentre}
    {V : Fin P.graph.arcs → γ.GCentre}
    (g : P.graph.Leg → G) (ψ : ∀ l, signed (l.tip.2 != false) (V l.tip.1) ⟶
      (B.action.F (g l)⁻¹).obj (signed (l.tip.2 != false) (U l)))
    (f : ∀ d : Fin P.graph.coupons,
      tensorObj (fun i => signed (((P.graph.legs d false).get i).2 != false) (U ⟨d, false, i⟩)) ⟶
        tensorObj fun i => signed (((P.graph.legs d true).get i).2 != true) (U ⟨d, true, i⟩))
    (x : ∀ l, Row (Q.mark l))
    (hx : ∀ η, (P.graph.region Q.map.1.1 η (rowTri x) : Region X x₀).IsRegular) :
    ∃ η' : ∀ q, Path (Q.map.1.1 q) x₀,
      (∀ (a : P.graph.Flank) (e z : Bool) (w : ↥P.graph.supportᶜ),
        (w : P.space.W) = sheet a (level e, outward z) → (η' w).Homotopic (η w)) ∧
      (P.graph.region Q.map.1.1 η' (rowTri x)).sum φ (Reps.ofFamily hγ n I hI) (fun χ s =>
        rowWeight (Grading.GCentre.forget γ) U V (crossing hB g ψ) f
          (P.graph.steps (Reps.ofFamily hγ n I hI) Q.mark (rowTri x) χ s)) =
      (PivotalCategoryB.categoryDim k (I 1))⁻¹ ^ Q.T.numVertices *
        ∑ᶠ c : Q.FaceColouring φ I, (∏ᶠ r, StateSum.sphericalTrace k (c.1 r) (𝟙 _)) *
          scalar hB g ψ f c := by
  obtain ⟨A, hA⟩ := Q.exists_stripMap x
  obtain ⟨η', hη', ⟨h⟩⟩ := A.exists_rowIsotopy x Q.exists_tip Q.map.1.1 η
  obtain ⟨S, ⟨H⟩⟩ := hA.exists_cutSystem φ hΓ (h.isRegular (hx η'))
  refine ⟨η', hη', ?_⟩
  rw [← H.value_eq (h.isRegular (hx η')) hη hγ hI hB g ψ f]
  refine (h.sum_eq (fun χ χ' s s' h₁ h₂ => ?_) (hx η') hγ hc (isWeight_rowWeight ..)
    (isWeight_rowWeight ..)).symm.trans
      (Region.sum_eq_value (h.isRegular (hx η')) hγ hc S (isWeight_rowWeight ..))
  refine congrArg (rowWeight _ U V _ f) (funext fun l => congrArg List.ofFn (funext fun i => ?_))
  exact congrArg₂ (Step.mk _) (funext fun o => funext fun j =>
    congrArg (Reps.ofFamily hγ n I hI).obj (h₁ _ j)) (funext fun o => h₂ _)

end FurtherTheory.GraphHQFT.PlexusPresentation

end
