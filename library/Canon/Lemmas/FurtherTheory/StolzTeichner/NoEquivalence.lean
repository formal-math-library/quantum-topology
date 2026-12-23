import Canon.Lemmas.FurtherTheory.StolzTeichner.DualLines
import Canon.Lemmas.FurtherTheory.StolzTeichner.LabelCircle
import Canon.Lemmas.FurtherTheory.StolzTeichner.LabelTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.PartTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.PfaffianTorus
import Canon.Lemmas.FurtherTheory.StolzTeichner.PointCircle

/-!
# Field theories that are no equivalences

The theory that evaluates functions on labellings does not determine them.  The theory that is zero
on nonempty collars and bordisms does not give all maps.

## Main results

* `FurtherTheory.not_isEquivalence_labelTheory`, `FurtherTheory.not_isEquivalence_partTheory`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf SuperCylinder Bordism.Over

theorem exists_evalLabel_eq_zero {S : CSManifold.{0}} [Nonempty S.space] {Y₀ Y₁ : Collar S}
    {B : Bordism Y₀ Y₁} (h : ∀ s, ∃ x : B.core, B.surface.proj x = s) {F : Type} [Finite F]
    {i j : F} (hij : i ≠ j) : ∃ x ≠ 0, (B.evalLabel i).app ⊤ x = (0 : S.functions ⊤) := by
  refine ⟨FiniteCovering.delta (B.constLabels j ⊤), fun h₀ => ?_,
    (B.evalLabel_delta i h j).trans (truthValue_of_not hij)⟩
  have := nontrivial_functions (S := S) (U := ⊤) (x := Classical.arbitrary _) trivial
  refine zero_ne_one (α := S.functions ⊤) (Eq.trans ?_
    ((B.evalLabel_delta j h j).trans (truthValue_of rfl)))
  rw [h₀]
  exact (map_zero _).symm

/-- The theory that evaluates functions on labellings at one of several labels is no equivalence:
it does not determine the functions. -/
theorem not_isEquivalence_labelTheory {F : Type} [Finite F] [Nontrivial F] (i : F) :
    ¬ FermionicPowers.IsEquivalence
      (labelTheory i (.const () : C^∞⟮𝓘(ℝ, Unit), Unit; 𝓘(ℝ, Unit), Unit⟯)) := by
  intro h
  obtain ⟨j, hij⟩ := exists_ne i
  have : Nonempty (superDomain 0 0 ⊤).space := ⟨⟨0, trivial⟩⟩
  obtain ⟨x, hx, h₀⟩ := exists_evalLabel_eq_zero (B := Bordism.refl pointCircle.1)
    (fun s => let ⟨x, hx⟩ := (connectedSpace_circle ⊤ 0 s).toNonempty; ⟨x, hx⟩) hij.symm
  refine hx ((h.2 (refl pointCircle) ⊤).1 ((LinearMap.ext fun y => ?_).trans (map_zero _).symm))
  exact (congrArg (fun a => (mulBilinear _).app ⊤ a y) h₀).trans
    (zero_mul (M₀ := (superDomain 0 0 ⊤).functions ⊤) y)

/-- The theory that is zero on nonempty collars and bordisms is no equivalence: it is zero on tori,
which does not give all functions. -/
theorem not_isEquivalence_partTheory :
    ¬ FermionicPowers.IsEquivalence
      (partTheory ⊥ (.const () : C^∞⟮𝓘(ℝ, Unit), Unit; 𝓘(ℝ, Unit), Unit⟯)) := by
  intro h
  let B := SuperTorus.pointTorus contDiffOn_const SuperTorus.im_I_pos 1
  obtain ⟨L, -, hL⟩ := h.exists_inverse B inferInstance inferInstance
  have := nontrivial_functions (S := superDomain 0 0 ⊤) (U := ⊤) (x := ⟨0, trivial⟩) trivial
  have h₀ : L.app ⊤ (1 : (superDomain 0 0 ⊤).functions ⊤) = 0 :=
    (subsingleton_cutFunctions (within_bot (B := B.push (.const ())) fun s =>
      ⟨⟨((s, 0) : SuperTorus.Points ⊤), (core_closedBordism _
        (SuperTorus.isProperMap_proj _ _ _)).superset trivial⟩,
          SuperTorus.proj_apply _ _ _ _⟩) ⊤).elim _ _
  refine one_ne_zero (α := (superDomain 0 0 ⊤).functions ⊤) ?_
  refine (congrArg (fun L : Hom (.id _) _ _ => L.app ⊤ (1 : (superDomain 0 0 ⊤).functions ⊤))
    hL).symm.trans ?_
  exact (congrArg (((partTheory ⊥ _).partition B _ _).app ⊤) h₀).trans (map_zero _)

end FurtherTheory

end
