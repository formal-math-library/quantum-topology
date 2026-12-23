/-
Any two vertices of a based manifold are joined by moves.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.CarriedClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.CanonicalSystem.Proofs.AllLinked
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Perturbation
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.Naturality.ContinuationEdge

/-!
# Moves between any two vertices

Any two vertices have a naturality map of their Floer complexes, and the move of each of its parts
has an isomorphism of Floer groups.  So some sequence of moves leads from one vertex to the other.
If the second diagram has one generator, it carries all classes to classes on this generator.

## Main results

* `FurtherProofs.ContactClass.exists_isMovesMap`: any two vertices are joined by moves.
* `FurtherProofs.ContactClass.carriesClasses_of_forall_eq`: vertices with one generator.
-/

open FloerAnalysis HeegaardFloer FurtherProofs.FloerNaturality StatementNotions
open scoped Manifold Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {f : Flavour} {n n' : FloerVertex X f s}

/-- Moves can be made backwards. -/
theorem IsMovesMap.symm {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : IsMovesMap n n' m) :
    IsMovesMap n' n m.symm := by
  induction hm with
  | refl => exact .refl
  | tail _ he ih => exact (IsMovesMap.tail .refl (.symm _ he)).trans ih

/-- A homotopy equivalence of Floer complexes induces an isomorphism of Floer groups. -/
private theorem exists_equiv_inducesOnHomology {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : HasHomotopyInverse n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ) :
    ∃ e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup, InducesOnHomology φ e.toLinearMap := by
  obtain ⟨ψ, h, h', h₁, h₂⟩ := h
  obtain ⟨m, hm⟩ := exists_inducesOnHomology h.2 h.1
  obtain ⟨m', hm'⟩ := exists_inducesOnHomology h'.2 h'.1
  exact ⟨.ofLinearMap m m' ((inducesOnHomology_of_areHomotopic (hm.comp hm') h₂).unique .id)
    ((inducesOnHomology_of_areHomotopic (hm'.comp hm) h₁).unique .id), hm⟩

/-- Vertices with a naturality map are joined by moves. -/
theorem exists_isMovesMap_of_isNaturalityMap {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsNaturalityMap n n' φ) : ∃ m, IsMovesMap n n' m := by
  have key : ∀ {n n' : FloerVertex X f s} {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup},
      IsStepMap n n' m → Function.Bijective m → ∃ m, IsMovesMap n n' m := fun {n n' m} h hb =>
    ⟨_, .tail .refl (e := .ofBijective m hb) h⟩
  induction h with
  | refl n => exact ⟨_, .refl⟩
  | lower σ =>
    obtain ⟨φ, hφ, h⟩ := exists_isLowerChainMap σ
    obtain ⟨e, he⟩ := exists_equiv_inducesOnHomology h
    exact key (.lower σ _ (isMap_of_isLowerChainMap hφ he)) e.bijective
  | upper σ =>
    obtain ⟨φ, hφ, h⟩ := exists_isUpperChainMap σ
    obtain ⟨e, he⟩ := exists_equiv_inducesOnHomology h
    exact key (.upper σ _ (isMap_of_isUpperChainMap hφ he)) e.bijective
  | stabilisation K hs hK ε J' stretched long φ hφ =>
    obtain ⟨e, he⟩ := exists_equiv_inducesOnHomology
      (exists_isHomotopyInverse_of_isStabilisationChainMap long hφ)
    obtain ⟨hε, h, _, _, _, rfl, _, T, L, hL, hreg, hhom⟩ := hφ
    obtain ⟨c, hc, hb⟩ := exists_bijective_continuationChainMap long hL hreg
    have hA := (AreEquivariantlyHomotopic.of_comp_left ⟨hc.2.1, hc.1⟩ hb hhom.2.1.homotopic).1
    obtain ⟨σ, hσ⟩ := exists_inducesOnHomology hA.2 hA.1
    exact key (.stabilisation K hs hK ε J' stretched long _ ⟨σ, c,
      ⟨stretched.1, hε, h, by assumption, hσ⟩, ⟨T, L, hL, hreg, hc⟩,
        (inducesOnHomology_of_areHomotopic he hhom).unique (hc.comp hσ)⟩) e.bijective
  | diffeomorphism d hd h hh =>
    obtain ⟨m, hm, hb⟩ :=
      exists_isTautologicalMap (FurtherTheory.Naturality.pushesForward_self hd s) ⟨h, hh⟩
    exact key (.diffeomorphism d hd m hm) hb
  | @continuation n J hJ =>
    obtain ⟨m, hm, hb⟩ := FloerTheory.ContinuationEdge.exists_bijective_of_mem_genericPaths'
      n.isAdmissible n.mem_generic hJ
    exact key (.continuation (hJ := hJ) m hm) hb
  | perturbation hs =>
    obtain ⟨h, hh, m, hm, hb⟩ := exists_bijective_sameGenerators f hs
    exact key (.perturbation hs h hh m hm) hb
  | symm _ _ _ ih => exact ih.imp' _ fun _ => IsMovesMap.symm
  | trans _ _ ih ih' =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨m', hm'⟩ := ih'
    exact ⟨_, hm.trans hm'⟩

/-- **Any two vertices are joined by moves.** -/
theorem exists_isMovesMap (n n' : FloerVertex X f s) : ∃ m, IsMovesMap n n' m :=
  let ⟨_, h⟩ := exists_isNaturalityMap n n'
  exists_isMovesMap_of_isNaturalityMap h

/-- **Vertices with one generator.**  Moves carry all classes to classes on it. -/
theorem carriesClasses_of_forall_eq {T : Set n.diagram.Generator} {x : n'.diagram.Generator}
    (h : ∀ y ∈ n'.diagram.spinGenerators s, y = x) : CarriesClasses n T n' {x} := by
  obtain ⟨m, hm⟩ := exists_isMovesMap n n'
  refine ⟨m, hm, fun a _ => ?_⟩
  obtain ⟨⟨w, hw⟩, ha⟩ := Submodule.Quotient.mk_surjective _ (m a)
  exact ⟨(Module.AEval'.of (lowerLevel (ZMod 2) (n'.diagram.spinGenerators s) f.levels)).symm w, hw,
    fun p _ => h p.1 p.1.2, ha⟩

end FurtherProofs.ContactClass
