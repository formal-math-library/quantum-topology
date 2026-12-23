import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ExtensionExists
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepExistence

/-!
# Chains below a node

For a node extension with a node of the part least over the start, a bundle on the curve with a
map from the bundle of a chain over the part at that node is the bundle at the start of a chain
over the whole.  When the start comes from the part the node has no punctured label and the map
identifies the two bundles; otherwise the chain is the extension by the given bundle.

## Main results

* `LanglandsTheory.Hecke.exists_chain_over_node`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ ρ' : ModuleOperation.{u + 1}} {o : ρ ⟶ ρ'} {N : GlobalNode ρ'}

omit [IsSmoothProjectiveCurve X.hom] in
/-- The map of test schemes of an identity, on the curve. -/
theorem whiskerLeft_testHom_id (A : CommAlgCat.{u} k) :
    X ◁ testHom (𝟙 A) = 𝟙 (X ⊗ testScheme A) :=
  (congrArg (X ◁ ·) ((congrArg _ op_id).trans ((algSpec _).map_id _))).trans
    (MonoidalCategory.whiskerLeft_id _ _)

/-- The bundle to glue at a cut, with the least node of the part over the start. -/
def startData (hN : IsLeastOverStart o N) {b : (curveFibre X (hopfGroup k H) ρ').obj}
    {S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme b.1.algebra)}
    (s : MapOver (domainι b.1.points (nodeAt b N)) (b.1.torsor (nodeAt b N)) S)
    (hA : IsNodeExtension o) (c : GlobalCut ρ)
    (hc : ∀ m : GlobalNode b.1.operation,
      m.lift (o ≫ eqToHom (operation_eq b).symm) ≠ c.1) :
    OutsideData (o ≫ eqToHom (operation_eq b).symm) c
      (⟨b.1.algebra, S⟩ : BunPoint X (hopfGroup k H)) :=
  have e : c = GlobalCut.start ρ := by
    rcases hA.exists_cut_lift_or_start c with ⟨c', rfl⟩ | ⟨h, -⟩
    · refine absurd ?_ (hc (c'.1.lift (eqToHom (operation_eq b))))
      rw [← GlobalNode.lift_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl
    · exact h
  { node := nodeAt b N
    le_lift := by
      rw [e, nodeAt, ← GlobalNode.lift_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
      exact hN.start_le
    le_of_le := fun m hm => by
      have hm' : (GlobalCut.start ρ).1 ≤ (m.lift (eqToHom (operation_eq b).symm)).lift o := by
        rw [← GlobalNode.lift_comp, ← e]
        exact hm
      refine (GlobalNode.lift_monotone (eqToHom (operation_eq b))
        (hN.le_of_start_le _ hm')).trans_eq ?_
      rw [← GlobalNode.lift_comp, eqToHom_trans, eqToHom_refl, GlobalNode.lift_id]
    map := 𝟙 _
    toBun := s.compOver (MapOver.idMap S (f := 𝟙 _) rfl)
      (congrArg (domainι b.1.points (nodeAt b N) ≫ ·) (whiskerLeft_testHom_id _).symm) }

variable [IsAlgClosed k]

/-- **A bundle with a map from a chain over the part at the node is the bundle at the start of a
chain over the whole.** -/
theorem exists_chain_over_node (hA : IsNodeExtension o) (hN : IsLeastOverStart o N)
    (b : (curveFibre X (hopfGroup k H) ρ').obj)
    (S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme b.1.algebra))
    (s : MapOver (domainι b.1.points (nodeAt b N)) (b.1.torsor (nodeAt b N)) S) :
    ∃ (a : (curveFibre X (hopfGroup k H) ρ).obj) (ha : a.1.algebra = b.1.algebra)
      (f : GlobalChain.Hom a.1 b.1)
      (hf : f.operation = eqToHom (operation_eq a) ≫ o ≫ eqToHom (operation_eq b).symm)
      (μ : MapOver (X ◁ testHom (eqToHom ha.symm))
        (a.1.cutBundle (cutAt a (GlobalCut.start ρ)).1 (cutAt a (GlobalCut.start ρ)).2).torsor S),
      f.map = eqToHom ha ∧
        (sourceMap f (cutAt a (GlobalCut.start ρ)) (nodeAt b N)
          (wholeStart_le_lift f hf hN.start_le)).hom ≫ μ.hom = s.hom := by
  have hb : IsNodeExtension (o ≫ eqToHom (operation_eq b).symm) := by
    simpa using hA.conj rfl (operation_eq b).symm
  let a : (curveFibre X (hopfGroup k H) ρ).obj :=
    ⟨extensionChain hb (fun _ _ => (⟨b.1.algebra, S⟩ : BunPoint X (hopfGroup k H)))
      (startData hN s hA), rfl⟩
  let f : GlobalChain.Hom a.1 b.1 :=
    extensionHom hb (fun _ _ => (⟨b.1.algebra, S⟩ : BunPoint X (hopfGroup k H)))
      (startData hN s hA)
  have hf : f.operation = eqToHom (operation_eq a) ≫ o ≫ eqToHom (operation_eq b).symm :=
    (Category.id_comp _).symm
  have hle := wholeStart_le_lift f hf hN.start_le
  by_cases him : ∃ m : GlobalNode b.1.operation,
      m.lift (o ≫ eqToHom (operation_eq b).symm) = (cutAt a (GlobalCut.start ρ)).1
  · obtain ⟨m, hm⟩ := him
    have hm₀ : m.punctured = ∅ :=
      Set.image_eq_empty.1 ((congrArg GlobalNode.punctured hm).trans
        (cutAt a (GlobalCut.start ρ)).2)
    have hNm : nodeAt b N ≤ m := by
      have h₁ : (GlobalCut.start ρ).1 ≤ (m.lift (eqToHom (operation_eq b).symm)).lift o := by
        rw [← GlobalNode.lift_comp, hm]
        exact (GlobalNode.lift_id (GlobalCut.start ρ).1).ge
      refine (GlobalNode.lift_monotone (eqToHom (operation_eq b))
        (hN.le_of_start_le _ h₁)).trans_eq ?_
      rw [← GlobalNode.lift_comp, eqToHom_trans, eqToHom_refl, GlobalNode.lift_id]
    have hN₀ : (nodeAt b N).punctured = ∅ := Set.subset_empty_iff.1 (hm₀ ▸ hNm.1)
    have : IsIso (sourceBase f (cutAt a (GlobalCut.start ρ)) (nodeAt b N)) := by
      have := GlobalNode.isIso_ι b.1.points hN₀
      exact (show IsIso (domainι b.1.points (nodeAt b N) ≫ X ◁ testHom (𝟙 b.1.algebra)) by
        rw [whiskerLeft_testHom_id, Category.comp_id]; infer_instance)
    refine ⟨a, rfl, f, hf, (invOver (sourceMap f _ (nodeAt b N) hle)).compOver s ?_, rfl, ?_⟩
    · rw [IsIso.inv_comp_eq]
      change domainι b.1.points (nodeAt b N) =
        (domainι b.1.points (nodeAt b N) ≫ X ◁ testHom (𝟙 b.1.algebra)) ≫
          X ◁ testHom (𝟙 b.1.algebra)
      rw [whiskerLeft_testHom_id, Category.comp_id, Category.comp_id]
    · rw [compOver_hom, ← Category.assoc, hom_comp_invOver, Category.id_comp]
  · rw [not_exists] at him
    obtain ⟨⟨φ, t⟩, hφ, ht⟩ := exists_outside_bunHom hb
      (fun _ _ => (⟨b.1.algebra, S⟩ : BunPoint X (hopfGroup k H))) (startData hN s hA)
      (cutAt a (GlobalCut.start ρ)) him
    have hφ' : φ = 𝟙 b.1.algebra := hφ
    subst hφ'
    exact ⟨a, rfl, f, hf, t, rfl, ht.trans (Category.comp_id _)⟩

end LanglandsTheory.Hecke

end
