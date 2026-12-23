import Canon.LanglandsStatement.GlobalAutomorphicPoints
import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.LanglandsTheory.UnitLocus.CutExtension
import Canon.Lemmas.LanglandsSpectral.HK.Segal.MorphismsFromCuts

/-!
# The chains over the Hecke map with trivial modification

A chain on the curve over the operation of one acting colour has trivial modification when the
identification of its two bundles off the labels extends over them.  At every chain this is cut
out by finitely many parameters.

See more: Gaitsgory's outline for GL(2),
the unit of the spherical category; Zhu, *An introduction to affine Grassmannians and the
geometric Satake equivalence*, Theorem 1.4.3.

## Main definitions

* `LanglandsTheory.UnitLocus.endCut`: the cut with all modifications made.
* `LanglandsTheory.UnitLocus.HasTrivialModification`: its bundle agrees with that at the start.

## Main results

* `LanglandsTheory.UnitLocus.exists_finset_hasTrivialModification`: the parameters that decide it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open LanglandsStatement.HeckeActionOperad HopfAlgebra LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.UnitLocus

/-- The cut with every modification made. -/
def endCut (ρ : ModuleOperation.{u + 1}) : GlobalCut ρ :=
  ⟨{ inputs := ModuleOperation.actingInputs ρ
     punctured := ∅
     inputs_subset := subset_rfl
     mem_of_before := fun a b h _ => (ρ.hom.acting_of_before a b h).1 }, rfl⟩

/-- The operation of one acting colour. -/
abbrev actingOperation (n : ℕ) : ModuleOperation.{u + 1} :=
  ⟨heckeObject n, moduleObject (n + 1), heckeMap n⟩

/-- Under a map of the Hecke map to the identity of its colour the nodes around all labels lie
under the two cuts and the node off all labels. -/
theorem lift_colour_nodes {n : ℕ}
    (o : CrossMap (actingOperation.{u} n)
      (⟨heckeObject n, heckeObject n, 𝟙 _, ⟨0, Nat.one_pos⟩⟩ : ColourOperation.{u + 1}))
    (hpre : o.pre = 𝟙 _) (hpost : o.post = heckeMap n)
    (h : (FactorisationOperation.colour (ColourOperation.toFactorisation.obj
      (⟨heckeObject n, heckeObject n, 𝟙 _, ⟨0, Nat.one_pos⟩⟩ : ColourOperation.{u + 1}))).isHecke =
        true) :
    o.lift ((ChainPoint.startNode h).around Set.univ) =
        (GlobalCut.start (actingOperation.{u} n)).1 ∧
      o.lift ((ChainPoint.endNode h).around Set.univ) = (endCut (actingOperation.{u} n)).1 ∧
      o.lift ((ChainPoint.startNode h).offPoints Set.univ) = wholeNode _ := by
  obtain ⟨pre, post, fac, hroot⟩ := o
  dsimp only at hpre hpost
  subst hpre hpost
  let o : CrossMap (actingOperation.{u} n)
      (⟨heckeObject n, heckeObject n, 𝟙 _, ⟨0, Nat.one_pos⟩⟩ : ColourOperation.{u + 1}) :=
    ⟨𝟙 _, heckeMap n, fac, hroot⟩
  show o.lift _ = _ ∧ o.lift _ = _ ∧ o.lift _ = _
  have hlab : o.labelMap '' Set.univ = Set.univ :=
    Set.eq_univ_of_forall fun i => ⟨i, trivial, congrFun
      (Option.some_injective _ (o.act_post.symm.trans rfl)) i⟩
  have hb : ∀ a c, ¬ (actingOperation.{u} n).hom.before a c := fun a c h => h
  refine ⟨GlobalNode.ext ?_ (Set.image_empty _), GlobalNode.ext ?_ (Set.image_empty _),
    GlobalNode.ext ?_ hlab⟩
  · exact Set.eq_empty_of_forall_notMem fun a ha => ha.elim (fun h => h.2.elim fun _ h => h.1)
      fun h => h.2.elim fun c hc => hb a c hc.2
  · refine Set.ext fun a => ⟨fun ha => (o.lift _).inputs_subset ha, fun _ => Or.inl
      ⟨rfl, a, ⟨rfl, ?_⟩, rfl, ?_⟩⟩ <;>
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  · exact Set.eq_empty_of_forall_notMem fun a ha => ha.elim (fun h => h.2.elim fun _ h => h.1)
      fun h => h.2.elim fun c hc => hb a c hc.2

/-- It has a part with the colour as output whose nodes around all labels lie under the two cuts
and the node off all labels. -/
theorem exists_colourPart (n : ℕ) :
    ∃ (τ : ColourOperation.{u + 1}) (o : CrossMap (actingOperation.{u} n) τ)
      (h : (FactorisationOperation.colour
        (ColourOperation.toFactorisation.obj τ)).isHecke = true),
      o.lift ((ChainPoint.startNode h).around Set.univ) =
          (GlobalCut.start (actingOperation.{u} n)).1 ∧
        o.lift ((ChainPoint.endNode h).around Set.univ) = (endCut (actingOperation.{u} n)).1 ∧
        o.lift ((ChainPoint.startNode h).offPoints Set.univ) = wholeNode _ := by
  let τ : ColourOperation.{u + 1} := ⟨heckeObject n, heckeObject n, 𝟙 _, ⟨0, Nat.one_pos⟩⟩
  let o : CrossMap (actingOperation.{u} n) τ :=
    { pre := 𝟙 _
      post := heckeMap n
      fac := by
        change 𝟙 (heckeObject.{u + 1} n) ≫ 𝟙 (heckeObject n) ≫ heckeMap n = heckeMap n
        rw [Category.id_comp, Category.id_comp]
      map_root := rfl }
  exact ⟨τ, o, rfl, lift_colour_nodes o rfl rfl rfl⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The modification of a chain is trivial: the identification of its last bundle with the first
off all labels extends over the curve. -/
def HasTrivialModification [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (A : GlobalChain.{u, u + 1} X G) : Prop :=
  CutsAgree A (le_wholeNode (GlobalCut.start A.operation).1) (le_wholeNode (endCut A.operation).1)
    (endCut A.operation).2

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H]

/-- **Trivial modification is cut out by finitely many parameters.** -/
theorem exists_finset_hasTrivialModification {n : ℕ}
    (A : GlobalChain.{u, u + 1} X (hopfGroup k H)) (hA : A.operation = actingOperation n) :
    ∃ T : Finset A.algebra, ∀ (A' : GlobalChain.{u, u + 1} X (hopfGroup k H)) (g : A ⟶ A')
      (hA' : A'.operation = actingOperation n),
      GlobalChain.Hom.operation g = eqToHom (hA.trans hA'.symm) →
        (HasTrivialModification A' ↔ ∀ r ∈ T, (GlobalChain.Hom.map g).hom r = 0) := by
  obtain ⟨τ, o, h, h₀, h₁, h₂⟩ := exists_colourPart.{u} n
  have key : ∀ {ρ : ModuleOperation.{u + 1}} (e : ρ = actingOperation n),
      (o.precomp (eqToHom e)).lift ((ChainPoint.startNode h).around Set.univ) =
          (GlobalCut.start ρ).1 ∧
        (o.precomp (eqToHom e)).lift ((ChainPoint.endNode h).around Set.univ) = (endCut ρ).1 ∧
        (o.precomp (eqToHom e)).lift ((ChainPoint.startNode h).offPoints Set.univ) =
          wholeNode ρ := fun e => by
    subst e
    simp only [eqToHom_refl, CrossMap.lift_precomp, GlobalNode.lift_id]
    exact ⟨h₀, h₁, h₂⟩
  obtain ⟨T, hT⟩ := exists_finset_cutsAgree A (o.precomp (eqToHom hA))
    (m₀ := (ChainPoint.startNode h).around Set.univ)
    (m₁ := (ChainPoint.endNode h).around Set.univ)
    (e := (ChainPoint.startNode h).offPoints Set.univ) rfl rfl rfl rfl rfl rfl
    Set.univ_nonempty (ChainNode.around_le_offPoints _ _)
    (ChainNode.AgreesOff.around_le fun _ _ _ _ _ => trivial)
  refine ⟨T, fun A' g hA' hg => ?_⟩
  obtain ⟨e₀, e₁, e₂⟩ := key hA'
  refine hT A' g (o.precomp (eqToHom hA')) ?_ (le_wholeNode _) (le_wholeNode _) (endCut _).2
    e₀.symm e₁.symm e₂.symm
  rw [hg]
  show CategoryStruct.comp (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) _
      (CategoryStruct.comp (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) _ o) = _
  rw [← Category.assoc]
  exact congrArg (CategoryStruct.comp (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) · o)
    (eqToHom_trans (C := ModuleOperation.{u + 1}) (hA.trans hA'.symm) hA')

end LanglandsTheory.UnitLocus

end
