import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.ModuleRoots
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.PairChain

/-!
# Chains with roots over a composite with kept middle colours

Chains with roots over the outer part and over the inner part at the module of a composite, whose
middle Hecke colours that act are kept, come compatibly from one over the composite once they
agree over the middle: the chains are glued at the cuts and so are the roots.

## Main results

* `LanglandsTheory.SegalSquare.exists_moduleObject`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SegalSquare

/-- The nodes of such a composite in terms of those of its two parts. -/
theorem nodes_of_keepsActing {S T Z : HeckeActionOperad.{w}} {h : S ⟶ T} {g : T ⟶ Z}
    (hk : Segal.KeepsActing h g) {σP σQ σE : ModuleOperation.{w}} (hP : σP = moduleOp g)
    (hQ : σQ = moduleOp h) (hE : σE = moduleOp (𝟙 T)) {pE : σP ⟶ σE} {qE : σQ ⟶ σE}
    (hpE : pE = eqToHom hP ≫ outerToMiddle g ≫ eqToHom hE.symm)
    (hqE : qE = eqToHom hQ ≫ innerToMiddle h ≫ eqToHom hE.symm) :
    Function.Bijective (ModuleOperation.labelMap (toOuter h g ≫ eqToHom hP.symm)) ∧
      ((wholeNode σE).lift qE).punctured = Set.univ ∧
      (toOuter h g ≫ eqToHom hP.symm) ≫ pE = (toInner h g ≫ eqToHom hQ.symm) ≫ qE ∧
      ∀ (c n : GlobalNode (moduleOp (h ≫ g))) (a : Fin S.points.index.card), c.punctured = ∅ →
        a ∉ c.inputs → n.inputs = insert a c.inputs →
        n.punctured = {j | ModuleOperation.Reaches (moduleOp (h ≫ g)) a j} →
          (∃ d d' : GlobalNode σQ, d ≤ d' ∧ d.punctured = ∅ ∧
            d.lift (toInner h g ≫ eqToHom hQ.symm) = c ∧
            d'.lift (toInner h g ≫ eqToHom hQ.symm) = n) ∨
          ∃ p p' : GlobalNode σP, p ≤ p' ∧ p.punctured = ∅ ∧
            p.lift (toOuter h g ≫ eqToHom hP.symm) = c ∧
            p'.lift (toOuter h g ≫ eqToHom hP.symm) = n := by
  subst hP hQ hE
  obtain rfl : pE = outerToMiddle g := by simpa using hpE
  obtain rfl : qE = innerToMiddle h := by simpa using hqE
  simp only [eqToHom_refl, Category.comp_id]
  exact ⟨Function.bijective_id, innerToMiddle_wholeNode_punctured h, toOuter_outerToMiddle h g,
    Segal.exists_inner_or_outer_step hk⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Chains with roots over the parts of such a composite that agree over the middle come from
one over the composite.** -/
theorem exists_moduleObject {S T Z : HeckeActionOperad.{w}} (h : S ⟶ T) (g : T ⟶ Z)
    (hk : Segal.KeepsActing h g) (P Q E : RootedGlobalChain.{u, w} L) (pE : P ⟶ E) (qE : Q ⟶ E)
    [IsIso pE.chain.map] [IsIso qE.chain.map] (hP : P.chain.operation = moduleOp g)
    (hQ : Q.chain.operation = moduleOp h) (hE : E.chain.operation = moduleOp (𝟙 T))
    (hpE : pE.chain.operation = eqToHom hP ≫ outerToMiddle g ≫ eqToHom hE.symm)
    (hqE : qE.chain.operation = eqToHom hQ ≫ innerToMiddle h ≫ eqToHom hE.symm) :
    ∃ (B : RootedGlobalChain.{u, w} L) (hB : B.chain.operation = moduleOp (h ≫ g))
      (u : B ⟶ P) (v : B ⟶ Q),
      u.chain.operation = eqToHom hB ≫ toOuter h g ≫ eqToHom hP.symm ∧
      v.chain.operation = eqToHom hB ≫ toInner h g ≫ eqToHom hQ.symm ∧
      IsIso u.chain.map ∧ IsIso v.chain.map ∧ u ≫ pE = v ≫ qE := by
  obtain ⟨hl, hq, sq, hstep⟩ := nodes_of_keepsActing hk hP hQ hE hpE hqE
  obtain ⟨hcover, hu, hv, -, hmeet⟩ := cuts_of_keepsActing hk rfl hP hQ hE
    (oP := toOuter h g ≫ eqToHom hP.symm) (oQ := toInner h g ≫ eqToHom hQ.symm)
    (Category.id_comp _).symm (Category.id_comp _).symm hpE hqE
  obtain ⟨C, hC, u₀, v₀, hu₀, hv₀, hu', hv', w⟩ := exists_pairChain (P := P.chain) (Q := Q.chain)
    (E := E.chain) (ρ := moduleOp (h ≫ g)) (pE := pE.chain) (qE := qE.chain)
    (x := fun j => P.chain.points (Function.surjInv hl.2 j))
    (oP := toOuter h g ≫ eqToHom hP.symm) (oQ := toInner h g ≫ eqToHom hQ.symm)
    (fun i => congrArg P.chain.points (hl.1 (Function.surjInv_eq hl.2 _)).symm) hl.2 hq sq
    (fun c => (hcover c).imp (fun ⟨p, e⟩ => ⟨p, congrArg Subtype.val e⟩)
      fun ⟨d, e⟩ => ⟨d, congrArg Subtype.val e⟩)
    (fun p p' e => hu (Subtype.ext e)) (fun d d' e => hv (Subtype.ext e))
    (fun p d e => (hmeet p d (Subtype.ext e)).elim fun em ⟨e₁, e₂⟩ =>
      ⟨em.1, congrArg Subtype.val e₁, congrArg Subtype.val e₂⟩)
    hstep
  exact exists_rooted_moduleObject h g hk P Q E pE qE hP hQ hE hpE hqE hC u₀ v₀ hu₀ hv₀ w

end LanglandsTheory.SegalSquare

end
