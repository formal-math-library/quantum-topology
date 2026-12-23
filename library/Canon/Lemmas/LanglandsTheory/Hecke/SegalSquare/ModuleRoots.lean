import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.KeptCuts
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.PartRoots
import Canon.Lemmas.LanglandsTheory.Hecke.Segal.CompositeCuts

/-!
# Roots on a chain over a composite with kept middle colours

Let a chain over a composite, whose middle Hecke colours that act are kept, map along isomorphisms
of algebras to chains with roots over the outer part and over the inner part at the module,
compatibly over the middle.  Then it has roots with maps to both, compatible over the middle.

## Main results

* `LanglandsTheory.SegalSquare.exists_rooted_moduleObject`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SegalSquare

/-- The cuts of such a composite in terms of those of its two parts. -/
theorem cuts_of_keepsActing {S T Z : HeckeActionOperad.{w}} {h : S ⟶ T} {g : T ⟶ Z}
    (hk : Segal.KeepsActing h g) {ρ σP σQ σE : ModuleOperation.{w}} (hρ : ρ = moduleOp (h ≫ g))
    (hP : σP = moduleOp g) (hQ : σQ = moduleOp h) (hE : σE = moduleOp (𝟙 T)) {oP : ρ ⟶ σP}
    {oQ : ρ ⟶ σQ} {pE : σP ⟶ σE} {qE : σQ ⟶ σE}
    (hoP : oP = eqToHom hρ ≫ toOuter h g ≫ eqToHom hP.symm)
    (hoQ : oQ = eqToHom hρ ≫ toInner h g ≫ eqToHom hQ.symm)
    (hpE : pE = eqToHom hP ≫ outerToMiddle g ≫ eqToHom hE.symm)
    (hqE : qE = eqToHom hQ ≫ innerToMiddle h ≫ eqToHom hE.symm) :
    (∀ c, (∃ p, c = GlobalCut.lift oP p) ∨ ∃ d, c = GlobalCut.lift oQ d) ∧
      Function.Injective (GlobalCut.lift oP) ∧ Function.Injective (GlobalCut.lift oQ) ∧
      Function.Injective (GlobalCut.lift qE) ∧
      ∀ p d, GlobalCut.lift oP p = GlobalCut.lift oQ d →
        ∃ e, GlobalCut.lift pE e = p ∧ GlobalCut.lift qE e = d := by
  subst hρ hP hQ hE
  obtain rfl : oP = toOuter h g := by simpa using hoP
  obtain rfl : oQ = toInner h g := by simpa using hoQ
  obtain rfl : pE = outerToMiddle g := by simpa using hpE
  obtain rfl : qE = innerToMiddle h := by simpa using hqE
  refine ⟨fun c => ?_, fun p p' e => Subtype.ext
    (Segal.toOuter_lift_injective h g p.2 p'.2 (congrArg Subtype.val e)),
    toInner_lift_injective h g, fun e e' _ => ?_, fun p d e => ?_⟩
  · rcases Segal.exists_inner_or_outer hk c.1 c.2 with ⟨d, hd, e⟩ | ⟨p, hp, e⟩
    · exact Or.inr ⟨⟨d, hd⟩, Subtype.ext e.symm⟩
    · exact Or.inl ⟨⟨p, hp⟩, Subtype.ext e.symm⟩
  · have hempty : ∀ n : GlobalNode (moduleOp (𝟙 T)), n.inputs = ∅ := fun n =>
      Set.eq_empty_of_forall_notMem fun a ha => nomatch (n.inputs_subset ha).1
    exact Subtype.ext (GlobalNode.ext ((hempty e.1).trans (hempty e'.1).symm)
      (e.2.trans e'.2.symm))
  · obtain ⟨m, hm, hmd, hmp⟩ :=
      Segal.exists_eq_lift_of_toInner h g p.2 d.2 (congrArg Subtype.val e).symm
    exact ⟨⟨m, hm⟩, Subtype.ext hmp, Subtype.ext hmd⟩

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **A chain over such a composite has roots with maps to both parts.** -/
theorem exists_rooted_moduleObject {S T Z : HeckeActionOperad.{w}} (h : S ⟶ T) (g : T ⟶ Z)
    (hk : Segal.KeepsActing h g) (P Q E : RootedGlobalChain.{u, w} L) (pE : P ⟶ E) (qE : Q ⟶ E)
    [IsIso qE.chain.map] (hP : P.chain.operation = moduleOp g)
    (hQ : Q.chain.operation = moduleOp h) (hE : E.chain.operation = moduleOp (𝟙 T))
    (hpE : pE.chain.operation = eqToHom hP ≫ outerToMiddle g ≫ eqToHom hE.symm)
    (hqE : qE.chain.operation = eqToHom hQ ≫ innerToMiddle h ≫ eqToHom hE.symm)
    {C : GlobalChain.{u, w} X (hopfGroup k H)} (hC : C.operation = moduleOp (h ≫ g))
    (u₀ : GlobalChain.Hom C P.chain) (v₀ : GlobalChain.Hom C Q.chain)
    [IsIso u₀.map] [IsIso v₀.map]
    (hu₀ : u₀.operation = eqToHom hC ≫ toOuter h g ≫ eqToHom hP.symm)
    (hv₀ : v₀.operation = eqToHom hC ≫ toInner h g ≫ eqToHom hQ.symm)
    (sq : GlobalChain.Hom.comp u₀ pE.chain = GlobalChain.Hom.comp v₀ qE.chain) :
    ∃ (B : RootedGlobalChain.{u, w} L) (hB : B.chain.operation = moduleOp (h ≫ g))
      (u : B ⟶ P) (v : B ⟶ Q),
      u.chain.operation = eqToHom hB ≫ toOuter h g ≫ eqToHom hP.symm ∧
      v.chain.operation = eqToHom hB ≫ toInner h g ≫ eqToHom hQ.symm ∧
      IsIso u.chain.map ∧ IsIso v.chain.map ∧ u ≫ pE = v ≫ qE := by
  obtain ⟨hcover, hu, hv, hqE', hmeet⟩ := cuts_of_keepsActing hk hC hP hQ hE hu₀ hv₀ hpE hqE
  obtain ⟨N, hN, s, hs, u, v, rfl, rfl, w⟩ :=
    exists_rooted_of_parts pE qE u₀ v₀ sq hcover hu hv hqE' hmeet
  exact ⟨⟨C, N, hN, s, hs⟩, hC, u, v, hu₀, hv₀, inferInstance, inferInstance, w⟩

end LanglandsTheory.SegalSquare

end
