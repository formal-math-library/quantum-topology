import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.RootedBackLift
import Canon.Lemmas.LanglandsTheory.Hecke.RootedPointOver
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.LocalChainFibration

/-!
# Chains with roots over given morphisms of chains

A morphism of chains between given chains lifts to chains with roots on them: forwards from roots
at its source, and backwards from roots at its target along a part with the same nodes and runs.
Maps of chains with roots over operations that fix the algebra have such morphisms under them.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_rootedRestriction`
* `LanglandsTheory.UnitAssociative.exists_rootedSquare`
* `LanglandsTheory.UnitAssociative.exists_rootedPoint_backLift`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsStatement.FactorisationOperation
open LanglandsTheory.Hecke (IsMapOver)
open scoped TensorProduct

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Y Z : RootedChainPoint.{u, u + 1} k H X} {C D : ChainPoint.{u, u + 1} X (hopfGroup k H)}

/-- **A map with a given morphism of chains under it lies over its map of operations.** -/
theorem isMapOver_of_chain (hY : Y.chain = C) (hZ : Z.chain = D) {g : C ⟶ D} {m : Y ⟶ Z}
    (hm : (RootedChainPoint.Hom.chain m : Y.chain ⟶ Z.chain) ≫ eqToHom hZ = eqToHom hY ≫ g)
    (hA : C.algebra = D.algebra) (hg : g.map = eqToHom hA) :
    IsMapOver (RootedChainPoint.toBase k H X) g.operation m := by
  subst hY hZ
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hm
  subst hm
  exact ⟨rfl, rfl, hA, Prod.ext ((Category.id_comp _).trans (Category.comp_id _)).symm hg⟩

/-- The morphism of chains under a map over a map of operations. -/
theorem exists_chain_of_isMapOver (hY : Y.chain = C) (hZ : Z.chain = D)
    {f : C.operation ⟶ D.operation} {m : Y ⟶ Z}
    (hm : IsMapOver (RootedChainPoint.toBase k H X) f m) :
    ∃ (g : C ⟶ D) (hA : C.algebra = D.algebra), g.operation = f ∧ g.map = eqToHom hA ∧
      (RootedChainPoint.Hom.chain m : Y.chain ⟶ Z.chain) ≫ eqToHom hZ = eqToHom hY ≫ g := by
  subst hY hZ
  obtain ⟨_, _, h, e⟩ := hm
  exact ⟨RootedChainPoint.Hom.chain m, h,
    (congrArg Prod.fst e).trans ((Category.id_comp _).trans (Category.comp_id _)),
    congrArg Prod.snd e, (Category.comp_id _).trans (by simp)⟩

variable
  (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
    Module.Invertible P.algebra (P.RunDet D))
  (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
      Submodule.span Q.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)

include hinv hpush hmul hcomp in
/-- **A morphism out of the chain of a chain with roots lifts to one on its target.** -/
theorem exists_rootedRestriction (hY : Y.chain = C) (g : C ⟶ D) (hA : C.algebra = D.algebra)
    (hg : g.map = eqToHom hA) :
    ∃ (W : RootedChainPoint.{u, u + 1} k H X) (m : Y ⟶ W) (hW : W.chain = D),
      IsMapOver (RootedChainPoint.toBase k H X) g.operation m ∧
        (RootedChainPoint.Hom.chain m : Y.chain ⟶ W.chain) ≫ eqToHom hW = eqToHom hY ≫ g := by
  obtain ⟨W, m, hW, hm⟩ :=
    Hecke.exists_rootedChainPoint_over hinv hpush hmul hcomp Y (eqToHom hY ≫ g)
  exact ⟨W, m, hW, isMapOver_of_chain hY hW hm hA hg, hm⟩

include hpush in
/-- **A square of morphisms of chains lifts**: maps out of one chain with roots over two sides,
with one over the third, have one over the fourth that commutes with them. -/
theorem exists_rootedSquare {W : RootedChainPoint.{u, u + 1} k H X} {E : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (hY : Y.chain = C) (hZ : Z.chain = D) (hW : W.chain = E) {g₁ : C ⟶ D} {g : C ⟶ E}
    {m : Y ⟶ Z} {l : Y ⟶ W}
    (hm : (RootedChainPoint.Hom.chain m : Y.chain ⟶ Z.chain) ≫ eqToHom hZ = eqToHom hY ≫ g₁)
    (hl : (RootedChainPoint.Hom.chain l : Y.chain ⟶ W.chain) ≫ eqToHom hW = eqToHom hY ≫ g)
    (g₂ : D ⟶ E) (hA : D.algebra = E.algebra) (hg : g₂.map = eqToHom hA) (hc : g₁ ≫ g₂ = g) :
    ∃ n : Z ⟶ W, IsMapOver (RootedChainPoint.toBase k H X) g₂.operation n ∧ m ≫ n = l ∧
      (RootedChainPoint.Hom.chain n : Z.chain ⟶ W.chain) ≫ eqToHom hW = eqToHom hZ ≫ g₂ := by
  subst hY hZ hW
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hm hl
  subst hm hl
  obtain ⟨n, ⟨hn₁, hn₂, hn⟩, -⟩ := rootedChainPoint_existsUnique_factor hpush m l g₂.operation
    g₂.map (congrArg ChainPoint.Hom.operation hc) (congrArg ChainPoint.Hom.map hc)
  have e : RootedChainPoint.Hom.chain n = g₂ :=
    (ChainPoint.existsUnique_factor (RootedChainPoint.Hom.chain m) (RootedChainPoint.Hom.chain l)
      g₂.operation g₂.map (congrArg ChainPoint.Hom.operation hc)
      (congrArg ChainPoint.Hom.map hc)).unique
      ⟨hn₁, hn₂, congrArg RootedChainPoint.Hom.chain hn⟩ ⟨rfl, rfl, hc⟩
  have e' : (RootedChainPoint.Hom.chain n : Z.chain ⟶ W.chain) ≫ eqToHom rfl =
      eqToHom rfl ≫ g₂ := (Category.comp_id _).trans (e.trans (Category.id_comp _).symm)
  exact ⟨n, isMapOver_of_chain rfl rfl e' hA hg, hn, e'⟩

include hinv hpush hmul hcomp in
/-- **A morphism into the chain of a chain with roots lifts backwards** along a part with the same
nodes and runs. -/
theorem exists_rootedPoint_backLift (hZ : Z.chain = D) (t : C ⟶ D)
    (ho : Hecke.IsBijectivePart t.operation) (hA : C.algebra = D.algebra)
    (ht : t.map = eqToHom hA) :
    ∃ (S : RootedChainPoint.{u, u + 1} k H X) (m : S ⟶ Z) (_ : S.chain = C),
      IsMapOver (RootedChainPoint.toBase k H X) t.operation m := by
  subst hZ
  obtain ⟨m, hm, -⟩ := Hecke.exists_rootedFromBack hinv hpush hmul hcomp Z t.operation ho
  have h₀ : IsMapOver (RootedChainPoint.toBase k H X) t.operation m :=
    ⟨rfl, rfl, rfl, Prod.ext (by
      change (RootedChainPoint.Hom.chain m).operation = _
      rw [hm]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm) (by
      change (RootedChainPoint.Hom.chain m).map = _
      rw [hm]
      rfl)⟩
  obtain ⟨ψ, ⟨hψ₁, hψ₂, -⟩, -⟩ := ChainPoint.existsUnique_factor
    (ho.toBack t (𝟙 _) (Category.id_comp _).symm) (ChainPoint.Hom.id C) (𝟙 C.operation)
    (eqToHom hA.symm) (Category.comp_id _)
    ((congrArg (· ≫ eqToHom hA.symm) ht).trans (eqToHom_trans _ _))
  obtain ⟨S, j, hS, hj, -⟩ := exists_rootedRestriction hinv hpush hmul hcomp
    (Y := Hecke.rootedBack hinv hpush hmul hcomp Z t.operation ho) rfl ψ hA.symm hψ₂
  obtain ⟨n, hn, -, -⟩ := IsMapOver.exists_inverse
    (fun {_ _ _} φ g w h => rootedChainPoint_existsUnique_factor_toBase hpush φ g w h)
    (IsMapOver.congr hψ₁ hj)
  exact ⟨S, n ≫ m, hS, IsMapOver.congr (Category.id_comp _) (hn.comp h₀)⟩

end LanglandsTheory.UnitAssociative

end
