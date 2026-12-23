import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ExtensionExists
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush

/-!
# Chains with roots that extend one on a part

A chain with roots on a part, together with square roots at bundles given at the cuts outside the
part, gives a chain with roots on the whole along a node extension.

## Main definitions

* `LanglandsTheory.Hecke.extensionRooted`, `LanglandsTheory.Hecke.extensionRootedHom`: the chain with
  roots and its map to the part.

## Main results

* `LanglandsTheory.Hecke.exists_outside_root`: the root given at a cut outside the part.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.ModuleOperation LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- The bundle under a square root. -/
abbrev rootBun (P : SquareRootPoint L) : BunPoint X (hopfGroup k H) :=
  P.point

/-- A map of bundles at cuts over an isomorphism of algebras is an isomorphism. -/
theorem isIso_cutMap {A B : GlobalChain.{u, u + 1} X (hopfGroup k H)} (f : GlobalChain.Hom A B)
    [IsIso f.map] {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (h : D.1 ≤ c.1.lift f.operation) : IsIso (GlobalChain.cutMap f h) := by
  have := BunPoint.isStronglyCocartesian (GlobalChain.cutMap f h)
  have : IsIso ((BunPoint.toAlgebra X (hopfGroup k H)).map (GlobalChain.cutMap f h)) :=
    inferInstanceAs (IsIso f.map)
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (BunPoint.toAlgebra X (hopfGroup k H))
    ((BunPoint.toAlgebra X (hopfGroup k H)).map (GlobalChain.cutMap f h)) (GlobalChain.cutMap f h)

variable [IsAlgClosed k] {U : RootedGlobalChain.{u, u + 1} L} {ρ : ModuleOperation.{u + 1}}
  {o : ρ ⟶ U.chain.operation} (hA : IsNodeExtension o)
  (P : ∀ c : GlobalCut ρ, (∀ m : GlobalNode U.chain.operation, m.lift o ≠ c.1) → SquareRootPoint L)
  (D : ∀ c hc, OutsideData o c (rootBun (P c hc)))

/-- The chain of the extension. -/
abbrev extChain : GlobalChain.{u, u + 1} X (hopfGroup k H) :=
  extensionChain hA (fun c hc => rootBun (P c hc)) D

/-- The map of chains of the extension. -/
abbrev extHom : GlobalChain.Hom (extChain hA P D) U.chain :=
  extensionHom hA (fun c hc => rootBun (P c hc)) D

/-- The bundle given outside maps to that of the extension. -/
def outsideBunHom (c : GlobalCut ρ) (hc : ∀ m : GlobalNode U.chain.operation, m.lift o ≠ c.1) :
    rootBun (P c hc) ⟶ (extChain hA P D).cutBundle c.1 c.2 :=
  (exists_outside_bunHom hA (fun c hc => rootBun (P c hc)) D c hc).choose

/-- A root at a cut of the extension: that of the part, or the given one. -/
theorem exists_extensionRoot (c : GlobalCut ρ) :
    ∃ (N : ModuleCat.{u} ((bunStack X (hopfGroup k H)).p.obj
        ((extChain hA P D).cutBundle c.1 c.2)))
      (hN : Module.Invertible _ N)
      (sq : N →ₗ[_] N →ₗ[_] L.module ((extChain hA P D).cutBundle c.1 c.2))
      (hs : Function.Surjective (TensorProduct.lift sq)),
      (∀ (c' : GlobalCut U.chain.operation) (e : c = c'.lift (extHom hA P D).operation),
        ∃ r : (⟨_, N, hN, sq, hs⟩ : SquareRootPoint L) ⟶ U.rootPoint c',
          r.point = GlobalChain.cutMap (extHom hA P D) (congrArg Subtype.val e).le) ∧
      ∀ hc, ∃ m : P c hc ⟶ (⟨_, N, hN, sq, hs⟩ : SquareRootPoint L),
        m.point = outsideBunHom hA P D c hc := by
  rcases hA.exists_cut_lift_or_start c with ⟨c₀, rfl⟩ | ⟨-, hout⟩
  · have : IsIso (extHom hA P D).map := inferInstanceAs (IsIso (𝟙 U.chain.algebra))
    obtain ⟨⟨γ, hγ₁, hγ₂⟩⟩ :=
      isIso_cutMap (extHom hA P D) (D := c₀.lift o) (c := c₀) (le_refl (c₀.1.lift o))
    obtain ⟨N, hN, sq, hs, m, hm⟩ := exists_squareRootPoint_push (U.rootPoint c₀) γ
    refine ⟨N, hN, sq, hs, fun c' e => ?_, fun hc => absurd rfl (hc c₀.1)⟩
    obtain rfl : c₀ = c' := hA.cut_lift_injective e
    have := SquareRootPoint.isStronglyCocartesian m
    have : IsIso ((SquareRootPoint.base L).map m) := by
      refine ⟨(bunStack X (hopfGroup k H)).p.map
        (GlobalChain.cutMap (extHom hA P D) (D := c₀.lift o) (c := c₀) (le_refl (c₀.1.lift o))), ?_, ?_⟩ <;>
        change (bunStack X (hopfGroup k H)).p.map _ ≫ (bunStack X (hopfGroup k H)).p.map _ = _ <;>
        rw [hm] <;>
        refine ((bunStack X (hopfGroup k H)).p.map_comp _ _).symm.trans ?_
      · exact (congrArg _ hγ₂).trans ((bunStack X (hopfGroup k H)).p.map_id _)
      · exact (congrArg _ hγ₁).trans ((bunStack X (hopfGroup k H)).p.map_id _)
    obtain ⟨⟨r, hr₁, hr₂⟩⟩ : IsIso m :=
      Functor.IsStronglyCocartesian.isIso_of_base_isIso (SquareRootPoint.base L)
        ((SquareRootPoint.base L).map m) m
    refine ⟨r, ?_⟩
    have h₁ : γ ≫ r.point = 𝟙 _ :=
      (congrArg (· ≫ r.point) hm).symm.trans ((SquareRootPoint.comp_point m r).symm.trans
        ((congrArg SquareRootPoint.Hom.point hr₁).trans (SquareRootPoint.id_point _)))
    exact ((Category.id_comp _).symm.trans (congrArg (· ≫ r.point) hγ₁.symm)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (Category.comp_id _)))
  · obtain ⟨N, hN, sq, hs, m, hm⟩ :=
      exists_squareRootPoint_push (P c hout) (outsideBunHom hA P D c hout)
    exact ⟨N, hN, sq, hs, fun c' e => absurd (congrArg Subtype.val e).symm (hout c'.1),
      fun _ => ⟨m, hm⟩⟩

/-- **The chain with roots on the whole.** -/
def extensionRooted : RootedGlobalChain.{u, u + 1} L where
  chain := extChain hA P D
  root c := (exists_extensionRoot hA P D c).choose
  invertible c := (exists_extensionRoot hA P D c).choose_spec.choose
  square c := (exists_extensionRoot hA P D c).choose_spec.choose_spec.choose
  square_surjective c := (exists_extensionRoot hA P D c).choose_spec.choose_spec.choose_spec.choose

/-- **Its map to the part.** -/
def extensionRootedHom : RootedGlobalChain.Hom (extensionRooted hA P D) U where
  chain := extHom hA P D
  root {d c} h :=
    ((exists_extensionRoot hA P D d).choose_spec.choose_spec.choose_spec.choose_spec.1 c h).choose
  root_point {d c} h :=
    ((exists_extensionRoot hA P D d).choose_spec.choose_spec.choose_spec.choose_spec.1
      c h).choose_spec

/-- **The root given at a cut outside the part is that of the whole there**, compatibly with the
least node over it. -/
theorem exists_outside_root (c : GlobalCut ρ)
    (hc : ∀ m : GlobalNode U.chain.operation, m.lift o ≠ c.1) :
    ∃ m : P c hc ⟶ (extensionRooted hA P D).rootPoint c,
      BunPoint.Hom.map (outsideBunHom hA P D c hc) = (D c hc).map ∧
        m.point = outsideBunHom hA P D c hc ∧
        (sourceMap (extHom hA P D) c (D c hc).node (D c hc).le_lift).hom ≫
          (BunPoint.Hom.torsor (outsideBunHom hA P D c hc)).hom = (D c hc).toBun.hom := by
  obtain ⟨m, hm⟩ :=
    (exists_extensionRoot hA P D c).choose_spec.choose_spec.choose_spec.choose_spec.2 hc
  have h := (exists_outside_bunHom hA (fun c hc => rootBun (P c hc)) D c hc).choose_spec
  exact ⟨m, h.1, hm, h.2⟩

end LanglandsTheory.Hecke

end
