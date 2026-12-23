import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.ProductTorsors

/-!
# Bundles for a product of groups are pairs of bundles

When `π₁`, `π₂` identify a group with a product, the pair of the maps of stacks of bundles along
them is fully faithful and reaches every pair of bundles.

## Main results

* `LanglandsTheory.BunPicard.bunStackPair_full`, `LanglandsTheory.BunPicard.bunStackPair_faithful`.
* `LanglandsTheory.BunPicard.reachesPoints_bunStackPair`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace LanglandsTheory.BunPicard

section ClassicalLanglands

open AlgebraicGeometry ClassicalLanglands

variable {k : CommRingCat.{u}} (X : Over (Spec k)) {G G₁ G₂ : Over (Spec k)} [GrpObj G]
  [GrpObj G₁] [GrpObj G₂] (π₁ : G ⟶ G₁) (π₂ : G ⟶ G₂) [IsMonHom π₁] [IsMonHom π₂]
  [IsIso (lift π₁ π₂)]
  [IsAffineHom G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom]
  [IsAffineHom G₂.hom] [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom]

/-- Maps of bundles are determined by the maps of the two induced bundles. -/
theorem bunStackPair_faithful :
    (prodLift (bunStackMap X π₁) (bunStackMap X π₂)).toFunctor.Faithful where
  map_injective {a b} m n h := by
    have h₁ : (inducedFunctor X π₁).map m = (inducedFunctor X π₁).map n :=
      congrArg FiberProductPoint.Hom.fst h
    have h₂ : (inducedFunctor X π₂).map m = (inducedFunctor X π₂).map n :=
      congrArg FiberProductPoint.Hom.snd h
    obtain ⟨f, t⟩ := m
    obtain ⟨f', t'⟩ := n
    obtain rfl : f = f' := congrArg BunPoint.Hom.map h₁
    exact congrArg (BunPoint.Hom.mk f) ((existsUnique_mapOver_of_induced π₁ π₂
      (inducedMapOver π₁ t') (inducedMapOver π₂ t')).unique
        ⟨SchemeTorsor.MapOver.ext (congrArg (fun z ↦ z.torsor.hom) h₁),
          SchemeTorsor.MapOver.ext (congrArg (fun z ↦ z.torsor.hom) h₂)⟩ ⟨rfl, rfl⟩)

/-- Every pair of maps of the induced bundles comes from a map of bundles. -/
theorem bunStackPair_full :
    (prodLift (bunStackMap X π₁) (bunStackMap X π₂)).toFunctor.Full where
  map_surjective {a b} μ := by
    let A : BunPoint X G := a
    let C : BunPoint X G := b
    let μ₁ : (inducedFunctor X π₁).obj A ⟶ (inducedFunctor X π₁).obj C := μ.fst
    let μ₂ : (inducedFunctor X π₂).obj A ⟶ (inducedFunctor X π₂).obj C := μ.snd
    have hμ : μ₁.map ≫ 𝟙 _ = 𝟙 _ ≫ μ₂.map := μ.w
    rw [Category.comp_id, Category.id_comp] at hμ
    obtain ⟨t, ⟨h₁, h₂⟩, -⟩ := existsUnique_mapOver_of_induced π₁ π₂ μ₁.torsor
      (⟨μ₂.torsor.hom, by rw [hμ]; exact μ₂.torsor.isPullback, μ₂.torsor.act_hom⟩ :
        SchemeTorsor.MapOver (X ◁ (algSpec k).map μ₁.map.op) _ _)
    exact ⟨⟨μ₁.map, t⟩, FiberProductPoint.Hom.ext
      (BunPoint.Hom.ext rfl (congrArg SchemeTorsor.MapOver.hom h₁))
      (BunPoint.Hom.ext hμ (congrArg SchemeTorsor.MapOver.hom h₂))⟩

/-- An isomorphism of torsors on one base as a map of points over the identity. -/
theorem exists_hom_of_iso {G' : Over (Spec k)} [GrpObj G'] (b : BunPoint X G')
    {T : SchemeTorsor G' (X ⊗ (algSpec k).obj (op b.algebra))} (e : b.torsor ≅ T) :
    ∃ m : (⟨b.algebra, T⟩ : BunPoint X G') ⟶ b, m.map = 𝟙 _ :=
  ⟨{ map := 𝟙 b.algebra
     torsor := (SchemeTorsor.MapOver.ofIso e).compOver
       (SchemeTorsor.MapOver.idMap T (rfl : 𝟙 (X ⊗ (algSpec k).obj (op b.algebra)) = _)) (by simp) },
    rfl⟩

/-- **Every pair of bundles over one algebra is induced from a bundle.** -/
theorem reachesPoints_bunStackPair :
    ReachesPoints (prodLift (bunStackMap X π₁) (bunStackMap X π₂)) := fun P ↦ by
  have key : ∀ {A B : CommAlgCat.{u} k} (p : A = B) (q : B = A),
      𝟙 A = eqToHom p ≫ 𝟙 B ≫ eqToHom q := by
    intros
    subst_vars
    simp
  obtain ⟨(A₁ : BunPoint X G₁), (A₂ : BunPoint X G₂), iso, hiso⟩ := P
  have hR : A₂.algebra = A₁.algebra :=
    (⟨A₁, A₂, iso, hiso⟩ : FiberProductPoint (bunStack X G₁).toFinal (bunStack X G₂).toFinal).base_eq
  obtain ⟨R, T₂⟩ := A₂
  obtain rfl : R = A₁.algebra := hR
  obtain ⟨E, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inducedAlong_pair π₁ π₂ A₁.torsor T₂
  obtain ⟨m₁, hm₁⟩ := exists_hom_of_iso X A₁ e₁.symm
  obtain ⟨m₂, hm₂⟩ := exists_hom_of_iso X (⟨A₁.algebra, T₂⟩ : BunPoint X G₂) e₂.symm
  have hφ : (bunStack X G₁).p.IsHomLift (𝟙 A₁.algebra) m₁ :=
    IsHomLift.of_fac' (bunStack X G₁).p (𝟙 A₁.algebra) m₁ rfl rfl (hm₁.trans (key _ _))
  have hψ : (bunStack X G₂).p.IsHomLift (𝟙 A₁.algebra) m₂ :=
    IsHomLift.of_fac' (bunStack X G₂).p (𝟙 A₁.algebra) m₂ rfl rfl (hm₂.trans (key _ _))
  obtain ⟨μ, hμ, -, -⟩ := exists_prod_hom
    (P := (prodLift (bunStackMap X π₁) (bunStackMap X π₂)).obj (⟨A₁.algebra, E⟩ : BunPoint X G))
    (Q := (⟨A₁, ⟨A₁.algebra, T₂⟩, iso, hiso⟩ : ((bunStack X G₁).prod (bunStack X G₂)).obj))
    (R := A₁.algebra) m₁ m₂ (hφ := hφ) (hψ := hψ)
  exact ⟨(⟨A₁.algebra, E⟩ : BunPoint X G), μ, hμ⟩

end ClassicalLanglands

end LanglandsTheory.BunPicard

end
