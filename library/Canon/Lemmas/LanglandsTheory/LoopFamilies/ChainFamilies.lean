import Canon.Lemmas.LanglandsTheory.ChainMoves.Position
import Canon.Lemmas.LanglandsTheory.ChainMoves.Push
import Canon.Lemmas.LanglandsTheory.LoopFamilies.MiddleLoops

/-!
# The loops of a bundle of a family of chains

Between a node with a section and a node whose disc is that of power series, a family of chains
has a torsor on discs with a point off the centres.  Its loops at a point of the parameters are
the moves on the specialised chains.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 5.1.4.

## Main definitions

* `LanglandsTheory.LoopFamilies.chainFrame`: the point off the centres of the bundle at a node.

## Main results

* `LanglandsTheory.LoopFamilies.isLoopAt_pushMove`: moves of specialisations are loops.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open LanglandsStatement
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsTheory.ChainMoves
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory.LoopFamilies

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {C : ChainPoint.{u, w} X (hopfGroup k H)} {n m N : ChainNode C.operation}

/-- A section at a node, on the punctured disc of a node to which it and a second node restrict,
as a point of the bundle at the second node. -/
def chainFrame (hn : n ≤ N) (hm : m ≤ N)
    (ψ : (functionsFunctor.obj (N.disc C.points) : Type u) →ₐ[k] (C.algebra : Type u)⸨X⸩)
    (s : Disc C n ⟶ (C.torsor n).tot) (hs : s ≫ (C.torsor n).proj = 𝟙 _) :
    testScheme (CommAlgCat.of k (C.algebra : Type u)⸨X⸩) ⟶ (C.torsor m).tot :=
  testHom (CommAlgCat.ofHom ψ) ≫ sectionAt hn s hs ≫ (C.restrict hm).hom

/-- It lies over the punctured discs of the second node. -/
theorem chainFrame_proj (hn : n ≤ N) (hm : m ≤ N)
    {ψ : (functionsFunctor.obj (N.disc C.points) : Type u) →ₐ[k] (C.algebra : Type u)⸨X⸩}
    {φ : (functionsFunctor.obj (m.disc C.points) : Type u) →ₐ[k] (C.algebra : Type u)⟦X⟧}
    (hres : ψ.comp (functionsFunctor.map (ChainNode.discHom C.disjoint hm)).hom =
      (LaurentSeries.ofPowerSeriesAlgHom k C.algebra).comp φ)
    {s : Disc C n ⟶ (C.torsor n).tot} (hs : s ≫ (C.torsor n).proj = 𝟙 _) :
    chainFrame hn hm ψ s hs ≫ (C.torsor m).proj =
      punctureMap C.algebra ≫ testHom (CommAlgCat.ofHom φ) := by
  rw [chainFrame, Category.assoc, Category.assoc, (C.restrict hm).isPullback.w,
    ← Category.assoc (sectionAt _ _ _), sectionAt_proj, Category.id_comp,
    ← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp]
  exact congrArg testHom (CommAlgCat.hom_ext hres)

/-- The point of the loop of a point over a disc. -/
theorem loopMap_pointMap {R A : CommAlgCat.{u} k} (ψ : (R : Type u) →ₐ[k] (A : Type u)⸨X⸩)
    (b : testScheme R ⟶ hopfGroup k H) :
    loopMap (pointMap ψ b) = testHom (CommAlgCat.ofHom ψ) ≫ b := by
  refine (testPointsEquiv (R := CommAlgCat.of k (A : Type u)⸨X⸩) AlgEquiv.refl).injective ?_
  rw [MulEquiv.apply_symm_apply, ← pointMap_toAlgHom]
  exact (pointMap_comp_testHom (CommAlgCat.ofHom ψ) (AlgEquiv.refl :
    (A : Type u)⸨X⸩ ≃ₐ[k] (A : Type u)⸨X⸩).toAlgHom b).symm

/-- **Moves of specialisations are loops.** A move on a chain to which the family maps, from the
inverse image of the section to any section at the second node, is a loop at the point. -/
theorem isLoopAt_pushMove {C' : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom C C')
    {n' m' N' : ChainNode C'.operation} {hn' : n' ≤ N'} {hm' : m' ≤ N'}
    (hn : n'.lift f.operation ≤ N'.lift f.operation)
    (hm : m'.lift f.operation ≤ N'.lift f.operation)
    {φ : (functionsFunctor.obj ((m'.lift f.operation).disc C.points) : Type u) ≃ₐ[k]
      (C.algebra : Type u)⟦X⟧}
    {ψ : (functionsFunctor.obj ((N'.lift f.operation).disc C.points) : Type u) →ₐ[k]
      (C.algebra : Type u)⸨X⸩}
    {A : CommAlgCat.{u} k} {z : C.algebra ⟶ A}
    {φ' : (functionsFunctor.obj (m'.disc C'.points) : Type u) →ₐ[k] (A : Type u)⟦X⟧}
    {ψ' : (functionsFunctor.obj (N'.disc C'.points) : Type u) →ₐ[k] (A : Type u)⸨X⸩}
    (hφ : φ'.comp (functionsFunctor.map
        (ChainPoint.liftDiscHom f.operation f.map f.points_eq m')).hom =
      (PowerSeries.mapAlgHom z.hom).comp φ.toAlgHom)
    (hψ : ψ'.comp (functionsFunctor.map
        (ChainPoint.liftDiscHom f.operation f.map f.points_eq N')).hom =
      (LaurentSeries.mapCoeffAlgHom z.hom).comp ψ)
    (hres : ψ'.comp (functionsFunctor.map (ChainNode.discHom C'.disjoint hm')).hom =
      (LaurentSeries.ofPowerSeriesAlgHom k A).comp φ')
    {s : Disc C (n'.lift f.operation) ⟶ (C.torsor (n'.lift f.operation)).tot}
    (hs : s ≫ (C.torsor (n'.lift f.operation)).proj = 𝟙 _)
    {t : Disc C' m' ⟶ (C'.torsor m').tot} {ht : t ≫ (C'.torsor m').proj = 𝟙 _}
    {b : Disc C' N' ⟶ hopfGroup k H} (hb : IsMove hn' hm' (pushSection_proj f hs) ht b) :
    IsLoopAt φ (C.torsor (m'.lift f.operation)) (chainFrame hn hm ψ s hs) z (pointMap ψ' b) := by
  refine ⟨testHom (CommAlgCat.ofHom φ') ≫ t ≫ (f.torsor m').hom, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, (f.torsor m').isPullback.w, ← Category.assoc t, ht,
      Category.id_comp, ← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp]
    exact congrArg testHom (CommAlgCat.hom_ext hφ)
  let θ := (f.torsor N').compOver (C.restrict hm) rfl
  have h1 : testHom (CommAlgCat.ofHom ψ') ≫
      sectionAt hn' (pushSection f hs) (pushSection_proj f hs) ≫ θ.hom =
      puncturedChange z ≫ chainFrame hn hm ψ s hs := by
    show testHom _ ≫ sectionAt hn' _ _ ≫ (f.torsor N').hom ≫ (C.restrict hm).hom = _
    rw [← Category.assoc (sectionAt hn' _ _), sectionAt_pushSection, Category.assoc, chainFrame,
      ← Category.assoc, ← Category.assoc (puncturedChange z), ← PuncturedDiscData.testHom_comp,
      ← PuncturedDiscData.testHom_comp]
    exact congrArg (· ≫ _) (congrArg testHom (CommAlgCat.hom_ext hψ))
  have h2 : testHom (CommAlgCat.ofHom ψ') ≫ sectionAt hm' t ht ≫ θ.hom =
      punctureMap A ≫ testHom (CommAlgCat.ofHom φ') ≫ t ≫ (f.torsor m').hom := by
    show testHom _ ≫ sectionAt hm' t ht ≫ (f.torsor N').hom ≫ (C.restrict hm).hom = _
    rw [← f.naturality hm', ← Category.assoc (sectionAt hm' t ht), sectionAt_restrict,
      Category.assoc, ← Category.assoc, ← Category.assoc (punctureMap A),
      ← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp]
    exact congrArg (· ≫ _) (congrArg testHom (CommAlgCat.hom_ext hres))
  rw [IsMove] at hb
  rw [← h2, ← hb, Category.assoc, θ.act_hom, comp_lift_assoc, comp_lift_assoc, lift_fst_assoc,
    lift_snd, Category.assoc, h1, loopMap_pointMap]

end LanglandsTheory.LoopFamilies

end
