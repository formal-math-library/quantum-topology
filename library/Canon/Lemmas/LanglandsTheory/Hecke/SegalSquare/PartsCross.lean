import Canon.Lemmas.LanglandsTheory.Hecke.Segal.CrossGlue
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.PartsChain

/-!
# The map of the chain of the parts to an inner part at a colour

At a node around all labels of an inner part at a colour the bundle of the part maps on the disc
to the glued bundle of the chain of the parts, as the outer part does where all labels of the
colour are punctured.  So the chain maps to the inner part, compatibly over the colour.

## Main results

* `LanglandsTheory.Segal.exists_toColourChain`
-/

noncomputable section

universe u w v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Segal

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The bundle at a node maps to that on the curve at its cut compatibly. -/
theorem isCompatible_cutBundlesOfMap [IsSmoothProjectiveCurve X.hom]
    {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ρ : ModuleOperation.{w}}
    {R : CommAlgCat.{u} k} {x : Fin ρ.tgt.size → (testScheme R ⟶ X)}
    {M : SchemeTorsor G ((wholeNode ρ).domain x)}
    (N : GlobalCut ρ → SchemeTorsor G (X ⊗ testScheme R))
    (t : ∀ c, MapOver (domainι x (wholeNode ρ)) M (N c)) (n : GlobalNode ρ) :
    IsCompatible ((cutBundlesOf N t).topMap n) (t (cutAt n)) (cutBundlesOfMap N t n) :=
  topMap_cutBundlesOfMap N t n

variable [IsSmoothProjectiveCurve X.hom] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : ModuleOperation.{w}} {P Q E : GlobalChain.{u, w} X (hopfGroup k H)}
  {ι : Type v} {B₀ E₀ : ι → ColourChain.{u, w} X (hopfGroup k H)}
  {x : Fin ρ.tgt.size → (testScheme P.algebra ⟶ X)} {oP : ρ ⟶ P.operation}
  {oQ : ρ ⟶ Q.operation} {oc : ∀ b, CrossMap ρ (B₀ b).operation} {pE : P ⟶ E} {qE : Q ⟶ E}
  [IsIso (GlobalChain.Hom.map pE)] [IsIso (GlobalChain.Hom.map qE)]
  {pc : ∀ b, CrossChain P (E₀ b)} {qc : ∀ b, B₀ b ⟶ E₀ b}
  [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (qc b)))] [∀ b, IsIso (pc b).map]
  (h : IsCompositeOperation oP oQ oc pE qE pc qc)
  (hx : ∀ i, P.points i = x (ModuleOperation.labelMap oP i))
  {N : GlobalCut ρ → SchemeTorsor (hopfGroup k H) (X ⊗ testScheme P.algebra)}
  {t : ∀ c, MapOver (domainι x (wholeNode ρ)) (topBundle hx) (N c)}
  (hN : ∀ c : GlobalCut ρ, Fits h hx c.1 (N c) (t c))

omit [IsAlgClosed k] [∀ b, IsIso (pc b).map] in
/-- The bundle of the outer part at a node maps to that at its lift compatibly. -/
theorem isCompatible_outerNodeMap (p : GlobalNode P.operation) :
    IsCompatible (topOuter hx p) ((cutBundlesOf N t).topMap (p.lift oP))
      (outerNodeMap h hx hN p) :=
  topOuter_outerNodeMap h hx hN p

include hN in
/-- **The chain of the parts maps to an inner part at a colour, compatibly over the colour.** -/
theorem exists_toColourChain (b : ι)
    (hnear : ∀ (s : Set (FactorisationOperation.Label (B₀ b).chain.operation)) j,
      s.Nonempty → FactorisationOperation.Near (B₀ b).chain.operation s j) :
    ∃ vc : CrossChain (partsChain h hx hN) (B₀ b), vc.operation = oc b ∧
      vc.map = 𝟙 _ ≫ colourAlgebraMap (pc b) (qc b) ∧
        CrossChain.precomp (toOuterChain h hx hN) (pc b) = vc.postcomp (qc b) := by
  choose j v hj hv using fun (m : ChainNode (B₀ b).chain.operation) (hs : m.support = Set.univ) =>
    exists_piece (C := partsChain h hx hN) (pc b) (qc b) (h.isHecke b) (h.label_bijective b)
      (toOuterChain h hx hN) (oc b) (h.colour_square b) hs
      (topOuter hx (outerNode (pc b) (puncNode (h.isHecke b))))
      ((cutBundlesOf N t).topMap _) ((cutBundlesOf N t).topMap (colourLift oc b m))
      (t (cutAt (colourLift oc b m))) (cutBundlesOfMap N t (colourLift oc b m))
      (pieceMap h hx hN b m) (discMap h hx hN b m)
      (show _ = _ ≫ X ◁ testHom (𝟙 P.algebra) by rw [whiskerLeft_testHom_id, Category.comp_id])
      (show _ = _ ≫ X ◁ testHom (𝟙 P.algebra) by rw [whiskerLeft_testHom_id, Category.comp_id])
      (fun _ _ e => eq_of_topOuter h hx e) (isCompatible_outerNodeMap h hx hN _)
      (Classical.choose_spec ((cutBundlesOf N t).exists_isCompatible (restricts_step h hx hN) _))
      (isCompatible_cutBundlesOfMap N t _) (topOuter_pieceMap h hx hN b m)
      (restriction_pieceMap h hx hN b m hs)
  obtain ⟨vc, ho, hm, hsq⟩ := exists_crossChain_of_pieces (C := partsChain h hx hN) (pc b) (qc b)
    (h.isHecke b) (h.label_bijective b) (toOuterChain h hx hN) (oc b) (h.colour_square b) hnear
    (fun _ hs => lift_le_puncNode (C := partsChain h hx hN) (pc b) (qc b) (h.isHecke b)
      (h.label_bijective b) (toOuterChain h hx hN) (oc b) (h.colour_square b) hs) j v hj hv
  exact ⟨vc, ho, hm, hsq⟩

end LanglandsTheory.Segal

end
