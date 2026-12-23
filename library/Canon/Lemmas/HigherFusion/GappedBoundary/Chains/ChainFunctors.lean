/-
The homotopy categories of chains of endomorphisms of a complete fold Segal space are categories
of tuples of endomorphisms.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainSegal
import Canon.Lemmas.HigherCat.NaturalSpanTerminal
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingFunctor

/-!
# Homotopy categories of chains

For an object `y` of a complete fold Segal space `Y`, chains of one endomorphism are the arrows
from `y` to `y`, chains of two, three and four are pairs, triples and quadruples of them, and
chains of length zero form a category equivalent to the point. In particular the Segal
conditions that the universal property of the category of endomorphisms asks for hold.

* `HigherFusion.isEquivalence_edgeSingle`, `isEquivalence_edgePair`, `isEquivalence_edgeTriple`,
  `isEquivalence_edgeQuadruple`: the equivalences.
* `HigherFusion.subsingleton_hom_chainZero`, `nonempty_hom_chainZero`: length zero.
* `HigherFusion.isSegalChains`: the Segal conditions.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

section Products

variable {C D E E' : Type*} [Category C] [Category D] [Category E] [Category E'] (A : C ⥤ D)
  (G : C ⥤ E)

/-- An equivalence may follow one component of an equivalence to a product. -/
theorem isEquivalence_prod'_comp (H : E ⥤ E') [(A.prod' G).IsEquivalence] [H.IsEquivalence] :
    (A.prod' (G ⋙ H)).IsEquivalence := by
  have : ((𝟭 D).prod H).IsEquivalence :=
    ((CategoryTheory.Equivalence.refl (C := D)).prod H.asEquivalence).isEquivalence_functor
  exact Functor.isEquivalence_of_iso (NatIso.ofComponents (fun _ => Iso.refl _) :
    A.prod' G ⋙ (𝟭 D).prod H ≅ A.prod' (G ⋙ H))

/-- The components of an equivalence to a product may be exchanged. -/
theorem isEquivalence_prod'_swap [(A.prod' G).IsEquivalence] : (G.prod' A).IsEquivalence :=
  Functor.isEquivalence_of_iso (NatIso.ofComponents (fun _ => Iso.refl _) :
    A.prod' G ⋙ CategoryTheory.Prod.swap D E ≅ G.prod' A)

end Products

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)} (y : Y.Obj)

/-- The edges of the image of a chain, on homotopy categories. -/
theorem hoCat_map_comp_edgeArrow {a b : SimplexCategory} (φ : b ⟶ a) (f : ⦋1⦌ ⟶ b) :
    hoCat.map (endChainsMap y φ) ⋙ edgeArrow Y y f = edgeArrow Y y (f ≫ φ) := by
  rw [edgeArrow, edgeArrow, ← hoCat.map_comp, endChainsMap_comp_chainEdge]

/-- Chains of one endomorphism are arrows. -/
theorem isEquivalence_edgeSingle : (edgeArrow Y y (𝟙 ⦋1⦌)).IsEquivalence := by
  have h : chainEdge y (𝟙 ⦋1⦌) = endChainsOneToHom y := by
    rw [chainEdge, show endChainsMap y (𝟙 ⦋1⦌) = 𝟙 _ from (endChains Y y).map_id (op ⦋1⦌),
      Category.id_comp]
  let P := Y.curry.obj (op ⦋0⦌)
  let c : (∏ᶜ fun _ : Fin 2 => P) ⟶ P ⊗ P := lift (Pi.π _ 0) (Pi.π _ 1)
  have : IsIso c := ⟨Pi.lift (fun i => if i = 0 then fst P P else snd P P), by
    refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i <;> simp [c], by
    ext : 1 <;> simp [c]⟩
  have hiso : ∀ K, IsIso ((endChainsOneToHom y).app K) := fun K => by
    have : IsIso (c.app K) := inferInstance
    dsimp only [endChainsOneToHom, hoPullbackFunctor.map]
    exact hoPullback.isIso_map _ _ _ _ _
  have : IsIso (endChainsOneToHom y) := NatIso.isIso_of_isIso_app _
  rw [edgeArrow, h]
  exact (CategoryTheory.Equivalence.mk (hoCat.map (endChainsOneToHom y))
    (hoCat.map (inv (endChainsOneToHom y)))
    (eqToIso (by rw [← hoCat.map_comp, IsIso.hom_inv_id, hoCat.map_id]))
    (eqToIso (by rw [← hoCat.map_comp, IsIso.inv_hom_id, hoCat.map_id]))).isEquivalence_functor

section Segal

variable (hY : IsNFoldSegal Y)

include hY

/-- The first edge and the rest of a chain, on homotopy categories. -/
theorem isEquivalence_firstRest (cY : ∀ i : Fin n, SatisfiesCSS Y i.succ.succ) (a : ℕ) :
    ((edgeArrow Y y (SimplexCategory.mkOfSucc (0 : Fin (a + 1)))).prod'
      (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin (a + 2)))))).IsEquivalence :=
  PairEquivalence.isEquivalence_prod' (isNFoldSegal_endChainSpace hY y _) (hY.homSpace y y)
    (isNFoldSegal_endChainSpace hY y _) (fun i => PairEquivalence.satisfiesCSS_homSpace (cY i) y y)
    (fun i => satisfiesCSS_endChainSpace (cY i) y _) (isWeakEquivalence_lift_firstEdge hY y a)

/-- The map of chains of length zero to the point is an equivalence on homotopy categories. -/
theorem isEquivalence_chainZero :
    ((hoCat.map (toPoint (endChainSpace Y y ⦋0⦌))).prod'
      (hoCat.map (toPoint (endChainSpace Y y ⦋0⦌)))).IsEquivalence :=
  PairEquivalence.isEquivalence_prod' (isNFoldSegal_endChainSpace hY y _) isNFoldSegal_const_point
    isNFoldSegal_const_point (fun _ => satisfiesCSS_const_point _)
    (fun _ => satisfiesCSS_const_point _) (isWeakEquivalence_lift_toPoint y)

/-- Between two chains of length zero there is a morphism. -/
theorem nonempty_hom_chainZero (s t : hoCat (endChainSpace Y y ⦋0⦌)) : Nonempty (s ⟶ t) := by
  have := isEquivalence_chainZero y hY
  have h := hoCat.subsingleton_of_isTerminal
    ((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}))
    fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  exact ⟨((hoCat.map (toPoint (endChainSpace Y y ⦋0⦌))).prod'
    (hoCat.map (toPoint (endChainSpace Y y ⦋0⦌)))).preimage
      (eqToHom (Subsingleton.elim _ _))⟩

/-- Between two chains of length zero there is only one morphism. -/
theorem subsingleton_hom_chainZero (s t : hoCat (endChainSpace Y y ⦋0⦌)) :
    Subsingleton (s ⟶ t) := by
  have := isEquivalence_chainZero y hY
  refine ⟨fun f g => ((hoCat.map (toPoint (endChainSpace Y y ⦋0⦌))).prod'
    (hoCat.map (toPoint (endChainSpace Y y ⦋0⦌)))).map_injective (Prod.ext ?_ ?_)⟩ <;>
    exact (hoCat.subsingleton_hom_of_isTerminal _
      (fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩) _ _).elim _ _

end Segal

variable (hY : IsCompleteNFoldSegal Y)

include hY

/-- Chains of two endomorphisms are pairs, the later one first. -/
theorem isEquivalence_edgePair : (edgePair Y y).IsEquivalence := by
  have := isEquivalence_firstRest y hY.1 (fun _ => hY.2.2 _) 1
  have := isEquivalence_edgeSingle y
  have h := isEquivalence_prod'_comp (edgeArrow Y y (SimplexCategory.mkOfSucc (0 : Fin 2)))
    (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 3)))) (edgeArrow Y y (𝟙 ⦋1⦌))
  rw [hoCat_map_comp_edgeArrow, Category.id_comp,
    show SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 by
      ext i; fin_cases i <;> rfl] at h
  exact isEquivalence_prod'_swap _ _

/-- Chains of three endomorphisms are triples: the first, then the pair of the third and the
second. -/
theorem isEquivalence_edgeTriple :
    ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))).prod'
      ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).prod'
        (edgeArrow Y y (SimplexCategory.δ (2 : Fin 3) ≫
          SimplexCategory.δ (0 : Fin 4))))).IsEquivalence := by
  have := isEquivalence_firstRest y hY.1 (fun _ => hY.2.2 _) 2
  have := isEquivalence_edgePair y hY
  have h := isEquivalence_prod'_comp (edgeArrow Y y (SimplexCategory.mkOfSucc (0 : Fin 3)))
    (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 4)))) (edgePair Y y)
  rw [show SimplexCategory.mkOfSucc (0 : Fin 3) =
      SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) by
    ext i; fin_cases i <;> rfl] at h
  rw [← hoCat_map_comp_edgeArrow y (SimplexCategory.δ (0 : Fin 4)),
    ← hoCat_map_comp_edgeArrow y (SimplexCategory.δ (0 : Fin 4))]
  exact h

/-- Chains of four endomorphisms are quadruples: the first, then the triple of the others. -/
theorem isEquivalence_edgeQuadruple :
    ((edgeArrow Y y (SimplexCategory.mkOfSucc (0 : Fin 4))).prod'
      (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 5))) ⋙
        (edgeArrow Y y (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))).prod'
          ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).prod'
            (edgeArrow Y y (SimplexCategory.δ (2 : Fin 3) ≫
              SimplexCategory.δ (0 : Fin 4)))))).IsEquivalence := by
  have := isEquivalence_firstRest y hY.1 (fun _ => hY.2.2 _) 3
  have := isEquivalence_edgeTriple y hY
  exact isEquivalence_prod'_comp _ _ _

/-- The chains of endomorphisms of a complete fold Segal space satisfy the Segal conditions. -/
theorem isSegalChains : IsSegalChains Y y where
  pair := isEquivalence_edgePair y hY
  triple p q r := by
    have := isEquivalence_edgeTriple y hY
    obtain ⟨T, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
      (F := (edgeArrow Y y (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))).prod'
        ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).prod'
          (edgeArrow Y y (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)))))
      (r, p, q)
    exact ⟨T, ⟨(CategoryTheory.Prod.fst _ _).mapIso ((CategoryTheory.Prod.snd _ _).mapIso e)⟩,
      ⟨(CategoryTheory.Prod.snd _ _).mapIso ((CategoryTheory.Prod.snd _ _).mapIso e)⟩,
      ⟨(CategoryTheory.Prod.fst _ _).mapIso e⟩⟩
  single := (isEquivalence_edgeSingle y).essSurj
  zero := nonempty_hom_chainZero y hY.1

end HigherFusion

end
