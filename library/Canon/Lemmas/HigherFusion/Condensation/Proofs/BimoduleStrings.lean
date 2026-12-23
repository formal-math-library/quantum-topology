import Canon.HigherFusion.Condensation.Envelope.Proofs.SegalMonads
import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Strict
import Canon.Lemmas.HigherCat.ComponentCategory
import Canon.Lemmas.HigherFusion.Condensation.Proofs.TensorMonad

/-!
# Strings of two bimodules

The bimodules of a locally condensation complete category form a Segal space. So two composable
bimodules are the short edges of a string, and its long edge, their composite, is unique up to
equivalence. In a chain of condensations and of arrows `ν` the composite of the bimodules of `ν₀₁`
and `ν₁₂` is the bimodule of the composite of these arrows.

## Main results

* `HigherFusion.Condensation.exists_string`: composable bimodules have a composite.
* `HigherFusion.Condensation.π₀_mk_string_eq`: a string is determined by its short edges.
* `HigherFusion.Condensation.π₀_mk_chainBimodule_eq`: composites in a chain.
* `HigherFusion.Condensation.toStrict_precomp`: restrictions of coherent strings as strict maps.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

section Strict

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}}

/-- The strict map of a coherent transformation, as a vertex of the mapping space. -/
theorem ofHom_toStrict (φ : (coherentNat F G) _⦋0⦌) :
    Canon.mapSpace.ofHom (toStrict φ) = (Bridge.coherentNatIso F G).hom.app (op ⦋0⦌) φ := by
  have h : pointProjection F ≫ pointSection F = 𝟙 _ := by
    ext d : 2
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp [pointProjection, pointSection]
  change pointProjection F ≫ pointSection F ≫ Bridge.coherentEquiv F G _ φ = _
  rw [← Category.assoc, h, Category.id_comp]
  rfl

/-- Precomposition with a strict map is composition. -/
theorem toStrict_precomp (f : F' ⟶ F) (φ : (coherentNat F G) _⦋0⦌) :
    toStrict ((coherentNat.precomp f G).app (op ⦋0⦌) φ) = f ≫ toStrict φ := by
  refine Canon.mapSpace.ofHom_injective ?_
  rw [ofHom_toStrict, ← Canon.mapSpace.precomp_ofHom, ofHom_toStrict]
  exact congrArg (fun t => t.app (op ⦋0⦌) φ) (Bridge.precomp_coherentNatIso f G)

end Strict

section Segal

variable {S : SimplicialObject SSet.{u}}

/-- Two points of level `2` of a Segal space with the same short edges are joined by a path. -/
theorem π₀_mk_eq_of_shortEdges (hS : IsSegalSpace S) {t t' : (S _⦋2⦌) _⦋0⦌}
    (h₂ : (S.δ (2 : Fin 3)).app (op ⦋0⦌) t = (S.δ (2 : Fin 3)).app (op ⦋0⦌) t')
    (h₀ : (S.δ (0 : Fin 3)).app (op ⦋0⦌) t = (S.δ (0 : Fin 3)).app (op ⦋0⦌) t') :
    SSet.π₀.mk t = SSet.π₀.mk t' := by
  have := hS.1 0
  have := hS.1 1
  have hP := hS.isHomotopyPullback_δ
  have hc : ∀ {i : Fin 3}, (S.δ i).app (op ⦋0⦌) t = (S.δ i).app (op ⦋0⦌) t' →
      SSet.yonedaEquiv.symm t ≫ S.δ i = SSet.yonedaEquiv.symm t' ≫ S.δ i := fun h =>
    (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg SSet.yonedaEquiv.symm h).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  refine hP.isWeakEquivalence_lift.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk ?_
  have key : SSet.yonedaEquiv.symm t ≫ hoPullback.lift hP.w =
      SSet.yonedaEquiv.symm t' ≫ hoPullback.lift hP.w :=
    (hoPullback.comp_lift hP.w _).trans ((hoPullback.lift_congr _ (hc h₂) (hc h₀)).trans
      (hoPullback.comp_lift hP.w _).symm)
  have := congrArg SSet.yonedaEquiv key
  rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at this

/-- In a Segal space two points of level `1` of which the first ends where the second begins, up to
a path, are up to paths the short edges of a point of level `2`. -/
theorem exists_shortEdges (hS : IsSegalSpace S) {p q : (S _⦋1⦌) _⦋0⦌}
    (h : SSet.π₀.mk ((S.δ (0 : Fin 2)).app (op ⦋0⦌) p) =
      SSet.π₀.mk ((S.δ (1 : Fin 2)).app (op ⦋0⦌) q)) :
    ∃ t : (S _⦋2⦌) _⦋0⦌, SSet.π₀.mk ((S.δ (2 : Fin 3)).app (op ⦋0⦌) t) = SSet.π₀.mk p ∧
      SSet.π₀.mk ((S.δ (0 : Fin 3)).app (op ⦋0⦌) t) = SSet.π₀.mk q := by
  have := hS.1 0
  have := hS.1 1
  have hP := hS.isHomotopyPullback_δ
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge _ _).2 (nonempty_edge_of_π₀_mk_eq _ h)
  let z : Δ[0] ⟶ hoPullback (S.δ (0 : Fin 2)) (S.δ (1 : Fin 2)) :=
    hoPullback.mk (SSet.const p) (SSet.const q) c
      (by rw [SSet.const_comp, h₀]) (by rw [SSet.const_comp, h₁])
  obtain ⟨t, ht⟩ := hP.isWeakEquivalence_lift.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv z))
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective t
  rw [SSet.mapπ₀_mk] at ht
  refine ⟨t, ?_, ?_⟩
  · have := congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) ht
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, hoPullback.mk_fst,
      SSet.yonedaEquiv_const] at this
    refine Eq.trans (congrArg SSet.π₀.mk ?_) this
    exact (congrArg (fun f => f.app (op ⦋0⦌) t) (hoPullback.lift_fst hP.w)).symm
  · have := congrArg (SSet.mapπ₀ (hoPullback.snd _ _)) ht
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, hoPullback.mk_snd,
      SSet.yonedaEquiv_const] at this
    refine Eq.trans (congrArg SSet.π₀.mk ?_) this
    exact (congrArg (fun f => f.app (op ⦋0⦌) t) (hoPullback.lift_snd hP.w)).symm

end Segal

variable {n : ℕ}

/-- **Composable bimodules have a composite.** Two bimodules of a locally condensation complete
category of which the first ends where the second begins are, up to paths, the short edges of a
string. -/
theorem exists_string {C : NUpleSimplicialSpace.{u} (n + 1)} (hC : IsCompleteNFoldSegal C)
    (lC : IsLocallyCondensationComplete C)
    {p q : ((monadsAndBimodules C).obj (op (firstIndex n ⦋1⦌))) _⦋0⦌}
    (h : SSet.π₀.mk (((monadsAndBimodules C).map
        (firstHom n (SimplexCategory.δ (0 : Fin 2))).op).app (op ⦋0⦌) p) =
      SSet.π₀.mk (((monadsAndBimodules C).map
        (firstHom n (SimplexCategory.δ (1 : Fin 2))).op).app (op ⦋0⦌) q)) :
    ∃ t : ((monadsAndBimodules C).obj (op (firstIndex n ⦋2⦌))) _⦋0⦌,
      SSet.π₀.mk (((monadsAndBimodules C).map
        (firstHom n (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) t) = SSet.π₀.mk p ∧
      SSet.π₀.mk (((monadsAndBimodules C).map
        (firstHom n (SimplexCategory.δ (0 : Fin 3))).op).app (op ⦋0⦌) t) = SSet.π₀.mk q :=
  exists_shortEdges (isSegalSpace_zeroSlice_of_isNFoldSegal
    (isNFoldSegal_monadsAndBimodules_of_isLocallyCondensationComplete ⟨C, hC⟩ lC)) h

/-- In a locally condensation complete category two strict strings of two bimodules with the same
short edges are equivalent. -/
theorem π₀_mk_string_eq {K : NUpleSimplicialSpace.{u} (n + 1)} (hK : IsCompleteNFoldSegal K)
    (lK : IsLocallyCondensationComplete K)
    {F F' : (walkingBimoduleStrings.{u} n).obj (firstIndex n ⦋2⦌) ⟶ K}
    (h₂ : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (2 : Fin 3))) ≫ F =
      (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (2 : Fin 3))) ≫ F')
    (h₀ : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (0 : Fin 3))) ≫ F =
      (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (0 : Fin 3))) ≫ F') :
    SSet.π₀.mk (coherentNat.ofNatTrans F) = SSet.π₀.mk (coherentNat.ofNatTrans F') :=
  π₀_mk_eq_of_shortEdges (isSegalSpace_zeroSlice_of_isNFoldSegal
    (isNFoldSegal_monadsAndBimodules_of_isLocallyCondensationComplete ⟨K, hK⟩ lK))
    (t := coherentNat.ofNatTrans F) (t' := coherentNat.ofNatTrans F')
    ((coherentNat.precomp_ofNatTrans _ _).trans
      ((congrArg coherentNat.ofNatTrans h₂).trans (coherentNat.precomp_ofNatTrans _ _).symm))
    ((coherentNat.precomp_ofNatTrans _ _).trans
      ((congrArg coherentNat.ofNatTrans h₀).trans (coherentNat.precomp_ofNatTrans _ _).symm))

/-- **Composites in a chain.** Let `b` be the composite of the bimodules `b₁` and `b₂`, in a string
`F`. In a locally condensation complete category with a chain `G` that gives the images of `b₁` and
`b₂`, the image of `b` is the bimodule that the composite of the arrows `ν` of the chain gives. -/
theorem π₀_mk_chainBimodule_eq {C K : NUpleSimplicialSpace.{u} (n + 1)}
    (hK : IsCompleteNFoldSegal K) (lK : IsLocallyCondensationComplete K) (j : C ⟶ K)
    (F : (walkingBimoduleStrings.{u} n).obj (firstIndex n ⦋2⦌) ⟶ C)
    {b₁ b₂ b : walkingBimodules.{u} n ⟶ C}
    (hb₁ : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (2 : Fin 3))) ≫ F = b₁)
    (hb₂ : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (0 : Fin 3))) ≫ F = b₂)
    (hb : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (1 : Fin 3))) ≫ F = b)
    (G : (walkingChains.{u} n).obj (firstIndex n ⦋2⦌) ⟶ K)
    (e₁ : chainBimodule G (SimplexCategory.δ (2 : Fin 3)) = b₁ ≫ j)
    (e₂ : chainBimodule G (SimplexCategory.δ (0 : Fin 3)) = b₂ ≫ j) :
    SSet.π₀.mk (coherentNat.ofNatTrans (chainBimodule G (SimplexCategory.δ (1 : Fin 3)))) =
      SSet.π₀.mk (coherentNat.ofNatTrans (b ≫ j)) := by
  subst hb₁ hb₂ hb
  have h := congrArg (SSet.mapπ₀ (coherentNat.precomp ((walkingBimoduleStrings.{u} n).map
    (firstHom n (SimplexCategory.δ (1 : Fin 3)))) K))
      (π₀_mk_string_eq hK lK (F := (walkingBimoduleStringsι n).app _ ≫ G) (F' := F ≫ j) e₁ e₂)
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
    coherentNat.precomp_ofNatTrans] at h

end HigherFusion.Condensation
