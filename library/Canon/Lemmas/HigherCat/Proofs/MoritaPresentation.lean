import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Homotopy
import Canon.HigherCat.DwyerKan.Proofs.CompletionExtension
import Canon.HigherCat.Morita.Proofs
import Canon.HigherCat.MoritaCell
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.ZeroProducts
import Canon.Lemmas.HigherCat.AlgUpleUnique
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.MoritaFreePathCell

/-!
# The higher Morita category exists and is unique

An infinity-category with `n` compatible tensor products and good relative tensor products has a
higher Morita category, and any two of them are equivalent, in such a way that algebras, bimodules
and their maps name the same cells, up to free paths.

## Main results

* `HigherCat.exists_moritaPresentation`: existence.
* `HigherCat.MoritaPresentation.exists_isFreePathCellOf_iff`: uniqueness.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat Limits

namespace HigherCat

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- **The higher Morita category exists** for every infinity-category with `n` compatible tensor
products, each of which has good relative tensor products. -/
theorem exists_moritaPresentation (hp : IsDeltaMonoidal n p)
    (hg : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r) :
    ∃ X : NUpleSimplicialSpace.{u} (n + 1), Nonempty (MoritaPresentation p X) := by
  have h : ∃ X : NUpleSimplicialSpace.{u} (n + 1), IsHigherMoritaCategory p X := by
    cases n with
    | zero =>
      have : SSet.InnerFibration p := hp.isCoCartesianFibration.1
      have : SSet.Quasicategory C := quasicategory_of_innerFibration_nDelta p
      exact ⟨_, (Checks.MoritaMapping.isHigherMoritaCategory_zero_iff p).2
        ⟨𝟙 _, isCompletion_id_hom (Checks.MoritaMapping.isCompleteNFoldSegal_classifyingDiagram C)⟩⟩
    | succ n =>
      have hr : IsUnderlyingMonoidal p 0 (pullback.snd p (NDelta.incl.{u} 0)) :=
        ⟨hp, _, .of_hasPullback _ _⟩
      obtain ⟨-, X, -, hX, -⟩ := exists_isMoritaCategory_proved (n + 1) n.succ_pos p 0 _ hr
        (hg 0 _ _ hr)
      exact ⟨X, hX⟩
  obtain ⟨X, hp, hg, Y, i, ⟨ι, hι⟩, hi⟩ := h
  exact ⟨X, ⟨⟨Y, ι, i, hp, hg, hι, hi⟩⟩⟩

variable {X X' Z : NUpleSimplicialSpace.{u} (n + 1)}

/-- Let the spaces presented by `P` and `Q` map to one space, compatibly with an isomorphism `e` of
the composite algebras up to paths, and let the second map be injective on path components.  Then
the cells for `P` are cells for `Q` of the same chains. -/
theorem MoritaPresentation.IsFreePathCellOf.of_common_target {P : MoritaPresentation p X}
    {Q : MoritaPresentation p X'} {e : P.uple ⟶ Q.uple} (he : e ≫ Q.toMaps = P.toMaps)
    {f : X ⟶ Z} {g : X' ⟶ Z} (hg : ∀ K, IsWeakEquivalence (g.app K))
    (h : ∀ K (a : (((underlyingSegal (n + 1)).obj P.uple).obj K) _⦋0⦌),
      SSet.π₀.mk (((P.toCategory ≫ f).app K).app _ a) =
        SSet.π₀.mk ((((underlyingSegal (n + 1)).map e ≫ Q.toCategory ≫ g).app K).app _ a))
    {K : Fin (n + 1) → SimplexCategory} {x : (X.obj (op K)) _⦋0⦌} {y : (X'.obj (op K)) _⦋0⦌}
    (hxy : SSet.π₀.mk ((f.app (op K)).app _ x) = SSet.π₀.mk ((g.app (op K)).app _ y)) {c}
    (hx : P.IsFreePathCellOf (K := K) c x) : Q.IsFreePathCellOf (K := K) c y := by
  obtain ⟨a, ha, hc⟩ := hx
  refine ⟨(((underlyingSegal (n + 1)).map e).app (op K)).app _ a,
    (hg (op K)).bijective_mapπ₀.1 ?_, ?_⟩
  · exact ((h (op K) a).symm.trans (congrArg (SSet.mapπ₀ (f.app (op K))) ha)).trans hxy
  · have w : (underlyingSegal (n + 1)).map e ≫ (underlyingSegalCounit (n + 1)).app Q.uple ≫
        Q.toMaps = (underlyingSegalCounit (n + 1)).app P.uple ≫ P.toMaps := by
      rw [← he]
      exact (underlyingSegalCounit (n + 1)).naturality_assoc e Q.toMaps
    exact (congrArg (fun t => ((t.app (op K)).app (op ⦋0⦌)) a) w).trans hc

/-- **The higher Morita category is unique.**  Any two spaces presented as the higher Morita
category of `p` map to one space by weak homotopy equivalences at every level.  Points that agree
there up to a path are cells of the same algebras, bimodules and maps. -/
theorem MoritaPresentation.exists_isFreePathCellOf_iff (P : MoritaPresentation p X)
    (Q : MoritaPresentation p X') :
    ∃ (Z : NUpleSimplicialSpace.{u} (n + 1)) (f : X ⟶ Z) (g : X' ⟶ Z),
      (∀ K, IsWeakEquivalence (f.app K)) ∧ (∀ K, IsWeakEquivalence (g.app K)) ∧
        ∀ {K : Fin (n + 1) → SimplexCategory} (x : (X.obj (op K)) _⦋0⦌) (y : (X'.obj (op K)) _⦋0⦌),
          SSet.π₀.mk ((f.app (op K)).app _ x) = SSet.π₀.mk ((g.app (op K)).app _ y) →
            ∀ c : NDelta.over.{u} ((initFunctor n).obj K) ⊗
                SSet.stdSimplex.{u}.obj (K (Fin.last n)) ⟶ C,
              P.IsFreePathCellOf c x ↔ Q.IsFreePathCellOf c y := by
  obtain ⟨e, he⟩ := P.isAlgEmbedding.exists_iso_comp_eq Q.isAlgEmbedding
  let U := underlyingSegal.{u} (n + 1)
  obtain ⟨Z, f, g, -, hf, hg, h⟩ := P.isCompletion.exists_common_target
    (Q.isCompletion.levelwise_comp (f := U.map e.hom) P.isCompletion.1.kanComplex_level
      Q.isCompletion.1.kanComplex_level fun _ => isWeakEquivalence_of_isIso _)
  refine ⟨Z, f, g, hf, hg, fun x y hxy c => ⟨fun hx => hx.of_common_target he hg h hxy,
    fun hy => hy.of_common_target (e := e.inv) ((Iso.inv_comp_eq e).2 he.symm) hf (fun K a => ?_)
      hxy.symm⟩⟩
  have w : U.map e.inv ≫ (U.map e.hom ≫ Q.toCategory) ≫ g = Q.toCategory ≫ g := by
    rw [Category.assoc, ← U.map_comp_assoc, e.inv_hom_id, U.map_id, Category.id_comp]
  refine Eq.trans ?_ (h K (((U.map e.inv).app K).app _ a)).symm
  exact congrArg (fun t => SSet.π₀.mk ((t.app K).app (op ⦋0⦌) a)) w.symm

end HigherCat
