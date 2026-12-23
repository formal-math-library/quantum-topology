import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CommaGroupoid

/-!
# Equivalent maps have equivalent comma objects

The comma object of two maps is a base change of the isofibration that sends an arrow to its two
ends. So an equivalence between two pairs of maps gives an equivalence between their comma objects.

## Main results

* `AdditionalLemmas.isEquivalence_of_isPullback_square`: equivalent base changes.
* `AdditionalLemmas.isEquivalence_comma_map`, `AdditionalLemmas.exists_comma_map`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace AdditionalLemmas

/-- Base changes of isofibrations along equivalent maps are equivalent. -/
theorem isEquivalence_of_isPullback_square {B B' X Y R R' P P' : SSet.{u}} [Quasicategory R]
    {q : X ⟶ B} {q' : Y ⟶ B'} (hq : InfinityCat.IsIsofibration q)
    (hq' : InfinityCat.IsIsofibration q')
    {f : X ⟶ Y} {g : B ⟶ B'} (hf : IsEquivalence f) (hg : IsEquivalence g) (w : f ≫ q' = q ≫ g)
    {r : R ⟶ B} {r' : R' ⟶ B'} {h : R ⟶ R'} (hh : IsEquivalence h) (w' : r ≫ g = h ≫ r')
    {a : P ⟶ X} {b : P ⟶ R} (sq : IsPullback a b q r) {a' : P' ⟶ Y} {b' : P' ⟶ R'}
    (sq' : IsPullback a' b' q' r') {m : P ⟶ P'} (hm : m ≫ a' = a ≫ f) (hm' : m ≫ b' = b ≫ h) :
    IsEquivalence m := by
  have := hg.1
  let sq₁ := IsPullback.of_hasPullback q' g
  have hs : InfinityCat.IsIsofibration (pullback.snd q' g) := hq'.of_isPullback sq₁
  have hP : IsEquivalence (pullback.fst q' g) :=
    LanglandsTheory.isEquivalence_of_isPullback_precomp
      (LanglandsTheory.isEquivalence_pullbackPrecomp hq' hg (𝟙 B')) sq₁ (IsPullback.id_horiz q')
      (Category.comp_id g).symm _ (Category.comp_id _) pullback.condition
  have ha : IsEquivalence (pullback.lift f q w) := hP.of_comp_right (by rwa [pullback.lift_fst])
  have := hq.2.2.1
  have := hs.2.2.1
  have hF := ha.isEquivalenceOver_of_isIsofibration hq hs (pullback.lift_snd _ _ _)
  let sq₂ := IsPullback.of_hasPullback (pullback.snd q' g) r
  have h₁ : IsEquivalence (sq₂.lift (a ≫ pullback.lift f q w) b (by
      rw [Category.assoc, pullback.lift_snd, sq.w])) :=
    hF.isEquivalence_baseChange sq sq₂ (sq₂.lift_fst _ _ _) (sq₂.lift_snd _ _ _)
  let sq₃ := (sq₂.flip.paste_vert sq₁.flip).flip
  have e : (pullback.fst _ _ ≫ pullback.fst _ _) ≫ q' =
      (pullback.snd (pullback.snd q' g) r ≫ h) ≫ r' := by
    rw [Category.assoc, Category.assoc, ← w', pullback.condition, pullback.condition_assoc]
  have h₂ : IsEquivalence (sq'.lift _ _ e) :=
    LanglandsTheory.isEquivalence_of_isPullback_precomp
      (LanglandsTheory.isEquivalence_pullbackPrecomp hq' hh r') sq₃ sq' w' _ (sq'.lift_fst _ _ _)
      (sq'.lift_snd _ _ _)
  refine (congrArg IsEquivalence (sq'.hom_ext ?_ ?_)).mp (h₁.comp h₂)
  · rw [Category.assoc, sq'.lift_fst, sq₂.lift_fst_assoc, Category.assoc, pullback.lift_fst, hm]
  · rw [Category.assoc, sq'.lift_snd, sq₂.lift_snd_assoc, hm']

/-- The ends of arrows are natural. -/
theorem map_arrowEnds {K K' : SSet.{u}} (k : K ⟶ K') :
    (ihom Δ[1]).map k ≫ lift (arrowEnd K' 0) (arrowEnd K' 1) =
      lift (arrowEnd K 0) (arrowEnd K 1) ≫ (k ⊗ₘ k) := by
  have h (i : Fin 2) : (ihom Δ[1]).map k ≫ arrowEnd K' i = arrowEnd K i ≫ k := rfl
  rw [comp_lift, h, h, lift_map]

/-- **Equivalent pairs of maps have equivalent comma objects.** -/
theorem isEquivalence_comma_map {A A' B B' K K' : SSet.{u}} {f : A ⟶ K} {g : B ⟶ K} {f' : A' ⟶ K'}
    {g' : B' ⟶ K'} {a : A ⟶ A'} {b : B ⟶ B'} {k : K ⟶ K'} (ha : IsEquivalence a)
    (hb : IsEquivalence b) (hk : IsEquivalence k) (wf : f ≫ k = a ≫ f') (wg : g ≫ k = b ≫ g')
    {m : comma f g ⟶ comma f' g'}
    (hm : m ≫ comma.toArrow f' g' = comma.toArrow f g ≫ (ihom Δ[1]).map k)
    (hm' : m ≫ comma.toProd f' g' = comma.toProd f g ≫ (a ⊗ₘ b)) : IsEquivalence m := by
  obtain ⟨_, _, -⟩ := id ha
  obtain ⟨_, _, -⟩ := id hb
  obtain ⟨_, _, -⟩ := id hk
  have := quasicategory_tensorObj A B
  refine isEquivalence_of_isPullback_square (isIsofibration_arrowEnds K)
    (isIsofibration_arrowEnds K') (hk.ihom_map Δ[1])
    (LanglandsTheory.isEquivalence_tensorHom hk hk) (map_arrowEnds k)
    (LanglandsTheory.isEquivalence_tensorHom ha hb) ?_
    (FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds f g)
    (FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds f' g') hm hm'
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, wf, wg]

/-- Maps of pairs of maps give maps of comma objects. -/
theorem exists_comma_map {A A' B B' K K' : SSet.{u}} {f : A ⟶ K} {g : B ⟶ K} {f' : A' ⟶ K'}
    {g' : B' ⟶ K'} {a : A ⟶ A'} {b : B ⟶ B'} {k : K ⟶ K'} (wf : f ≫ k = a ≫ f')
    (wg : g ≫ k = b ≫ g') :
    ∃ m : comma f g ⟶ comma f' g', m ≫ comma.toArrow f' g' = comma.toArrow f g ≫ (ihom Δ[1]).map k ∧
      m ≫ comma.toProd f' g' = comma.toProd f g ≫ (a ⊗ₘ b) := by
  have sq := FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds f g
  have sq' := FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds f' g'
  have w : (comma.toArrow f g ≫ (ihom Δ[1]).map k) ≫ lift (arrowEnd K' 0) (arrowEnd K' 1) =
      (comma.toProd f g ≫ (a ⊗ₘ b)) ≫ (f' ⊗ₘ g') := by
    refine (Category.assoc _ _ _).trans ((congrArg (comma.toArrow f g ≫ ·) (map_arrowEnds k)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (k ⊗ₘ k)) sq.w).trans
        ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))))
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, wf, wg]
  exact ⟨sq'.lift _ _ w, sq'.lift_fst _ _ w, sq'.lift_snd _ _ w⟩

end AdditionalLemmas
