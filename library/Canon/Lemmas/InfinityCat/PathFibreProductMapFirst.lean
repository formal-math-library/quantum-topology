import Canon.DerivedGeometry.IntegralTransform
import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# Base change of path replacements

The fibre product by paths of `f : X ⟶ V` and `g : U ⟶ V` is the strict fibre product of `f` and
the path replacement of `g`.  The latter projects to `V` by a left fibration, so the comparison
by constant paths with the fibre product by paths of that projection and `f` is a homotopy
equivalence on the fibres over the base.

## Main results

* `InfinityCat.pathFibreProduct.isPullback_mapFirst`
* `InfinityCat.pathFibreProduct.isWeakEquivalence_fibre_lift_mapFirst`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet

noncomputable section

namespace InfinityCat

/-- A map with an inverse up to homotopy over the base is a weak homotopy equivalence on the
fibres. -/
theorem isWeakEquivalence_fibre_of_homotopyInverse {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}
    (a : X ⟶ Y) (ha : a ≫ q = p) (b : Y ⟶ X) (hb : b ≫ p = q)
    (Φ : X ⊗ Δ[1] ⟶ X) (hΦ₀ : ι₀ ≫ Φ = 𝟙 X) (hΦ₁ : ι₁ ≫ Φ = a ≫ b)
    (hΦ : Φ ≫ p = CartesianMonoidalCategory.fst _ _ ≫ p)
    (Ψ : Y ⊗ Δ[1] ⟶ Y) (hΨ₀ : ι₀ ≫ Ψ = 𝟙 Y) (hΨ₁ : ι₁ ≫ Ψ = b ≫ a)
    (hΨ : Ψ ≫ q = CartesianMonoidalCategory.fst _ _ ≫ q) (s : B _⦋0⦌) :
    HigherCat.IsWeakEquivalence
      (pullback.map p (SSet.const (X := Δ[0]) s) q (SSet.const s) a (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans ha.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let c : (Δ[0] : SSet.{u}) ⟶ B := SSet.const s
  let a' := pullback.map p c q c a (𝟙 _) (𝟙 _) ((Category.comp_id _).trans ha.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  let b' := pullback.map q c p c b (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hb.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  let H : pullback p c ⊗ Δ[1] ⟶ pullback p c :=
    pullback.lift ((pullback.fst p c ▷ Δ[1]) ≫ Φ)
      (CartesianMonoidalCategory.fst _ _ ≫ pullback.snd p c)
      (by simp only [Category.assoc, hΦ, whiskerRight_fst_assoc, pullback.condition])
  let H' : pullback q c ⊗ Δ[1] ⟶ pullback q c :=
    pullback.lift ((pullback.fst q c ▷ Δ[1]) ≫ Ψ)
      (CartesianMonoidalCategory.fst _ _ ≫ pullback.snd q c)
      (by simp only [Category.assoc, hΨ, whiskerRight_fst_assoc, pullback.condition])
  refine HigherCat.isWeakEquivalence_of_homotopyInverse a' b'
    (HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyMk H ?_ ?_)).symm
    (HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyMk H' ?_ ?_)).symm
  all_goals refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  all_goals simp only [H, H', a', b', pullback.map, Category.assoc, Category.id_comp]
  · rw [pullback.lift_fst, ι₀_comp_assoc, hΦ₀, Category.comp_id]
  · rw [pullback.lift_fst, ι₁_comp_assoc, hΦ₁, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.assoc]
  · rw [pullback.lift_fst, ι₀_comp_assoc, hΨ₀, Category.comp_id]
  · rw [pullback.lift_fst, ι₁_comp_assoc, hΨ₁, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.assoc]

namespace pathFibreProduct

variable {B : SSet.{u}} {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V)

/-- The map to the path replacement keeps the point of `U`. -/
theorem mapFirst_snd : mapFirst f g ≫ snd (𝟙 V) g = snd f g := by
  ext1
  change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.snd V.hom U.hom =
    pullback.fst _ _ ≫ pullback.snd X.hom U.hom
  exact (pullback.lift_fst_assoc _ _ _ _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)))

/-- The map to the path replacement keeps the path. -/
theorem mapFirst_homotopy :
    ((mapFirst f g).left ▷ Δ[1]) ≫ homotopy (𝟙 V) g = homotopy f g := by
  change (pullback.lift _ _ _ ▷ Δ[1]) ≫ pullback.snd _ _ ▷ Δ[1] ≫ VerticalPath.ev V.hom = _
  exact (comp_whiskerRight_assoc _ _ _ _).symm.trans
    (congrArg (fun m => m ▷ Δ[1] ≫ VerticalPath.ev V.hom) (pullback.lift_snd _ _ _))

/-- **Base change of a path replacement.** -/
theorem isPullback_mapFirst :
    IsPullback (mapFirst f g).left (fst f g).left (fst (𝟙 V) g).left f.left := by
  let i : pullback X.hom U.hom ⟶ pullback V.hom U.hom :=
    pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _)
      (by rw [Category.assoc, Over.w f, pullback.condition])
  have h₁ : IsPullback i (pullback.fst X.hom U.hom) (pullback.fst V.hom U.hom) f.left := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback V.hom U.hom).flip
    rw [pullback.lift_snd, Over.w f]
    exact (IsPullback.of_hasPullback X.hom U.hom).flip
  have hi : i ≫ imagesOfPair (𝟙 V) g = imagesOfPair f g := by
    unfold imagesOfPair
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Over.id_left, Category.comp_id]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact (pullback.lift_snd_assoc _ _ _ _)
  have h₂ : IsPullback (mapFirst f g).left (pullback.fst (imagesOfPair f g) (VerticalPath.ends _))
      (pullback.fst (imagesOfPair (𝟙 V) g) (VerticalPath.ends _)) i := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (imagesOfPair (𝟙 V) g) (VerticalPath.ends _)).flip
    rw [hi]
    exact (congrArg (fun m => IsPullback m _ _ _) (pullback.lift_snd _ _ _)).mpr
      (IsPullback.of_hasPullback (imagesOfPair f g) (VerticalPath.ends V.hom)).flip
  exact h₂.paste_vert h₁

/-- The start of the paths of a path replacement is a left fibration. -/
theorem leftFibrations_fst_id (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) :
    leftFibrations (fst (𝟙 V) g).left :=
  leftHornInclusions.{u}.rlp.comp_mem _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hV.leftFibrations_ends)
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hU)

/-- **Comparison with the fibre product along the path replacement.** The map by constant paths
is a weak homotopy equivalence on the fibres over the base. -/
theorem isWeakEquivalence_fibre_lift_mapFirst (hU : leftFibrations U.hom)
    (hV : leftFibrations V.hom) (s : B _⦋0⦌) :
    HigherCat.IsWeakEquivalence
      (pullback.map (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) s)
        (pathFibreProduct (fst (𝟙 V) g) f).hom (SSet.const s)
        (lift (mapFirst f g) (fst f g) (mapFirst_fst f g)).left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let T := pathFibreProduct f g
  let S := strict (fst (𝟙 V) g) f
  let i : T.left ≅ S.left := (isPullback_mapFirst f g).isoPullback
  have hiS : i.hom ≫ S.hom = T.hom := by
    refine ((isPullback_mapFirst f g).isoPullback_hom_fst_assoc _).trans ?_
    exact Over.w (mapFirst f g)
  have he : (lift (mapFirst f g) (fst f g) (mapFirst_fst f g)).left =
      i.hom ≫ (ofStrict (fst (𝟙 V) g) f).left := by
    have hl := lift_projections (mapFirst f g) (fst f g) (mapFirst_fst f g)
    have hs := lift_projections (T := S)
      (Over.homMk (pullback.fst (fst (𝟙 V) g).left f.left) rfl)
      (Over.homMk (pullback.snd (fst (𝟙 V) g).left f.left) (by
        change _ ≫ X.hom = pullback.fst _ _ ≫ _
        rw [← Over.w f, ← Over.w (fst (𝟙 V) g), pullback.condition_assoc]))
      (Over.OverMorphism.ext pullback.condition)
    refine hom_ext ?_ ?_ ?_
    · rw [hl.1, Category.assoc]
      exact ((congrArg (i.hom ≫ ·) hs.1).trans (IsPullback.isoPullback_hom_fst _)).symm
    · rw [hl.2.1, Category.assoc]
      exact ((congrArg (i.hom ≫ ·) hs.2.1).trans (IsPullback.isoPullback_hom_snd _)).symm
    · rw [hl.2.2, comp_whiskerRight, Category.assoc]
      refine ((congrArg (i.hom ▷ Δ[1] ≫ ·) hs.2.2).trans ?_).symm
      rw [whiskerRight_fst_assoc]
      exact congrArg (_ ≫ ·) (IsPullback.isoPullback_hom_fst_assoc _ _)
  obtain ⟨r, -, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    exists_strictification (fst (𝟙 V) g) f (leftFibrations_fst_id g hU hV)
  refine isWeakEquivalence_fibre_of_homotopyInverse _ (Over.w _) (r.left ≫ i.inv) ?_
    ((i.hom ▷ Δ[1]) ≫ Φ ≫ i.inv) ?_ ?_ ?_ Ψ hΨ₀ ?_ hΨ s
  · rw [Category.assoc, ← hiS, i.inv_hom_id_assoc, Over.w r]
  · rw [ι₀_comp_assoc, reassoc_of% hΦ₀, i.hom_inv_id]
  · rw [ι₁_comp_assoc, reassoc_of% hΦ₁, he, Category.assoc]
  · rw [Category.assoc, Category.assoc, ← hiS, i.inv_hom_id_assoc, hΦ, whiskerRight_fst_assoc]
  · rw [hΨ₁, he, Category.assoc, i.inv_hom_id_assoc]

end pathFibreProduct

end InfinityCat
