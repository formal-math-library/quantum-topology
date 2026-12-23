import Canon.Lemmas.InfinityTwo.ConstantObject
import Canon.Lemmas.LanglandsTheory.Tori.IsofibrationBaseChange

/-!
# Comma objects over a space

The comma object of two maps to a space, one of which is an isofibration, is equivalent to their
pullback, through the constant paths.

## Main results

* `AdditionalLemmas.isEquivalence_of_constantPaths`
* `AdditionalLemmas.exists_isEquivalence_comma`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SimplicialCategory Opposite SSet InfinityCat Limits

namespace AdditionalLemmas

variable {A B K Q : SSet.{u}}

/-- The comma object of two maps is a base change of the comma object of the identity and the second
map. -/
theorem exists_isPullback_comma_id (f : A ⟶ K) (g : B ⟶ K) :
    ∃ r : comma f g ⟶ comma (𝟙 K) g, r ≫ comma.toArrow _ _ = comma.toArrow f g ∧
      r ≫ comma.toProd _ _ = comma.toProd f g ≫ f ▷ B ∧
      IsPullback (comma.toProd f g ≫ fst A B) r f (comma.toProd (𝟙 K) g ≫ fst K B) := by
  have right := FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds (𝟙 K) g
  have outer := FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds f g
  have hw : f ⊗ₘ g = f ▷ B ≫ (𝟙 K ⊗ₘ g) := by
    rw [id_tensorHom, MonoidalCategory.tensorHom_def]
  rw [hw] at outer
  have w := outer.w.trans (Category.assoc _ _ _).symm
  refine ⟨right.lift _ _ w, right.lift_fst _ _ w, right.lift_snd _ _ w, ?_⟩
  have sq : IsPullback (right.lift _ _ w) (comma.toProd f g) (comma.toProd (𝟙 K) g) (f ▷ B) :=
    IsPullback.of_right (by rw [right.lift_fst]; exact outer) (right.lift_snd _ _ w) right
  have sq' : IsPullback (f ▷ B) (fst A B) (fst K B) f :=
    IsPullback.mk' (whiskerRight_fst f B)
      (fun T φ φ' h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _ h₂ (by
        simpa using congrArg (· ≫ snd K B) h₁))
      fun T a b h => ⟨lift b (a ≫ snd K B), by ext : 1 <;> simp [h], by simp⟩
  exact (sq.paste_vert sq').flip

/-- Over a space, the pullback of an isofibration is equivalent to the comma object, through the
constant paths. -/
theorem isEquivalence_of_constantPaths [K.KanComplex] [B.Quasicategory] {f : A ⟶ K}
    (hf : InfinityCat.IsIsofibration f) {g : B ⟶ K} {a : Q ⟶ A} {b : Q ⟶ B}
    (sq : IsPullback a b f g) {c : Q ⟶ comma f g} (hc : c ≫ comma.toProd f g = lift a b)
    (hc' : c ≫ comma.toArrow f g = curry (snd Δ[1] Q ≫ a ≫ f)) : IsEquivalence c := by
  obtain ⟨d, hd, hd'⟩ := exists_comma_lift (𝟙 K) g (snd Δ[1] B ≫ g) g (𝟙 B)
    ((lift_snd_assoc _ _ _).trans (Category.id_comp _)) (lift_snd_assoc _ _ _)
  have : (comma (𝟙 K) g).Quasicategory :=
    (FieldTheoryResults.DefectTriple.isIsofibration_comma_toProd (𝟙 K) g).1
  have hde : IsEquivalence d := by
    refine IsEquivalence.of_comp_right (isEquivalence_of_trivialFibration _ fun n =>
      trivialFibrations_comma_id g _ (MorphismProperty.monomorphisms.infer_property _)) ?_
    rw [reassoc_of% hd', lift_snd]
    exact isEquivalence_of_isIso _
  obtain ⟨r, hr, hr', sq'⟩ := exists_isPullback_comma_id f g
  refine LanglandsTheory.isEquivalence_of_isPullback_precomp
    (LanglandsTheory.isEquivalence_pullbackPrecomp hf hde _) sq sq' ?_ c ?_ ?_
  · rw [reassoc_of% hd', lift_fst]
  · rw [reassoc_of% hc, lift_fst]
  · refine pullback.hom_ext ?_ ?_
    · change (c ≫ r) ≫ comma.toArrow _ _ = (b ≫ d) ≫ comma.toArrow _ _
      rw [Category.assoc, hr, hc', Category.assoc, hd, sq.w]
      exact (congrArg curry (whiskerLeft_snd_assoc _ _ _).symm).trans (curry_natural_left _ _)
    · change (c ≫ r) ≫ comma.toProd _ _ = (b ≫ d) ≫ comma.toProd _ _
      rw [Category.assoc, hr', reassoc_of% hc, Category.assoc, hd', lift_whiskerRight, sq.w,
        comp_lift, Category.comp_id]

/-- The constant paths at the values of a map. -/
theorem comp_constantPaths {X : SSet.{u}} (x : X ⟶ K) :
    x ≫ K.toEHomStdSimplexZero ≫ eHomWhiskerRight SSet
      (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) K = curry (snd Δ[1] X ≫ x) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eHomWhiskerRight SSet _ K)
    (comp_toEHomStdSimplexZero_eq x)).trans ((curry_comp_eHomWhiskerRight_eq _ _).trans
      (congrArg curry ?_)))
  rw [whiskerRight_snd_assoc]

/-- Over a space, a simplicial set with a trivial fibration to the pullback of an isofibration is
equivalent to the comma object, through the constant paths. -/
theorem exists_isEquivalence_comma {X : SSet.{u}} [K.KanComplex] [X.Quasicategory] [B.Quasicategory]
    {f : A ⟶ K} (hf : InfinityCat.IsIsofibration f) {g : B ⟶ K} {a : Q ⟶ A} {b : Q ⟶ B}
    (sq : IsPullback a b f g) {t : X ⟶ Q} (ht : (MorphismProperty.monomorphisms SSet.{u}).rlp t) :
    ∃ s : X ⟶ comma f g, s ≫ comma.toProd _ _ = lift (t ≫ a) (t ≫ b) ∧
      s ≫ comma.toArrow _ _ = (t ≫ a ≫ f) ≫ K.toEHomStdSimplexZero ≫
        eHomWhiskerRight SSet (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) K ∧
      IsEquivalence s := by
  obtain ⟨c, hc, hc'⟩ := exists_comma_lift f g (snd Δ[1] Q ≫ a ≫ f) a b
    ((lift_snd_assoc _ _ _).trans (Category.id_comp _))
    ((lift_snd_assoc _ _ _).trans ((Category.id_comp _).trans sq.w))
  have : Quasicategory Q := (hf.of_isPullback sq).1
  refine ⟨t ≫ c, ?_, ?_, ?_⟩
  · rw [Category.assoc, hc', comp_lift]
  · rw [comp_constantPaths, Category.assoc, hc]
    exact (curry_natural_left _ _).symm.trans (congrArg curry (whiskerLeft_snd_assoc _ _ _))
  · exact (isEquivalence_of_trivialFibration t fun n =>
      ht _ (MorphismProperty.monomorphisms.infer_property _)).comp
        (isEquivalence_of_constantPaths hf sq hc' hc)

end AdditionalLemmas
