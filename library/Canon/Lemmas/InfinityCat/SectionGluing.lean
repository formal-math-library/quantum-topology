import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionPairs

/-!
# Restriction of sections to two parts

Sections over the union of two parts of a simplicial set are pairs of sections over the parts that
agree over their intersection.  So restriction of sections to both parts at once is an isofibration
to such pairs.

## Main results

* `InfinityCat.isPushout_intoUnion`: a union is glued from its parts;
* `InfinityCat.isIsofibration_restrict`: restriction to one part;
* `InfinityCat.isIsofibration_of_isPullback_restrict`: restriction to two parts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed Opposite Limits
open FieldTheoryResults.DefectTriple

noncomputable section

namespace InfinityCat

variable {P Q R K V S : SSet.{u}} {q : V ⟶ S} {v : K ⟶ S} {u₁ : P ⟶ S} {u₂ : Q ⟶ S}
  {C : Set (((ihom K).obj V) _⦋0⦌)} {A : Set (((ihom P).obj V) _⦋0⦌)}
  {B : Set (((ihom Q).obj V) _⦋0⦌)} {i : P ⟶ K} {j : Q ⟶ K} {a : R ⟶ P} {b : R ⟶ Q}

/-- The union of two parts is glued along their intersection. -/
theorem isPushout_intoUnion [Mono i] [Mono j] (sq : IsPullback a b i j) :
    IsPushout a b (intoUnion₁ i j) (intoUnion₂ i j) := by
  refine IsPushout.of_forall_isPushout_app fun d => ?_
  refine Types.isPushout_of_isPullback_of_mono
    (k := (Subcomplex.range i ⊔ Subcomplex.range j).ι.app d) (r' := i.app d) (b' := j.app d)
    (sq.map ((evaluation _ _).obj d)) rfl rfl ?_ fun _ _ _ _ h =>
      (mono_iff_injective (j.app d)).1 inferInstance h
  refine Set.eq_univ_of_forall fun ⟨_, hx⟩ => ?_
  rcases id hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

/-- Restriction of sections to a part is an isofibration. -/
theorem isIsofibration_restrict [Mono i] [InnerFibration q] [Quasicategory S] (h₁ : i ≫ v = u₁)
    (hA : ∀ s ∈ C, (sections q v).obj (op ⦋0⦌) s → ((pre i).app V).app _ s ∈ A)
    (hC : ∀ x y : ((ihom K).obj V) _⦋0⦌, AreNaturallyEquivalentOver q
      ((homVertexEquiv K V).symm x) ((homVertexEquiv K V).symm y) → x ∈ C → y ∈ C) :
    IsIsofibration (SectionKan.restrict (q := q) i h₁ hA) :=
  ⟨SectionKan.quasicategory_fullSections q v C, SectionKan.quasicategory_fullSections q u₁ A,
    innerFibration_restrict i h₁ hA, fun x _ f ⟨hf⟩ =>
      have := SectionKan.quasicategory_fullSections q v C
      have ⟨x', e, he, h⟩ := exists_invertible_lift i h₁ hA hC x f
        (CoreKan.isInvertibleEdge_of_invStruct hf)
      ⟨x', e, he.nonempty_invStruct, h⟩⟩

/-- Sections over a union are pairs of sections over its parts that agree over the intersection. -/
theorem isPullback_restrict_union [Mono i] [Mono j] (sq : IsPullback a b i j) (h₁ : i ≫ v = u₁)
    (h₂ : j ≫ v = u₂)
    {r₁ : (fullSections q ((Subcomplex.range i ⊔ Subcomplex.range j).ι ≫ v)
      (pairCondition i j A B) : SSet.{u}) ⟶ (fullSections q u₁ A : SSet.{u})}
    {r₂ : (fullSections q ((Subcomplex.range i ⊔ Subcomplex.range j).ι ≫ v)
      (pairCondition i j A B) : SSet.{u}) ⟶ (fullSections q u₂ B : SSet.{u})}
    (hr₁ : r₁ ≫ (fullSections q u₁ A).ι = Subcomplex.ι _ ≫ (pre (intoUnion₁ i j)).app V)
    (hr₂ : r₂ ≫ (fullSections q u₂ B).ι = Subcomplex.ι _ ≫ (pre (intoUnion₂ i j)).app V) :
    IsPullback r₁ r₂ ((fullSections q u₁ A).ι ≫ (pre a).app V)
      ((fullSections q u₂ B).ι ≫ (pre b).app V) := by
  have hc : ∀ {L : SSet.{u}} (w : L ⟶ S) (D : Set (((ihom L).obj V) _⦋0⦌)),
      (fullSections q w D).ι ≫ (ihom L).map q = SSet.const (homVertexEquiv L S w) := fun w D => by
    rw [← Subcomplex.homOfLE_ι (inf_le_left : fullSections q w D ≤ sections q w), Category.assoc,
      fibre_ι_comp, comp_const]
  have hV := (isPullback_pre (C := V) (isPushout_intoUnion sq)).flip
  have hS := (isPullback_pre (C := S) (isPushout_intoUnion sq)).flip
  refine IsPullback.mk' ?_ (fun T x y hx hy => ?_) fun T x y h => ?_
  · rw [reassoc_of% hr₁, reassoc_of% hr₂, hV.w]
  · refine (cancel_mono (Subcomplex.ι _)).1 (hV.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, ← hr₁, reassoc_of% hx]
    · rw [Category.assoc, Category.assoc, ← hr₂, reassoc_of% hy]
  · rw [← Category.assoc, ← Category.assoc] at h
    have hr : Subcomplex.range (hV.lift _ _ h) ≤ fullSections q
        ((Subcomplex.range i ⊔ Subcomplex.range j).ι ≫ v) (pairCondition i j A B) := by
      refine le_inf (range_le_fibre _ _ _ (hS.hom_ext ?_ ?_)) (range_le_fullSubcomplex _ fun w =>
        ⟨?_, ?_⟩)
      · rw [Category.assoc, (pre (intoUnion₁ i j)).naturality q, hV.lift_fst_assoc, Category.assoc,
          hc, comp_const, const_comp, pre_app_homVertexEquiv, Subcomplex.lift_ι_assoc, h₁]
      · rw [Category.assoc, (pre (intoUnion₂ i j)).naturality q, hV.lift_snd_assoc, Category.assoc,
          hc, comp_const, const_comp, pre_app_homVertexEquiv, Subcomplex.lift_ι_assoc, h₂]
      · rw [← NatTrans.comp_app_apply, hV.lift_fst]
        exact (vertex_mem_fullSubcomplex_iff _).1 (x.app _ w).2.2
      · rw [← NatTrans.comp_app_apply, hV.lift_snd]
        exact (vertex_mem_fullSubcomplex_iff _).1 (y.app _ w).2.2
    refine ⟨Subcomplex.lift _ hr, ?_, ?_⟩
    · rw [← cancel_mono (fullSections q u₁ A).ι, Category.assoc, hr₁, Subcomplex.lift_ι_assoc,
        hV.lift_fst]
    · rw [← cancel_mono (fullSections q u₂ B).ι, Category.assoc, hr₂, Subcomplex.lift_ι_assoc,
        hV.lift_snd]

/-- **Restriction of sections to two parts** is an isofibration to the pairs of sections over the
parts that agree over the intersection. -/
theorem isIsofibration_of_isPullback_restrict [Mono i] [Mono j] [InnerFibration q]
    [Quasicategory S] (sq : IsPullback a b i j) (h₁ : i ≫ v = u₁) (h₂ : j ≫ v = u₂)
    (hA : ∀ s ∈ C, (sections q v).obj (op ⦋0⦌) s → ((pre i).app V).app _ s ∈ A)
    (hB : ∀ s ∈ C, (sections q v).obj (op ⦋0⦌) s → ((pre j).app V).app _ s ∈ B)
    (hC : ∀ x y : ((ihom K).obj V) _⦋0⦌, AreNaturallyEquivalentOver q
      ((homVertexEquiv K V).symm x) ((homVertexEquiv K V).symm y) → x ∈ C → y ∈ C)
    {Y : SSet.{u}} {y₁ : Y ⟶ (fullSections q u₁ A : SSet.{u})}
    {y₂ : Y ⟶ (fullSections q u₂ B : SSet.{u})}
    (hY : IsPullback y₁ y₂ ((fullSections q u₁ A).ι ≫ (pre a).app V)
      ((fullSections q u₂ B).ι ≫ (pre b).app V))
    {G : (fullSections q v C : SSet.{u}) ⟶ Y}
    (hG₁ : G ≫ y₁ ≫ (fullSections q u₁ A).ι = (fullSections q v C).ι ≫ (pre i).app V)
    (hG₂ : G ≫ y₂ ≫ (fullSections q u₂ B).ι = (fullSections q v C).ι ≫ (pre j).app V) :
    IsIsofibration G := by
  have hU := isPullback_restrict_union (q := q) (A := A) (B := B) sq h₁ h₂
    (SectionKan.restrict_ι (q := q) (intoUnion₁ i j) (by rw [Subcomplex.lift_ι_assoc, h₁])
      fun _ hs _ => hs.1)
    (SectionKan.restrict_ι (q := q) (intoUnion₂ i j) (by rw [Subcomplex.lift_ι_assoc, h₂])
      fun _ hs _ => hs.2)
  have hr := isIsofibration_restrict (q := q) (i := (Subcomplex.range i ⊔ Subcomplex.range j).ι)
    (v := v) rfl (pairCondition_of_restrict i j hA hB) hC
  have := hr.2.1
  have e : SectionKan.restrict (q := q) (Subcomplex.range i ⊔ Subcomplex.range j).ι rfl
      (pairCondition_of_restrict i j hA hB) ≫ (hU.isoIsPullback _ _ hY).hom = G := by
    refine hY.hom_ext ?_ ?_
    · rw [Category.assoc, hU.isoIsPullback_hom_fst, ← cancel_mono (fullSections q u₁ A).ι,
        Category.assoc, Category.assoc, hG₁, SectionKan.restrict_ι, ← Category.assoc,
        SectionKan.restrict_ι, Category.assoc, ← NatTrans.comp_app, ← pre_map, Subcomplex.lift_ι]
    · rw [Category.assoc, hU.isoIsPullback_hom_snd, ← cancel_mono (fullSections q u₂ B).ι,
        Category.assoc, Category.assoc, hG₂, SectionKan.restrict_ι, ← Category.assoc,
        SectionKan.restrict_ι, Category.assoc, ← NatTrans.comp_app, ← pre_map, Subcomplex.lift_ι]
  exact e ▸ hr.trans (isIsofibration_isoMap _)

end InfinityCat

end
