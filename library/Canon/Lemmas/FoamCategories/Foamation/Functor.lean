/-
The 2-functor to foams given by the foams of diagrams.
-/
import Canon.Lemmas.FoamCategories.Foamation.GenFoamIdeal
import Canon.Lemmas.FoamCategories.Foamation.GeneratorDegrees
import Canon.Lemmas.FoamCategories.Foamation.FoamRep

/-!
# The 2-functor of the foams of diagrams

If the relations of the categorified quantum group of `gl_m` go to relations of foams, taking
foams of diagrams gives a pseudofunctor to `nFoam`: a sum goes to the sum of the ladders of its
summands through bounded weights, and a matrix to the matrix of the foams of any representative.

* `FoamCat.RespectsRelations`: the hypothesis.
* `FoamCat.RespectsRelations.toPseudofunctor`: the pseudofunctor.
* `FoamCat.RespectsRelations.foamRep_map₂`: its values on representatives.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- The grading of the 2-category of all diagrams, seen on its presentation. -/
@[instance_reducible]
def glPresentedGrading :
    Grading (PresentedBicategory k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) fun lam x y => coreRel k (glRoot m) (glQ k m) lam x y ∪
        extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m)
          lam x y) :=
  CategorifiedGl.grading k

attribute [local instance] glPresentedGrading

variable (k n m) in
/-- The foams of the relations of the categorified quantum group of `gl_m` at words through
bounded weights are relations of foams. -/
def RespectsRelations : Prop :=
  ∀ (mu : Fin m → ℤ) (x y : List (Letter (Fin (m - 1)))) (ρ : GlCell k m),
    WordBounded n x mu → WordBounded n y mu →
      ρ ∈ coreRel k (glRoot m) (glQ k m) mu x y ∪
        extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) mu x y →
      ρ ∈ glCells k mu x y →
      FoamEq k n (weightLabels n mu) (rungWord n x mu) (rungWord n y mu)
        (diagramFoam n k mu ρ) 0

/-- The weight of an object of the graded additive categorified quantum group. -/
abbrev sumWeight (a : FormalSums (Shifted (CategorifiedGl.Diagrams k m))) : Fin m → ℤ := a.as.as.as

variable (k n) in
/-- The image of an object. -/
abbrev sumFoamObj (a : CategorifiedGl k m) : NFoam k n := foamObj k n (sumWeight a)

variable {a b c d : CategorifiedGl k m} {M N : a ⟶ b}

variable (n) in
/-- The summands that pass bounded weights. -/
abbrev GoodIndex (M : a ⟶ b) : Type _ :=
  {i : M.ι // WordBounded n (M.X i).1.1 (sumWeight a)}

/-- The ladder of a summand leads from the one object to the other. -/
theorem wordAct_rungWord_summand (M : a ⟶ b) (i : GoodIndex n M) :
    wordAct (webAct n) (rungWord n (M.X i.1).1.1 (sumWeight a))
        (eraseObject (FoamTwoCategory.label (underObj (sumFoamObj k n a)))) =
      eraseObject (FoamTwoCategory.label (underObj (sumFoamObj k n b))) := by
  rw [eraseObject_foamObj, eraseObject_foamObj]
  exact (wordAct_rungWord_of_bounded i.2).trans (congrArg (weightLabels n) (M.X i.1).1.2)

variable (n) in
/-- The image of a sum: the ladders of its summands through bounded weights. -/
def sumFoam (M : a ⟶ b) : sumFoamObj k n a ⟶ sumFoamObj k n b :=
  haveI : Fintype (GoodIndex n M) := Fintype.ofFinite _
  { ι := GoodIndex n M
    X := fun i => Shifted.Hom.mk (FoamTwoCategory.web
      (rungWord n (M.X i.1).1.1 (sumWeight a)) (wordAct_rungWord_summand M i)) (M.X i.1).2 }

/-- The ladders of the image do not leave the labels. -/
theorem allLead_sumFoam (M : a ⟶ b) : AllLead (sumFoam n M) :=
  wordAct_rungWord_summand M

/-- The foam of a diagram between two summands joins their ladders. -/
theorem diagramFoam_mem_between {γ : GlCell k m} {i : GoodIndex n M} {j : GoodIndex n N}
    (h : γ ∈ glCells k (sumWeight a) (M.X i.1).1.1 (N.X j.1).1.1) :
    diagramFoam n k (sumWeight a) γ ∈
      FoamTwoCategory.cellsBetween ((sumFoam n M).X i).1 ((sumFoam n N).X j).1 := by
  rw [FoamTwoCategory.cellsBetween, eraseObject_foamObj]
  exact diagramFoam_mem h

variable (hR : RespectsRelations k n m)
include hR

/-- Relations between summands go to relations. -/
theorem RespectsRelations.mem_ideal {γ : GlCell k m} {i : GoodIndex n M} {j : GoodIndex n N}
    (h : γ ∈ ideal k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam x y => coreRel k (glRoot m) (glQ k m) lam x y ∪ extendedRel k (glRoot m)
        (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam x y)
      (sumWeight a) (M.X i.1).1.1 (N.X j.1).1.1) :
    diagramFoam n k (sumWeight a) γ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (foamRel k n) (eraseObject (FoamTwoCategory.label (underObj (sumFoamObj k n a))))
      (FoamTwoCategory.word ((sumFoam n M).X i).1)
      (FoamTwoCategory.word ((sumFoam n N).X j).1) := by
  rw [eraseObject_foamObj]
  exact genFoam_mem_ideal wordAct_dom_eq_cod foamationImage_mem hR h

/-- The image of a matrix, computed on a chosen representative. -/
def RespectsRelations.sumMap₂ (φ : M ⟶ N) : sumFoam n M ⟶ sumFoam n N := fun i j =>
  ⟨FoamTwoCategory.foam _ _
      (diagramFoam n k (sumWeight a) ((exists_rep φ).choose i.1 j.1)),
    by
      obtain ⟨h₀, h⟩ := (exists_rep φ).choose_spec i.1 j.1
      have e := (φ i.1 j.1).2
      rw [h] at e
      obtain ⟨σ, hσ, hσd, he⟩ := Hom₂.mem_degree_iff.1 e
      have hfoam := (FoamTwoCategory.foam_eq_foam_iff
        (f := ((sumFoam n M).X i).1) (g := ((sumFoam n N).X j).1) (diagramFoam_mem_between hσ)
        (diagramFoam_mem_between h₀)).2 (by
          rw [← map_sub]
          exact hR.mem_ideal (cell_eq_cell_iff.1 he))
      rw [← hfoam]
      exact NFoamDiagrams.foam_mem_deg (genFoam_mem_homogeneousPart
        (fun g hd hc => (isDeg_foamationImage g hd hc).mem) hσ hσd)⟩

/-- The image of a matrix is represented by the foams of any representative. -/
theorem RespectsRelations.foamRep_sumMap₂ {φ : M ⟶ N} {ρ : M.ι → N.ι → GlCell k m}
    (h : Rep φ ρ) :
    FoamRep (hR.sumMap₂ φ) fun i j => diagramFoam n k (sumWeight a) (ρ i.1 j.1) := fun i j => by
  obtain ⟨h₁, e₁⟩ := h i.1 j.1
  obtain ⟨h₂, e₂⟩ := (exists_rep φ).choose_spec i.1 j.1
  refine ⟨diagramFoam_mem_between h₁, (FoamTwoCategory.foam_eq_foam_iff
    (diagramFoam_mem_between h₂) (diagramFoam_mem_between h₁)).2 ?_⟩
  rw [← map_sub]
  exact hR.mem_ideal (cell_eq_cell_iff.1 (e₂.symm.trans e₁))

/-- The image of an identity matrix. -/
theorem RespectsRelations.sumMap₂_id (M : a ⟶ b) : hR.sumMap₂ (𝟙 M) = 𝟙 (sumFoam n M) :=
  (hR.foamRep_sumMap₂ (rep_id M)).ext' (foamRep_id _) fun i j => by
    rw [map_oneMat]
    exact oneMat_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The image of a composite of matrices: the summands at unbounded weights contribute
relations. -/
theorem RespectsRelations.sumMap₂_comp {N' : a ⟶ b} (φ : M ⟶ N) (ψ : N ⟶ N') :
    hR.sumMap₂ (φ ≫ ψ) = hR.sumMap₂ φ ≫ hR.sumMap₂ ψ := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_rep φ
  obtain ⟨σ, hσ⟩ := exists_rep ψ
  refine (hR.foamRep_sumMap₂ (hρ.comp hσ)).ext
    ((hR.foamRep_sumMap₂ hρ).comp (hR.foamRep_sumMap₂ hσ)) fun i j => ?_
  simp only [map_sum, map_mul]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun l => WordBounded n (N.X l).1.1 (sumWeight a))
    fun l => diagramFoam n k (sumWeight a) (ρ i.1 l) * diagramFoam n k (sumWeight a) (σ l j.1)]
  rw [add_sub_right_comm]
  refine Submodule.add_mem _ ((congrArg (· ∈ _) (sub_eq_zero.2 ?_)).mpr (zero_mem _))
    (Submodule.sum_mem _ fun l _ => ?_)
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext
    exact iff_of_true (@Finset.mem_univ _ (_) _) (@Finset.mem_univ _ (_) _)
  · rw [eraseObject_foamObj]
    exact mul_mem_ideal_of_mem_cells (genFoam_mem_ideal_of_not_bounded wordAct_dom_eq_cod
      foamationImage_mem (hρ.mem_cells i.1 l.1) (Or.inr l.2))
      (diagramFoam_mem (hσ.mem_cells l.1 j.1))

omit hR

/-- The ones from the identity to the good summand of the image of an identity. -/
def unitFoam (a : CategorifiedGl k m) : 𝟙 (sumFoamObj k n a) ⟶ sumFoam n (𝟙 a) := fun _ _ =>
  ⟨FoamTwoCategory.foam _ _ 1, Grading.mem_of_eq (sub_self _).symm
    (NFoamDiagrams.foam_mem_deg one_mem_homogeneousPart)⟩

/-- Its entries are ones. -/
theorem foamRep_unitFoam (a : CategorifiedGl k m) :
    FoamRep (unitFoam (n := n) a) fun _ _ => (1 : FoamCell k) :=
  fun _ _ => ⟨one_mem_cells_of_eq _ rfl, rfl⟩

/-- The ones from the good summand of the image of an identity to the identity. -/
def counitFoam (a : CategorifiedGl k m) : sumFoam n (𝟙 a) ⟶ 𝟙 (sumFoamObj k n a) :=
  webShuffle (fun _ => PUnit.unit) fun _ => ⟨rfl, rfl⟩

/-- Its entries are ones. -/
theorem foamRep_counitFoam (a : CategorifiedGl k m) :
    FoamRep (counitFoam (n := n) a) (oneMat (A := FoamCell k) fun _ => PUnit.unit) :=
  foamRep_webShuffle (M := sumFoam n (𝟙 a)) (N := 𝟙 (sumFoamObj k n a)) (fun _ => PUnit.unit)
    fun _ => ⟨rfl, rfl⟩

/-- The image of an identity has at most one summand. -/
instance subsingleton_sumFoam_id (a : CategorifiedGl k m) :
    Subsingleton (sumFoam n (𝟙 a)).ι :=
  ⟨fun x y => Subtype.ext (Subsingleton.elim (α := PUnit) x.1 y.1)⟩

/-- The ones between the identity and itself through the good summand are an identity. -/
theorem sum_unitFoam_sub_mem (a : CategorifiedGl k m)
    (f : (sumFoam n (𝟙 a)).ι → FoamCell k) (hf : ∀ l, f l = 1) :
    ∑ l, f l - 1 ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n)
      (eraseObject (FoamTwoCategory.label (underObj (sumFoamObj k n a)))) [] [] := by
  by_cases hg : WordBounded n ([] : List (Letter (Fin (m - 1)))) (sumWeight a)
  · rw [Fintype.sum_subsingleton f ⟨PUnit.unit, hg⟩,
      show f ⟨PUnit.unit, hg⟩ = 1 from hf _, sub_self]
    exact zero_mem _
  · have : IsEmpty (sumFoam n (𝟙 a)).ι := ⟨fun l => hg l.2⟩
    rw [Fintype.sum_empty, zero_sub, eraseObject_foamObj]
    have h1 := one_mem_ideal_of_not_bounded (k := k) hg
    rw [rungWord] at h1
    exact (ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n)
      (weightLabels n (sumWeight a)) [] []).neg_mem h1

/-- The foam out of the image of an identity and the foam back compose to the identity. -/
theorem counitFoam_comp_unitFoam (a : CategorifiedGl k m) :
    counitFoam (n := n) a ≫ unitFoam a = 𝟙 (sumFoam n (𝟙 a)) := by
  classical
  refine ((foamRep_webShuffle (M := sumFoam n (𝟙 a)) (fun _ => PUnit.unit) fun _ => ⟨rfl, rfl⟩).comp
    (foamRep_unitFoam a)).ext' (foamRep_id _) fun i j => ?_
  rw [sum_oneMat_mul]
  exact (if_pos (Subsingleton.elim i j)).symm

/-- The foam into the image of an identity and the foam back compose to the identity. -/
theorem unitFoam_comp_counitFoam (a : CategorifiedGl k m) :
    unitFoam (n := n) a ≫ counitFoam a = 𝟙 (𝟙 (sumFoamObj k n a)) := by
  classical
  refine ((foamRep_unitFoam a).comp (foamRep_webShuffle (M := sumFoam n (𝟙 a))
    (fun _ => PUnit.unit) fun _ => ⟨rfl, rfl⟩)).ext (foamRep_id _) fun i j => ?_
  have e : oneMat (A := FoamCell k) id i j = 1 :=
    if_pos (Subsingleton.elim (α := PUnit) i j)
  rw [e]
  refine sum_unitFoam_sub_mem a _ fun l => ?_
  rw [one_mul]
  exact if_pos (Subsingleton.elim (α := PUnit) _ _)

/-- The image of an identity 1-morphism is an identity. -/
def sumFoamId (a : CategorifiedGl k m) : sumFoam n (𝟙 a) ≅ 𝟙 (sumFoamObj k n a) where
  hom := counitFoam a
  inv := unitFoam a
  hom_inv_id := counitFoam_comp_unitFoam a
  inv_hom_id := unitFoam_comp_counitFoam a

/-- The index types of the image of a composite and the composite of the images. -/
def compIndex (M : a ⟶ b) (N : b ⟶ c) :
    (sumFoam n (M ≫ N)).ι ≃ (sumFoam n M ≫ sumFoam n N).ι where
  toFun p :=
    have h := (Translation.good_append _ _).1 p.2
    (⟨p.1.1, h.1⟩, ⟨p.1.2, Eq.mp (congrArg (WordBounded n _) (M.X p.1.1).1.2) h.2⟩)
  invFun q := ⟨(q.1.1, q.2.1), (Translation.good_append _ _).2
    ⟨q.1.2, Eq.mp (congrArg (WordBounded n _) (M.X q.1.1).1.2.symm) q.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The ladder of a composite summand. -/
theorem word_compIndex (M : a ⟶ b) (N : b ⟶ c) (p : (sumFoam n (M ≫ N)).ι) :
    FoamTwoCategory.word ((sumFoam n (M ≫ N)).X p).1 =
        FoamTwoCategory.word ((sumFoam n M ≫ sumFoam n N).X (compIndex M N p)).1 ∧
      ((sumFoam n (M ≫ N)).X p).2 = ((sumFoam n M ≫ sumFoam n N).X (compIndex M N p)).2 :=
  ⟨(rungWord_append_of_eq n (M.X p.1.1).1.2).trans rfl, rfl⟩

/-- The ladder of a pair of summands. -/
theorem word_compIndex_symm (M : a ⟶ b) (N : b ⟶ c) (q : (sumFoam n M ≫ sumFoam n N).ι) :
    FoamTwoCategory.word ((sumFoam n M ≫ sumFoam n N).X q).1 =
        FoamTwoCategory.word ((sumFoam n (M ≫ N)).X ((compIndex M N).symm q)).1 ∧
      ((sumFoam n M ≫ sumFoam n N).X q).2 =
        ((sumFoam n (M ≫ N)).X ((compIndex M N).symm q)).2 :=
  ⟨(rungWord_append_of_eq n (M.X q.1.1).1.2).symm.trans rfl, rfl⟩

/-- The image of a composite is the composite of the images. -/
def sumFoamComp (M : a ⟶ b) (N : b ⟶ c) : sumFoam n (M ≫ N) ≅ sumFoam n M ≫ sumFoam n N :=
  webShuffleIso (compIndex M N) (word_compIndex M N)

/-- The zeros and ones of the image of a composite. -/
theorem foamRep_sumFoamComp_hom (M : a ⟶ b) (N : b ⟶ c) :
    FoamRep (sumFoamComp (n := n) M N).hom (oneMat (A := FoamCell k) (compIndex M N)) :=
  foamRep_webShuffle (compIndex M N) (word_compIndex M N)

/-- The zeros and ones of the inverse. -/
theorem foamRep_sumFoamComp_inv (M : a ⟶ b) (N : b ⟶ c) :
    FoamRep (sumFoamComp (n := n) M N).inv (oneMat (A := FoamCell k) (compIndex M N).symm) :=
  foamRep_webShuffle (compIndex M N).symm (word_compIndex_symm M N)

include hR

/-- Whiskering on the left is kept. -/
theorem RespectsRelations.sumMap₂_whiskerLeft (M : a ⟶ b) {N N' : b ⟶ c} (ψ : N ⟶ N') :
    hR.sumMap₂ (M ◁ ψ) =
      (sumFoamComp M N).hom ≫ sumFoam n M ◁ hR.sumMap₂ ψ ≫ (sumFoamComp M N').inv := by
  obtain ⟨σ, hσ⟩ := exists_rep ψ
  have h := (foamRep_sumFoamComp_hom M N).comp
    (((foamRep_id (sumFoam n M)).matCompMap (allLead_sumFoam M) (hR.foamRep_sumMap₂ hσ)).comp
      (foamRep_sumFoamComp_inv M N'))
  refine (hR.foamRep_sumMap₂ (φ := M ◁ ψ) ((rep_id M).matCompMap hσ)).ext' h fun p q => ?_
  simp only [sum_oneMat_mul, sum_mul_oneMat, Equiv.symm_symm]
  have hv := ((Translation.good_append _ _).1 q.2).1
  simp only [map_mul, map_oneMat]
  have hσ' : σ p.1.2 q.1.2 ∈ glCells k (wordAct (act (glRoot m)) (M.X q.1.1).1.1 (sumWeight a))
      (N.X p.1.2).1.1 (N'.X q.1.2).1.1 := by
    exact (congrArg (fun w => σ p.1.2 q.1.2 ∈ glCells k w (N.X p.1.2).1.1 (N'.X q.1.2).1.1)
      (M.X q.1.1).1.2).mpr (hσ.mem_cells p.1.2 q.1.2)
  rw [diagramFoam_whisk hv hσ', (M.X q.1.1).1.2]
  refine congrArg₂ (· * ·) ?_ rfl
  exact oneMat_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- Whiskering on the right is kept. -/
theorem RespectsRelations.sumMap₂_whiskerRight {M M' : a ⟶ b} (φ : M ⟶ M') (N : b ⟶ c) :
    hR.sumMap₂ (φ ▷ N) =
      (sumFoamComp M N).hom ≫ hR.sumMap₂ φ ▷ sumFoam n N ≫ (sumFoamComp M' N).inv := by
  obtain ⟨ρ, hρ⟩ := exists_rep φ
  have h := (foamRep_sumFoamComp_hom M N).comp
    (((hR.foamRep_sumMap₂ hρ).matCompMap (allLead_sumFoam M') (foamRep_id (sumFoam n N))).comp
      (foamRep_sumFoamComp_inv M' N))
  refine (hR.foamRep_sumMap₂ (φ := φ ▷ N) (hρ.matCompMap (rep_id N))).ext' h fun p q => ?_
  simp only [sum_oneMat_mul, sum_mul_oneMat, Equiv.symm_symm]
  have hv := ((Translation.good_append _ _).1 p.2).1
  simp only [map_mul, map_oneMat]
  rw [diagramFoam_whisk (q := []) hv.source (hρ.mem_cells p.1.1 q.1.1), List.append_nil,
    (M.X p.1.1).1.2]
  refine congrArg₂ (· * ·) rfl ?_
  exact oneMat_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The associators are kept. -/
theorem RespectsRelations.sumMap₂_associator (M : a ⟶ b) (N : b ⟶ c) (K : c ⟶ d) :
    hR.sumMap₂ (α_ M N K).hom =
      (sumFoamComp (M ≫ N) K).hom ≫ (sumFoamComp M N).hom ▷ sumFoam n K ≫
        (α_ (sumFoam n M) (sumFoam n N) (sumFoam n K)).hom ≫
          sumFoam n M ◁ (sumFoamComp N K).inv ≫ (sumFoamComp M (N ≫ K)).inv := by
  have hMN : AllLead (sumFoam n M ≫ sumFoam n N) := (allLead_sumFoam M).comp (allLead_sumFoam N)
  have h := (foamRep_sumFoamComp_hom (n := n) (M ≫ N) K).comp
    (((foamRep_sumFoamComp_hom M N).matCompMap hMN (foamRep_id (sumFoam n K))).comp
      ((foamRep_associator (allLead_sumFoam M) (allLead_sumFoam N) (sumFoam n K)).comp
        (((foamRep_id (sumFoam n M)).matCompMap (allLead_sumFoam M)
          (foamRep_sumFoamComp_inv N K)).comp (foamRep_sumFoamComp_inv M (N ≫ K)))))
  refine (hR.foamRep_sumMap₂ (rep_associator M N K)).ext' h fun p q => ?_
  simp only [sum_oneMat_mul, map_oneMat, oneMat_mul_oneMat]
  refine Eq.trans ?_ (sum_oneMat_mul _ _ _).symm
  exact oneMat_congr (A := FoamCell k) ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The left unitors are kept. -/
theorem RespectsRelations.sumMap₂_leftUnitor (M : a ⟶ b) :
    hR.sumMap₂ (λ_ M).hom =
      (sumFoamComp (𝟙 a) M).hom ≫ (sumFoamId a).hom ▷ sumFoam n M ≫ (λ_ (sumFoam n M)).hom := by
  have h := (foamRep_sumFoamComp_hom (n := n) (𝟙 a) M).comp
    (((foamRep_counitFoam a).matCompMap (fun _ => rfl) (foamRep_id (sumFoam n M))).comp
      (foamRep_leftUnitor (sumFoam n M)))
  refine (hR.foamRep_sumMap₂ (rep_leftUnitor M)).ext' h fun p q => ?_
  simp only [sum_oneMat_mul, map_oneMat, oneMat_mul_oneMat]
  refine Eq.trans ?_ (sum_oneMat_mul _ _ _).symm
  exact oneMat_congr (A := FoamCell k) ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The right unitors are kept. -/
theorem RespectsRelations.sumMap₂_rightUnitor (M : a ⟶ b) :
    hR.sumMap₂ (ρ_ M).hom =
      (sumFoamComp M (𝟙 b)).hom ≫ sumFoam n M ◁ (sumFoamId b).hom ≫ (ρ_ (sumFoam n M)).hom := by
  have h := (foamRep_sumFoamComp_hom (n := n) M (𝟙 b)).comp
    (((foamRep_id (sumFoam n M)).matCompMap (allLead_sumFoam M) (foamRep_counitFoam b)).comp
      (foamRep_rightUnitor (sumFoam n M)))
  refine (hR.foamRep_sumMap₂ (rep_rightUnitor M)).ext' h fun p q => ?_
  simp only [sum_oneMat_mul, map_oneMat, oneMat_mul_oneMat]
  refine Eq.trans ?_ (sum_oneMat_mul _ _ _).symm
  exact oneMat_congr (A := FoamCell k) ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The pseudofunctor of the foams of diagrams. -/
def RespectsRelations.toPseudofunctor :
    Pseudofunctor (CategorifiedGl k m) (NFoam k n) where
  obj := sumFoamObj k n
  map := sumFoam n
  map₂ := hR.sumMap₂
  map₂_id := hR.sumMap₂_id
  map₂_comp φ ψ := hR.sumMap₂_comp φ ψ
  mapId := sumFoamId
  mapComp := sumFoamComp
  map₂_whisker_left {_ _ _} M {_ _} ψ := hR.sumMap₂_whiskerLeft M ψ
  map₂_whisker_right φ N := hR.sumMap₂_whiskerRight φ N
  map₂_associator M N K := hR.sumMap₂_associator M N K
  map₂_left_unitor M := hR.sumMap₂_leftUnitor M
  map₂_right_unitor M := hR.sumMap₂_rightUnitor M

/-- The value of the pseudofunctor on a matrix with a given representative. -/
theorem RespectsRelations.foamRep_map₂ {φ : M ⟶ N} {ρ : M.ι → N.ι → GlCell k m} (h : Rep φ ρ) :
    FoamRep (M := sumFoam n M) (N := sumFoam n N) (hR.toPseudofunctor.map₂ φ)
      fun i j => diagramFoam n k (sumWeight a) (ρ i.1 j.1) :=
  hR.foamRep_sumMap₂ h

end FoamCat
