import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.Descent.CofaceSquares
import Canon.Lemmas.InfinityCat.Descent.RightDescent
import Canon.Lemmas.InfinityCat.Monadicity.Comonadic
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# The coaugmentation on coCartesian sections

Evaluation of the coCartesian sections over the orders with a marked greatest element at the
order with one element is an equivalence with `C⁰`, and through it and the evaluation at `[-1]`
the restriction to these sections is the coaugmentation `G`.  So the split objects of the
restriction have preserved realisations, or totalisations, when those of `G` do, and the
restriction is conservative when `G` is (Lurie, *Higher algebra*, proof of Corollary 4.7.5.3).

## Main results

* `InfinityCat.isEquivalence_evalBase`, `InfinityCat.areNaturallyEquivalent_evalBase`
* `InfinityCat.hasPreservedRealization_toLastShiftSections`,
  `InfinityCat.hasPreservedTotalization_toLastShiftSections`,
  `InfinityCat.isConservative_toLastShiftSections`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open LastCoface (base forget)

section Transfer

variable {A A' C C' : SSet.{u}} [Quasicategory A] [Quasicategory A'] [Quasicategory C]
  [Quasicategory C'] {G : C ⟶ C'} {res : A ⟶ A'} {e : A ⟶ C} {b : A' ⟶ C'}

omit [Quasicategory A'] in
/-- Preserved realisations of split objects pass along a square with equivalences as sides. -/
theorem hasPreservedRealization_of_square (he : IsEquivalence e) (hb : IsEquivalence b)
    (h : AreNaturallyEquivalent (e ≫ G) (res ≫ b))
    (hG : ∀ V : SimplicialObjectIn C, IsGSplit G V → HasPreservedRealization G V)
    (V : SimplicialObjectIn A) (hV : IsGSplit res V) : HasPreservedRealization res V := by
  obtain ⟨W, hW⟩ := hV
  obtain ⟨k, x, hk₀, hk, hkb⟩ := hasPreservedRealization_of_isEquivalence he h hG V
    ⟨W ≫ b, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ b) hW).trans (Category.assoc _ _ _))⟩
  refine ⟨k, x, hk₀, hk, (hb.isColimitCocone_comp_iff ?_).1 ?_⟩
  · rw [← Category.assoc, hk.1, const_comp]
  · rw [Category.assoc]
    exact hkb

/-- Preserved totalisations of split objects pass along a square with equivalences as sides. -/
theorem hasPreservedTotalization_of_square (he : IsEquivalence e) (hb : IsEquivalence b)
    (h : AreNaturallyEquivalent (e ≫ G) (res ≫ b))
    (hG : ∀ V : CosimplicialObjectIn C, IsFSplit G V → HasPreservedTotalization G V)
    (V : CosimplicialObjectIn A) (hV : IsFSplit res V) : HasPreservedTotalization res V := by
  have : Quasicategory A.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory A'.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory C'.op := SSet.JoyalHorn.quasicategory_op
  refine (hasPreservedTotalization_iff_opposite res V).2
    (hasPreservedRealization_of_square he.op hb.op (G := opFunctor.map G) ?_ (fun W hW => ?_) _
      ((isGSplit_opSimplicialObject_iff res V).2 hV))
  · rw [← Functor.map_comp, ← Functor.map_comp]
    exact h.op.symm
  · obtain ⟨W, rfl⟩ := opSimplicialObject_surjective W
    exact (hasPreservedTotalization_iff_opposite G W).1
      (hG W ((isGSplit_opSimplicialObject_iff G W).1 hW))

omit [Quasicategory A'] [Quasicategory C] in
/-- Conservativity passes along a square with equivalences as sides. -/
theorem isConservative_of_square (he : IsEquivalence e)
    (h : AreNaturallyEquivalent (e ≫ G) (res ≫ b)) (hG : IsConservative G) : IsConservative res :=
  fun _ _ a ha => he.isInvertibleEdge_of_map a (hG _ (isInvertibleEdge_of_edge_eq
    (f := a.map (e ≫ G)) rfl ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent h a).2
      (isInvertibleEdge_of_edge_eq (f := a.map (res ≫ b)) rfl (ha.map b)))))

end Transfer

/-- The functor associated to an edge agrees with the values of a family of sections, up to natural
equivalence. -/
theorem areNaturallyEquivalent_associated {D : Type u} [Category.{u} D] {A X : SSet.{u}}
    {p : X ⟶ nerve D} (hp : IsCoCartesianFibration p) (ev : A ⊗ nerve D ⟶ X)
    (hev : ev ≫ p = snd _ _)
    (hevc : ∀ (a : A _⦋0⦌) (f : (nerve D) _⦋1⦌), IsCoCartesianEdge p (ev.app _ (A.σ 0 a, f)))
    {s t : (nerve D) _⦋0⦌} {f : Edge s t}
    {F : (fibre p s : SSet.{u}) ⟶ (fibre p t : SSet.{u})} (hF : IsAssociatedFunctor p f F)
    {e : A ⟶ (fibre p s : SSet.{u})} (he : e ≫ (fibre p s).ι = lift (𝟙 A) (SSet.const s) ≫ ev)
    {e' : A ⟶ (fibre p t : SSet.{u})}
    (he' : e' ≫ (fibre p t).ι = lift (𝟙 A) (SSet.const t) ≫ ev) :
    AreNaturallyEquivalent (e ≫ F) e' := by
  obtain ⟨h, hh, h₀, h₁⟩ := hF
  have hends : ι₀ ≫ A ◁ SSet.yonedaEquiv.symm f.edge = lift (𝟙 A) (SSet.const s) ∧
      ι₁ ≫ A ◁ SSet.yonedaEquiv.symm f.edge = lift (𝟙 A) (SSet.const t) := by
    constructor
    · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      rw [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, lift_snd, const_comp,
        yonedaEquiv_symm_app_zero, f.src_eq]
    · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      rw [Category.assoc, whiskerLeft_snd, ι₁_snd_assoc, lift_snd, const_comp,
        yonedaEquiv_symm_app_one, f.tgt_eq]
  refine hp.areNaturallyEquivalent_transport f (h := e ▷ Δ[1] ≫ h)
    (h' := A ◁ SSet.yonedaEquiv.symm f.edge ≫ ev)
    ⟨by rw [Category.assoc, hh.1, whiskerRight_snd_assoc], fun k => ?_⟩
    ⟨by rw [Category.assoc, hev, whiskerLeft_snd], fun k => ?_⟩ ?_
    (by rw [ι₁_comp_assoc, h₁, Category.assoc]) (by rw [reassoc_of% hends.2, he'])
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hh.2 _
  · refine (congrArg (IsCoCartesianEdge p) ?_).mpr (hevc k f.edge)
    rw [lift_whiskerLeft_assoc, Category.id_comp, SSet.yonedaEquiv_comp]
    refine congrArg (fun z => ev.app _ z) (Prod.ext ?_ ?_)
    · exact (const_app_edge k (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
    · exact Equiv.apply_symm_apply SSet.yonedaEquiv f.edge
  · rw [ι₀_comp_assoc, h₀, he, reassoc_of% hends.1]

variable {X : SSet.{u}} (p : X ⟶ nerve AugDelta.{u})

/-- The marked order with one element lies over `[0]`. -/
theorem forget_inclusion_base :
    (forget ≫ AugDelta.inclusion).app _ base.{u} = nerveEquiv.symm AugDelta.zero.{u} :=
  rfl

/-- Evaluation of the sections over the orders with a marked greatest element at the order with
one element. -/
noncomputable def evalBase :
    (lastShiftSections p : SSet.{u}) ⟶ (fibre p (nerveEquiv.symm AugDelta.zero) : SSet.{u}) :=
  Subcomplex.lift (coCartesianSectionsEval p _ base)
    (range_le_fibre p _ _ ((coCartesianSectionsEval_comp p _ _).trans (by
      rw [whiskerRight_fst, lift_fst_assoc, const_comp, forget_inclusion_base])))

/-- The last coface, as the edge of its cylinder. -/
theorem inclusion_cylinderEdge_homotopy (n : ℕ) :
    AugDelta.inclusion.{u}.app _ (cylinderEdge LastCoface.homotopy
        (nerveEquiv.symm (AsSmall.up.obj ⦋n⦌ : AsSmall.{u} SimplexCategory))) =
      (nerve.edgeMk (AugDelta.ofHom (SimplexCategory.δ (Fin.last (n + 1))))).edge := by
  have e : cylinderEdge LastCoface.homotopy.{u}
      (nerveEquiv.symm (AsSmall.up.obj ⦋n⦌ : AsSmall.{u} _)) =
      (nerve.edgeMk (LastCoface.transformation.app (AsSmall.up.obj ⦋n⦌))).edge := by
    change SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫
      lift (snd _ _) (fst _ _) ≫ nerveHomotopy LastCoface.transformation) = _
    rw [comp_lift_assoc, lift_snd, lift_fst]
    exact component_nerveHomotopy LastCoface.transformation _
  rw [e]
  exact ComposableArrows.ext₁ rfl rfl rfl

variable {p}

/-- The family of sections over the augmented simplex category lies over it. -/
theorem sectionsEval_fst_comp :
    sectionsEval p (fst (nerve AugDelta.{u}) Δ[0]) ≫ p = snd _ _ ≫ 𝟙 _ :=
  sectionsEval_comp (Category.comp_id _).symm

/-- The values of the sections over the augmented simplex category at a vertex. -/
theorem lift_const_sectionsEval_eq_eval (v : (nerve AugDelta.{u}) _⦋0⦌) :
    lift (𝟙 _) (SSet.const v) ≫ sectionsEval p (fst (nerve AugDelta.{u}) Δ[0]) =
      coCartesianSectionsEval p (fst _ _) v := by
  rw [sectionsEval, coCartesianSectionsEval, ← Category.assoc, comp_lift, lift_snd, lift_fst]

/-- Evaluation at the order with one element, as a value of the family. -/
theorem evalBase_ι :
    evalBase p ≫ (fibre p (nerveEquiv.symm AugDelta.zero)).ι =
      lift (𝟙 _) (SSet.const base) ≫ lastShiftEval p := by
  rw [evalBase, Subcomplex.lift_ι, lastShiftEval, sectionsEval, coCartesianSectionsEval,
    ← Category.assoc, comp_lift, lift_snd, lift_fst]

variable [InnerFibration p]

/-- Evaluation at `[-1]`, as a value of the family. -/
theorem evalPoint_ι :
    (evalPoint p).hom ≫ (fibre p (nerveEquiv.symm AugDelta.point)).ι =
      lift (𝟙 _) (SSet.const (nerveEquiv.symm AugDelta.point)) ≫
        sectionsEval p (fst (nerve AugDelta.{u}) Δ[0]) :=
  (Subcomplex.lift_ι _ (range_le_fibre p _ _ ((coCartesianSectionsEval_comp p _ _).trans
    (lift_fst _ _)))).trans (lift_const_sectionsEval_eq_eval _).symm

variable (hp : IsCoCartesianFibration p)
include hp

/-- The evaluation at the order with one element is an equivalence. -/
theorem isEquivalence_evalBase : IsEquivalence (evalBase p) := by
  let v : (nerve AugDelta.{u}) _⦋0⦌ := nerveEquiv.symm AugDelta.zero
  have sq : IsPullback (fibre p v).ι (stdSimplex.isTerminalObj₀.from (fibre p v : SSet.{u})) p
      (lift (SSet.const base) (𝟙 (Δ[0] : SSet.{u})) ≫
        (forget ≫ AugDelta.inclusion) ▷ Δ[0] ≫ fst _ _) := by
    rw [whiskerRight_fst, lift_fst_assoc, const_comp, forget_inclusion_base]
    exact isPullback_fibre_point p v
  obtain ⟨e, -, he, hr⟩ := hp.exists_evaluation_trivialFibration_of_contraction
    LastCoface.ι₀_contraction LastCoface.ι₁_contraction LastCoface.contraction_base sq
  obtain rfl : e = evalBase p :=
    (cancel_mono (fibre p v).ι).1 (he.trans (Subcomplex.lift_ι _ _).symm)
  have : Quasicategory (lastShiftSections p : SSet.{u}) :=
    quasicategory_coCartesianSections_point p _
  have : Quasicategory (fibre p v : SSet.{u}) := quasicategory_fibre p v
  exact isEquivalence_of_trivialFibration _ fun n =>
    hr _ (MorphismProperty.monomorphisms.infer_property _)

/-- **Restriction is the coaugmentation**, through the evaluations. -/
theorem areNaturallyEquivalent_evalBase {G : augmentationCategory p ⟶ zerothCategory p}
    (hG : IsCoaugmentation p G) :
    AreNaturallyEquivalent ((evalPoint p).hom ≫ G.hom) (toLastShiftSections p ≫ evalBase p) := by
  refine areNaturallyEquivalent_associated hp
    (sectionsEval p (fst (nerve AugDelta.{u}) Δ[0]))
    ((sectionsEval_comp (F := 𝟙 _) (Category.comp_id _).symm).trans (Category.comp_id _))
    isCoCartesianEdge_sectionsEval hG evalPoint_ι ?_
  have h : (toLastShiftSections p ≫ evalBase p) ≫ (fibre p (nerveEquiv.symm AugDelta.zero)).ι =
      coCartesianSectionsEval p (fst _ _) ((forget ≫ AugDelta.inclusion).app _ base) := by
    rw [Category.assoc, evalBase, Subcomplex.lift_ι]
    exact coCartesianSectionsRestrict_comp_eval p _ _ base
  exact h.trans (lift_const_sectionsEval_eq_eval _).symm

variable {G : augmentationCategory p ⟶ zerothCategory p} (hG : IsCoaugmentation p G)
include hG

/-- Split objects of the restriction have preserved realisations if those of `G` do. -/
theorem hasPreservedRealization_toLastShiftSections
    (h : ∀ V : SimplicialObjectIn (augmentationCategory p).obj,
      IsGSplit G.hom V → HasPreservedRealization G.hom V)
    (V : SimplicialObjectIn (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}))
    (hV : IsGSplit (toLastShiftSections p) V) :
    HasPreservedRealization (toLastShiftSections p) V :=
  have : Quasicategory (augmentedSections p).obj := (augmentedSections p).property
  have : Quasicategory (lastShiftSections p : SSet.{u}) :=
    quasicategory_coCartesianSections_point p _
  have : Quasicategory (augmentationCategory p).obj := (augmentationCategory p).property
  have : Quasicategory (zerothCategory p).obj := (zerothCategory p).property
  have : Quasicategory (fibre p (nerveEquiv.symm AugDelta.zero.{u}) : SSet.{u}) :=
    quasicategory_fibre p _
  hasPreservedRealization_of_square (isEquivalence_evalPoint p hp) (isEquivalence_evalBase hp)
    (areNaturallyEquivalent_evalBase hp hG) h V hV

/-- Split objects of the restriction have preserved totalisations if those of `G` do. -/
theorem hasPreservedTotalization_toLastShiftSections
    (h : ∀ V : CosimplicialObjectIn (augmentationCategory p).obj,
      IsFSplit G.hom V → HasPreservedTotalization G.hom V)
    (V : CosimplicialObjectIn (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}))
    (hV : IsFSplit (toLastShiftSections p) V) :
    HasPreservedTotalization (toLastShiftSections p) V :=
  have : Quasicategory (augmentedSections p).obj := (augmentedSections p).property
  have : Quasicategory (lastShiftSections p : SSet.{u}) :=
    quasicategory_coCartesianSections_point p _
  have : Quasicategory (augmentationCategory p).obj := (augmentationCategory p).property
  have : Quasicategory (zerothCategory p).obj := (zerothCategory p).property
  have : Quasicategory (fibre p (nerveEquiv.symm AugDelta.zero.{u}) : SSet.{u}) :=
    quasicategory_fibre p _
  hasPreservedTotalization_of_square (isEquivalence_evalPoint p hp) (isEquivalence_evalBase hp)
    (areNaturallyEquivalent_evalBase hp hG) h V hV

/-- The restriction is conservative if `G` is. -/
theorem isConservative_toLastShiftSections (h : IsConservative G.hom) :
    IsConservative (toLastShiftSections p) :=
  have : Quasicategory (augmentedSections p).obj := (augmentedSections p).property
  have : Quasicategory (lastShiftSections p : SSet.{u}) :=
    quasicategory_coCartesianSections_point p _
  have : Quasicategory (augmentationCategory p).obj := (augmentationCategory p).property
  have : Quasicategory (zerothCategory p).obj := (zerothCategory p).property
  have : Quasicategory (fibre p (nerveEquiv.symm AugDelta.zero.{u}) : SSet.{u}) :=
    quasicategory_fibre p _
  have : Quasicategory (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}) :=
    quasicategory_coCartesianSections_point p _
  isConservative_of_square (isEquivalence_evalPoint p hp)
    (areNaturallyEquivalent_evalBase hp hG) h

end InfinityCat
