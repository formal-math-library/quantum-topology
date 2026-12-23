import Canon.HigherFusion.Ribbon.Functors
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherFusion.Ribbon.CoherentInverse
import Canon.Lemmas.HigherFusion.Ribbon.DiscreteExtension
import Canon.Lemmas.Supplements.HigherCat.CoherentEquivalence

/-!
# The ribbon category free on an object is unique

A ribbon (∞,1)-category that is free on an object is determined up to equivalence, with the object:
a second one is free on an object exactly when an equivalence from the first carries the one object
to the other.  Coherent transformations are composed through the cobar resolution, up to homotopy.

## Main results

* `HigherCat.coherentNat.exists_comp`: composites of coherent transformations.
* `HigherFusion.RibbonCategory.isFreeOn_iff_exists_equivalence`: the uniqueness.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace HigherCat

variable {D : Type} [SmallCategory D] {F G H : D ⥤ SSet.{0}}

/-- Evaluation of the cobar resolution at the identity is inverse to the unit up to homotopy. -/
theorem cobar.homotopyClass_eval_unit (hG : ∀ d, SSet.KanComplex (G.obj d)) (d : D) :
    HomotopyClass.mk (cobar.eval G d ≫ (cobar.unit G).app d) = HomotopyClass.mk (𝟙 _) := by
  have : SSet.KanComplex ((cobar G).obj d) := coherentNat.kanComplex_of_kanComplex hG
  obtain ⟨c, hc⟩ := (cobar.isWeakEquivalence_eval G d ((cobar G).obj d)).2 (HomotopyClass.mk (𝟙 _))
  obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
  rw [HomotopyClass.precomp_mk] at hc
  have h := HomotopyClass.mk_comp_congr_right ((cobar.unit G).app d) hc
  rw [← Category.assoc, cobar.unit_eval, Category.id_comp, Category.comp_id] at h
  exact (HomotopyClass.mk_comp_congr_right _ h.symm).trans hc

/-- Coherent transformations of diagrams of Kan complexes have composites: coherent transformations
whose components are the composites of the components up to homotopy. -/
theorem coherentNat.exists_comp (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hH : ∀ d, SSet.KanComplex (H.obj d)) (Z : (coherentNat F G) _⦋0⦌)
    (W : (coherentNat G H) _⦋0⦌) : ∃ V : (coherentNat F H) _⦋0⦌, ∀ d,
      HomotopyClass.mk (component V d) = HomotopyClass.mk (component Z d ≫ component W d) := by
  obtain ⟨c, hc⟩ := (HigherFusion.coherentNat.isWeakEquivalence_precomp (cobar.unit G)
    (cobar.isWeakEquivalence_unit_app G) hH).bijective_mapπ₀.2 (SSet.π₀.mk W)
  obtain ⟨W', rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨(precomp (cobar.transpose Z) H).app _ W', fun d => ?_⟩
  have hW := HomotopyClass.mk_comp_congr_right (component Z d) (homotopyClass_component_eq hc d)
  rw [FusionFieldTheory.component_precomp] at hW ⊢
  rw [← hW, ← Supplements.transpose_eval Z, Category.assoc]
  refine HomotopyClass.mk_comp_congr_right _ ?_
  have h := HomotopyClass.mk_comp_congr_left (cobar.homotopyClass_eval_unit hG d) (component W' d)
  rw [Category.id_comp, Category.assoc] at h
  exact h.symm

/-- Evaluations at vertices of one component are homotopic. -/
theorem coherentNat.homotopyClass_evalAt_eq (d : D) {x y : (F.obj d) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    HomotopyClass.mk (evalAt (G := G) d x) = HomotopyClass.mk (evalAt d y) :=
  congrArg (SSet.π₀.lift (fun v => HomotopyClass.mk (evalAt (G := G) d v)) fun v w e => by
    have h := HomotopyClass.mk_eq_of_homotopy (coherentNat.evalAtHomotopy G d e.edge)
    rwa [show (F.obj d).map (SimplexCategory.δ 1).op e.edge = v from e.src_eq,
      show (F.obj d).map (SimplexCategory.δ 0).op e.edge = w from e.tgt_eq] at h) h

end HigherCat

namespace HigherFusion.RibbonCategory

open HigherCat

variable {D D' : RibbonCategory} {a : D.objects _⦋0⦌} {a' : D'.objects _⦋0⦌}

/-- Ribbon functors that carry objects into each other's components are inverse to each other at
every picture, if their source is free. -/
theorem IsFreeOn.homotopyClass_component_eq (hD : D.IsFreeOn a)
    (F : (D.functors D'.toRotatedPictureExtension) _⦋0⦌)
    (F' : (D'.functors D.toRotatedPictureExtension) _⦋0⦌)
    (h : SSet.π₀.mk ((coherentNat.component F' _).app _ ((coherentNat.component F _).app _ a)) =
      SSet.π₀.mk a) (J : PictureCellᵒᵖ) :
    HomotopyClass.mk (coherentNat.component F J ≫ coherentNat.component F' J) =
      HomotopyClass.mk (𝟙 _) := by
  obtain ⟨V, hV⟩ := coherentNat.exists_comp D'.kanComplex D.kanComplex F F'
  refine (hV J).symm.trans (Eq.trans (coherentNat.homotopyClass_component_eq
    ((hD D).bijective_mapπ₀.1 ?_) J) (congrArg _ (coherentNat.component_ofNatTrans (𝟙 D.G) J)))
  have h₁ : SSet.π₀.mk ((coherentNat.component V _).app _ a) =
      SSet.π₀.mk ((coherentNat.component F' _).app _ ((coherentNat.component F _).app _ a)) :=
    congrFun (FurtherTheory.FusionLoops.HigherCat.mapπ₀_eq_of_homotopyClass_mk_eq
      (hV (op (PictureCell.mk pointCell)))) (SSet.π₀.mk a)
  have hv : ∀ W : (D.functors D.toRotatedPictureExtension) _⦋0⦌,
      SSet.mapπ₀ (D.evalFunctors D.toRotatedPictureExtension a) (SSet.π₀.mk W) =
        SSet.π₀.mk ((coherentNat.component W _).app _ a) := fun W =>
    (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (component_app_vertex W _ a).symm)
  have h₂ : (coherentNat.component (coherentNat.ofNatTrans (𝟙 D.G)) _).app _ a = a :=
    congrArg (fun f => f.app (op ⦋0⦌) a) (coherentNat.component_ofNatTrans (𝟙 D.G) _)
  exact (hv V).trans ((h₁.trans h).trans ((hv _).trans (congrArg SSet.π₀.mk h₂)).symm)

/-- **The free ribbon category is unique** (`HigherFusion.RibbonCategory.IsFreeOn`).  Let `D` be
free on the object `a`.  Then `D'` is free on the object `a'` if and only if some equivalence of
ribbon categories from `D` to `D'` carries `a` to `a'`, up to a path. -/
theorem isFreeOn_iff_exists_equivalence (hD : D.IsFreeOn a) :
    D'.IsFreeOn a' ↔ ∃ F : (D.functors D'.toRotatedPictureExtension) _⦋0⦌,
      (∀ J, IsWeakEquivalence (coherentNat.component F J)) ∧
        SSet.π₀.mk ((D.evalFunctors D'.toRotatedPictureExtension a).app _ F) = SSet.π₀.mk a' := by
  have hv : ∀ {C C' : RibbonCategory} (c : C.objects _⦋0⦌)
      (W : (C.functors C'.toRotatedPictureExtension) _⦋0⦌),
      (C.evalFunctors C'.toRotatedPictureExtension c).app _ W =
        (coherentNat.component W _).app _ c := fun c W => (component_app_vertex W _ c).symm
  have hm : ∀ {X Y : SSet.{0}} (f : X ⟶ Y) {x y : X _⦋0⦌}, SSet.π₀.mk x = SSet.π₀.mk y →
      SSet.π₀.mk (f.app _ x) = SSet.π₀.mk (f.app _ y) := fun f _ _ h => by
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, h]
  refine ⟨fun hD' => ?_, fun ⟨F, hF, ha⟩ E => ?_⟩
  · obtain ⟨c, hc⟩ := (hD D').bijective_mapπ₀.2 (SSet.π₀.mk a')
    obtain ⟨F, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨c', hc'⟩ := (hD' D).bijective_mapπ₀.2 (SSet.π₀.mk a)
    obtain ⟨F', rfl⟩ := SSet.π₀.mk_surjective c'
    rw [SSet.mapπ₀_mk] at hc hc'
    refine ⟨F, fun J => isWeakEquivalence_of_homotopyInverse _ (coherentNat.component F' J)
      (hD.homotopyClass_component_eq F F' ?_ J) (hD'.homotopyClass_component_eq F' F ?_ J), hc⟩
    · rw [hv] at hc hc'
      exact (hm _ hc).trans hc'
    · rw [hv] at hc hc'
      exact (hm _ hc').trans hc
  · let pt : PictureCellᵒᵖ := op (PictureCell.mk pointCell)
    have hT : ∀ J, IsWeakEquivalence ((cobar.transpose F).app J) := fun J =>
      (cobar.isWeakEquivalence_eval D'.G J).of_comp_right
        ((Supplements.transpose_eval F J).symm ▸ hF J)
    have h₁ := (coherentNat.isWeakEquivalence_precomp _ hT E.kanComplex).comp (hD E)
    have e : SSet.π₀.mk (((cobar.transpose F).app pt).app _ a) =
        SSet.π₀.mk (((cobar.unit D'.G).app pt).app _ a') :=
      (cobar.π₀_mk_transpose F pt a).trans (hm _ ha)
    have h₂ := (congrArg IsWeakEquivalence
      (coherentNat.precomp_evalAt (cobar.transpose F) pt a)).mp h₁
    exact (coherentNat.isWeakEquivalence_precomp _ (cobar.isWeakEquivalence_unit_app D'.G)
      E.kanComplex).of_comp_left ((congrArg IsWeakEquivalence
        (coherentNat.precomp_evalAt (cobar.unit D'.G) pt a')).mpr
          (h₂.of_homotopyClass_eq (coherentNat.homotopyClass_evalAt_eq pt e)))

end HigherFusion.RibbonCategory

end
