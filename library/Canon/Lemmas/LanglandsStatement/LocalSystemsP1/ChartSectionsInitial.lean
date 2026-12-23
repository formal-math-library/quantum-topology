import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TranslationCoproduct
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialTriples
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.Stable.InitialTransfer
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSections

/-!
# Triples given by coproducts are initial

A triple of a point, an arrow out of it and an arrow out of `s` with a common end is initial over
its point as soon as the two arrows are a coproduct in the homotopy category and some initial
triple over that point exists.  So the arrows of the sections over a chart may be any natural
choice of coproducts, such as the maps into tensor products.

Route: the edge from the initial triple is invertible on the two ends of the second arrow, hence
invertible, and being initial passes along invertible edges.

## Main results

* `InfinityCat.LeftLocalization.pointTriples.isInitialOver_of_existsUnique_desc`
* `InfinityCat.mappingFibration.isInitialOver_triplePoint`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.LeftLocalization.pointTriples

variable {S : SSet.{u}} [SSet.Quasicategory S] (s : S _⦋0⦌)

/-- The point of a triple is an inner fibration. -/
theorem innerFibration_point : SSet.InnerFibration (point s) := by
  have h₁ : SSet.leftFibrations
      (pullback.snd (sliceEnd s) ((outgoingArrows S).obj (Over.mk (𝟙 S))).hom) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) (leftFibrations_sliceEnd s)
  have := h₁.innerFibration
  have h₂ : SSet.InnerFibration (pullback.fst (Over.mk (𝟙 S)).hom (arrowSource S)) := by
    have := (isIsofibration_arrowEnd_zero S).2.2.1
    rw [arrowEnd_eq_evalAt] at this
    exact Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip this
  exact ⟨SSet.innerFibrations.comp_mem _ _ (SSet.mem_innerFibrations _) h₂.mem⟩

/-- **A coproduct is initial.** A triple whose two legs are a coproduct in the homotopy category is
initial over its point when an initial triple over that point exists. -/
theorem isInitialOver_of_existsUnique_desc {v : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌}
    (hex : ∃ m, (point s).app _ m = (point s).app _ v ∧ IsInitialOver (point s) m)
    (hv : ∀ {y : S _⦋0⦌}
      (f : HomotopyCategory.mk (V := (SSet.truncation 2).obj S) s ⟶ HomotopyCategory.mk y)
      (g : HomotopyCategory.mk (V := (SSet.truncation 2).obj S) ((point s).app _ v) ⟶
        HomotopyCategory.mk y),
      ∃! u, leftHom s v ≫ u = f ∧ rightHom s v ≫ u = g) :
    IsInitialOver (point s) v := by
  obtain ⟨m, hb, hm⟩ := hex
  obtain ⟨E, hE⟩ := hm.exists_edge_lift ((SSet.Edge.id _).ofEq rfl hb)
  have := innerFibration_point s
  have : SSet.Quasicategory (pointTriples s (Over.mk (𝟙 S))) :=
    SSet.quasicategory_of_innerFibration (point s)
  -- the two ends of the second arrow move invertibly
  have hp : S.IsInvertibleEdge (E.map (point s)).edge := by
    change S.IsInvertibleEdge ((point s).app _ E.edge)
    rw [hE]
    exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩
  let e := HomotopyCategory.homMk (E.map (point s)).toTruncated
  let u := HomotopyCategory.homMk (E.map (hom s (Over.mk (𝟙 S)))).toTruncated
  have : IsIso e := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 hp
  obtain ⟨w, ⟨hw₁, hw₂⟩, -⟩ := hv (leftHom s m) (inv e ≫ rightHom s m)
  have huw : IsIso u := by
    refine ⟨w, (existsUnique_desc s hm _ _).unique ⟨?_, ?_⟩ ⟨Category.comp_id _,
      Category.comp_id _⟩,
        (hv _ _).unique ⟨?_, ?_⟩ ⟨Category.comp_id _, Category.comp_id _⟩⟩
    · rw [← Category.assoc, leftHom_comp s E, hw₁]
    · rw [← Category.assoc, rightHom_comp s E, Category.assoc, hw₂, IsIso.hom_inv_id_assoc]
    · rw [← Category.assoc, hw₁, leftHom_comp s E]
    · rw [← Category.assoc, hw₂, Category.assoc, rightHom_comp s E, IsIso.inv_hom_id_assoc]
  have hh : S.IsInvertibleEdge (E.map (hom s (Over.mk (𝟙 S)))).edge :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).2 huw
  -- so the second arrow moves invertibly
  have hR : ((ihom (Δ[1] : SSet.{u})).obj S).IsInvertibleEdge ((rightArrow s).app _ E.edge) := by
    refine isInvertibleEdge_of_components (E.map (rightArrow s)) fun i ↦ ?_
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · exact (rightArrow_source_edge s E.edge).symm ▸ hp
    · exact (rightArrow_target_edge s E.edge).symm ▸ hh
  -- and the edge is invertible
  let t := pullback.snd (sliceEnd s) ((outgoingArrows S).obj (Over.mk (𝟙 S))).hom
  have ht : SSet.leftFibrations t :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) (leftFibrations_sliceEnd s)
  let i := pullback.snd (𝟙 S) (arrowSource S)
  have hi : rightArrow s = t ≫ i := rfl
  have : SSet.Quasicategory ((outgoingArrows S).obj (Over.mk (𝟙 S))).left := by
    change SSet.Quasicategory (pullback (𝟙 S) (arrowSource S))
    have : SSet.InnerFibration i := by
      have : IsIso i := inferInstance
      exact ⟨MorphismProperty.of_isIso _ i⟩
    exact SSet.quasicategory_of_innerFibration i
  have hinv : SSet.IsInvertibleEdge _ E.edge := by
    refine ht.isInvertibleEdge_of_map ?_
    obtain ⟨I⟩ := hR
    have h' : t.app _ E.edge = (inv i).app _ ((rightArrow s).app _ E.edge) := by
      rw [hi, NatTrans.comp_app_apply, ← NatTrans.comp_app_apply i (inv i), IsIso.hom_inv_id]
      rfl
    exact ⟨(I.map (inv i)).ofEq h'.symm⟩
  obtain ⟨I⟩ := hinv
  let I' : E.InvStruct := I.ofEq rfl
  have hJ : SSet.IsInvertibleEdge _ I'.inv.edge := ⟨I'.invStructInv.ofEq rfl⟩
  have h := IsInitialOver.of_invertible (π := point s) _ hJ
    (by rw [I'.inv.tgt_eq]; exact hm)
  rwa [I'.inv.src_eq] at h

end InfinityCat.LeftLocalization.pointTriples

namespace InfinityCat.mappingFibration

open InfinityCat.LeftLocalization

variable {S : SSet.{u}} {K : Over S} (s : S _⦋0⦌)

/-- A triple over the arrows out of `s` with the arrows exchanged, over the identity of `S`. -/
def exchange : arrowTriples K.hom (sliceEnd s) ⟶ pointTriples s (Over.mk (𝟙 S)) :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm ≫
    pointTriples.map s (Over.homMk K.hom (Category.comp_id _) : K ⟶ Over.mk (𝟙 S))

/-- The arrow out of `s` of an exchanged triple is that of the triple. -/
theorem exchange_leftArrow :
    exchange (K := K) s ≫ pointTriples.leftArrow s =
      tripleEnd K.hom (sliceEnd s) ≫ pullback.snd _ _ := by
  simp only [exchange, pointTriples.leftArrow, Category.assoc, pullback.lift_fst_assoc]
  exact pullback.lift_fst_assoc _ _ _ _

/-- The second arrow of an exchanged triple is that of the triple. -/
theorem exchange_rightArrow :
    exchange (K := K) s ≫ pointTriples.rightArrow s = tripleArrow K.hom (sliceEnd s) := by
  simp only [exchange, pointTriples.rightArrow, Category.assoc, pullback.lift_snd_assoc]
  refine Eq.trans
    (congrArg (pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ ·) (pullback.lift_snd _ _ _)) ?_
  exact pullback.lift_snd_assoc _ _ _ _

section PointSection

variable (α β : (Δ[0] : SSet.{u}) ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
  (hα : α ≫ arrowSource S = fst _ _ ≫ (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
  (hβ : β ≫ arrowSource S = snd _ _ ≫ K.hom)
  (hαβ : β ≫ arrowTarget S = α ≫ arrowTarget S)

/-- The exchanged triples of the section have the first given arrow out of `s`. -/
theorem pointSection_leftArrow :
    (pointSection s α β hα hβ hαβ ≫ exchange s) ≫ pointTriples.leftArrow s =
      atPoint K ≫ α := by
  rw [Category.assoc, exchange_leftArrow]
  exact (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans (pullback.lift_snd _ _ _)

/-- The exchanged triples of the section have the second given arrow out of the element. -/
theorem pointSection_rightArrow :
    (pointSection s α β hα hβ hαβ ≫ exchange s) ≫ pointTriples.rightArrow s =
      atPoint K ≫ β := by
  rw [Category.assoc, exchange_rightArrow]
  exact triplesLift_arrow _ _ _ _ _ _ _

end PointSection

/-- A triple is initial over its element when its image over the identity is initial over its
point. -/
theorem isInitialOver_triplePoint (v : (arrowTriples K.hom (sliceEnd s)) _⦋0⦌)
    (hv : IsInitialOver (pointTriples.point s) ((exchange (K := K) s).app _ v)) :
    IsInitialOver (triplePoint K.hom (sliceEnd s)) v := by
  let x : arrowTriples K.hom (sliceEnd s) ⟶ pointTriples s K :=
    pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm
  let y : pointTriples s K ⟶ arrowTriples K.hom (sliceEnd s) :=
    pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm
  have : IsIso x := ⟨y, by
    refine pullback.hom_ext ?_ ?_ <;>
      simp only [x, y, Category.assoc, Category.id_comp, pullback.lift_fst, pullback.lift_snd],
    by
    refine pullback.hom_ext ?_ ?_ <;>
      simp only [x, y, Category.assoc, Category.id_comp, pullback.lift_fst, pullback.lift_snd]⟩
  have hx : x ≫ pointTriples.base s K = triplePoint K.hom (sliceEnd s) :=
    pullback.lift_snd_assoc _ _ _ _
  refine isInitialOver_of_isPullback
    (IsPullback.of_horiz_isIso (fst := x) (snd := triplePoint K.hom (sliceEnd s))
      (f := pointTriples.base s K) (g := 𝟙 _) ⟨hx.trans (Category.comp_id _).symm⟩) ?_
  refine isInitialOver_of_isPullback
    (pointTriples.isPullback_base s
      (Over.homMk K.hom (Category.comp_id _) : K ⟶ Over.mk (𝟙 S))) ?_
  rwa [← NatTrans.comp_app_apply]

end InfinityCat.mappingFibration

end
