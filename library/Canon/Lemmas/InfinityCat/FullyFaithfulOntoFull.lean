import Canon.InfinityCat.EssentialImage
import Canon.Lemmas.InfinityCat.MappingClasses
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# Trivial fibrations onto full subcategories

A functor `F : C ⟶ D` that factors as a trivial fibration onto the full subcategory spanned by a
set `Q` of objects is fully faithful; if `Q` is closed under equivalence, it is the essential
image of `F`.

## Main results

* `InfinityCat.isFullyFaithful_of_lifting`: the functor is fully faithful.
* `InfinityCat.mem_essentialImage_iff_of_lifting`: its essential image is `Q`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The ends of `Δ[1]` lie in its boundary. -/
theorem endSimplex_mem_boundary_one (d : SimplexCategoryᵒᵖ) (j : Fin 2) :
    endSimplex.{u} d j ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d :=
  (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])

variable {C D : SSet.{u}} {F : C ⟶ D} {Q : Set (D _⦋0⦌)}
  (g : C ⟶ (fullSubcomplex D Q : SSet.{u})) (hg : g ≫ (fullSubcomplex D Q).ι = F)
  (hlift : ∀ {K L : SSet.{u}} (i : K ⟶ L) [Mono i], HasLiftingProperty i g)

include hg in
/-- The values of `F` lie in `Q`. -/
theorem app_mem_of_factorization (x : C _⦋0⦌) : F.app _ x ∈ Q :=
  hg ▸ (vertex_mem_fullSubcomplex_iff _).1 (g.app _ x).2

include hg hlift in
/-- The maps into the mapping spaces of `C` lift against monomorphisms along the map of mapping
spaces. -/
theorem exists_lift_mapSpaceMap (x y : C _⦋0⦌) {L : SSet.{u}} (A : L.Subcomplex)
    (a : (A : SSet.{u}) ⟶ C.mapSpace x y) (b : L ⟶ D.mapSpace (F.app _ x) (F.app _ y))
    (h : a ≫ mapSpaceMap F x y = A.ι ≫ b) :
    ∃ t : L ⟶ C.mapSpace x y, A.ι ≫ t = a ∧ t ≫ mapSpaceMap F x y = b := by
  -- the given part and the ends
  let G : (A : SSet.{u}) ⊗ Δ[1] ⟶ C := MappingClass.cylinder a
  obtain ⟨f, hf₀, hf₁, hfA⟩ := exists_glueEnds A G (SSet.const x) (SSet.const y)
    ((MappingClass.ι₀_cylinder a).trans (comp_const _ _).symm)
    ((MappingClass.ι₁_cylinder a).trans (comp_const _ _).symm)
  -- the cylinder of `b` lies over `Q`
  let B : L ⊗ Δ[1] ⟶ D := MappingClass.cylinder b
  have hB₀ : ∀ (d : SimplexCategoryᵒᵖ) (l : L.obj d),
      B.app d (l, endSimplex d 0) = (SSet.const (F.app _ x) : L ⟶ D).app d l := fun d l =>
    congrArg (fun φ : L ⟶ D => φ.app d l) (MappingClass.ι₀_cylinder b)
  have hB₁ : ∀ (d : SimplexCategoryᵒᵖ) (l : L.obj d),
      B.app d (l, endSimplex d 1) = (SSet.const (F.app _ y) : L ⟶ D).app d l := fun d l =>
    congrArg (fun φ : L ⟶ D => φ.app d l) (MappingClass.ι₁_cylinder b)
  have hBQ : ∀ z : (L ⊗ Δ[1] : SSet.{u}) _⦋0⦌, B.app _ z ∈ Q := by
    rintro ⟨l, c⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective c
    fin_cases i
    · exact (congrArg (· ∈ Q) ((congrArg (fun c => B.app _ (l, c)) (by
        ext j; fin_cases j; rfl)).trans ((hB₀ _ l).trans (const_app_vertex _ _)))).mpr
          (app_mem_of_factorization g hg x)
    · exact (congrArg (· ∈ Q) ((congrArg (fun c => B.app _ (l, c)) (by
        ext j; fin_cases j; rfl)).trans ((hB₁ _ l).trans (const_app_vertex _ _)))).mpr
          (app_mem_of_factorization g hg y)
  let B' : L ⊗ Δ[1] ⟶ (fullSubcomplex D Q : SSet.{u}) :=
    Subcomplex.lift B (range_le_fullSubcomplex B hBQ)
  -- the lift
  have sq : CommSq f (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι g B' := by
    refine ⟨(cancel_mono (fullSubcomplex D Q).ι).1 ?_⟩
    rw [Category.assoc, Category.assoc, hg, Subcomplex.lift_ι]
    ext d ⟨⟨l, c⟩, hy⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with hc | hl
    · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary hc
      fin_cases i
      · exact (congrArg (F.app d) (hf₀ d ⟨(l, _), hy⟩ rfl)).trans
          ((congrArg (fun φ : L ⟶ D => φ.app d l) (const_comp x F)).trans (hB₀ d l).symm)
      · exact (congrArg (F.app d) (hf₁ d ⟨(l, _), hy⟩ rfl)).trans
          ((congrArg (fun φ : L ⟶ D => φ.app d l) (const_comp y F)).trans (hB₁ d l).symm)
    · refine (congrArg (F.app d) (hfA d ⟨(l, c), hy⟩ hl)).trans ?_
      have e := congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ D => φ.app d (c, ⟨l, hl⟩))
        ((arrows_comp_mapSpaceMap F a).symm.trans (congrArg mapSpace.arrows h))
      exact e.trans (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ D =>
        φ.app d (c, ⟨l, hl⟩)) (mapSpace.arrows_comp A.ι b))
  have := hlift (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι
  have hT : sq.lift ≫ F = B := by
    rw [← hg, sq.fac_right_assoc, Subcomplex.lift_ι]
  have hTf : ∀ (d : SimplexCategoryᵒᵖ) z hz, sq.lift.app d z = f.app d ⟨z, hz⟩ := fun d z hz =>
    congrArg (fun φ : (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C =>
      φ.app d ⟨z, hz⟩) sq.fac_left
  refine ⟨mapSpace.ofArrows ((β_ _ _).hom ≫ sq.lift) ?_ ?_, ?_, ?_⟩
  · ext d l
    have hz : (l, endSimplex d 0) ∈
        (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (endSimplex_mem_boundary_one d 0))
    exact ((hTf d _ hz).trans (hf₀ d ⟨_, hz⟩ rfl))
  · ext d l
    have hz : (l, endSimplex d 1) ∈
        (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (endSimplex_mem_boundary_one d 1))
    exact ((hTf d _ hz).trans (hf₁ d ⟨_, hz⟩ rfl))
  · refine mapSpace.hom_ext ?_
    rw [mapSpace.arrows_comp, mapSpace.arrows_ofArrows]
    ext d ⟨c, l⟩
    have hz : (l.1, c) ∈ (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr l.2)
    exact (hTf d _ hz).trans (hfA d ⟨_, hz⟩ l.2)
  · refine mapSpace.hom_ext ?_
    rw [arrows_comp_mapSpaceMap, mapSpace.arrows_ofArrows, Category.assoc, hT]
    exact SymmetricCategory.symmetry_assoc _ _ _

include hg hlift in
/-- A functor that is a trivial fibration onto a full subcategory is fully faithful. -/
theorem isFullyFaithful_of_lifting [Quasicategory D] : IsFullyFaithful F := by
  have := quasicategory_fullSubcomplex (X := D) Q
  have : InnerFibration g := ⟨fun _ _ i hi =>
    have : Mono i := innerHornInclusions_le_monomorphisms _ hi
    hlift i⟩
  have := quasicategory_of_innerFibration g
  refine isFullyFaithful_iff.2 fun x y => ?_
  refine isHomotopyEquivalence_of_homotopy _ (fun K a a' ⟨H⟩ => ?_) fun K b => ?_
  · let U : (K ⊗ Δ[1] : SSet.{u}).Subcomplex :=
      (⊥ : K.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
    let e := (Subcomplex.isInitialBot (X := K)).to
    obtain ⟨f, hf₀, hf₁, -⟩ := exists_glueEnds (⊥ : K.Subcomplex) (fst _ _ ≫ e _) a a'
      ((Subcomplex.isInitialBot).hom_ext _ _) ((Subcomplex.isInitialBot).hom_ext _ _)
    have hU : f ≫ mapSpaceMap F x y = U.ι ≫ H.h := by
      ext d ⟨⟨k, c⟩, hy⟩
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with hc | hl
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary hc
        fin_cases i
        · exact (congrArg ((mapSpaceMap F x y).app d) (hf₀ d ⟨_, hy⟩ rfl)).trans
            (congrArg (fun φ : K ⟶ _ => φ.app d k) H.h₀).symm
        · exact (congrArg ((mapSpaceMap F x y).app d) (hf₁ d ⟨_, hy⟩ rfl)).trans
            (congrArg (fun φ : K ⟶ _ => φ.app d k) H.h₁).symm
      · exact absurd hl (by simp)
    obtain ⟨t, ht, -⟩ := exists_lift_mapSpaceMap g hg hlift x y U f H.h hU
    exact ⟨{ h := t
             h₀ := by
              ext d k
              have hy : (k, endSimplex d 0) ∈ U.obj d :=
                (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (endSimplex_mem_boundary_one d 0))
              exact (congrArg (fun φ : (U : SSet.{u}) ⟶ _ => φ.app d ⟨_, hy⟩) ht).trans
                (hf₀ d ⟨_, hy⟩ rfl)
             h₁ := by
              ext d k
              have hy : (k, endSimplex d 1) ∈ U.obj d :=
                (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (endSimplex_mem_boundary_one d 1))
              exact (congrArg (fun φ : (U : SSet.{u}) ⟶ _ => φ.app d ⟨_, hy⟩) ht).trans
                (hf₁ d ⟨_, hy⟩ rfl)
             rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }⟩
  · obtain ⟨t, -, ht⟩ := exists_lift_mapSpaceMap g hg hlift x y (⊥ : K.Subcomplex)
      ((Subcomplex.isInitialBot).to _) b ((Subcomplex.isInitialBot).hom_ext _ _)
    exact ⟨t, ht ▸ ⟨SSet.RelativeMorphism.Homotopy.refl _⟩⟩

include hg hlift in
/-- The essential image of such a functor is the set of objects `Q`, when that set is closed under
equivalence. -/
theorem mem_essentialImage_iff_of_lifting
    (hQ : ∀ {a b : D _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → a ∈ Q → b ∈ Q) (d : D _⦋0⦌) :
    d ∈ (essentialImage F).obj (op ⦋0⦌) ↔ d ∈ Q := by
  refine (vertex_mem_fullSubcomplex_iff d).trans ⟨fun ⟨c, e, he⟩ =>
    hQ e he (app_mem_of_factorization g hg c), fun hd => ?_⟩
  have := hlift (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  have sq : CommSq ((Subcomplex.isInitialBot).to C) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι g
      (SSet.const ⟨d, (vertex_mem_fullSubcomplex_iff d).2 hd⟩) :=
    ⟨(Subcomplex.isInitialBot).hom_ext _ _⟩
  let c : C _⦋0⦌ := SSet.yonedaEquiv sq.lift
  have hc : F.app _ c = d := by
    have h := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ (fullSubcomplex D Q : SSet.{u}) =>
      (SSet.yonedaEquiv φ).1) sq.fac_right
    rw [SSet.yonedaEquiv_comp] at h
    refine hg ▸ h.trans ?_
    change D.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op d = d
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
      Functor.map_id_apply]
  refine ⟨c, ?_⟩
  rw [hc]
  exact ⟨Edge.id d, isInvertibleEdge_id d⟩

end InfinityCat
