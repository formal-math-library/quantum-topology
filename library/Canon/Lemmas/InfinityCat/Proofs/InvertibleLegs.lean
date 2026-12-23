import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good
import Canon.Lemmas.InfinityCat.Proofs.ProductEquivalenceColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceReflection

/-!
# Cocones with invertible legs

A cocone whose legs are invertible contracts onto the constant cocone at its apex.  Over a shape
for which constant cocones are colimit cocones it is therefore a colimit cocone, and so is the
image under a functor of two variables of the pair of it and of a colimit cocone that the
functor preserves in the second variable.

## Main results

* `InfinityCat.HasInvertibleLegs.exists_homotopy`
* `InfinityCat.HasInvertibleLegs.isColimitCocone`
* `InfinityCat.HasInvertibleLegs.isColimitCocone_lift`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {L X Y Z : SSet.{u}}

/-- The legs of a cocone are invertible. -/
def HasInvertibleLegs (a : L ⊗ Δ[1] ⟶ X) : Prop :=
  ∀ l : L _⦋0⦌,
    Nonempty (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 _) ≫ a))).InvStruct

/-- A constant edge is degenerate. -/
theorem yonedaEquiv_const_one (x : X _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const x : Δ[1] ⟶ X) = X.σ 0 x :=
  congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map ψ.op x)
    (SimplexCategory.eq_const_to_zero _).symm

namespace HasInvertibleLegs

/-- A constant cocone has invertible legs. -/
theorem const (x : X _⦋0⦌) : HasInvertibleLegs (SSet.const x : L ⊗ Δ[1] ⟶ X) := fun l => by
  refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
  exact (Edge.id_edge x).trans (yonedaEquiv_const_one x).symm

/-- Functors keep legs invertible. -/
theorem comp {a : L ⊗ Δ[1] ⟶ X} (ha : HasInvertibleLegs a) (F : X ⟶ Y) :
    HasInvertibleLegs (a ≫ F) := fun l => by
  obtain ⟨I⟩ := ha l
  refine ⟨(I.map F).ofEq ?_⟩
  rw [← Category.assoc]
  exact (SSet.yonedaEquiv_comp _ F).symm

/-- Equivalent functors make the same legs invertible. -/
theorem comp_of_areEquivalentMaps [Quasicategory Y] {a : L ⊗ Δ[1] ⟶ X} {F G : X ⟶ Y}
    (ha : HasInvertibleLegs (a ≫ F)) (h : AreEquivalentMaps F G) :
    HasInvertibleLegs (a ≫ G) := fun l => by
  obtain ⟨H, hH⟩ := areNaturallyEquivalent_iff.1
    (areNaturallyEquivalent_of_areEquivalentMaps h.symm)
  let e := SSet.yonedaEquiv (lift (SSet.const l) (𝟙 _) ≫ a)
  have he : ∀ K : X ⟶ Y, SSet.yonedaEquiv (lift (SSet.const l) (𝟙 _) ≫ a ≫ K) = K.app _ e :=
    fun K => by rw [← Category.assoc]; exact SSet.yonedaEquiv_comp _ K
  rw [he]
  exact hH.isEquivalenceEdge_of_target e (he F ▸ ha l)

/-- The maximum of two points of the interval. -/
def intervalMax : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  mapOfPair ⟨fun x => max x.1 x.2, fun _ _ h => max_le_max h.1 h.2⟩

/-- **A cocone with invertible legs contracts onto its apex.** -/
theorem exists_homotopy {a : L ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (ha : HasInvertibleLegs a)
    (hx : ι₁ ≫ a = SSet.const x) :
    ∃ H : Homotopy a (SSet.const x), H.IsInvertible ∧ ι₁ ▷ Δ[1] ≫ H.h = SSet.const x := by
  let h : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ X :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ intervalMax) ≫ a
  have hmax₀ : ∀ d (t : (Δ[1] : SSet.{u}).obj d),
      intervalMax.app d (t, endSimplex d 0) = t := fun d t =>
    SSet.stdSimplex.ext _ _ fun i => max_eq_left (Fin.zero_le _)
  have hmax₁ : ∀ d (t : (Δ[1] : SSet.{u}).obj d),
      intervalMax.app d (t, endSimplex d 1) = endSimplex d 1 := fun d t =>
    SSet.stdSimplex.ext _ _ fun i => max_eq_right (Fin.le_last _)
  have hend : ∀ d (l : L.obj d), a.app d (l, endSimplex d 1) = (SSet.const x : L ⟶ X).app d l :=
    fun d l => congrArg (fun φ : L ⟶ X => φ.app d l) hx
  refine ⟨Homotopy.ofCylinder h ?_ ?_, fun c => ?_, ?_⟩
  · ext d ⟨l, t⟩
    exact congrArg (fun s => a.app d (l, s)) (hmax₀ d t)
  · ext d ⟨l, t⟩
    exact (congrArg (fun s => a.app d (l, s)) (hmax₁ d t)).trans (hend d l)
  · obtain ⟨l, t⟩ := c
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine isEquivalenceEdge_of_edge_eq ?_ (ha l)
      refine congrArg (a.app _) (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun j => ?_))
      · exact (yonedaEquiv_const_one l).trans (Edge.id_edge _).symm
      · fin_cases j <;> rfl
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.id x) ?_ ⟨Edge.InvStruct.invStructId x⟩
      refine ((Edge.id_edge x).trans (yonedaEquiv_const_one x).symm).trans
        (((hend (op ⦋1⦌) (L.σ 0 l)).symm.trans ?_))
      exact congrArg (a.app _) (Prod.ext (Edge.id_edge _).symm
        (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl))
  · ext d ⟨l, t⟩
    exact (congrArg (fun s => a.app d (l, s)) (SSet.stdSimplex.ext _ _ fun i =>
      max_eq_left (Fin.le_last _))).trans (hend d l)

variable [Quasicategory X]
  (hconst : ∀ (W : SSet.{u}) [Quasicategory W] (w : W _⦋0⦌),
    IsColimitCocone (SSet.const w : L ⊗ Δ[1] ⟶ W) w)

include hconst

/-- Over a shape for which constant cocones are colimit cocones, a cocone with invertible legs
is one. -/
theorem isColimitCocone {a : L ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (ha : HasInvertibleLegs a)
    (hx : ι₁ ≫ a = SSet.const x) : IsColimitCocone a x := by
  obtain ⟨H, hH, hend⟩ := ha.exists_homotopy hx
  refine isColimitCocone_iff_isColimitCylinder.2 ((IsColimitCylinder.iff_of_homotopy H hH
    (Edge.id x) ⟨Edge.InvStruct.invStructId x⟩ ?_).2
      (isColimitCocone_iff_isColimitCylinder.1 (hconst X x)))
  rw [hend, Edge.id_edge, ← yonedaEquiv_const_one, Equiv.symm_apply_apply, comp_const]

omit hconst [Quasicategory X] in
/-- A pair of a cocone with invertible legs and of a colimit cocone goes to a colimit cocone
under a functor of two variables that preserves it in the second. -/
theorem isColimitCocone_lift [Quasicategory Z] {a : L ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (ha : HasInvertibleLegs a) (hx : ι₁ ≫ a = SSet.const x) {b : L ⊗ Δ[1] ⟶ Y} {y : Y _⦋0⦌}
    (hy : ι₁ ≫ b = SSet.const y) (T : X ⊗ Y ⟶ Z)
    (hT : IsColimitCocone (b ≫ lift (SSet.const x) (𝟙 Y) ≫ T) (T.app _ (x, y))) :
    IsColimitCocone (lift a b ≫ T) (T.app _ (x, y)) := by
  obtain ⟨H, hH, hend⟩ := ha.exists_homotopy hx
  let H' : Homotopy (lift a b ≫ T) (lift (SSet.const x) b ≫ T) :=
    Homotopy.ofCylinder (lift H.h (fst _ _ ≫ b) ≫ T)
      (by rw [← Category.assoc, comp_lift, H.h₀]; rfl)
      (by rw [← Category.assoc, comp_lift, H.h₁]; rfl)
  have hH' : H'.IsInvertible := fun c => by
    refine isEquivalenceEdge_of_edge_eq
      (e := (H.track c).map (lift (𝟙 X) (SSet.const (b.app _ c)) ≫ T)) ?_
      ((hH c).map fun I => I.map _)
    refine congrArg (T.app _) (Prod.ext rfl ?_)
    exact ((yonedaEquiv_const_one _).trans (NatTrans.naturality_apply b _ c).symm).trans
      (congrArg (b.app _) (Edge.id_edge c).symm)
  refine isColimitCocone_iff_isColimitCylinder.2 ((IsColimitCylinder.iff_of_homotopy H' hH'
    (Edge.id _) ⟨Edge.InvStruct.invStructId _⟩ ?_).2 (isColimitCocone_iff_isColimitCylinder.1 ?_))
  · rw [Edge.id_edge, ← yonedaEquiv_const_one, Equiv.symm_apply_apply, comp_const]
    ext d ⟨l, t⟩
    refine Eq.trans ?_ (NatTrans.naturality_apply T (SimplexCategory.const d.unop ⦋0⦌ 0).op
      ((x, y) : (X ⊗ Y : SSet.{u}) _⦋0⦌))
    exact congrArg (T.app d) (Prod.ext
      (congrArg (fun φ : L ⊗ Δ[1] ⟶ X => φ.app d (l, t)) hend)
      (congrArg (fun φ : L ⟶ Y => φ.app d l) hy))
  · rwa [← Category.assoc, comp_lift, comp_const, Category.comp_id] at hT

end HasInvertibleLegs

end InfinityCat
