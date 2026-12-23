import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration
import Canon.Lemmas.SSet.DiscreteBase
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.ShapeValues

/-!
# Values of a diagram of sets over a filtered shape

A diagram of sets on a category `A` has a simplicial set of values over every shape `X ⟶ nerve A`.
Over a filtered shape it is weakly equivalent to the colimit of the diagram: a finite family of
values over one point becomes constant at a later stage.

## Main results

* `FurtherNotions.AccessibleNerve.isDiscreteLeftFibration_valuesProj`: the values over the shape.
* `FurtherNotions.AccessibleNerve.isWeakEquivalence_valuesToApex`: the comparison with the colimit.
-/

universe v₁ u₁ u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open DerivedGeometry InfinityCat SatakeTheory.AnimatedEquivalence

noncomputable section

namespace FurtherNotions.AccessibleNerve

/-- Elements of one stage of a filtered diagram of sets that have one image in the colimit agree at
a later stage, finitely many at a time. -/
theorem exists_common_image {A : Type u₁} [Category.{v₁} A] [IsFiltered A] {Q : A ⥤ Type u}
    {c : Cocone Q} (hc : IsColimit c) (t : c.pt) {ι : Type*} [Finite ι] (a : A) (g : ι → Q.obj a)
    (hg : ∀ i, c.ι.app a (g i) = t) :
    ∃ (b : A) (f : a ⟶ b) (y : Q.obj b), c.ι.app b y = t ∧ ∀ i, Q.map f (g i) = y := by
  obtain ⟨a₀, g₀, h₀⟩ := Types.jointly_surjective Q hc t
  let b₀ := IsFiltered.max a a₀
  let l : a ⟶ b₀ := IsFiltered.leftToMax a a₀
  let r : a₀ ⟶ b₀ := IsFiltered.rightToMax a a₀
  have hr : c.ι.app b₀ (Q.map r g₀) = t := (ConcreteCategory.congr_hom (c.w r) g₀).trans h₀
  have h : ∀ i, ∃ (k : A) (f : b₀ ⟶ k), Q.map f (Q.map l (g i)) = Q.map f (Q.map r g₀) := fun i ↦
    (Types.FilteredColimit.isColimit_eq_iff' hc _ _).1
      (((ConcreteCategory.congr_hom (c.w l) (g i)).trans (hg i)).trans hr.symm)
  choose k f hf using h
  obtain ⟨b, m, n, hm⟩ := IsFiltered.wideSpan f
  refine ⟨b, l ≫ m, Q.map m (Q.map r g₀),
    (ConcreteCategory.congr_hom (c.w m) _).trans hr, fun i ↦ ?_⟩
  rw [Functor.map_comp_apply, ← hm i, Functor.map_comp_apply, Functor.map_comp_apply, hf i]

variable {A : Type} [Category.{u} A] (Q : A ⥤ Type u) (X : Over (nerve A))

/-- The projection of the values of a diagram of sets over a shape to the shape. -/
def valuesProj : shapeValues (Q ⋙ discreteKanComplex) X ⟶ X.left where
  app _ := ↾fun z ↦ z.1.1
  naturality _ _ _ := rfl

/-- A simplex of the shape has one lift to the values that starts at a given value. -/
theorem isDiscreteLeftFibration_valuesProj : IsDiscreteLeftFibration (valuesProj Q X) := by
  intro n t z hz
  obtain ⟨v, g, rfl⟩ := exists_eq_valueOver z
  obtain rfl : v = vertexOf t 0 := hz
  let θ : op ⦋n⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
  let s : ComposableArrows A n := X.hom.app _ t
  have h : s.obj (θ.unop.toOrderHom 0) =
      (X.hom.app _ (X.left.map θ t) : ComposableArrows A 0).obj 0 :=
    congrArg (fun s : ComposableArrows A 0 ↦ s.obj 0) (NatTrans.naturality_apply X.hom θ t).symm
  let m : s.obj 0 ⟶ (X.hom.app _ (X.left.map θ t) : ComposableArrows A 0).obj 0 :=
    s.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) ≫ eqToHom h
  have : IsIso m := by
    have : IsIso (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) := ⟨𝟙 _, rfl, rfl⟩
    infer_instance
  have key : ∀ g' : Q.obj (s.obj 0), vertexOf (valueOver (G := Q ⋙ discreteKanComplex) X t g') 0 =
      valueOver X (vertexOf t 0) (Q.map m g') := fun g' ↦
    map_valueOver (G := Q ⋙ discreteKanComplex) X θ t g' h
  let e : Q.obj (s.obj 0) ≃ Q.obj _ := (Q.mapIso (asIso m)).toEquiv
  refine ⟨valueOver X t (e.symm g),
    ⟨rfl, (key _).trans (congrArg (valueOver X _) (e.apply_symm_apply g))⟩, ?_⟩
  rintro y ⟨hy, hy₀⟩
  obtain ⟨x, g', rfl⟩ := exists_eq_valueOver y
  obtain rfl : x = t := hy
  exact congrArg (valueOver X x) (e.eq_symm_apply.2 (eq_of_heq (Sigma.mk.inj_iff.1
    (congrArg (fun z : (shapeValues (Q ⋙ discreteKanComplex) X) _⦋0⦌ ↦ z.1.2)
      ((key g').symm.trans hy₀))).2))

variable {Q}

/-- The values of a diagram of sets over a shape map to the apex of each cocone. -/
def valuesToApex (c : Cocone Q) :
    shapeValues (Q ⋙ discreteKanComplex) X ⟶ HigherCat.discrete.obj c.pt where
  app _ := ↾fun z ↦ c.ι.app (z.1.2.1.obj 0) z.1.2.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z ↦
    ConcreteCategory.congr_hom (c.w (z.1.2.1.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))))
      z.1.2.2

/-- **Filtered colimits of sets are homotopy colimits.**  The values of a filtered diagram of sets
over a filtered shape are weakly equivalent to its colimit. -/
theorem isWeakEquivalence_valuesToApex [IsFiltered A] [Quasicategory X.left]
    (hK : ∀ (L : SSet.{u}) [L.Finite] (s : L ⟶ X.left), ∃ (v : X.left _⦋0⦌)
      (H : L ⊗ Δ[1] ⟶ X.left), ι₀ ≫ H = s ∧ ι₁ ≫ H = SSet.const v)
    (hX : ∀ (v : X.left _⦋0⦌) (b : A) (f : (X.hom.app _ v : ComposableArrows A 0).obj 0 ⟶ b),
      ∃ e : X.left _⦋1⦌, X.left.δ 1 e = v ∧ X.hom.app _ e = ComposableArrows.mk₁ f)
    {c : Cocone Q} (hc : IsColimit c) : HigherCat.IsWeakEquivalence (valuesToApex X c) := by
  refine (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    (isWeakEquivalence_of_finite_nullhomotopic_fibres (valuesToApex X c) (𝟙 _)
      (fun t L _ s hs ↦ ?_) fun t L _ s hs ↦ ?_)
  · have hd := isDiscreteLeftFibration_valuesProj Q X
    have hl := hd.leftFibrations
    have := hl.innerFibration
    have := quasicategory_of_innerFibration (valuesProj Q X)
    obtain ⟨v, H, H₀, H₁⟩ := hK L (s ≫ valuesProj Q X)
    obtain ⟨H', hH', hH'₀⟩ := hl.exists_homotopy_lift₀ H s H₀.symm
    have hv : (ι₁ ≫ H') ≫ valuesProj Q X = SSet.const v := by rw [Category.assoc, hH', H₁]
    have h₁ : ∀ z : L _⦋0⦌, ∃ g : Q.obj ((X.hom.app _ v : ComposableArrows A 0).obj 0),
        (ι₁ ≫ H').app _ z = valueOver (G := Q ⋙ discreteKanComplex) X v g ∧
          c.ι.app _ g = t := fun z ↦ by
      obtain ⟨x, g, hg⟩ := exists_eq_valueOver ((ι₁ ≫ H').app _ z)
      obtain rfl : x = v := (congrArg (fun w ↦ (valuesProj Q X).app _ w) hg).symm.trans
        ((congrArg (fun φ ↦ φ.app _ z) hv).trans (SSet.const_app_vertex v z))
      refine ⟨g, hg, ?_⟩
      have h := HigherCat.discrete_app_edge (valuesToApex X c) (homotopyEdge H' z)
      rw [hH'₀] at h
      exact (congrArg (fun w ↦ (valuesToApex X c).app _ w) hg).symm.trans (h.symm.trans (hs z))
    choose g hg hgt using h₁
    obtain ⟨b, f, y, hy, hf⟩ := exists_common_image hc t _ g hgt
    obtain ⟨e, he, hef⟩ := hX v b f
    let ε (z : L _⦋0⦌) : (shapeValues (Q ⋙ discreteKanComplex) X) _⦋1⦌ :=
      ⟨(e, ⟨ComposableArrows.mk₁ f, g z⟩), hef.symm⟩
    have hw : ComposableArrows.mk₀ b = X.hom.app _ (X.left.δ 0 e) := by
      refine Eq.trans ?_ (NatTrans.naturality_apply X.hom (SimplexCategory.δ 0).op e).symm
      rw [hef]
      exact ComposableArrows.ext₀ rfl
    let w : (shapeValues (Q ⋙ discreteKanComplex) X) _⦋0⦌ :=
      ⟨(X.left.δ 0 e, ⟨ComposableArrows.mk₀ b, y⟩), hw⟩
    obtain ⟨U, hU, hU₀⟩ := hl.exists_transport_along (ι₁ ≫ H') hv (Edge.mk e he rfl)
    have hU₁ : ι₁ ≫ U = SSet.const w := hd.hom_ext
      (by rw [Category.assoc, hU, Edge.ι₁_snd_toMap, const_comp]; rfl) fun z ↦ by
      have key : (homotopyEdge U z).edge = ε z := by
        refine hd.simplex_ext ?_ ?_
        · change (U ≫ valuesProj Q X).app _ _ = e
          rw [hU]
          exact Equiv.apply_symm_apply yonedaEquiv e
        · rw [vertexOf_zero_one, (homotopyEdge U z).src_eq, hU₀, hg]
          refine shapeValues_ext ((vertexOf_zero_one e).trans he).symm
            (Sigma.ext (ComposableArrows.ext₀ rfl) (heq_of_eq ?_))
          exact (Functor.map_id_apply Q _ (g z)).symm
      have h := congrArg ((shapeValues (Q ⋙ discreteKanComplex) X).δ 0) key
      refine (homotopyEdge U z).tgt_eq.symm.trans (h.trans (Eq.trans ?_
        (SSet.const_app_vertex w z).symm))
      exact shapeValues_ext rfl (Sigma.ext (ComposableArrows.ext₀ rfl) (heq_of_eq (hf z)))
    obtain ⟨σ, hσ₂, hσ₀⟩ := exists_triangle_of_transformations H' U hU₀.symm
    refine ⟨w, L ◁ stdSimplex.δ 1 ≫ σ, hy, ?_, ?_⟩
    · refine Eq.trans ?_ hH'₀
      rw [← hσ₂, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      ext d x
      exact SSet.stdSimplex.ext _ _ fun _ ↦ rfl
    · refine Eq.trans ?_ hU₁
      rw [← hσ₀, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      ext d x
      exact SSet.stdSimplex.ext _ _ fun _ ↦ rfl
  · have h : s = SSet.const t := SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      (HigherCat.discrete_app_map s (SimplexCategory.const ⦋0⦌ d.unop 0).op x).symm.trans (hs _)
    exact ⟨t, fst _ _ ≫ s, rfl, ι₀_fst_assoc _ s, (ι₁_fst_assoc _ s).trans h⟩

end FurtherNotions.AccessibleNerve

end
