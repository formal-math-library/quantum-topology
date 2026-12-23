import Canon.Lemmas.ComplementaryLemmas.ProLeftAdjoint.CommaEquivalence
import Canon.Lemmas.InfinityCat.CompactObjects.SquareTriangles
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts
import Canon.Lemmas.InfinityCat.Stable.HomotopyEvaluation

/-!
# The weak universal property of comma quasi-categories

Let `p : E ⟶ B` and `q : F ⟶ B` be maps of quasi-categories. The arrows of the comma object
`p ↓ q` give, for every simplicial set `A`, a functor from the homotopy category of `(p ↓ q) ^ A`
to the comma category of the functors that `p` and `q` induce on the homotopy categories of maps
out of `A`. This functor is surjective on objects, full and conservative.

## Main definitions and results

* `SSet.commaComparison`: the functor.
* `SSet.commaComparison_obj_surjective`, `SSet.full_commaComparison`,
  `SSet.reflectsIsomorphisms_commaComparison`: its three properties.
* `InfinityCat.MapEdge.exists_square`: equal composites of classes bound a family of squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.MapEdge

variable {K D : SSet.{u}}

/-- Every vertex of the simplicial set of maps is the vertex of a map. -/
theorem mapVertex_surjective : Function.Surjective (mapVertex : (K ⟶ D) → _) := fun v => by
  obtain ⟨h, rfl⟩ := TwoCells.exists_funSimplex_eq v
  refine ⟨lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ h,
    congrArg TwoCells.funSimplex ?_⟩
  rw [← Category.assoc]
  exact (congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ (𝟙 _) (by simp)
    (stdSimplex.isTerminalObj₀.hom_ext _ _))).trans (Category.id_comp h)

/-- The component at a map of the transformation given by a homotopy of the targets. -/
theorem component_postcompTransformation {X Y : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) (c : K ⟶ X) :
    yonedaEquiv (lift (SSet.const (mapVertex c)) (𝟙 Δ[1]) ≫ postcompTransformation K h) =
      TwoCells.funSimplex ((c ▷ Δ[1]) ≫ h) := by
  apply Functor.functorHom_ext
  intro e f
  ext a
  exact congrArg (h.app e) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => rfl))

/-- Composition with a map sends the class of a homotopy to the class of the composite. -/
theorem hoEHomMap_map_cls {X : SSet.{u}} (φ : D ⟶ X) {f g : K ⟶ D} (h : K ⊗ Δ[1] ⟶ D)
    (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    (hoEHomMap K φ).map (cls h h₀ h₁) = cls (f := f ≫ φ) (g := g ≫ φ) (h ≫ φ)
      (by rw [← Category.assoc, h₀]) (by rw [← Category.assoc, h₁]) :=
  rfl

/-- Two equal composites of classes bound a family of squares. -/
theorem exists_square [Quasicategory D] {f g g' k : K ⟶ D} {a b a' b' : K ⊗ Δ[1] ⟶ D}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = k}
    {a₀' : ι₀ ≫ a' = f} {a₁' : ι₁ ≫ a' = g'} {b₀' : ι₀ ≫ b' = g'} {b₁' : ι₁ ≫ b' = k}
    (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls a' a₀' a₁' ≫ cls b' b₀' b₁') :
    ∃ φ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ D, ι₀ ≫ φ = a ∧ (ι₁ ▷ Δ[1]) ≫ φ = b ∧ (ι₀ ▷ Δ[1]) ≫ φ = a' ∧
      ι₁ ≫ φ = b' := by
  obtain ⟨d, d₀, d₁, hd⟩ := exists_cls_eq (cls a a₀ a₁ ≫ cls b b₀ b₁)
  obtain ⟨σ, rfl, rfl, s⟩ := (cls_comp_cls_iff a b d a₀ a₁ b₀ b₁ d₀ d₁).1 hd.symm
  obtain ⟨τ, rfl, rfl, t⟩ :=
    (cls_comp_cls_iff a' b' d a₀' a₁' b₀' b₁' d₀ d₁).1 (h.symm.trans hd.symm)
  obtain ⟨φ, rfl, rfl⟩ := InfinityCat.exists_square σ τ (s.trans t.symm)
  have hσ : ∀ (i : Fin 3) (j v : Fin 2) {m} (t : (Δ[1] : SSet.{u}).obj m),
      (∀ r, j.predAbove (i.succAbove r) = v) → ∀ l, v =
        stdSimplex.asOrderHom ((stdSimplex.σ (n := 1) j).app m
          ((stdSimplex.δ (n := 1) i).app m t)) l := fun i j v m t hr l => (hr _).symm
  have hid : ∀ (i : Fin 3) (j : Fin 2) {m} (t : (Δ[1] : SSet.{u}).obj m),
      (∀ r, j.predAbove (i.succAbove r) = r) →
        t = (stdSimplex.σ (n := 1) j).app m ((stdSimplex.δ (n := 1) i).app m t) :=
    fun i j m t hr => SSet.stdSimplex.ext _ _ fun l => (hr _).symm
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  all_goals ext m x
  · exact congrArg (φ.app m) (Prod.ext (Prod.ext rfl (hid 2 1 x.2 (by decide)))
      (SSet.stdSimplex.ext _ _ (hσ 2 0 0 x.2 (by decide))))
  · exact congrArg (φ.app m) (Prod.ext
      (Prod.ext rfl (SSet.stdSimplex.ext _ _ (hσ 0 1 1 x.2 (by decide)))) (hid 0 0 x.2 (by decide)))
  · exact congrArg (φ.app m) (Prod.ext
      (Prod.ext rfl (SSet.stdSimplex.ext _ _ (hσ 2 0 0 x.2 (by decide)))) (hid 2 1 x.2 (by decide)))
  · exact congrArg (φ.app m) (Prod.ext (Prod.ext rfl (hid 0 0 x.2 (by decide)))
      (SSet.stdSimplex.ext _ _ (hσ 0 1 1 x.2 (by decide))))

end InfinityCat.MapEdge

namespace SSet

open InfinityCat InfinityCat.MapEdge

variable (A : SSet.{u}) {E F B : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B)

/-- The first projection of a comma object. -/
abbrev comma.left : comma p q ⟶ E := comma.toProd p q ≫ fst E F

/-- The second projection of a comma object. -/
abbrev comma.right : comma p q ⟶ F := comma.toProd p q ≫ snd E F

/-- The transformation between maps out of `A` given by the arrows of a comma object starts at the
first projection. -/
theorem ι₀_postcompTransformation_commaCylinder :
    ι₀ ≫ postcompTransformation A (commaCylinder (𝟙 (comma p q))) =
      eHomWhiskerLeft SSet A (comma.left p q) ≫ eHomWhiskerLeft SSet A p :=
  (lift_const_postcompTransformation _ _).trans
    ((congrArg (ihom A).map ((ι₀_commaCylinder _).trans
      ((Category.id_comp _).trans (Category.assoc _ _ _).symm))).trans ((ihom A).map_comp _ _))

/-- The transformation between maps out of `A` given by the arrows of a comma object ends at the
second projection. -/
theorem ι₁_postcompTransformation_commaCylinder :
    ι₁ ≫ postcompTransformation A (commaCylinder (𝟙 (comma p q))) =
      eHomWhiskerLeft SSet A (comma.right p q) ≫ eHomWhiskerLeft SSet A q :=
  (lift_const_postcompTransformation _ _).trans
    ((congrArg (ihom A).map ((ι₁_commaCylinder _).trans
      ((Category.id_comp _).trans (Category.assoc _ _ _).symm))).trans ((ihom A).map_comp _ _))

variable {A p q} in
/-- The cylinder of a map to a comma object starts at the image of its first projection. -/
theorem ι₀_commaCylinder_left (c : A ⟶ comma p q) :
    ι₀ ≫ commaCylinder c = (c ≫ comma.left p q) ≫ p := by
  simp [ι₀_commaCylinder]

variable {A p q} in
/-- The cylinder of a map to a comma object ends at the image of its second projection. -/
theorem ι₁_commaCylinder_right (c : A ⟶ comma p q) :
    ι₁ ≫ commaCylinder c = (c ≫ comma.right p q) ≫ q := by
  simp [ι₁_commaCylinder]

variable [Quasicategory B]

/-- The arrows of a comma object, as a natural transformation between functors of homotopy
categories of maps out of `A`. -/
def commaTwoCell : hoEHomMap A (comma.left p q) ⋙ hoEHomMap A p ⟶
    hoEHomMap A (comma.right p q) ⋙ hoEHomMap A q :=
  HomotopyCategory.mkNatTrans
    (fun x => HomotopyCategory.homMk (component _ (ι₀_postcompTransformation_commaCylinder A p q)
      (ι₁_postcompTransformation_commaCylinder A p q) x).toTruncated)
    fun _ _ e => (homMk_component_square _ (ι₀_postcompTransformation_commaCylinder A p q)
      (ι₁_postcompTransformation_commaCylinder A p q) (Edge.ofTruncated e)).symm

/-- At a map to the comma object the natural transformation is the class of its cylinder. -/
theorem commaTwoCell_app_mapVertex (c : A ⟶ comma p q) :
    (commaTwoCell A p q).app (HomotopyCategory.mk (mapVertex c)) =
      cls (f := (c ≫ comma.left p q) ≫ p) (g := (c ≫ comma.right p q) ≫ q) (commaCylinder c)
        (ι₀_commaCylinder_left c) (ι₁_commaCylinder_right c) := by
  refine congrArg (fun e => HomotopyCategory.homMk e) (Truncated.Edge.ext ?_)
  refine (component_postcompTransformation _ c).trans ?_
  rw [← commaCylinder_comp, Category.comp_id]
  rfl

/-- The functor from the homotopy category of maps from `A` to the comma object of `p` and `q` to
the comma category of the functors induced by `p` and `q`. -/
def commaComparison :
    hoFunctor.obj (sHom A (comma p q)) ⥤ Comma (hoEHomMap A p) (hoEHomMap A q) where
  obj z := ⟨(hoEHomMap A (comma.left p q)).obj z, (hoEHomMap A (comma.right p q)).obj z,
    (commaTwoCell A p q).app z⟩
  map w := ⟨(hoEHomMap A (comma.left p q)).map w, (hoEHomMap A (comma.right p q)).map w,
    (commaTwoCell A p q).naturality w⟩

/-- The comparison functor of a comma object is surjective on objects. -/
theorem commaComparison_obj_surjective : Function.Surjective (commaComparison A p q).obj := by
  rintro ⟨x, y, m⟩
  obtain ⟨a, rfl⟩ := x.mk_surjective
  obtain ⟨b, rfl⟩ := y.mk_surjective
  obtain ⟨f, rfl⟩ := mapVertex_surjective (D := E) a
  obtain ⟨g, rfl⟩ := mapVertex_surjective (D := F) b
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_cls_eq (f := f ≫ p) (g := g ≫ q) m
  obtain ⟨c, rfl, he⟩ := exists_commaCylinder_eq (p := p) (q := q) (lift f g) h
    (by simpa using h₀) (by simpa using h₁)
  obtain rfl : c ≫ comma.left p q = f := by rw [← Category.assoc, he, lift_fst]
  obtain rfl : c ≫ comma.right p q = g := by rw [← Category.assoc, he, lift_snd]
  exact ⟨HomotopyCategory.mk (mapVertex c),
    congrArg (Comma.mk _ _) (commaTwoCell_app_mapVertex A p q c)⟩

variable [Quasicategory E] [Quasicategory F]

/-- The comparison functor of a comma object is full. -/
instance full_commaComparison : (commaComparison A p q).Full where
  map_surjective {z z'} m := by
    obtain ⟨a, rfl⟩ := z.mk_surjective
    obtain ⟨b, rfl⟩ := z'.mk_surjective
    obtain ⟨c, rfl⟩ := mapVertex_surjective (D := comma p q) a
    obtain ⟨c', rfl⟩ := mapVertex_surjective (D := comma p q) b
    obtain ⟨U, U₀, U₁, hU⟩ :=
      exists_cls_eq (D := E) (f := c ≫ comma.left p q) (g := c' ≫ comma.left p q) m.left
    obtain ⟨V, V₀, V₁, hV⟩ :=
      exists_cls_eq (D := F) (f := c ≫ comma.right p q) (g := c' ≫ comma.right p q) m.right
    have hm : cls (f := (c ≫ comma.left p q) ≫ p) (g := (c' ≫ comma.left p q) ≫ p) (U ≫ p)
          (by rw [← Category.assoc, U₀]) (by rw [← Category.assoc, U₁]) ≫
        cls (commaCylinder c') (ι₀_commaCylinder_left c') (ι₁_commaCylinder_right c') =
      cls (commaCylinder c) (ι₀_commaCylinder_left c) (ι₁_commaCylinder_right c) ≫
        cls (f := (c ≫ comma.right p q) ≫ q) (g := (c' ≫ comma.right p q) ≫ q) (V ≫ q)
          (by rw [← Category.assoc, V₀]) (by rw [← Category.assoc, V₁]) := by
      have := m.w
      rw [← hU, ← hV] at this
      rw [← commaTwoCell_app_mapVertex, ← commaTwoCell_app_mapVertex]
      exact this
    obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := InfinityCat.MapEdge.exists_square hm
    obtain ⟨W, hW, he⟩ := exists_commaCylinder_eq (p := p) (q := q) (lift U V) φ
      (by simpa using h₁) (by simpa using h₄)
    have W₀ : ι₀ ≫ W = c := comma_hom_ext (by rw [commaCylinder_comp, hW, h₃]) (by
      rw [Category.assoc, he]
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp [U₀]) (by simp [V₀]))
    have W₁ : ι₁ ≫ W = c' := comma_hom_ext (by rw [commaCylinder_comp, hW, h₂]) (by
      rw [Category.assoc, he]
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp [U₁]) (by simp [V₁]))
    exact ⟨cls W W₀ W₁, Comma.hom_ext _ _
      ((hoEHomMap_map_cls _ W W₀ W₁).trans
        ((cls_congr (by rw [reassoc_of% he, lift_fst])).trans hU))
      ((hoEHomMap_map_cls _ W W₀ W₁).trans
        ((cls_congr (by rw [reassoc_of% he, lift_snd])).trans hV))⟩

/-- The comparison functor of a comma object is conservative. -/
instance reflectsIsomorphisms_commaComparison :
    (commaComparison A p q).ReflectsIsomorphisms where
  reflects {z z'} w _ := by
    have : Quasicategory (comma p q) := (FieldTheoryResults.DefectTriple.isIsofibration_comma_toProd p q).1
    obtain ⟨a, rfl⟩ := z.mk_surjective
    obtain ⟨b, rfl⟩ := z'.mk_surjective
    obtain ⟨c, rfl⟩ := mapVertex_surjective (D := comma p q) a
    obtain ⟨c', rfl⟩ := mapVertex_surjective (D := comma p q) b
    obtain ⟨W, W₀, W₁, rfl⟩ := exists_cls_eq (f := c) (g := c') w
    have key : ∀ {X : SSet.{u}} [Quasicategory X] (φ : comma p q ⟶ X)
        (_ : IsIso ((hoEHomMap A φ).map (cls W W₀ W₁))) (k : A _⦋0⦌),
        InfinityCat.IsInvertibleEdge
          (Edge.mk' (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ W ≫ φ))) := fun φ hφ k => by
      rw [hoEHomMap_map_cls] at hφ
      exact (isInvertibleTransformation_iff_at _ _ _ k).2
        (@isIso_component_of_isIso_cls _ _ _ _ _ _ _ _ hφ k)
    exact isIso_cls W W₀ W₁ fun k => ComplementaryLemmas.isInvertibleEdge_comma _
      (Operators.isInvertibleEdge_of_fst_snd _
        (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (key (comma.left p q)
          (inferInstanceAs (IsIso ((commaComparison A p q).map (cls W W₀ W₁)).left)) k))
        (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (key (comma.right p q)
          (inferInstanceAs (IsIso ((commaComparison A p q).map (cls W W₀ W₁)).right)) k)))

end SSet

end
