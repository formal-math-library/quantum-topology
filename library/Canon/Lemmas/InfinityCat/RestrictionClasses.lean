import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.SpacesHomotopyProduct
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Restrictions of a map along natural transformations

A map `P` out of the nerve of a category `D` into a quasicategory restricts along functors into
`D`, and a natural transformation of such functors gives a transformation of restrictions.  On
the homotopy category of maps this is a functor.  It commutes with further restriction, and a
transformation between two maps out of the nerve is natural for it.

## Main definitions and results

* `InfinityCat.restrictionClasses`: the functor.
* `InfinityCat.restrictionClasses_natural`: naturality for transformations of maps.
* `InfinityCat.MapEdge.precompHom`: restriction on classes of transformations.
* `InfinityCat.MapEdge.precompHom_const_congr`: restricted to a constant map, a class depends
  only on the class of its component.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory

noncomputable section

namespace InfinityCat

open MapEdge (cls mapVertex cls_congr)

/-- An edge, as a transformation between the constant maps at its ends. -/
def constantTransformation (K : SSet.{u}) {X : SSet.{u}} {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    K ⊗ Δ[1] ⟶ X :=
  snd K Δ[1] ≫ SSet.yonedaEquiv.symm e.edge

/-- A transformation that is constant on an edge starts at the constant map at the source. -/
theorem ι₀_constantTransformation (K : SSet.{u}) {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : SSet.Edge x y) : ι₀ ≫ constantTransformation K e = SSet.const x := by
  rw [constantTransformation, ι₀_snd_assoc, const_comp]
  refine congrArg SSet.const (Eq.trans ?_ e.src_eq)
  exact SSet.yonedaEquiv_symm_app_vertex_zero e.edge

/-- A transformation that is constant on an edge ends at the constant map at the target. -/
theorem ι₁_constantTransformation (K : SSet.{u}) {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : SSet.Edge x y) : ι₁ ≫ constantTransformation K e = SSet.const y := by
  rw [constantTransformation, ι₁_snd_assoc, const_comp]
  refine congrArg SSet.const (Eq.trans ?_ e.tgt_eq)
  exact SSet.yonedaEquiv_symm_app_vertex_one e.edge

/-- Transformations that are constant on edges with one class have one class. -/
theorem cls_snd_congr {K X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌} {e e' : SSet.Edge x y}
    (h : homotopyHom e = homotopyHom e') :
    cls (constantTransformation K e) (ι₀_constantTransformation K e)
        (ι₁_constantTransformation K e) =
      cls (constantTransformation K e') (ι₀_constantTransformation K e')
        (ι₁_constantTransformation K e') := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e (SSet.Edge.id y) e').2
    (((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _)).trans h)
  have hface : ∀ (i : Fin 3) {a b : X _⦋0⦌} (d : SSet.Edge a b), X.δ i s.simplex = d.edge →
      (K ◁ stdSimplex.δ i) ≫ snd K Δ[2] ≫ SSet.yonedaEquiv.symm s.simplex =
        constantTransformation K d := fun i _ _ d hd => by
    rw [whiskerLeft_snd_assoc, SSet.δ_comp_yonedaEquiv_symm, hd]
    rfl
  have hid : constantTransformation K (SSet.Edge.id y) = fst K Δ[1] ≫ SSet.const y := by
    rw [constantTransformation, SSet.Edge.id_edge,
      ← SSet.yonedaEquiv_const_one, Equiv.symm_apply_apply, comp_const, comp_const]
  have key := (MapEdge.cls_comp_cls_iff _ (constantTransformation K (SSet.Edge.id y)) _
    (ι₀_constantTransformation K e) (ι₁_constantTransformation K e)
    (ι₀_constantTransformation K (SSet.Edge.id y)) (ι₁_constantTransformation K (SSet.Edge.id y))
    (ι₀_constantTransformation K e') (ι₁_constantTransformation K e')).2
      ⟨_, hface 2 e s.d₂, hface 0 _ s.d₀, hface 1 e' s.d₁⟩
  rw [← key, cls_congr hid (h₀' := ι₀_fst_assoc _ _) (h₁' := ι₁_fst_assoc _ _), MapEdge.cls_fst]
  exact (Category.comp_id _).symm

namespace MapEdge

variable {K L M X : SSet.{u}} [Quasicategory X]

/-- Restriction of the class of a transformation along a map. -/
def precompHom (p : L ⟶ K) {f g : K ⟶ X}
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K X)) (mapVertex f) ⟶
      Truncated.HomotopyCategory.mk (mapVertex g)) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom L X)) (mapVertex (p ≫ f)) ⟶
      Truncated.HomotopyCategory.mk (mapVertex (p ≫ g)) :=
  cls (p ▷ Δ[1] ≫ (exists_cls_eq m).choose)
    (by rw [ι₀_comp_assoc, (exists_cls_eq m).choose_spec.choose])
    (by rw [ι₁_comp_assoc, (exists_cls_eq m).choose_spec.choose_spec.choose])

/-- The restriction of the class of a transformation is the class of its restriction. -/
theorem precompHom_cls (p : L ⟶ K) {f g : K ⟶ X} (a : K ⊗ Δ[1] ⟶ X) (a₀ : ι₀ ≫ a = f)
    (a₁ : ι₁ ≫ a = g) :
    precompHom p (cls a a₀ a₁) = cls (f := p ≫ f) (g := p ≫ g) (p ▷ Δ[1] ≫ a)
      (by rw [ι₀_comp_assoc, a₀]) (by rw [ι₁_comp_assoc, a₁]) := by
  have h := (exists_cls_eq (cls a a₀ a₁)).choose_spec.choose_spec.choose_spec
  have key := cls_comp_precomp p (b := fst K Δ[1] ≫ g) (b₀ := ι₀_fst_assoc _ _)
    (b₁ := ι₁_fst_assoc _ _) (c := a) (c₀ := a₀) (c₁ := a₁)
    (show cls _ _ _ ≫ _ = _ by rw [cls_fst]; exact (Category.comp_id _).trans h)
  refine ((Category.comp_id _).symm.trans ?_).trans key
  exact congrArg (_ ≫ ·) (((cls_congr (whiskerRight_fst_assoc p Δ[1] g)).trans
    (cls_fst (p ≫ g) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _))).symm)

/-- Restriction of classes respects composites. -/
theorem precompHom_comp (p : L ⟶ K) {f g h : K ⟶ X}
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K X)) (mapVertex f) ⟶
      Truncated.HomotopyCategory.mk (mapVertex g))
    (n : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K X)) (mapVertex g) ⟶
      Truncated.HomotopyCategory.mk (mapVertex h)) :
    precompHom p (m ≫ n) = precompHom p m ≫ precompHom p n := by
  obtain ⟨a, a₀, a₁, rfl⟩ := exists_cls_eq m
  obtain ⟨b, b₀, b₁, rfl⟩ := exists_cls_eq n
  obtain ⟨c, c₀, c₁, hc⟩ := exists_cls_eq (cls a a₀ a₁ ≫ cls b b₀ b₁)
  rw [← hc, precompHom_cls, precompHom_cls, precompHom_cls]
  exact (cls_comp_precomp p hc.symm).symm

/-- Restricting twice is restricting along the composite. -/
theorem precompHom_precompHom (q : M ⟶ L) (p : L ⟶ K) {f g : K ⟶ X}
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K X)) (mapVertex f) ⟶
      Truncated.HomotopyCategory.mk (mapVertex g)) :
    precompHom q (precompHom p m) = precompHom (q ≫ p) m := by
  obtain ⟨a, a₀, a₁, rfl⟩ := exists_cls_eq m
  rw [precompHom_cls, precompHom_cls, precompHom_cls]
  exact cls_congr (comp_whiskerRight_assoc q p Δ[1] a).symm

/-- Restricted to a constant map, a class depends only on the class of its component. -/
theorem precompHom_const_congr (v : K _⦋0⦌) {f g : K ⟶ X} (a a' : K ⊗ Δ[1] ⟶ X)
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (a'₀ : ι₀ ≫ a' = f) (a'₁ : ι₁ ≫ a' = g)
    (h : homotopyHom (component a a₀ a₁ v) = homotopyHom (component a' a'₀ a'₁ v)) :
    precompHom (SSet.const v : L ⟶ K) (cls a a₀ a₁) =
      precompHom (SSet.const v) (cls a' a'₀ a'₁) := by
  have e : ∀ (b : K ⊗ Δ[1] ⟶ X) (b₀ : ι₀ ≫ b = f) (b₁ : ι₁ ≫ b = g),
      constantTransformation L (component b b₀ b₁ v) = (SSet.const v : L ⟶ K) ▷ Δ[1] ≫ b :=
    fun b b₀ b₁ => by
      rw [constantTransformation, component]
      change snd L Δ[1] ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
      rw [Equiv.symm_apply_apply, ← Category.assoc]
      refine congrArg (· ≫ b) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  rw [precompHom_cls, precompHom_cls]
  have hf : ∀ (b : K ⊗ Δ[1] ⟶ X) (b₀ : ι₀ ≫ b = f) (b₁ : ι₁ ≫ b = g),
      ι₀ ≫ constantTransformation L (component b b₀ b₁ v) = (SSet.const v : L ⟶ K) ≫ f :=
    fun b b₀ b₁ => (ι₀_constantTransformation L _).trans (SSet.const_comp v f).symm
  have hg : ∀ (b : K ⊗ Δ[1] ⟶ X) (b₀ : ι₀ ≫ b = f) (b₁ : ι₁ ≫ b = g),
      ι₁ ≫ constantTransformation L (component b b₀ b₁ v) = (SSet.const v : L ⟶ K) ≫ g :=
    fun b b₀ b₁ => (ι₁_constantTransformation L _).trans (SSet.const_comp v g).symm
  refine (cls_congr (h₀' := hf a a₀ a₁) (h₁' := hg a a₀ a₁) (e a a₀ a₁).symm).trans
    (Eq.trans ?_ (cls_congr (h₀ := hf a' a'₀ a'₁) (h₁ := hg a' a'₀ a'₁) (e a' a'₀ a'₁)))
  exact cls_eq_cls_of_eq (SSet.const_comp v f).symm (SSet.const_comp v g).symm (cls_snd_congr h)

end MapEdge

variable {J J' D : Type u} [Category.{v} J] [Category.{v} J'] [Category.{v} D]
  {E : SSet.{max u v}} [Quasicategory E]

omit [Quasicategory E] in
/-- The transformation of restrictions of a natural transformation starts at the first one. -/
theorem ι₀_nerveHomotopy_comp (P : nerve D ⟶ E) {F G : J ⥤ D} (α : F ⟶ G) :
    ι₀ ≫ nerveHomotopy α ≫ P = nerveMap F ≫ P :=
  ι₀_nerveHomotopy_assoc α P

omit [Quasicategory E] in
/-- The transformation of restrictions of a natural transformation ends at the second one. -/
theorem ι₁_nerveHomotopy_comp (P : nerve D ⟶ E) {F G : J ⥤ D} (α : F ⟶ G) :
    ι₁ ≫ nerveHomotopy α ≫ P = nerveMap G ≫ P :=
  ι₁_nerveHomotopy_assoc α P

/-- The restrictions of a map along functors, as a functor to the homotopy category of maps. -/
def restrictionClasses (P : nerve D ⟶ E) :
    (J ⥤ D) ⥤ ((truncation 2).obj (sHom (nerve J) E)).HomotopyCategory where
  obj F := Truncated.HomotopyCategory.mk (mapVertex (nerveMap F ≫ P))
  map α := cls (nerveHomotopy α ≫ P) (ι₀_nerveHomotopy_comp P α) (ι₁_nerveHomotopy_comp P α)
  map_id F := (cls_congr ((congrArg (· ≫ P) (nerveHomotopy_id F)).trans
    (Category.assoc _ _ _))).trans (MapEdge.cls_fst _ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _))
  map_comp α β := ((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
    ⟨nervePrism α β ≫ P, by rw [← Category.assoc, δ_two_nervePrism],
      by rw [← Category.assoc, δ_zero_nervePrism],
      by rw [← Category.assoc, δ_one_nervePrism]⟩).symm

/-- Restricting further is whiskering. -/
theorem cls_precomp_restrictionClasses (P : nerve D ⟶ E) (H : J' ⥤ J) {F G : J ⥤ D}
    (α : F ⟶ G)
    (h₀ : ι₀ ≫ nerveMap H ▷ Δ[1] ≫ nerveHomotopy α ≫ P = nerveMap (H ⋙ F) ≫ P)
    (h₁ : ι₁ ≫ nerveMap H ▷ Δ[1] ≫ nerveHomotopy α ≫ P = nerveMap (H ⋙ G) ≫ P) :
    cls (nerveMap H ▷ Δ[1] ≫ nerveHomotopy α ≫ P) h₀ h₁ =
      (restrictionClasses P).map (Functor.whiskerLeft H α) :=
  cls_congr ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ P) (whiskerRight_nerveMap_comp_nerveHomotopy H α)))

/-- A transformation of maps commutes with the transformations of restrictions. -/
theorem restrictionClasses_natural {P Q : nerve D ⟶ E} (τ : nerve D ⊗ Δ[1] ⟶ E)
    (τ₀ : ι₀ ≫ τ = P) (τ₁ : ι₁ ≫ τ = Q) {F G : J ⥤ D} (α : F ⟶ G) :
    (restrictionClasses P).map α ≫
        cls (f := nerveMap G ≫ P) (g := nerveMap G ≫ Q) (nerveMap G ▷ Δ[1] ≫ τ)
          (by rw [ι₀_comp_assoc, τ₀]) (by rw [ι₁_comp_assoc, τ₁]) =
      cls (f := nerveMap F ≫ P) (g := nerveMap F ≫ Q) (nerveMap F ▷ Δ[1] ≫ τ)
          (by rw [ι₀_comp_assoc, τ₀]) (by rw [ι₁_comp_assoc, τ₁]) ≫
        (restrictionClasses Q).map α :=
  MapEdge.cls_whisker_natural τ τ₀ τ₁ (nerveHomotopy α) (ι₀_nerveHomotopy α) (ι₁_nerveHomotopy α)

end InfinityCat

end
