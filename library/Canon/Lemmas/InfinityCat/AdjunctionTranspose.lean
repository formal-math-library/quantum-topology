import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory

/-!
# Transposition of families of arrows along an adjunction

For an adjunction `F ⊣ G` of quasicategories and maps `g : T ⟶ C`, `f : T ⟶ D`, a family of
arrows from `g ≫ F` to `f` is transposed to one from `g` to `f ≫ G` by the unit, and back by
the counit.  On classes of homotopies these are inverse: each round trip is a naturality square
followed by a triangle equality.

## Main results

* `InfinityCat.MapEdge.cls_comp_precomp`, `InfinityCat.MapEdge.cls_comp_postcomp`: composites of
  classes of homotopies are respected by composition with maps.
* `InfinityCat.MapEdge.cls_whisker_natural`: the naturality square of a transformation at a
  family of arrows.
* `InfinityCat.Adjunction.cls_transpose_symm`, `InfinityCat.Adjunction.cls_transpose`: the two
  round trips.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace MapEdge

variable {K L D D' : SSet.{u}}

/-- Classes of equal homotopies between the same maps agree. -/
theorem cls_congr {f g : K ⟶ D} {h h' : K ⊗ Δ[1] ⟶ D} {h₀ : ι₀ ≫ h = f} {h₁ : ι₁ ≫ h = g}
    {h₀' : ι₀ ≫ h' = f} {h₁' : ι₁ ≫ h' = g} (e : h = h') : cls h h₀ h₁ = cls h' h₀' h₁' := by
  subst e
  rfl

/-- Equality of two classes does not depend on how their common ends are written. -/
theorem cls_eq_cls_of_eq {f g f' g' : K ⟶ D} (ef : f = f') (eg : g = g') {r r' : K ⊗ Δ[1] ⟶ D}
    {r₀ : ι₀ ≫ r = f} {r₁ : ι₁ ≫ r = g} {r₀' : ι₀ ≫ r' = f} {r₁' : ι₁ ≫ r' = g}
    {u₀ : ι₀ ≫ r = f'} {u₁ : ι₁ ≫ r = g'} {u₀' : ι₀ ≫ r' = f'} {u₁' : ι₁ ≫ r' = g'}
    (h : cls r r₀ r₁ = cls r' r₀' r₁') : cls r u₀ u₁ = cls r' u₀' u₁' := by
  subst ef eg
  exact h

variable [SSet.Quasicategory D]

/-- Two homotopies of the same class are the ends of a square that is constant on the two other
sides. -/
theorem exists_square_of_cls_eq {f g : K ⟶ D} {r r' : K ⊗ Δ[1] ⟶ D} {r₀ : ι₀ ≫ r = f}
    {r₁ : ι₁ ≫ r = g} {r₀' : ι₀ ≫ r' = f} {r₁' : ι₁ ≫ r' = g}
    (h : cls r r₀ r₁ = cls r' r₀' r₁') :
    ∃ S : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ D, ι₀ ≫ S = fst K Δ[1] ≫ f ∧ ι₁ ≫ S = fst K Δ[1] ≫ g ∧
      (ι₀ ▷ Δ[1]) ≫ S = r ∧ (ι₁ ▷ Δ[1]) ≫ S = r' := by
  have key : cls r r₀ r₁ ≫ cls (fst K Δ[1] ≫ g) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) =
      cls r' r₀' r₁' := by
    rw [cls_fst]
    exact (Category.comp_id _).trans h
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 key
  refine ⟨(α_ K Δ[1] Δ[1]).hom ≫ (K ◁ squareToTriangle) ≫ σ, ?_, ?_, ?_, ?_⟩
  · rw [← r₀, ← s₂]
    ext m q
    exact congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a 0 =
        (2 : Fin 3).succAbove 0) (stdSimplex.asOrderHom q.2 l)))
  · rw [← s₀]
    ext m q
    exact congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a 1 =
        (0 : Fin 3).succAbove a) (stdSimplex.asOrderHom q.2 l)))
  · rw [← s₂]
    ext m q
    exact congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) 0 a =
        (2 : Fin 3).succAbove a) (stdSimplex.asOrderHom q.2 l)))
  · rw [← s₁]
    ext m q
    exact congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) 1 a =
        (1 : Fin 3).succAbove a) (stdSimplex.asOrderHom q.2 l)))

/-- Restriction along a map respects composites of classes of homotopies. -/
theorem cls_comp_precomp (φ : L ⟶ K) {f g k : K ⟶ D} {a b c : K ⊗ Δ[1] ⟶ D}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = k}
    {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = k} (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) :
    cls (f := φ ≫ f) (g := φ ≫ g) ((φ ▷ Δ[1]) ≫ a) (by rw [ι₀_comp_assoc, a₀])
        (by rw [ι₁_comp_assoc, a₁]) ≫
      cls (g := φ ≫ k) ((φ ▷ Δ[1]) ≫ b) (by rw [ι₀_comp_assoc, b₀])
        (by rw [ι₁_comp_assoc, b₁]) =
      cls ((φ ▷ Δ[1]) ≫ c) (by rw [ι₀_comp_assoc, c₀]) (by rw [ι₁_comp_assoc, c₁]) := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  refine (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨(φ ▷ Δ[2]) ≫ σ, ?_, ?_, ?_⟩
  all_goals rw [← Category.assoc, whisker_exchange, Category.assoc]
  · rw [h₂]
  · rw [h₀]
  · rw [h₁]

/-- Composition with a map respects composites of classes of homotopies. -/
theorem cls_comp_postcomp [SSet.Quasicategory D'] (F : D ⟶ D') {f g k : K ⟶ D}
    {a b c : K ⊗ Δ[1] ⟶ D}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = k}
    {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = k} (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) :
    cls (f := f ≫ F) (g := g ≫ F) (a ≫ F) (by rw [← Category.assoc, a₀])
        (by rw [← Category.assoc, a₁]) ≫
      cls (g := k ≫ F) (b ≫ F) (by rw [← Category.assoc, b₀]) (by rw [← Category.assoc, b₁]) =
      cls (c ≫ F) (by rw [← Category.assoc, c₀]) (by rw [← Category.assoc, c₁]) := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  refine (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ ≫ F, ?_, ?_, ?_⟩
  all_goals rw [← Category.assoc]
  · rw [h₂]
  · rw [h₀]
  · rw [h₁]

/-- A transformation is natural at a family of arrows. -/
theorem cls_whisker_natural {X : SSet.{u}} {P Q : X ⟶ D} (θ : X ⊗ Δ[1] ⟶ D) (θ₀ : ι₀ ≫ θ = P)
    (θ₁ : ι₁ ≫ θ = Q) {f f' : K ⟶ X} (a : K ⊗ Δ[1] ⟶ X) (a₀ : ι₀ ≫ a = f)
    (a₁ : ι₁ ≫ a = f') :
    cls (f := f ≫ P) (g := f' ≫ P) (a ≫ P) (by rw [← Category.assoc, a₀])
        (by rw [← Category.assoc, a₁]) ≫
      cls (g := f' ≫ Q) ((f' ▷ Δ[1]) ≫ θ) (by rw [ι₀_comp_assoc, θ₀])
        (by rw [ι₁_comp_assoc, θ₁]) =
      cls (f := f ≫ P) (g := f ≫ Q) ((f ▷ Δ[1]) ≫ θ) (by rw [ι₀_comp_assoc, θ₀])
          (by rw [ι₁_comp_assoc, θ₁]) ≫
        cls (a ≫ Q) (by rw [← Category.assoc, a₀]) (by rw [← Category.assoc, a₁]) :=
  cls_square ((a ▷ Δ[1]) ≫ θ) _ _ _ _ _ _ _ _ _ _ _ _
    (by rw [ι₀_comp_assoc, θ₀]) (by rw [← comp_whiskerRight_assoc, a₁])
    (by rw [← comp_whiskerRight_assoc, a₀]) (by rw [ι₁_comp_assoc, θ₁])

end MapEdge

namespace Adjunction

open MapEdge

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {T : SSet.{u}}

/-- The simplicial set underlying an object of `QCat` is a quasicategory. -/
theorem quasicategory_obj (X : SSet.QCat.{u}) : SSet.Quasicategory X.obj := X.property

attribute [local instance] quasicategory_obj

/-- The unit at a family starts at the family. -/
theorem ι₀_whisker_unit (adj : InfinityCat.Adjunction F G) (g : T ⟶ C.obj) :
    ι₀ ≫ (g ▷ Δ[1]) ≫ adj.unit = g := by
  rw [ι₀_comp_assoc, adj.ι₀_unit, Category.comp_id]

/-- The unit at a family ends at its image under both adjoints. -/
theorem ι₁_whisker_unit (adj : InfinityCat.Adjunction F G) (g : T ⟶ C.obj) :
    ι₁ ≫ (g ▷ Δ[1]) ≫ adj.unit = (g ≫ F.hom) ≫ G.hom := by
  rw [ι₁_comp_assoc, adj.ι₁_unit, Category.assoc]

/-- The counit at a family starts at its image under both adjoints. -/
theorem ι₀_whisker_counit (adj : InfinityCat.Adjunction F G) (f : T ⟶ D.obj) :
    ι₀ ≫ (f ▷ Δ[1]) ≫ adj.counit = (f ≫ G.hom) ≫ F.hom := by
  rw [ι₀_comp_assoc, adj.ι₀_counit, Category.assoc]

/-- The counit at a family ends at the family. -/
theorem ι₁_whisker_counit (adj : InfinityCat.Adjunction F G) (f : T ⟶ D.obj) :
    ι₁ ≫ (f ▷ Δ[1]) ≫ adj.counit = f := by
  rw [ι₁_comp_assoc, adj.ι₁_counit, Category.comp_id]

/-- The first triangle equality at a family. -/
theorem cls_left_triangle (adj : InfinityCat.Adjunction F G) (g : T ⟶ C.obj) :
    cls (f := g ≫ F.hom) (g := ((g ≫ F.hom) ≫ G.hom) ≫ F.hom) (((g ▷ Δ[1]) ≫ adj.unit) ≫ F.hom)
        (by rw [← Category.assoc, adj.ι₀_whisker_unit g])
        (by rw [← Category.assoc, adj.ι₁_whisker_unit g]) ≫
      cls (((g ≫ F.hom) ▷ Δ[1]) ≫ adj.counit) (adj.ι₀_whisker_counit _)
        (adj.ι₁_whisker_counit _) = 𝟙 _ := by
  obtain ⟨σ, t₂, t₀, t₁⟩ := adj.left_triangle
  rw [← cls_fst (g ≫ F.hom) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)]
  refine (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨(g ▷ Δ[2]) ≫ σ, ?_, ?_, ?_⟩
  all_goals rw [← Category.assoc, whisker_exchange, Category.assoc]
  · rw [t₂, Category.assoc]
  · rw [t₀, ← comp_whiskerRight_assoc]
  · rw [t₁, whiskerRight_fst_assoc]

/-- The second triangle equality at a family. -/
theorem cls_right_triangle (adj : InfinityCat.Adjunction F G) (f : T ⟶ D.obj) :
    cls (((f ≫ G.hom) ▷ Δ[1]) ≫ adj.unit) (adj.ι₀_whisker_unit _) (adj.ι₁_whisker_unit _) ≫
      cls (f := ((f ≫ G.hom) ≫ F.hom) ≫ G.hom) (g := f ≫ G.hom)
        (((f ▷ Δ[1]) ≫ adj.counit) ≫ G.hom)
        (by rw [← Category.assoc, adj.ι₀_whisker_counit f])
        (by rw [← Category.assoc, adj.ι₁_whisker_counit f]) = 𝟙 _ := by
  obtain ⟨τ, t₂, t₀, t₁⟩ := adj.right_triangle
  rw [← cls_fst (f ≫ G.hom) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)]
  refine (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨(f ▷ Δ[2]) ≫ τ, ?_, ?_, ?_⟩
  all_goals rw [← Category.assoc, whisker_exchange, Category.assoc]
  · rw [t₂, ← comp_whiskerRight_assoc]
  · rw [t₀, Category.assoc]
  · rw [t₁, whiskerRight_fst_assoc]

/-- If `b` is the transpose of `a` by the unit, `a` is the transpose of `b` by the counit. -/
theorem cls_transpose_symm (adj : InfinityCat.Adjunction F G) {g : T ⟶ C.obj} {f : T ⟶ D.obj}
    {a : T ⊗ Δ[1] ⟶ D.obj} (a₀ : ι₀ ≫ a = g ≫ F.hom) (a₁ : ι₁ ≫ a = f)
    {b : T ⊗ Δ[1] ⟶ C.obj} (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = f ≫ G.hom)
    (hb : cls ((g ▷ Δ[1]) ≫ adj.unit) (adj.ι₀_whisker_unit g) (adj.ι₁_whisker_unit g) ≫
      cls (a ≫ G.hom) (by rw [← Category.assoc, a₀]) (by rw [← Category.assoc, a₁]) =
        cls b b₀ b₁) :
    cls (b ≫ F.hom) (by rw [← Category.assoc, b₀] : ι₀ ≫ b ≫ F.hom = g ≫ F.hom)
        (by rw [← Category.assoc, b₁] : ι₁ ≫ b ≫ F.hom = (f ≫ G.hom) ≫ F.hom) ≫
      cls ((f ▷ Δ[1]) ≫ adj.counit) (adj.ι₀_whisker_counit f) (adj.ι₁_whisker_counit f) =
      cls a a₀ a₁ := by
  have e := cls_comp_postcomp F.hom hb
  have n := cls_whisker_natural adj.counit adj.ι₀_counit adj.ι₁_counit a a₀ a₁
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 e
  calc _ = (cls (((g ▷ Δ[1]) ≫ adj.unit) ≫ F.hom)
          (by rw [← Category.assoc, adj.ι₀_whisker_unit g] : _ = g ≫ F.hom)
          (by rw [← Category.assoc, adj.ι₁_whisker_unit g] :
            _ = ((g ≫ F.hom) ≫ G.hom) ≫ F.hom) ≫
        cls ((a ≫ G.hom) ≫ F.hom) (by rw [← Category.assoc, ← Category.assoc ι₀, a₀])
          (by rw [← Category.assoc, ← Category.assoc ι₁, a₁])) ≫ _ :=
        congrArg (· ≫ _) ((cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, s₂, s₀, s₁⟩).symm
    _ = cls (((g ▷ Δ[1]) ≫ adj.unit) ≫ F.hom) _ _ ≫
        cls (((g ≫ F.hom) ▷ Δ[1]) ≫ adj.counit) (adj.ι₀_whisker_counit _)
          (adj.ι₁_whisker_counit _) ≫ cls a a₀ a₁ := by
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        simp only [Category.assoc, Category.comp_id] at n ⊢
        exact n
    _ = _ := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ cls a a₀ a₁) (adj.cls_left_triangle g)).trans (Category.id_comp _))

/-- If `a` is the transpose of `b` by the counit, `b` is the transpose of `a` by the unit. -/
theorem cls_transpose (adj : InfinityCat.Adjunction F G) {g : T ⟶ C.obj} {f : T ⟶ D.obj}
    {a : T ⊗ Δ[1] ⟶ D.obj} (a₀ : ι₀ ≫ a = g ≫ F.hom) (a₁ : ι₁ ≫ a = f)
    {b : T ⊗ Δ[1] ⟶ C.obj} (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = f ≫ G.hom)
    (ha : cls (b ≫ F.hom) (by rw [← Category.assoc, b₀] : ι₀ ≫ b ≫ F.hom = g ≫ F.hom)
        (by rw [← Category.assoc, b₁] : ι₁ ≫ b ≫ F.hom = (f ≫ G.hom) ≫ F.hom) ≫
      cls ((f ▷ Δ[1]) ≫ adj.counit) (adj.ι₀_whisker_counit f) (adj.ι₁_whisker_counit f) =
      cls a a₀ a₁) :
    cls ((g ▷ Δ[1]) ≫ adj.unit) (adj.ι₀_whisker_unit g) (adj.ι₁_whisker_unit g) ≫
      cls (a ≫ G.hom) (by rw [← Category.assoc, a₀]) (by rw [← Category.assoc, a₁]) =
        cls b b₀ b₁ := by
  have e := cls_comp_postcomp G.hom ha
  have n := cls_whisker_natural adj.unit adj.ι₀_unit adj.ι₁_unit b b₀ b₁
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 e
  calc _ = cls ((g ▷ Δ[1]) ≫ adj.unit) _ _ ≫
        (cls ((b ≫ F.hom) ≫ G.hom)
            (by rw [← Category.assoc, ← Category.assoc ι₀, b₀] : _ = (g ≫ F.hom) ≫ G.hom)
            (by rw [← Category.assoc, ← Category.assoc ι₁, b₁] :
              _ = ((f ≫ G.hom) ≫ F.hom) ≫ G.hom) ≫
          cls (((f ▷ Δ[1]) ≫ adj.counit) ≫ G.hom)
            (by rw [← Category.assoc, adj.ι₀_whisker_counit f])
            (by rw [← Category.assoc, adj.ι₁_whisker_counit f])) :=
        congrArg (_ ≫ ·) ((cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, s₂, s₀, s₁⟩).symm
    _ = cls b b₀ b₁ ≫
        cls (((f ≫ G.hom) ▷ Δ[1]) ≫ adj.unit) (adj.ι₀_whisker_unit _) (adj.ι₁_whisker_unit _) ≫
        cls (((f ▷ Δ[1]) ≫ adj.counit) ≫ G.hom) _ _ := by
        refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
        refine congrArg (· ≫ _) ?_
        simp only [Category.assoc, Category.comp_id] at n ⊢
        exact n.symm
    _ = _ := (congrArg (cls b b₀ b₁ ≫ ·) (adj.cls_right_triangle f)).trans (Category.comp_id _)

end Adjunction

end InfinityCat
