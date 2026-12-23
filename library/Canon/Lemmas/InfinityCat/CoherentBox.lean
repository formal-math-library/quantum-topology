import Canon.Lemmas.InfinityCat.CoherentChains
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Boxes in the cubes of chains of paths

The simplicial set of chains of paths from `z` to `t` in a linear order is a cube with one
coordinate for each element strictly between `z` and `t`: the chains that avoid `c` form the
face where the coordinate of `c` is `0`, and the chains that pass through `c` form the face
where it is `1`.  A box is the union of all faces but one.  Its inclusion lifts against Kan
fibrations, because it is a retract of a pushout-product with the inclusion of a vertex in
`Δ[1]`; in particular every map from a box to a Kan complex extends to the cube.

## Main results

* `CoherentNerve.Chains.exists_lift_of_box`, `CoherentNerve.Chains.exists_lift_of_innerBox`:
  lifting of both boxes against Kan fibrations.
* `CoherentNerve.Chains.exists_extension_of_box`: extension from the box whose missing face is
  the face of the chains through `o`.
* `CoherentNerve.Chains.exists_extension_of_innerBox`: extension from the box whose missing
  face is the face of the chains that avoid `o`.
-/

universe v

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CoherentNerve

namespace Chains

variable {J : Type v} [LinearOrder J]

/-- The box in the cube of chains of paths from `z` to `t` whose missing face is the face of
the chains through `o`: the chains that avoid some element strictly between `z` and `t`, and
the chains that pass through some element strictly between `o` and `t`. -/
def box (z o t : J) : (Chains z t).Subcomplex where
  obj d := {s | (∃ c, z < c ∧ c < t ∧ s ∈ (avoid c z t).obj d) ∨
    ∃ c, o < c ∧ c < t ∧ s ∈ (through c z t).obj d}
  map θ := by
    rintro s (⟨c, h₁, h₂, hs⟩ | ⟨c, h₁, h₂, hs⟩)
    · exact Or.inl ⟨c, h₁, h₂, (avoid c z t).map θ hs⟩
    · exact Or.inr ⟨c, h₁, h₂, (through c z t).map θ hs⟩

/-- The box in the cube of chains of paths from `z` to `t` whose missing face is the face of
the chains that avoid `o`: the chains that avoid some element other than `o` strictly between
`z` and `t`, and the chains that pass through some element strictly between `z` and `t`. -/
def innerBox (z o t : J) : (Chains z t).Subcomplex where
  obj d := {s | (∃ c, z < c ∧ c < t ∧ c ≠ o ∧ s ∈ (avoid c z t).obj d) ∨
    ∃ c, z < c ∧ c < t ∧ s ∈ (through c z t).obj d}
  map θ := by
    rintro s (⟨c, h₁, h₂, h₃, hs⟩ | ⟨c, h₁, h₂, hs⟩)
    · exact Or.inl ⟨c, h₁, h₂, h₃, (avoid c z t).map θ hs⟩
    · exact Or.inr ⟨c, h₁, h₂, (through c z t).map θ hs⟩

/-- A retract of a pushout-product with an anodyne inclusion in the interval has the lifting
property for Kan fibrations. -/
theorem exists_lift_of_retract {X : SSet.{v}} (B A : X.Subcomplex)
    (L : (Δ[1] : SSet.{v}).Subcomplex) (hL : anodyneExtensions L.ι) (i : X ⟶ Δ[1])
    (r : X ⊗ Δ[1] ⟶ X) (hir : lift (𝟙 X) i ≫ r = 𝟙 X)
    (hi : ∀ (d : SimplexCategoryᵒᵖ) (s : X.obj d), s ∈ B.obj d →
      s ∈ A.obj d ∨ i.app d s ∈ L.obj d)
    (hr : ∀ (d : SimplexCategoryᵒᵖ) (x : (X ⊗ Δ[1] : SSet.{v}).obj d),
      x ∈ (A.unionProd L).obj d → r.app d x ∈ B.obj d)
    {K M : SSet.{v}} (p : K ⟶ M) [Fibration p] (g : (B : SSet.{v}) ⟶ K) (τ : X ⟶ M)
    (w : g ≫ p = B.ι ≫ τ) : ∃ φ : X ⟶ K, B.ι ≫ φ = g ∧ φ ≫ p = τ := by
  have hU : anodyneExtensions (A.unionProd L).ι := anodyneExtensions_unionProd_ι A L hL
  let i' : (B : SSet.{v}) ⟶ (A.unionProd L : SSet.{v}) :=
    Subcomplex.lift (B.ι ≫ lift (𝟙 X) i) (by
      rintro d _ ⟨s, rfl⟩
      rcases hi d s.1 s.2 with h | h
      · exact Or.inr ⟨h, trivial⟩
      · exact Or.inl ⟨trivial, h⟩)
  let r' : (A.unionProd L : SSet.{v}) ⟶ (B : SSet.{v}) :=
    Subcomplex.lift ((A.unionProd L).ι ≫ r) (by
      rintro d _ ⟨x, rfl⟩
      exact hr d x.1 x.2)
  have := hU _ ((HomotopicalAlgebra.fibration_iff p).1 inferInstance)
  have sq : CommSq (r' ≫ g) (A.unionProd L).ι p (r ≫ τ) :=
    ⟨by rw [Category.assoc, w, ← Category.assoc]; rfl⟩
  have h1 : B.ι ≫ lift (𝟙 X) i = i' ≫ (A.unionProd L).ι := rfl
  have h2 : i' ≫ r' = 𝟙 _ := by
    rw [← cancel_mono B.ι]
    change (i' ≫ (A.unionProd L).ι) ≫ r = _
    rw [← h1, Category.assoc, hir, Category.comp_id, Category.id_comp]
  refine ⟨lift (𝟙 X) i ≫ sq.lift, ?_, ?_⟩
  · rw [← Category.assoc, h1, Category.assoc, sq.fac_left, ← Category.assoc, h2,
      Category.id_comp]
  · rw [Category.assoc, sq.fac_right, ← Category.assoc, hir, Category.id_comp]

/-- A simplex of the interval lies in the horn that is the vertex `e` exactly when it is
constant at `e`. -/
theorem mem_horn_one_iff (e : Fin 2) {d : SimplexCategoryᵒᵖ} (ε : (Δ[1] : SSet.{v}).obj d) :
    ε ∈ (horn.{v} 1 e).obj d ↔ ∀ l, stdSimplex.asOrderHom ε l = e := by
  rw [mem_horn_iff]
  constructor
  · intro h l
    by_contra hl
    refine h (Set.eq_univ_of_forall fun y => ?_)
    by_cases hy : y = e
    · exact Or.inr hy
    · have key : ∀ e y a : Fin 2, ¬a = e → ¬y = e → a = y := by decide
      exact Or.inl ⟨l, key e y _ hl hy⟩
  · intro h hu
    have h1 : ∀ y : Fin 2, y = e := fun y => by
      rcases (hu ▸ Set.mem_univ y : y ∈ Set.range (stdSimplex.asOrderHom ε) ∪ {e}) with
        ⟨l, rfl⟩ | hy
      · exact h l
      · exact hy
    exact absurd ((h1 0).trans (h1 1).symm) (by decide)

/-- The map from the chains of paths from `z` to `t` to the interval that records which paths
of a chain pass through `o`. -/
noncomputable def indicator (o z t : J) : Chains z t ⟶ (Δ[1] : SSet.{v}) where
  app d := ↾fun s => stdSimplex.objEquiv.symm (pathIndicator o (m := d.unop.len) s)
  naturality d d' θ := by
    ext s
    rfl

open Classical in
/-- The indicator of `o` on a chain of paths takes the value `1` at the paths through `o` and
the value `0` at the others. -/
theorem asOrderHom_indicator_app (o z t : J) {d : SimplexCategoryᵒᵖ} (s : (Chains z t).obj d)
    (l : Fin (d.unop.len + 1)) :
    stdSimplex.asOrderHom ((indicator o z t).app d s) l = if o ∈ (s.obj l).I then 1 else 0 :=
  rfl


/-- The chain of paths obtained from a chain of paths from `z` to `t` and a chain of elements
of `{0, 1}` by removing `o` from the paths marked `0` and adding `o` to the paths marked
`1`. -/
def toggle {o z t : J} (hzo : z < o) (hot : o < t) {m : ℕ}
    (s : ComposableArrows (SimplicialThickening.mk z ⟶ SimplicialThickening.mk t) m)
    (ε : Fin (m + 1) →o Fin 2) :
    ComposableArrows (SimplicialThickening.mk z ⟶ SimplicialThickening.mk t) m where
  obj l :=
    { I := {x | x ∈ (s.obj l).I ∧ x ≠ o} ∪ {x | x = o ∧ ε l = 1}
      left := Or.inl ⟨(s.obj l).left, hzo.ne⟩
      right := Or.inl ⟨(s.obj l).right, hot.ne'⟩
      left_le := fun k hk => by
        rcases hk with hk | ⟨rfl, -⟩
        · exact (s.obj l).left_le k hk.1
        · exact hzo.le
      le_right := fun k hk => by
        rcases hk with hk | ⟨rfl, -⟩
        · exact (s.obj l).le_right k hk.1
        · exact hot.le }
  map {l l'} f := ⟨⟨⟨by
    rintro x (⟨hx, hxo⟩ | ⟨rfl, hx⟩)
    · exact Or.inl ⟨path_subset (s.map f) hx, hxo⟩
    · refine Or.inr ⟨rfl, le_antisymm (Fin.le_last _) ?_⟩
      rw [← hx]
      exact ε.monotone (leOfHom f)⟩⟩⟩
  map_id l := by
    apply InducedCategory.hom_ext
    exact Subsingleton.elim _ _
  map_comp f g := by
    apply InducedCategory.hom_ext
    exact Subsingleton.elim _ _

/-- The map from the product of the chains of paths from `z` to `t` with the interval to the
chains of paths that removes `o` from a path over the vertex `0` and adds it over the vertex
`1`. -/
noncomputable def toggleMap {o z t : J} (hzo : z < o) (hot : o < t) :
    Chains z t ⊗ (Δ[1] : SSet.{v}) ⟶ Chains z t where
  app d := ↾fun x => toggle hzo hot (m := d.unop.len) x.1 (stdSimplex.asOrderHom x.2)
  naturality d d' θ := by
    ext x
    exact ext fun l => rfl

/-- The paths of the image of a chain of paths and a simplex of the interval under the map that
removes or adds `o`. -/
theorem toggleMap_app_obj {o z t : J} (hzo : z < o) (hot : o < t) {d : SimplexCategoryᵒᵖ}
    (x : (Chains z t ⊗ (Δ[1] : SSet.{v}) : SSet.{v}).obj d) (l : Fin (d.unop.len + 1)) :
    (((toggleMap hzo hot).app d x).obj l).I =
      {y | y ∈ (x.1.obj l).I ∧ y ≠ o} ∪ {y | y = o ∧ stdSimplex.asOrderHom x.2 l = 1} :=
  rfl


/-- Removing or adding `o` according to whether a path passes through `o` does not change the
path. -/
theorem lift_indicator_toggleMap {o z t : J} (hzo : z < o) (hot : o < t) :
    lift (𝟙 (Chains z t)) (indicator o z t) ≫ toggleMap hzo hot = 𝟙 (Chains z t) := by
  classical
  ext d s
  refine ext fun l => ?_
  change {y | y ∈ (s.obj l).I ∧ y ≠ o} ∪
    {y | y = o ∧ stdSimplex.asOrderHom ((indicator o z t).app d s) l = 1} = (s.obj l).I
  rw [asOrderHom_indicator_app]
  ext y
  constructor
  · rintro (⟨hy, -⟩ | ⟨rfl, hy⟩)
    · exact hy
    · by_contra h
      rw [if_neg h] at hy
      exact absurd hy (by decide)
  · intro hy
    by_cases hyo : y = o
    · subst hyo
      exact Or.inr ⟨rfl, if_pos hy⟩
    · exact Or.inl ⟨hy, hyo⟩

/-- The chains of paths from `z` to `t` that avoid some element other than `o` strictly between
`z` and `t`, or pass through some element other than `o` strictly between `w` and `t`: the
faces of the cube of chains on which the coordinate of `o` is free. -/
def sideFaces (z w o t : J) : (Chains z t).Subcomplex where
  obj d := {s | (∃ c, z < c ∧ c < t ∧ c ≠ o ∧ s ∈ (avoid c z t).obj d) ∨
    ∃ c, w < c ∧ c < t ∧ c ≠ o ∧ s ∈ (through c z t).obj d}
  map θ := by
    rintro s (⟨c, h₁, h₂, h₃, hs⟩ | ⟨c, h₁, h₂, h₃, hs⟩)
    · exact Or.inl ⟨c, h₁, h₂, h₃, (avoid c z t).map θ hs⟩
    · exact Or.inr ⟨c, h₁, h₂, h₃, (through c z t).map θ hs⟩

/-- Removing or adding `o` keeps a chain of paths among those that avoid `c`, for `c` other
than `o`. -/
theorem toggleMap_app_mem_avoid {o z t : J} (hzo : z < o) (hot : o < t) {c : J} (hc : c ≠ o)
    {d : SimplexCategoryᵒᵖ} (x : (Chains z t ⊗ (Δ[1] : SSet.{v}) : SSet.{v}).obj d)
    (hx : x.1 ∈ (avoid c z t).obj d) : (toggleMap hzo hot).app d x ∈ (avoid c z t).obj d := by
  intro l hl
  rw [toggleMap_app_obj] at hl
  rcases hl with ⟨hl, -⟩ | ⟨hl, -⟩
  · exact hx l hl
  · exact hc hl

/-- Removing or adding `o` keeps a chain of paths among those that pass through `c`, for `c`
other than `o`. -/
theorem toggleMap_app_mem_through {o z t : J} (hzo : z < o) (hot : o < t) {c : J} (hc : c ≠ o)
    {d : SimplexCategoryᵒᵖ} (x : (Chains z t ⊗ (Δ[1] : SSet.{v}) : SSet.{v}).obj d)
    (hx : x.1 ∈ (through c z t).obj d) :
    (toggleMap hzo hot).app d x ∈ (through c z t).obj d := by
  intro l
  rw [toggleMap_app_obj]
  exact Or.inl ⟨hx l, hc⟩

/-- The inclusion of the box of chains of paths from `z` to `t` whose missing face is the face
of the chains through `o`, for `z < o < t`, has the lifting property for Kan fibrations. -/
theorem exists_lift_of_box {z o t : J} (hzo : z < o) (hot : o < t) {K M : SSet.{v}} (p : K ⟶ M)
    [Fibration p] (g : (box z o t : SSet.{v}) ⟶ K) (τ : Chains z t ⟶ M)
    (w : g ≫ p = (box z o t).ι ≫ τ) :
    ∃ φ : Chains z t ⟶ K, (box z o t).ι ≫ φ = g ∧ φ ≫ p = τ := by
  classical
  refine exists_lift_of_retract (box z o t) (sideFaces z o o t) (horn.{v} 1 0)
    (anodyneExtensions.horn_ι 0) (indicator o z t) (toggleMap hzo hot)
    (lift_indicator_toggleMap hzo hot) ?_ ?_ p g τ w
  · rintro d s (⟨c, h₁, h₂, hs⟩ | ⟨c, h₁, h₂, hs⟩)
    · by_cases hc : c = o
      · subst hc
        refine Or.inr ((mem_horn_one_iff 0 _).2 fun l => ?_)
        rw [asOrderHom_indicator_app, if_neg (hs l)]
      · exact Or.inl (Or.inl ⟨c, h₁, h₂, hc, hs⟩)
    · exact Or.inl (Or.inr ⟨c, h₁, h₂, h₁.ne', hs⟩)
  · intro d x hx
    rcases (Subcomplex.mem_unionProd_iff _ _ x).1 hx with h | ⟨c, h₁, h₂, h₃, hs⟩ |
      ⟨c, h₁, h₂, h₃, hs⟩
    · refine Or.inl ⟨o, hzo, hot, fun l hl => ?_⟩
      rw [toggleMap_app_obj] at hl
      rcases hl with ⟨-, hl⟩ | ⟨-, hl⟩
      · exact hl rfl
      · rw [(mem_horn_one_iff 0 _).1 h l] at hl
        exact absurd hl (by decide)
    · exact Or.inl ⟨c, h₁, h₂, toggleMap_app_mem_avoid hzo hot h₃ x hs⟩
    · exact Or.inr ⟨c, h₁, h₂, toggleMap_app_mem_through hzo hot h₃ x hs⟩

/-- The inclusion of the box of chains of paths from `z` to `t` whose missing face is the face
of the chains that avoid `o`, for `z < o < t`, has the lifting property for Kan fibrations. -/
theorem exists_lift_of_innerBox {z o t : J} (hzo : z < o) (hot : o < t) {K M : SSet.{v}}
    (p : K ⟶ M) [Fibration p] (g : (innerBox z o t : SSet.{v}) ⟶ K) (τ : Chains z t ⟶ M)
    (w : g ≫ p = (innerBox z o t).ι ≫ τ) :
    ∃ φ : Chains z t ⟶ K, (innerBox z o t).ι ≫ φ = g ∧ φ ≫ p = τ := by
  classical
  refine exists_lift_of_retract (innerBox z o t) (sideFaces z z o t) (horn.{v} 1 1)
    (anodyneExtensions.horn_ι 1) (indicator o z t) (toggleMap hzo hot)
    (lift_indicator_toggleMap hzo hot) ?_ ?_ p g τ w
  · rintro d s (⟨c, h₁, h₂, h₃, hs⟩ | ⟨c, h₁, h₂, hs⟩)
    · exact Or.inl (Or.inl ⟨c, h₁, h₂, h₃, hs⟩)
    · by_cases hc : c = o
      · subst hc
        refine Or.inr ((mem_horn_one_iff 1 _).2 fun l => ?_)
        rw [asOrderHom_indicator_app, if_pos (hs l)]
      · exact Or.inl (Or.inr ⟨c, h₁, h₂, hc, hs⟩)
  · intro d x hx
    rcases (Subcomplex.mem_unionProd_iff _ _ x).1 hx with h | ⟨c, h₁, h₂, h₃, hs⟩ |
      ⟨c, h₁, h₂, h₃, hs⟩
    · refine Or.inr ⟨o, hzo, hot, fun l => ?_⟩
      rw [toggleMap_app_obj]
      exact Or.inr ⟨rfl, (mem_horn_one_iff 1 _).1 h l⟩
    · exact Or.inl ⟨c, h₁, h₂, h₃, toggleMap_app_mem_avoid hzo hot h₃ x hs⟩
    · exact Or.inr ⟨c, h₁, h₂, toggleMap_app_mem_through hzo hot h₃ x hs⟩

/-- Every map to a Kan complex from the box of chains of paths from `z` to `t` whose missing
face is the face of the chains through `o`, for `z < o < t`, extends to all chains. -/
theorem exists_extension_of_box {z o t : J} (hzo : z < o) (hot : o < t) {K : SSet.{v}}
    [KanComplex K] (g : (box z o t : SSet.{v}) ⟶ K) :
    ∃ φ : Chains z t ⟶ K, (box z o t).ι ≫ φ = g :=
  let ⟨φ, hφ, _⟩ := exists_lift_of_box hzo hot (terminal.from K) g (terminal.from _)
    (Subsingleton.elim _ _)
  ⟨φ, hφ⟩

/-- Every map to a Kan complex from the box of chains of paths from `z` to `t` whose missing
face is the face of the chains that avoid `o`, for `z < o < t`, extends to all chains. -/
theorem exists_extension_of_innerBox {z o t : J} (hzo : z < o) (hot : o < t) {K : SSet.{v}}
    [KanComplex K] (g : (innerBox z o t : SSet.{v}) ⟶ K) :
    ∃ φ : Chains z t ⟶ K, (innerBox z o t).ι ≫ φ = g :=
  let ⟨φ, hφ, _⟩ := exists_lift_of_innerBox hzo hot (terminal.from K) g (terminal.from _)
    (Subsingleton.elim _ _)
  ⟨φ, hφ⟩

end Chains

end CoherentNerve
