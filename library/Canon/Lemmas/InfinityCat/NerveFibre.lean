import Canon.InfinityFoundations.HomotopyEquivalence
import Canon.Lemmas.InfinityCat.NerveSlice

/-!
# Fibres of slices over the objects of a nerve

For a diagram in the nerve of a category, the fibre over an object of the slice under it has no
edge between two different vertices, and in the nerve of a preorder it has at most one simplex in
each degree. A homotopy equivalence out of such a simplicial set is injective on vertices.

## Main results

* `InfinityCat.injective_app_zero_of_isHomotopyEquivalence`.
* `InfinityCat.altSlice.δ_one_eq_δ_zero_of_fibre`.
* `InfinityCat.altSlice.exists_vertex_fibre`: a vertex of the fibre from a compatible family.
* `InfinityCat.altSlice.exists_vertex_fibre_edge`: a vertex of the fibre of the slice under an edge
  from a morphism out of its target.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- If every edge of `A` begins and ends at the same vertex, a homotopy equivalence out of `A` is
injective on vertices. -/
theorem injective_app_zero_of_isHomotopyEquivalence {A B : SSet.{u}} {f : A ⟶ B}
    (hA : ∀ e : A _⦋1⦌, A.δ 1 e = A.δ 0 e) (hf : InfinityFoundations.IsHomotopyEquivalence f) :
    Function.Injective (f.app (op ⦋0⦌)) := by
  obtain ⟨g, ⟨H⟩, -⟩ := hf
  refine Function.LeftInverse.injective (g := g.app (op ⦋0⦌)) fun a => ?_
  have h₀ : (f ≫ g).app _ a = (ι₀ ≫ H.h).app _ a := by rw [SSet.Homotopy.h₀]
  have h₁ : (𝟙 A : A ⟶ A).app _ a = (ι₁ ≫ H.h).app _ a := by rw [SSet.Homotopy.h₁]
  exact h₀.trans ((homotopyEdge H.h a).src_eq.symm.trans ((hA _).trans
    ((homotopyEdge H.h a).tgt_eq.trans h₁.symm)))

/-- A map between simplicial sets with at most one simplex in each degree is a homotopy
equivalence exactly when its source has a vertex as soon as its target has one. -/
theorem isHomotopyEquivalence_iff_of_subsingleton {A B : SSet.{u}}
    [∀ n, Subsingleton (A.obj n)] [∀ n, Subsingleton (B.obj n)] (f : A ⟶ B) :
    InfinityFoundations.IsHomotopyEquivalence f ↔ (Nonempty (B _⦋0⦌) → Nonempty (A _⦋0⦌)) := by
  constructor
  · rintro ⟨g, -, -⟩ ⟨b⟩
    exact ⟨g.app _ b⟩
  · intro h
    let g : B ⟶ A :=
      { app := fun n => ↾fun b =>
          A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
            (h ⟨B.map (SimplexCategory.const ⦋0⦌ n.unop 0).op b⟩).some
        naturality := fun _ _ _ =>
          ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _ }
    have h₁ : f ≫ g = 𝟙 A :=
      NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _)
    have h₂ : g ≫ f = 𝟙 B :=
      NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _)
    exact ⟨g, ⟨h₁ ▸ RelativeMorphism.Homotopy.refl _⟩, ⟨h₂ ▸ RelativeMorphism.Homotopy.refl _⟩⟩

namespace altSlice

/-- The fibre over `Z` of a slice has a vertex exactly when the slice has one over `Z`. -/
theorem nonempty_fibre_iff {C K : SSet.{u}} (p : K ⟶ C) (Z : C _⦋0⦌) :
    Nonempty ((pullback (forget p) (SSet.const Z : Δ[0] ⟶ C)) _⦋0⦌) ↔
      ∃ s : (altSlice p) _⦋0⦌, (forget p).app _ s = Z := by
  constructor
  · rintro ⟨x⟩
    refine ⟨(pullback.fst _ _ : _ ⟶ altSlice p).app _ x, ?_⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := forget p)
      (g := (SSet.const Z : Δ[0] ⟶ C))) (op ⦋0⦌)) x).trans ?_
    exact yonedaEquiv_const Z
  · rintro ⟨s, hs⟩
    exact ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm s) (𝟙 _) (by
      rw [SSet.yonedaEquiv_symm_comp, hs, Category.id_comp, SSet.yonedaEquiv_symm_zero]))⟩

/-- A simplex of a fibre of a slice is determined by its image in the slice. -/
theorem fibre_ext {C K : SSet.{u}} {p : K ⟶ C} {Z : C _⦋0⦌} {n : SimplexCategoryᵒᵖ}
    {x y : (pullback (forget p) (SSet.const Z : Δ[0] ⟶ C)).obj n}
    (h : (pullback.fst _ _ : _ ⟶ altSlice p).app n x =
      (pullback.fst _ _ : _ ⟶ altSlice p).app n y) : x = y := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_
    (stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h])

/-- In the nerve of a preorder the fibres of the slices have at most one simplex in each
degree. -/
theorem subsingleton_fibre {P : Type u} [Preorder P] {K : SSet.{u}} (p : K ⟶ nerve P)
    (Z : (nerve P) _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((pullback (forget p) (SSet.const Z : Δ[0] ⟶ nerve P)).obj n) := by
  refine ⟨fun x y => fibre_ext (nerve_obj_ext (SSet.yonedaEquiv.injective ?_))⟩
  have key := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := forget p) (g := (SSet.const Z : Δ[0] ⟶ nerve P))) n) z
  refine (key x).trans (Eq.trans ?_ (key y).symm)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact congrArg _ (SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))

section Category

variable {D : Type (max u v)} [Category.{v} D] {K : SSet.{max u v}}

/-- In a fibre over an object of the slice under a diagram in a nerve every edge begins and ends at
the same vertex. -/
theorem δ_one_eq_δ_zero_of_fibre (p : K ⟶ nerve D) (Z : (nerve D) _⦋0⦌)
    (e : (pullback (forget p) (SSet.const Z : Δ[0] ⟶ nerve D)) _⦋1⦌) :
    (pullback (forget p) (SSet.const Z : Δ[0] ⟶ nerve D)).δ 1 e =
      (pullback (forget p) (SSet.const Z : Δ[0] ⟶ nerve D)).δ 0 e := by
  let π : pullback (forget p) (SSet.const Z : Δ[0] ⟶ nerve D) ⟶ altSlice p := pullback.fst _ _
  refine fibre_ext ?_
  change π.app _ _ = π.app _ _
  refine (SSet.δ_naturality_apply π 1 e).trans (Eq.trans ?_ (SSet.δ_naturality_apply π 0 e).symm)
  set t := π.app _ e
  have hd : ∀ i : Fin 2, (altSlice p).δ i ((altSlice p).σ 0 ((altSlice p).δ 1 t)) =
      (altSlice p).δ 1 t := fun i => by
    fin_cases i
    · exact ConcreteCategory.congr_hom ((altSlice p).δ_comp_σ_self (i := 0)) _
    · exact ConcreteCategory.congr_hom ((altSlice p).δ_comp_σ_succ (i := 0)) _
  have hp : (proj p).app _ t = (nerve D).σ 0 Z := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := forget p)
      (g := (SSet.const Z : Δ[0] ⟶ nerve D))) (op ⦋1⦌)) e).trans ?_
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact ((congrArg ((SSet.const Z : Δ[0] ⟶ nerve D).app (op ⦋1⦌))
      (SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _) :
        _ = (Δ[0] : SSet.{max u v}).σ 0 (stdSimplex.obj₀Equiv.symm 0))).trans
        (σ_naturality_apply _ 0 _)).trans (congrArg _ (SSet.yonedaEquiv_const Z))
  have h : t = (altSlice p).σ 0 ((altSlice p).δ 1 t) := by
    refine (isDiscreteLeftFibration_proj_nerve p).eq_of_app_eq ?_ ?_
    · rw [σ_naturality_apply, δ_naturality_apply, hp]
      have hz : (nerve D).δ 1 ((nerve D).σ 0 Z) = Z :=
        ConcreteCategory.congr_hom ((nerve D).δ_comp_σ_succ (i := 0)) Z
      exact congrArg ((nerve D).σ 0) hz.symm
    · rw [vertexOf_zero_one, vertexOf_zero_one, hd 1]
  exact ((hd 0).symm.trans (congrArg ((altSlice p).δ 0) h.symm))

/-- A compatible family of morphisms to `a` gives a vertex of the fibre over `a` with these
legs. -/
theorem exists_vertex_fibre {p : K ⟶ nerve D} (a : D)
    (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a)
    (hα : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k) :
    ∃ x : (pullback (forget p) (SSet.const (nerveEquiv.symm a) : Δ[0] ⟶ nerve D)) _⦋0⦌,
      ∀ k, legEdge ((pullback.fst _ _ : _ ⟶ altSlice p).app _ x) k =
        ComposableArrows.mk₁ (α k) := by
  obtain ⟨y, hy, hl⟩ := exists_simplex_of_legs a α hα (ComposableArrows.mk₀ a) (𝟙 a)
  have hy' : (forget p).app _ y = nerveEquiv.symm a := hy
  refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y) (𝟙 _) (by
    rw [SSet.yonedaEquiv_symm_comp, hy', Category.id_comp]
    exact SSet.yonedaEquiv_symm_zero _)),
    fun k => ?_⟩
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply,
    ← map_const_zero_zero y]
  refine (hl 0 k).trans ?_
  change ComposableArrows.mk₁ (α k ≫ 𝟙 _ ≫ 𝟙 _) = _
  rw [Category.comp_id, Category.comp_id]

/-- A morphism `g` from the target of an edge `e` to `a` gives a vertex of the fibre over `a` of
the slice under `e`, whose leg at a vertex is the morphism of `e` to the target followed by
`g`. -/
theorem exists_vertex_fibre_edge (e : ComposableArrows D 1) {a : D} (g : e.obj 1 ⟶ a) :
    ∃ x : (pullback (forget (SSet.yonedaEquiv.symm (e : (nerve D) _⦋1⦌)))
        (SSet.const (nerveEquiv.symm a) : Δ[0] ⟶ nerve D)) _⦋0⦌,
      ∀ k, legEdge ((pullback.fst _ _ : _ ⟶ altSlice _).app _ x) k =
        ComposableArrows.mk₁ (e.map (homOfLE (Fin.le_last (stdSimplex.obj₀Equiv k))) ≫ g) := by
  refine exists_vertex_fibre (p := SSet.yonedaEquiv.symm e) a
    (fun k => e.map (homOfLE (Fin.le_last (stdSimplex.obj₀Equiv k))) ≫ g) fun d => ?_
  rcases d with ⟨E, h₁, h₂⟩
  subst h₁ h₂
  change (𝟙 _ ≫ e.map _ ≫ 𝟙 _) ≫ e.map _ ≫ g = e.map _ ≫ g
  rw [Category.id_comp, Category.comp_id, ← Category.assoc]
  exact congrArg (· ≫ g) ((e.map_comp _ _).symm.trans
    (congrArg e.map (Subsingleton.elim _ _)))

end Category

end altSlice

end InfinityCat
