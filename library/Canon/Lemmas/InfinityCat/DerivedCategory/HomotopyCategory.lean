import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveTruncated
import Canon.Lemmas.InfinityCat.DerivedCategory.Edges
import Canon.Lemmas.InfinityCat.DerivedCategory.Quasicategory
import Canon.Lemmas.InfinityCat.DerivedCategory.Reindex
import Canon.Lemmas.InfinityCat.TwoCells
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# The homotopy category of the derived infinity-category

It maps fully faithfully to the homotopy category of cochain complexes: an edge goes to the class
of its chain map.  So an isomorphism in it gives isomorphisms of homology.

## Main definitions

* `InfinityCat.DerivedHo.toHomotopy`: the functor.

## Main results

* `InfinityCat.DerivedHo.exists_edge`, `InfinityCat.DerivedHo.toHomotopy_map`
* `InfinityCat.DerivedHo.nonempty_homology_iso`: homology is invariant under isomorphism.
* `InfinityCat.mem_derivedGE_of_iso`, `InfinityCat.mem_derivedLE_of_iso`
-/

universe v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet CochainComplex.HomComplex

noncomputable section

namespace InfinityCat

open EnrichedDGCategory

namespace DerivedHo

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- The chain map of a cycle of degree `0`. -/
def cyclesToCochain : ZeroCycles ℤ (ChainComplex A ℤ) ⥤ CochainComplex A ℤ where
  obj M := reindexUp A M.as
  map f := Cocycle.homOf (Cocycle.mk f.1 1 (by omega) (LinearMap.mem_ker.1 f.2))
  map_id M := Cocycle.homOf_ofHom_eq_self (𝟙 (reindexUp A M.as))
  map_comp {L M N} f g := by
    ext i
    exact Cochain.comp_v f.1 g.1 rfl i i i (add_zero i) (add_zero i)

/-- Homotopy classes of cycles of degree `0` as classes of chain maps. -/
def cyclesClassToHomotopy : EnrichedDGCategory.HomotopyCategory ℤ (ChainComplex A ℤ) ⥤
    HomotopyCategory A (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift _ (cyclesToCochain A ⋙ HomotopyCategory.quotient _ _)
    fun M N f g ⟨z, hz⟩ => by
      refine HomotopyCategory.eq_of_homotopy _ _ ((Cochain.equivHomotopy _ _).symm ⟨z, ?_⟩)
      erw [Cocycle.cochain_ofHom_homOf_eq_coe, Cocycle.cochain_ofHom_homOf_eq_coe]
      exact sub_eq_iff_eq_add.1 hz.symm

/-- The map to the nerve of the homotopy category, read in a small equivalent category. -/
def toSmallHomotopy : derivedInfinityCategory A ⟶
    nerve (AsSmall.{max u v} (EnrichedDGCategory.HomotopyCategory ℤ (ChainComplex A ℤ))) :=
  (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ)) {x | IsFibrantComplex A (x.obj 0)}).ι ≫
    dgNerveToHomotopyCategory ℤ (ChainComplex A ℤ) ≫
      { app := fun _ => ↾fun F => F ⋙ AsSmall.up
        naturality := fun _ _ _ => rfl }

/-- The functor to the homotopy category of cochain complexes. -/
def toHomotopy : ((truncation 2).obj (derivedInfinityCategory A)).HomotopyCategory ⥤
    HomotopyCategory A (ComplexShape.up ℤ) :=
  Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map (toSmallHomotopy A)) ⋙
    AsSmall.down ⋙ cyclesClassToHomotopy A

variable {A}

/-- The complex of an object. -/
abbrev complexOf (x : (derivedInfinityCategory A) _⦋0⦌) : CochainComplex A ℤ :=
  reindexUp A (derivedUnderlying A x)

/-- The functor sends an object to its complex. -/
theorem toHomotopy_obj (x : (derivedInfinityCategory A) _⦋0⦌) :
    (toHomotopy A).obj (hoObj x) = (HomotopyCategory.quotient _ _).obj (complexOf x) :=
  rfl

/-- Objects are their complexes. -/
theorem vertex_ext {x y : (derivedInfinityCategory A) _⦋0⦌}
    (h : derivedUnderlying A x = derivedUnderlying A y) : x = y :=
  Subtype.ext (DerivedRectification.simplex_zero_ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h))

/-- An object of the derived infinity-category has a fibrant complex. -/
theorem isFibrantComplex_derivedUnderlying (x : (derivedInfinityCategory A) _⦋0⦌) :
    IsFibrantComplex A (derivedUnderlying A x) :=
  (vertex_mem_fullSubcomplex_iff x.1).1 x.2

/-- A chain map is an edge. -/
theorem exists_edge {x y : (derivedInfinityCategory A) _⦋0⦌} (φ : complexOf x ⟶ complexOf y) :
    ∃ e : Edge x y, e.edge.1 = DGNerve.chainEdge φ := by
  let s : (derivedInfinityCategory A) _⦋1⦌ := ⟨DGNerve.chainEdge φ, fun w => by
    show IsFibrantComplex A ((DGNerve.chainEdge φ).obj (w.toOrderHom 0))
    match w.toOrderHom 0 with
    | 0 => exact isFibrantComplex_derivedUnderlying x
    | 1 => exact isFibrantComplex_derivedUnderlying y⟩
  exact ⟨Edge.mk s (vertex_ext rfl) (vertex_ext rfl), rfl⟩

/-- An edge is a chain map. -/
theorem exists_eq_chainEdge {x y : (derivedInfinityCategory A) _⦋0⦌} (e : Edge x y) :
    ∃ φ : complexOf x ⟶ complexOf y, e.edge.1 = DGNerve.chainEdge φ :=
  DGNerve.exists_eq_chainEdge (a := derivedUnderlying A x) (b := derivedUnderlying A y) e.edge.1
    (congrArg (derivedUnderlying A) e.src_eq) (congrArg (derivedUnderlying A) e.tgt_eq)

/-- The class of an edge goes to the class of its chain map. -/
theorem toHomotopy_map {x y : (derivedInfinityCategory A) _⦋0⦌} (e : Edge x y)
    {φ : complexOf x ⟶ complexOf y} (h : e.edge.1 = DGNerve.chainEdge φ) :
    (toHomotopy A).map (Truncated.HomotopyCategory.homMk e.toTruncated) =
      (HomotopyCategory.quotient _ _).map φ := by
  let π := toSmallHomotopy A
  let F := dgNerveToHomotopyCategory ℤ (ChainComplex A ℤ)
  let c : (EnrichedDGCategory.ZeroCycles.mk (derivedUnderlying A x) :
      ZeroCycles ℤ (ChainComplex A ℤ)) ⟶ ZeroCycles.mk (derivedUnderlying A y) :=
    ⟨(Cochain.ofHom φ : Cochain _ _ 0), LinearMap.mem_ker.2 (δ_ofHom φ)⟩
  have hπ : (e.map π).edge =
      ComposableArrows.mk₁ (AsSmall.up.map ((CategoryTheory.Quotient.functor _).map c)) := by
    show F.app (op ⦋1⦌) e.edge.1 ⋙ AsSmall.up = _
    rw [h]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hc : (Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map π)).map
      (Truncated.HomotopyCategory.homMk e.toTruncated) =
        AsSmall.up.map ((CategoryTheory.Quotient.functor _).map c) :=
    (Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
      (nerve.homEquiv.symm.injective ((Equiv.symm_apply_apply _ (e.map π)).trans (Edge.ext hπ)))
  refine (congrArg (fun f => (cyclesClassToHomotopy A).map (AsSmall.down.map f)) hc).trans ?_
  exact congrArg (HomotopyCategory.quotient _ _).map (Cocycle.homOf_ofHom_eq_self φ)

/-- The functor is full. -/
instance full_toHomotopy : (toHomotopy A).Full := by
  refine ⟨fun {a b} g => ?_⟩
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  obtain ⟨φ, hφ⟩ := (HomotopyCategory.quotient _ _).map_surjective
    (X := complexOf x) (Y := complexOf y) g
  obtain ⟨e, he⟩ := exists_edge φ
  exact ⟨_, (toHomotopy_map e he).trans hφ⟩

/-- Edges with homotopic chain maps have one class. -/
theorem homMk_eq_of_homotopy {x y : (derivedInfinityCategory A) _⦋0⦌} (e e' : Edge x y)
    {φ φ' : complexOf x ⟶ complexOf y} (hφ : e.edge.1 = DGNerve.chainEdge φ)
    (hφ' : e'.edge.1 = DGNerve.chainEdge φ') (H : Homotopy φ φ') :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  obtain ⟨t, ht₂, ht₀, ht₁, hobj⟩ :=
    DGNerve.exists_triangle_of_homotopy H
  have hfib : ∀ i : Fin 3, IsFibrantComplex A (t.obj i) := fun i => by
    rw [hobj]
    match i with
    | 0 => exact isFibrantComplex_derivedUnderlying x
    | 1 => exact isFibrantComplex_derivedUnderlying y
    | 2 => exact isFibrantComplex_derivedUnderlying y
  let t' : (derivedInfinityCategory A) _⦋2⦌ := ⟨t, fun w => hfib (w.toOrderHom 0)⟩
  let c : Edge.CompStruct e (Edge.id (X := derivedInfinityCategory A) y) e' := Edge.CompStruct.mk t'
    (Subtype.ext (ht₂.trans hφ.symm))
    (Subtype.ext (ht₀.trans (DGNerve.σ_zero_eq_chainEdge y.1).symm))
    (Subtype.ext (ht₁.trans hφ'.symm))
  have hc := Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated
  rw [Edge.toTruncated_id] at hc
  erw [Truncated.HomotopyCategory.homMk_id, Category.comp_id] at hc
  exact hc

/-- The functor is faithful: homotopic chain maps bound a triangle. -/
instance faithful_toHomotopy : (toHomotopy A).Faithful := by
  refine ⟨fun {a b} g g' h => ?_⟩
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq g
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g'
  obtain ⟨φ, hφ⟩ := exists_eq_chainEdge e
  obtain ⟨φ', hφ'⟩ := exists_eq_chainEdge e'
  rw [toHomotopy_map e hφ, toHomotopy_map e' hφ'] at h
  exact homMk_eq_of_homotopy e e' hφ hφ' (HomotopyCategory.homotopyOfEq _ _ h)

/-- Isomorphic objects have isomorphic homology. -/
theorem nonempty_homology_iso {x y : (derivedInfinityCategory A) _⦋0⦌}
    (h : Nonempty (hoObj x ≅ hoObj y)) (i : ℤ) :
    Nonempty ((derivedUnderlying A x).homology i ≅ (derivedUnderlying A y).homology i) := by
  obtain ⟨e⟩ := h
  let q : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (complexOf x) ≅
      (HomotopyCategory.quotient _ _).obj (complexOf y) := (toHomotopy A).mapIso e
  let F := HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) (-i)
  exact ⟨(homologyReindexIso _ (-i) i (neg_neg i)).symm ≪≫ (F.app (complexOf x)).symm ≪≫
    (HomotopyCategory.homologyFunctor A _ (-i)).mapIso q ≪≫ F.app (complexOf y) ≪≫
      homologyReindexIso _ (-i) i (neg_neg i)⟩

end DerivedHo

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Vanishing of homology below `n` is invariant under isomorphism in the homotopy category. -/
theorem mem_derivedGE_of_iso {x y : (derivedInfinityCategory A) _⦋0⦌} {n : ℤ}
    (h : Nonempty (hoObj x ≅ hoObj y)) (hx : x ∈ derivedGE A n) : y ∈ derivedGE A n :=
  fun i hi => (hx i hi).of_iso (DerivedHo.nonempty_homology_iso h i).some.symm

/-- Vanishing of homology above `n` is invariant under isomorphism in the homotopy category. -/
theorem mem_derivedLE_of_iso {x y : (derivedInfinityCategory A) _⦋0⦌} {n : ℤ}
    (h : Nonempty (hoObj x ≅ hoObj y)) (hx : x ∈ derivedLE A n) : y ∈ derivedLE A n :=
  fun i hi => (hx i hi).of_iso (DerivedHo.nonempty_homology_iso h i).some.symm

/-- There is at most one map in the homotopy category from an object without homology below `n`
to one without homology above `m` when `m < n`. -/
theorem subsingleton_hom_of_mem {x y : (derivedInfinityCategory A) _⦋0⦌} {n m : ℤ} (hnm : m < n)
    (hx : x ∈ derivedGE A n) (hy : y ∈ derivedLE A m) : Subsingleton (hoObj x ⟶ hoObj y) := by
  have := (mem_derivedGE_iff x n _ rfl).1 hx
  have := (mem_derivedLE_iff y m _ rfl).1 hy
  have := isKInjective_derivedUnderlying y
  refine ⟨fun g g' => (DerivedHo.toHomotopy A).map_injective ?_⟩
  obtain ⟨φ, hφ⟩ := (HomotopyCategory.quotient _ _).map_surjective
    (X := DerivedHo.complexOf x) (Y := DerivedHo.complexOf y) ((DerivedHo.toHomotopy A).map g)
  obtain ⟨φ', hφ'⟩ := (HomotopyCategory.quotient _ _).map_surjective
    (X := DerivedHo.complexOf x) (Y := DerivedHo.complexOf y) ((DerivedHo.toHomotopy A).map g')
  rw [← hφ, ← hφ']
  obtain ⟨w, hw⟩ := CochainComplex.IsKInjective.exists_δ_eq_of_isLE_of_isGE (-n) (-m)
    (n := 0) (by omega) (Cocycle.ofHom φ - Cocycle.ofHom φ') (-1) (by omega)
  exact HomotopyCategory.eq_of_homotopy _ _ ((Cochain.equivHomotopy _ _).symm
    ⟨w, sub_eq_iff_eq_add.1 hw.symm⟩)

end InfinityCat

end
