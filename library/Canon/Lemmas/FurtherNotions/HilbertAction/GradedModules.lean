/-
Graded modules over a graded algebra as functors.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Graded modules as functors

The degrees of a graded algebra are the objects of a category, with the homogeneous elements of
degree `w - v` as maps from `v` to `w`.  Linear functors from it to vector spaces are the graded
modules.

## Main definitions and results

* `Supplements.GradedModule.Degree 𝒜`: the category of degrees.
* `Supplements.GradedModule.IsFinite V`: the functor `V` is a finitely generated graded module.
* `Supplements.GradedModule.IsFinite.exists_generators`: its graded submodules are finitely
  generated if the algebra is Noetherian.
* `Supplements.GradedModule.IsFinite.le_of_combinations_le`: they are determined by submodules of
  a free module over the algebra.
-/

noncomputable section

open CategoryTheory

namespace Supplements.GradedModule

variable {Γ k R : Type} [AddCommGroup Γ] [DecidableEq Γ] [Field k] [CommRing R] [Algebra k R]

/-- The degrees of a graded algebra as the objects of a category. -/
@[ext]
structure Degree (𝒜 : Γ → Submodule k R) where
  /-- the degree -/
  val : Γ

variable {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

instance : Category (Degree 𝒜) where
  Hom v w := 𝒜 (w.val - v.val)
  id v := ⟨1, by
    rw [sub_self]
    exact SetLike.GradedOne.one_mem⟩
  comp {v w u} f g := ⟨f.1 * g.1, by
    rw [← sub_add_sub_cancel' w.val v.val u.val]
    exact SetLike.GradedMul.mul_mem f.2 g.2⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

namespace Degree

/-- The element of a map. -/
def elt {v w : Degree 𝒜} (f : v ⟶ w) : R := f.1

/-- The map of a homogeneous element. -/
def hom {v w : Degree 𝒜} (f : R) (hf : f ∈ 𝒜 (w.val - v.val)) : v ⟶ w := ⟨f, hf⟩

variable {u v w : Degree 𝒜}

theorem elt_mem (f : v ⟶ w) : elt f ∈ 𝒜 (w.val - v.val) := f.2

@[ext]
theorem hom_ext {f g : v ⟶ w} (h : elt f = elt g) : f = g := Subtype.ext h

@[simp] theorem elt_hom {f : R} (hf : f ∈ 𝒜 (w.val - v.val)) : elt (hom f hf) = f := rfl

@[simp] theorem elt_id : elt (𝟙 v) = 1 := rfl

@[simp] theorem elt_comp (f : u ⟶ v) (g : v ⟶ w) : elt (f ≫ g) = elt f * elt g := rfl

/-- Raising the degrees. -/
def up (χ : Γ) : Degree 𝒜 ⥤ Degree 𝒜 where
  obj v := ⟨v.val + χ⟩
  map f := hom (elt f) (by
    rw [add_sub_add_right_eq_sub]
    exact elt_mem f)

@[simp] theorem up_obj_val (χ : Γ) (v : Degree 𝒜) : ((up χ).obj v).val = v.val + χ := rfl

@[simp] theorem elt_up (χ : Γ) (f : v ⟶ w) : elt ((up χ).map f) = elt f := rfl

end Degree

open Degree

variable {V W : Degree 𝒜 ⥤ ModuleCat.{0} k} {u v w : Degree 𝒜}

theorem map_congr {f g : v ⟶ w} (h : elt f = elt g) (x : V.obj v) : V.map f x = V.map g x := by
  rw [hom_ext h]

theorem map_map (f : u ⟶ v) (g : v ⟶ w) (x : V.obj u) : V.map g (V.map f x) = V.map (f ≫ g) x := by
  rw [V.map_comp]
  rfl

theorem app_map (φ : V ⟶ W) (f : v ⟶ w) (x : V.obj v) :
    φ.app w (V.map f x) = W.map f (φ.app v x) :=
  congrArg (fun k : V.obj v ⟶ W.obj w => k x) (φ.naturality f)

/-- The functor is a finitely generated graded module. -/
structure IsFinite (V : Degree 𝒜 ⥤ ModuleCat.{0} k) : Prop where
  linear {v w : Degree 𝒜} (c : k) (f g h : v ⟶ w) (hfg : elt h = c • elt f + elt g) (x : V.obj v) :
    V.map h x = c • V.map f x + V.map g x
  finite : ∃ (n : ℕ) (w : Fin n → Degree 𝒜) (x : ∀ i, V.obj (w i)),
    ∀ v (y : V.obj v), ∃ f : ∀ i, w i ⟶ v, y = ∑ i, V.map (f i) (x i)

namespace IsFinite

variable (hV : IsFinite V)

section

include hV

theorem map_zero {h : v ⟶ w} (hh : elt h = 0) (x : V.obj v) : V.map h x = 0 := by
  have h1 := hV.linear 1 h h h (by rw [hh, smul_zero, add_zero]) x
  rw [one_smul] at h1
  exact left_eq_add.1 h1

theorem map_add {f g h : v ⟶ w} (hfg : elt h = elt f + elt g) (x : V.obj v) :
    V.map h x = V.map f x + V.map g x := by
  rw [hV.linear 1 f g h (by rw [hfg, one_smul]), one_smul]

theorem map_smul {c : k} {f h : v ⟶ w} (hf : elt h = c • elt f) (x : V.obj v) :
    V.map h x = c • V.map f x := by
  rw [hV.linear c f (hom 0 (zero_mem _)) h (by rw [hf, elt_hom, add_zero]),
    hV.map_zero (h := hom 0 (zero_mem _)) rfl, add_zero]

end

/-- Quotients of finitely generated modules are finitely generated. -/
theorem of_epi (hV : IsFinite V) (φ : V ⟶ W) (hφ : ∀ v, Function.Surjective (φ.app v)) :
    IsFinite W where
  linear {v w} c f g h hfg x := by
    obtain ⟨x, rfl⟩ := hφ v x
    rw [← app_map, hV.linear c f g h hfg, ← app_map, ← app_map]
    exact (_root_.map_add (φ.app w).hom _ _).trans
      (congrArg (· + _) (_root_.map_smul (φ.app w).hom _ _))
  finite := by
    obtain ⟨n, w, x, hx⟩ := hV.finite
    refine ⟨n, w, fun i => φ.app _ (x i), fun v y => ?_⟩
    obtain ⟨y, rfl⟩ := hφ v y
    obtain ⟨f, rfl⟩ := hx v y
    exact ⟨f, (map_sum (φ.app v).hom _ _).trans (Finset.sum_congr rfl fun i _ => app_map _ _ _)⟩

section Noetherian

/-- The homogeneous part of an element. -/
def part (f : R) (v w : Degree 𝒜) : v ⟶ w :=
  hom (DirectSum.decompose 𝒜 f (w.val - v.val)) (SetLike.coe_mem _)

@[simp]
theorem elt_part (f : R) (v w : Degree 𝒜) :
    elt (part f v w) = DirectSum.decompose 𝒜 f (w.val - v.val) := rfl

variable {n : ℕ} {w : Fin n → Degree 𝒜}

/-- The coefficients of the combinations of the `x i` with a property. -/
def combinations (x : ∀ i, V.obj (w i)) (q : ∀ v, Submodule k (V.obj v)) :
    Submodule R (Fin n → R) :=
  Submodule.span _ {f | ∃ (v : Degree 𝒜) (g : ∀ i, w i ⟶ v),
    ∑ i, V.map (g i) (x i) ∈ q v ∧ f = fun i => elt (g i)}

variable {x : ∀ i, V.obj (w i)} {q q' : ∀ v, Submodule k (V.obj v)}

/-- The combinations determine a graded submodule. -/
theorem sum_map_mem (hV : IsFinite V) (hq : ∀ {v w} (f : v ⟶ w) {z}, z ∈ q v → V.map f z ∈ q w)
    {v : Degree 𝒜} {g : ∀ i, w i ⟶ v} (hg : (fun i => elt (g i)) ∈ combinations x q) :
    ∑ i, V.map (g i) (x i) ∈ q v := by
  suffices H : ∀ f ∈ combinations x q, ∀ v, ∑ i, V.map (part (f i) (w i) v) (x i) ∈ q v by
    convert H _ hg v using 2 with i
    exact map_congr (by rw [elt_part, DirectSum.decompose_of_mem_same _ (elt_mem (g i))]) _
  intro f hf
  induction hf using Submodule.closure_induction with
  | zero =>
    intro v
    rw [Finset.sum_eq_zero fun i _ => hV.map_zero (by simp) _]
    exact zero_mem _
  | add f f' _ _ h h' =>
    intro v
    rw [Finset.sum_congr rfl fun i _ => hV.map_add (f := part (f i) (w i) v)
      (g := part (f' i) (w i) v) (by simp) _, Finset.sum_add_distrib]
    exact add_mem (h v) (h' v)
  | smul_mem r f hf =>
    obtain ⟨u, g, hg, rfl⟩ := hf
    intro v
    have h1 := hq (part r u v) hg
    rw [_root_.map_sum] at h1
    convert h1 using 2 with i
    rw [map_map]
    refine map_congr ?_ _
    rw [elt_part, elt_comp, elt_part, Pi.smul_apply, smul_eq_mul,
      ← sub_add_sub_cancel v.val u.val (w i).val,
      DirectSum.coe_decompose_mul_add_of_right_mem _ (elt_mem (g i)), mul_comm]

theorem combinations_mono (h : ∀ v, q' v ≤ q v) : combinations x q' ≤ combinations x q :=
  Submodule.span_mono fun _ ⟨v, g, hg, hf⟩ => ⟨v, g, h v hg, hf⟩

/-- Larger combinations belong to larger graded submodules. -/
theorem le_of_combinations_le (hV : IsFinite V)
    (hx : ∀ v (y : V.obj v), ∃ f : ∀ i, w i ⟶ v, y = ∑ i, V.map (f i) (x i))
    (hq : ∀ {v w} (f : v ⟶ w) {z}, z ∈ q v → V.map f z ∈ q w)
    (h : combinations x q' ≤ combinations x q) (v : Degree 𝒜) : q' v ≤ q v := fun y hy => by
  obtain ⟨g, rfl⟩ := hx v y
  exact hV.sum_map_mem hq (h (Submodule.subset_span ⟨v, g, hy, rfl⟩))

variable [IsNoetherianRing R]

/-- **Graded submodules are finitely generated** over a Noetherian graded algebra: for subspaces
`q v` of a finitely generated graded module finitely many elements of them generate all. -/
theorem exists_generators (hV : IsFinite V) (q : ∀ v, Submodule k (V.obj v)) :
    ∃ (m : ℕ) (u : Fin m → Degree 𝒜) (y : ∀ j, V.obj (u j)), (∀ j, y j ∈ q (u j)) ∧
      ∀ v, ∀ z ∈ q v, ∃ f : ∀ j, u j ⟶ v, z = ∑ j, V.map (f j) (y j) := by
  classical
  obtain ⟨n, w, x, hx⟩ := hV.finite
  obtain ⟨t, ht, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (IsNoetherian.noetherian (combinations x q))
  choose u g hg hfn using fun j : t => ht j.2
  let e := t.equivFin
  refine ⟨t.card, fun j => u (e.symm j), fun j => ∑ i, V.map (g (e.symm j) i) (x i),
    fun j => hg _, fun v z hz => ?_⟩
  let q' : ∀ v, Submodule k (V.obj v) := fun v =>
    { carrier := {z | ∃ f : ∀ j : t, u j ⟶ v, z = ∑ j, V.map (f j) (∑ i, V.map (g j i) (x i))}
      zero_mem' := ⟨fun j => hom 0 (zero_mem _),
        (Finset.sum_eq_zero fun j _ => hV.map_zero rfl _).symm⟩
      add_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨f', rfl⟩
        refine ⟨fun j => hom (elt (f j) + elt (f' j)) (add_mem (elt_mem _) (elt_mem _)), ?_⟩
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => (hV.map_add rfl _).symm
      smul_mem' := by
        rintro c _ ⟨f, rfl⟩
        refine ⟨fun j => hom (c • elt (f j)) (Submodule.smul_mem _ _ (elt_mem _)), ?_⟩
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => (hV.map_smul rfl _).symm }
  have h1 : z ∈ q' v := by
    refine hV.le_of_combinations_le hx (q := q') ?_ ?_ v hz
    · rintro v w f _ ⟨g, rfl⟩
      refine ⟨fun j => g j ≫ f, ?_⟩
      rw [_root_.map_sum]
      exact Finset.sum_congr rfl fun j _ => map_map _ _ _
    · rw [combinations, hspan]
      refine Submodule.span_le.2 fun f hf => ?_
      let i : t := ⟨f, hf⟩
      refine Submodule.subset_span ⟨u i, g i, ⟨fun j => if h : j = i then h ▸ 𝟙 _ else
        hom 0 (zero_mem _), ?_⟩, hfn i⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        beta_reduce
        rw [dif_neg hj]
        exact hV.map_zero rfl _
      · simp
  obtain ⟨f, rfl⟩ := h1
  exact ⟨fun j => f (e.symm j), (Equiv.sum_comp e.symm fun j => V.map (f j) _).symm⟩

/-- Submodules of finitely generated modules are finitely generated. -/
theorem of_mono (hV : IsFinite V) (φ : W ⟶ V) (hφ : ∀ v, Function.Injective (φ.app v)) :
    IsFinite W where
  linear {v w} c f g h hfg x := hφ w <| by
    rw [app_map, hV.linear c f g h hfg, ← app_map, ← app_map]
    exact ((_root_.map_add (φ.app w).hom _ _).trans
      (congrArg (· + _) (_root_.map_smul (φ.app w).hom _ _))).symm
  finite := by
    obtain ⟨m, u, y, hy, h⟩ := hV.exists_generators fun v => LinearMap.range (φ.app v).hom
    choose x hx using hy
    refine ⟨m, u, x, fun v z => ?_⟩
    obtain ⟨f, hf⟩ := h v _ ⟨z, rfl⟩
    refine ⟨f, hφ v (hf.trans ?_)⟩
    refine ((map_sum (φ.app v).hom _ _).trans (Finset.sum_congr rfl fun j _ => ?_)).symm
    exact (app_map _ _ _).trans (congrArg _ (hx j))

end Noetherian

end IsFinite

end Supplements.GradedModule

end
