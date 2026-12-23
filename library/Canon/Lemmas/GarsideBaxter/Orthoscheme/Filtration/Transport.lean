import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Level
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Transport of weighted flags

Weighted flags restrict along injective linear maps and move along linear equivalences, which
keep their distance. Two weighted flags of two spaces give one of the product, and the squares of
distances add.

* `GarsideBaxter.Orthoscheme.WeightedFlag.dist_map`: linear equivalences are isometries.
* `GarsideBaxter.Orthoscheme.WeightedFlag.dist_sq_prod`: products of weighted flags.
-/

open Module Finset

namespace GarsideBaxter.Orthoscheme.WeightedFlag

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ι κ : Type*}

/-- The weighted flag that gives each vector the value of its image under an injective linear
map. -/
def restrict (f : W →ₗ[K] V) (hf : Function.Injective f) (v : WeightedFlag K V) :
    WeightedFlag K W where
  toFun x := v (f x)
  map_zero' := by rw [map_zero, v.map_zero']
  map_ne_top' x hx := v.map_ne_top' _ fun h => hx (hf (h.trans (map_zero f).symm))
  min_le_map_add' x y := by simpa using v.min_le_map_add' (f x) (f y)
  map_smul' c hc x := by simpa using v.map_smul' c hc (f x)

/-- The values of a restriction. -/
@[simp]
theorem restrict_apply (f : W →ₗ[K] V) (hf : Function.Injective f) (v : WeightedFlag K V)
    (x : W) : v.restrict f hf x = v (f x) :=
  rfl

/-- The image of a weighted flag under a linear equivalence. -/
def map (e : V ≃ₗ[K] W) (v : WeightedFlag K V) : WeightedFlag K W :=
  v.restrict e.symm.toLinearMap e.symm.injective

/-- The values of an image. -/
@[simp]
theorem map_apply (e : V ≃ₗ[K] W) (v : WeightedFlag K V) (x : W) :
    v.map e x = v (e.symm x) :=
  rfl

/-- The levels of a restriction are the preimages of the levels. -/
theorem level_restrict (f : W →ₗ[K] V) (hf : Function.Injective f) (v : WeightedFlag K V)
    (s : ℝ) : (v.restrict f hf).level s = (v.level s).comap f :=
  rfl

/-- The levels of an image are the images of the levels. -/
theorem level_map (e : V ≃ₗ[K] W) (v : WeightedFlag K V) (s : ℝ) :
    (v.map e).level s = (v.level s).map (e : V →ₗ[K] W) :=
  (Submodule.map_equiv_eq_comap_symm e (v.level s)).symm

/-- The image of an adapted basis is adapted, with the same values. -/
theorem Adapted.map {v : WeightedFlag K V} {b : Basis ι K V} {a : ι → ℝ} (h : v.Adapted b a)
    (e : V ≃ₗ[K] W) : (v.map e).Adapted (b.map e) a := fun x => by
  rw [map_apply, h]
  rfl

/-- A linear equivalence is an isometry of weighted flags. -/
theorem dist_map [Finite V] [Finite W] (e : V ≃ₗ[K] W) (v w : WeightedFlag K V) :
    dist (v.map e) (w.map e) = dist v w := by
  obtain ⟨b, a, c, hv, hw⟩ := exists_common_adapted v w
  rw [dist_eq_of_adapted hv hw, dist_eq_of_adapted (hv.map e) (hw.map e)]

/-- The weighted flag of a product whose value at a pair is the lesser of the two values. -/
def prod (v : WeightedFlag K V) (w : WeightedFlag K W) : WeightedFlag K (V × W) where
  toFun x := min (v x.1) (w x.2)
  map_zero' := by simp [v.map_zero', w.map_zero']
  map_ne_top' x hx h := by
    rw [_root_.min_eq_top] at h
    refine hx (Prod.ext ?_ ?_)
    · by_contra h1
      exact v.map_ne_top' _ h1 h.1
    · by_contra h2
      exact w.map_ne_top' _ h2 h.2
  min_le_map_add' x y := le_min
    ((min_le_min (min_le_left _ _) (min_le_left _ _)).trans (v.min_le_map_add' x.1 y.1))
    ((min_le_min (min_le_right _ _) (min_le_right _ _)).trans (w.min_le_map_add' x.2 y.2))
  map_smul' c hc x := by simp [v.map_smul' c hc, w.map_smul' c hc]

/-- The values of a product. -/
@[simp]
theorem prod_apply (v : WeightedFlag K V) (w : WeightedFlag K W) (x : V × W) :
    v.prod w x = min (v x.1) (w x.2) :=
  rfl

/-- The levels of a product are the products of the levels. -/
theorem level_prod (v : WeightedFlag K V) (w : WeightedFlag K W) (s : ℝ) :
    (v.prod w).level s = (v.level s).prod (w.level s) := by
  ext x
  simp

/-- Adapted bases of two flags give one of their product. -/
theorem Adapted.prod {v : WeightedFlag K V} {w : WeightedFlag K W} {b : Basis ι K V}
    {b' : Basis κ K W} {a : ι → ℝ} {a' : κ → ℝ} (hv : v.Adapted b a) (hw : w.Adapted b' a') :
    (v.prod w).Adapted (b.prod b') (Sum.elim a a') := by
  intro x
  rw [prod_apply, hv, hw]
  refine le_antisymm (Finset.le_inf fun i hi => ?_)
    (le_min (Finset.le_inf fun i hi => ?_) (Finset.le_inf fun i hi => ?_)) <;>
    rw [Finsupp.mem_support_iff] at hi
  · rcases i with i | i
    · rw [Basis.prod_repr_inl] at hi
      exact (min_le_left _ _).trans (Finset.inf_le (Finsupp.mem_support_iff.2 hi))
    · rw [Basis.prod_repr_inr] at hi
      exact (min_le_right _ _).trans (Finset.inf_le (Finsupp.mem_support_iff.2 hi))
  · exact Finset.inf_le (f := fun j => ((Sum.elim a a' j : ℝ) : WithTop ℝ)) (b := Sum.inl i)
      (by rwa [Finsupp.mem_support_iff, Basis.prod_repr_inl])
  · exact Finset.inf_le (f := fun j => ((Sum.elim a a' j : ℝ) : WithTop ℝ)) (b := Sum.inr i)
      (by rwa [Finsupp.mem_support_iff, Basis.prod_repr_inr])

/-- The square of the distance of two products is the sum of the squares of the distances. -/
theorem dist_sq_prod [Finite V] [Finite W] (v v' : WeightedFlag K V) (w w' : WeightedFlag K W) :
    dist (v.prod w) (v'.prod w') ^ 2 = dist v v' ^ 2 + dist w w' ^ 2 := by
  obtain ⟨b, a, c, hv, hv'⟩ := exists_common_adapted v v'
  obtain ⟨b', a', c', hw, hw'⟩ := exists_common_adapted w w'
  rw [dist_eq_of_adapted hv hv', dist_eq_of_adapted hw hw',
    dist_eq_of_adapted (hv.prod hw) (hv'.prod hw'),
    Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _), Fintype.sum_sum_type]
  rfl

section Values

variable [Finite V] {v w : WeightedFlag K V}

end Values

end GarsideBaxter.Orthoscheme.WeightedFlag
