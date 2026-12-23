import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex

/-!
# The mapping path space deforms onto its source

For a map `f : X ⟶ Z` of simplicial sets the homotopy fibre product of `f` with the identity of
`Z` is the mapping path space of `f`: triples of a simplex `x` of `X`, a simplex `z` of `Z` and a
path from `f x` to `z`. Shrinking the path towards its start deforms it onto `X`. Hence the
inclusion of `X` by constant paths is a weak homotopy equivalence; no fibrancy is needed. (So a
square whose two parallel sides are identities is a homotopy pullback square.)

The shrinking uses the minimum map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. With the maximum map, paths shrink
towards their end: the homotopy fibre product of the identity of `Z` with `g : Y ⟶ Z`, the
mapping path space of `g` with the paths ending on `Y`, deforms onto `Y` in the same way.

The file ends with a simplicial set that is not a Kan complex: in a Kan complex every edge can
be reversed, by filling an outer horn, and the simplicial interval `Δ[1]` has an edge from `0`
to `1` and none back.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits Opposite

namespace HigherCat

/-- The minimum map of the interval: on simplices, the pointwise minimum of two monotone maps
to `Fin 2`. -/
def intervalMin : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app m := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => min ((SSet.stdSimplex.objEquiv x.1).toOrderHom i)
      ((SSet.stdSimplex.objEquiv x.2).toOrderHom i),
      fun _ _ h => min_le_min ((SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h)
        ((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩)
  naturality m m' θ := by
    ext x
    rfl

/-- The minimum with the end point `0` on the right is `0`. -/
theorem lift_id_const_zero_intervalMin :
    CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ intervalMin =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((min (x i) (0 : Fin 2) : Fin 2) : ℕ) = ((0 : Fin 2) : ℕ)
  simp

/-- The minimum with the end point `1` on the right is the identity. -/
theorem lift_id_const_one_intervalMin :
    CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ intervalMin = 𝟙 _ := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((min (x i) (1 : Fin 2) : Fin 2) : ℕ) = ((x i : Fin 2) : ℕ)
  have h : x i ≤ (1 : Fin 2) := (x i).le_last
  exact congrArg Fin.val (min_eq_left h)

/-- The minimum with the end point `0` on the left is `0`. -/
theorem lift_const_zero_id_intervalMin :
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (𝟙 (Δ[1] : SSet.{u})) ≫ intervalMin =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((min (0 : Fin 2) (x i) : Fin 2) : ℕ) = ((0 : Fin 2) : ℕ)
  simp

/-- The maximum map of the interval: on simplices, the pointwise maximum of two monotone maps
to `Fin 2`. -/
def intervalMax : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app m := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => max ((SSet.stdSimplex.objEquiv x.1).toOrderHom i)
      ((SSet.stdSimplex.objEquiv x.2).toOrderHom i),
      fun _ _ h => max_le_max ((SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h)
        ((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩)
  naturality m m' θ := by
    ext x
    rfl

/-- The maximum with the end point `0` on the left is the identity. -/
theorem lift_const_zero_id_intervalMax :
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (𝟙 (Δ[1] : SSet.{u})) ≫ intervalMax =
      𝟙 _ := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((max (0 : Fin 2) (x i) : Fin 2) : ℕ) = ((x i : Fin 2) : ℕ)
  simp

/-- The maximum with the end point `1` on the left is `1`. -/
theorem lift_const_one_id_intervalMax :
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
      (𝟙 (Δ[1] : SSet.{u})) ≫ intervalMax =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((max (1 : Fin 2) (x i) : Fin 2) : ℕ) = ((1 : Fin 2) : ℕ)
  have h : x i ≤ (1 : Fin 2) := (x i).le_last
  exact congrArg Fin.val (max_eq_left h)

/-- The maximum with the end point `0` on the right is the identity. -/
theorem lift_id_const_zero_intervalMax :
    CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ intervalMax =
      𝟙 _ := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((max (x i) (0 : Fin 2) : Fin 2) : ℕ) = ((x i : Fin 2) : ℕ)
  simp

/-- The maximum with the end point `1` on the right is `1`. -/
theorem lift_id_const_one_intervalMax :
    CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ intervalMax =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((max (x i) (1 : Fin 2) : Fin 2) : ℕ) = ((1 : Fin 2) : ℕ)
  have h : x i ≤ (1 : Fin 2) := (x i).le_last
  exact congrArg Fin.val (max_eq_right h)

open CartesianMonoidalCategory in
/-- The contracting homotopy of the path space: it sends a path `p` and a time `t` to the path
`s ↦ p (min s t)`. -/
noncomputable def pathSpace.contraction (Z : SSet.{u}) : pathSpace Z ⊗ Δ[1] ⟶ pathSpace Z :=
  MonoidalClosed.curry
    (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin) (snd _ _ ≫ fst _ _) ≫
      (ihom.ev Δ[1]).app Z)

open CartesianMonoidalCategory in
/-- At time `1` the contracting homotopy is the identity. -/
theorem pathSpace.ι₁_contraction (Z : SSet.{u}) :
    SSet.ι₁ ≫ pathSpace.contraction Z = 𝟙 _ := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.contraction, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_id_eq_ev]
  have h : Δ[1] ◁ SSet.ι₁ ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin) (snd _ _ ≫ fst _ _) =
      𝟙 (Δ[1] ⊗ pathSpace Z) := by
    ext : 1
    · have h' : Δ[1] ◁ SSet.ι₁ ≫ lift (fst Δ[1] (pathSpace Z ⊗ Δ[1])) (snd _ _ ≫ snd _ _) =
          fst _ _ ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
        ext : 1 <;> simp [SSet.ι₁_snd]
      rw [Category.id_comp, Category.assoc, lift_fst, reassoc_of% h',
        lift_id_const_one_intervalMin, Category.comp_id]
    · rw [Category.id_comp, Category.assoc, lift_snd, whiskerLeft_snd_assoc, SSet.ι₁_fst,
        Category.comp_id]
  rw [reassoc_of% h]

open CartesianMonoidalCategory in
/-- At time `0` the contracting homotopy sends a path to the constant path at its start. -/
theorem pathSpace.ι₀_contraction (Z : SSet.{u}) :
    SSet.ι₀ ≫ pathSpace.contraction Z = pathSpace.ev Z 0 ≫ pathSpace.const Z := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.contraction, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, pathSpace.const, MonoidalClosed.uncurry_curry]
  have h : Δ[1] ◁ SSet.ι₀ ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin) (snd _ _ ≫ fst _ _) =
      snd Δ[1] (pathSpace Z) ≫
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (pathSpace Z)) := by
    ext : 1
    · have h' : Δ[1] ◁ SSet.ι₀ ≫ lift (fst Δ[1] (pathSpace Z ⊗ Δ[1])) (snd _ _ ≫ snd _ _) =
          fst _ _ ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
        ext : 1 <;> simp [SSet.ι₀_snd]
      rw [Category.assoc, lift_fst, reassoc_of% h', lift_id_const_zero_intervalMin,
        Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
    · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, SSet.ι₀_fst, Category.comp_id,
        Category.assoc, lift_snd, Category.comp_id]
  rw [reassoc_of% h, whiskerLeft_snd]
  rfl

open CartesianMonoidalCategory in
/-- The contracting homotopy keeps the start of a path fixed. -/
theorem pathSpace.contraction_ev_zero (Z : SSet.{u}) :
    pathSpace.contraction Z ≫ pathSpace.ev Z 0 = fst _ _ ≫ pathSpace.ev Z 0 := by
  have h1 : pathSpace.contraction Z ≫
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (pathSpace Z)) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (pathSpace Z ⊗ Δ[1])) ≫
        (Δ[1] ◁ pathSpace.contraction Z) := by
    ext : 1 <;> simp [SSet.comp_const]
  have h2 : Δ[1] ◁ pathSpace.contraction Z ≫ (ihom.ev Δ[1]).app Z =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin) (snd _ _ ≫ fst _ _) ≫
        (ihom.ev Δ[1]).app Z := by
    rw [pathSpace.contraction, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  have h3 : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (pathSpace Z ⊗ Δ[1])) ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin) (snd _ _ ≫ fst _ _) =
      fst (pathSpace Z) Δ[1] ≫
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (pathSpace Z)) := by
    ext : 1
    · have h' : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
          (𝟙 (pathSpace Z ⊗ Δ[1])) ≫ lift (fst Δ[1] (pathSpace Z ⊗ Δ[1])) (snd _ _ ≫ snd _ _) =
          snd _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
        ext : 1 <;> simp [SSet.comp_const]
      rw [Category.assoc, lift_fst, reassoc_of% h', lift_const_zero_id_intervalMin,
        Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
    · rw [Category.assoc, lift_snd, lift_snd_assoc, Category.id_comp, Category.assoc, lift_snd,
        Category.comp_id]
  unfold pathSpace.ev
  rw [reassoc_of% h1, h2, reassoc_of% h3]

open CartesianMonoidalCategory in
/-- The contracting homotopy of the path space towards the end of the paths: it sends a path
`p` and a time `t` to the path `s ↦ p (max s t)`. -/
noncomputable def pathSpace.contractionEnd (Z : SSet.{u}) : pathSpace Z ⊗ Δ[1] ⟶ pathSpace Z :=
  MonoidalClosed.curry
    (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMax) (snd _ _ ≫ fst _ _) ≫
      (ihom.ev Δ[1]).app Z)

open CartesianMonoidalCategory in
/-- At time `0` the contracting homotopy towards the end is the identity. -/
theorem pathSpace.ι₀_contractionEnd (Z : SSet.{u}) :
    SSet.ι₀ ≫ pathSpace.contractionEnd Z = 𝟙 _ := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.contractionEnd, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_id_eq_ev]
  have h : Δ[1] ◁ SSet.ι₀ ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMax) (snd _ _ ≫ fst _ _) =
      𝟙 (Δ[1] ⊗ pathSpace Z) := by
    ext : 1
    · have h' : Δ[1] ◁ SSet.ι₀ ≫ lift (fst Δ[1] (pathSpace Z ⊗ Δ[1])) (snd _ _ ≫ snd _ _) =
          fst _ _ ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
        ext : 1 <;> simp [SSet.ι₀_snd]
      rw [Category.id_comp, Category.assoc, lift_fst, reassoc_of% h',
        lift_id_const_zero_intervalMax, Category.comp_id]
    · rw [Category.id_comp, Category.assoc, lift_snd, whiskerLeft_snd_assoc, SSet.ι₀_fst,
        Category.comp_id]
  rw [reassoc_of% h]

open CartesianMonoidalCategory in
/-- At time `1` the contracting homotopy towards the end sends a path to the constant path at
its end. -/
theorem pathSpace.ι₁_contractionEnd (Z : SSet.{u}) :
    SSet.ι₁ ≫ pathSpace.contractionEnd Z = pathSpace.ev Z 1 ≫ pathSpace.const Z := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.contractionEnd, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, pathSpace.const, MonoidalClosed.uncurry_curry]
  have h : Δ[1] ◁ SSet.ι₁ ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMax) (snd _ _ ≫ fst _ _) =
      snd Δ[1] (pathSpace Z) ≫
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (pathSpace Z)) := by
    ext : 1
    · have h' : Δ[1] ◁ SSet.ι₁ ≫ lift (fst Δ[1] (pathSpace Z ⊗ Δ[1])) (snd _ _ ≫ snd _ _) =
          fst _ _ ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
        ext : 1 <;> simp [SSet.ι₁_snd]
      rw [Category.assoc, lift_fst, reassoc_of% h', lift_id_const_one_intervalMax,
        Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
    · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, SSet.ι₁_fst, Category.comp_id,
        Category.assoc, lift_snd, Category.comp_id]
  rw [reassoc_of% h, whiskerLeft_snd]
  rfl

open CartesianMonoidalCategory in
/-- The contracting homotopy towards the end keeps the end of a path fixed. -/
theorem pathSpace.contractionEnd_ev_one (Z : SSet.{u}) :
    pathSpace.contractionEnd Z ≫ pathSpace.ev Z 1 = fst _ _ ≫ pathSpace.ev Z 1 := by
  have h1 : pathSpace.contractionEnd Z ≫
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (pathSpace Z)) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (pathSpace Z ⊗ Δ[1])) ≫
        (Δ[1] ◁ pathSpace.contractionEnd Z) := by
    ext : 1 <;> simp [SSet.comp_const]
  have h2 : Δ[1] ◁ pathSpace.contractionEnd Z ≫ (ihom.ev Δ[1]).app Z =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMax) (snd _ _ ≫ fst _ _) ≫
        (ihom.ev Δ[1]).app Z := by
    rw [pathSpace.contractionEnd, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  have h3 : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (pathSpace Z ⊗ Δ[1])) ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMax) (snd _ _ ≫ fst _ _) =
      fst (pathSpace Z) Δ[1] ≫
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (pathSpace Z)) := by
    ext : 1
    · have h' : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
          (𝟙 (pathSpace Z ⊗ Δ[1])) ≫ lift (fst Δ[1] (pathSpace Z ⊗ Δ[1])) (snd _ _ ≫ snd _ _) =
          snd _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
        ext : 1 <;> simp [SSet.comp_const]
      rw [Category.assoc, lift_fst, reassoc_of% h', lift_const_one_id_intervalMax,
        Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
    · rw [Category.assoc, lift_snd, lift_snd_assoc, Category.id_comp, Category.assoc, lift_snd,
        Category.comp_id]
  unfold pathSpace.ev
  rw [reassoc_of% h1, h2, reassoc_of% h3]

variable {X Y Z : SSet.{u}}

open CartesianMonoidalCategory in
/-- The deformation of the mapping path space of `f : X ⟶ Z` onto `X`: at time `t` it sends a
triple `(x, z, p)` with `p` a path from `f x` to `z` to the triple of `x`, the point `p t` and
the path `s ↦ p (min s t)`. -/
noncomputable def hoPullback.deformation (f : X ⟶ Z) :
    hoPullback f (𝟙 Z) ⊗ Δ[1] ⟶ hoPullback f (𝟙 Z) :=
  hoPullback.mk (CartesianMonoidalCategory.fst _ _ ≫ hoPullback.fst f (𝟙 Z))
    ((hoPullback.path f (𝟙 Z) ▷ Δ[1]) ≫ pathSpace.contraction Z ≫ pathSpace.ev Z 1)
    ((hoPullback.path f (𝟙 Z) ▷ Δ[1]) ≫ pathSpace.contraction Z)
    (by
      rw [Category.assoc, Category.assoc, pathSpace.contraction_ev_zero, whiskerRight_fst_assoc,
        hoPullback.condition₀])
    (by rw [Category.comp_id, Category.assoc])

open CartesianMonoidalCategory in
/-- At time `1` the deformation of the mapping path space is the identity. -/
theorem hoPullback.ι₁_deformation (f : X ⟶ Z) :
    SSet.ι₁ ≫ hoPullback.deformation f = 𝟙 _ := by
  have h : (SSet.ι₁ : hoPullback f (𝟙 Z) ⟶ _) ≫ (hoPullback.path f (𝟙 Z) ▷ Δ[1]) =
      hoPullback.path f (𝟙 Z) ≫ SSet.ι₁ := by
    ext : 1 <;> simp
  apply hoPullback.hom_ext
  · rw [hoPullback.deformation, Category.assoc, hoPullback.mk_fst, SSet.ι₁_fst_assoc,
      Category.id_comp]
  · rw [hoPullback.deformation, Category.assoc, hoPullback.mk_snd, reassoc_of% h,
      reassoc_of% (pathSpace.ι₁_contraction Z), Category.id_comp, ← hoPullback.condition₁,
      Category.comp_id]
  · rw [hoPullback.deformation, Category.assoc, hoPullback.mk_path, reassoc_of% h,
      pathSpace.ι₁_contraction, Category.comp_id, Category.id_comp]

open CartesianMonoidalCategory in
/-- At time `0` the deformation of the mapping path space is the projection to `X` followed by
the inclusion of `X` by constant paths. -/
theorem hoPullback.ι₀_deformation (f : X ⟶ Z) :
    SSet.ι₀ ≫ hoPullback.deformation f =
      hoPullback.fst f (𝟙 Z) ≫
        hoPullback.lift (a := 𝟙 X) (b := f) (f := f) (g := 𝟙 Z) (by simp) := by
  have h : (SSet.ι₀ : hoPullback f (𝟙 Z) ⟶ _) ≫ (hoPullback.path f (𝟙 Z) ▷ Δ[1]) =
      hoPullback.path f (𝟙 Z) ≫ SSet.ι₀ := by
    ext : 1 <;> simp
  apply hoPullback.hom_ext
  · rw [hoPullback.deformation, Category.assoc, hoPullback.mk_fst, SSet.ι₀_fst_assoc,
      Category.assoc, hoPullback.lift_fst, Category.comp_id]
  · rw [hoPullback.deformation, Category.assoc, hoPullback.mk_snd, reassoc_of% h,
      reassoc_of% (pathSpace.ι₀_contraction Z), pathSpace.const_ev, Category.comp_id,
      ← hoPullback.condition₀, Category.assoc, hoPullback.lift_snd]
  · rw [hoPullback.deformation, Category.assoc, hoPullback.mk_path, reassoc_of% h,
      pathSpace.ι₀_contraction, ← hoPullback.condition₀_assoc, Category.assoc,
      hoPullback.lift_path, Category.id_comp]

/-- The inclusion of `X` into the mapping path space of `f : X ⟶ Z`, by constant paths, is a
weak homotopy equivalence: the projection back to `X` is a homotopy inverse. -/
theorem isWeakEquivalence_hoPullback_lift_id (f : X ⟶ Z) :
    IsWeakEquivalence (hoPullback.lift (a := 𝟙 X) (b := f) (f := f) (g := 𝟙 Z) (by simp)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (hoPullback.fst f (𝟙 Z)) ?_ ?_
  · rw [hoPullback.lift_fst]
  · refine HomotopyClass.mk_eq_of_homotopy
      { h := hoPullback.deformation f
        h₀ := hoPullback.ι₀_deformation f
        h₁ := hoPullback.ι₁_deformation f
        rel := ?_ }
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

open CartesianMonoidalCategory in
/-- The deformation of the mapping path space of `g : Y ⟶ Z`, with the paths ending on `Y`,
onto `Y`: at time `t` it sends a triple `(z, y, p)` with `p` a path from `z` to `g y` to the
triple of the point `p t`, the point `y` and the path `s ↦ p (max s t)`. -/
noncomputable def hoPullback.deformationEnd (g : Y ⟶ Z) :
    hoPullback (𝟙 Z) g ⊗ Δ[1] ⟶ hoPullback (𝟙 Z) g :=
  hoPullback.mk ((hoPullback.path (𝟙 Z) g ▷ Δ[1]) ≫ pathSpace.contractionEnd Z ≫ pathSpace.ev Z 0)
    (CartesianMonoidalCategory.fst _ _ ≫ hoPullback.snd (𝟙 Z) g)
    ((hoPullback.path (𝟙 Z) g ▷ Δ[1]) ≫ pathSpace.contractionEnd Z)
    (by rw [Category.comp_id, Category.assoc])
    (by
      rw [Category.assoc, Category.assoc, pathSpace.contractionEnd_ev_one, whiskerRight_fst_assoc,
        hoPullback.condition₁])

open CartesianMonoidalCategory in
/-- At time `0` the deformation onto `Y` is the identity. -/
theorem hoPullback.ι₀_deformationEnd (g : Y ⟶ Z) :
    SSet.ι₀ ≫ hoPullback.deformationEnd g = 𝟙 _ := by
  have h : (SSet.ι₀ : hoPullback (𝟙 Z) g ⟶ _) ≫ (hoPullback.path (𝟙 Z) g ▷ Δ[1]) =
      hoPullback.path (𝟙 Z) g ≫ SSet.ι₀ := by
    ext : 1 <;> simp
  apply hoPullback.hom_ext
  · rw [hoPullback.deformationEnd, Category.assoc, hoPullback.mk_fst, reassoc_of% h,
      reassoc_of% (pathSpace.ι₀_contractionEnd Z), Category.id_comp, ← hoPullback.condition₀,
      Category.comp_id]
  · rw [hoPullback.deformationEnd, Category.assoc, hoPullback.mk_snd, SSet.ι₀_fst_assoc,
      Category.id_comp]
  · rw [hoPullback.deformationEnd, Category.assoc, hoPullback.mk_path, reassoc_of% h,
      pathSpace.ι₀_contractionEnd, Category.comp_id, Category.id_comp]

open CartesianMonoidalCategory in
/-- At time `1` the deformation onto `Y` is the projection to `Y` followed by the inclusion of
`Y` by constant paths. -/
theorem hoPullback.ι₁_deformationEnd (g : Y ⟶ Z) :
    SSet.ι₁ ≫ hoPullback.deformationEnd g =
      hoPullback.snd (𝟙 Z) g ≫
        hoPullback.lift (a := g) (b := 𝟙 Y) (f := 𝟙 Z) (g := g) (by simp) := by
  have h : (SSet.ι₁ : hoPullback (𝟙 Z) g ⟶ _) ≫ (hoPullback.path (𝟙 Z) g ▷ Δ[1]) =
      hoPullback.path (𝟙 Z) g ≫ SSet.ι₁ := by
    ext : 1 <;> simp
  apply hoPullback.hom_ext
  · rw [hoPullback.deformationEnd, Category.assoc, hoPullback.mk_fst, reassoc_of% h,
      reassoc_of% (pathSpace.ι₁_contractionEnd Z), pathSpace.const_ev, Category.comp_id,
      ← hoPullback.condition₁, Category.assoc, hoPullback.lift_fst]
  · rw [hoPullback.deformationEnd, Category.assoc, hoPullback.mk_snd, SSet.ι₁_fst_assoc,
      Category.assoc, hoPullback.lift_snd, Category.comp_id]
  · rw [hoPullback.deformationEnd, Category.assoc, hoPullback.mk_path, reassoc_of% h,
      pathSpace.ι₁_contractionEnd, ← hoPullback.condition₁_assoc, Category.assoc,
      hoPullback.lift_path, Category.id_comp]

/-- The inclusion of `Y` into the mapping path space of `g : Y ⟶ Z` with the paths ending on
`Y`, by constant paths, is a weak homotopy equivalence: the projection back to `Y` is a homotopy
inverse. -/
theorem isWeakEquivalence_hoPullback_lift_id_left (g : Y ⟶ Z) :
    IsWeakEquivalence (hoPullback.lift (a := g) (b := 𝟙 Y) (f := 𝟙 Z) (g := g) (by simp)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (hoPullback.snd (𝟙 Z) g) ?_ ?_
  · rw [hoPullback.lift_snd]
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := hoPullback.deformationEnd g
        h₀ := hoPullback.ι₀_deformationEnd g
        h₁ := hoPullback.ι₁_deformationEnd g
        rel := ?_ }).symm
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-! ### A simplicial set that is not a Kan complex -/

/-- In a Kan complex every edge can be reversed: for an edge `e`, given as a map `Δ[1] ⟶ X`,
there is an edge from the target of `e` to its source. -/
theorem exists_reverse_edge (X : SSet.{u}) [SSet.KanComplex X] (e : Δ[1] ⟶ X) :
    ∃ e' : Δ[1] ⟶ X, SSet.stdSimplex.δ 1 ≫ e' = SSet.stdSimplex.δ 0 ≫ e ∧
      SSet.stdSimplex.δ 0 ≫ e' = SSet.stdSimplex.δ 1 ≫ e := by
  let c : Δ[1] ⟶ X := SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 1 ≫ e
  let f : ∀ (j : Fin 3) (_ : j ≠ 0), Δ[1] ⟶ X := fun j _ => if j = 1 then c else e
  have h10 : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ SSet.stdSimplex.σ 0 = 𝟙 _ :=
    SSet.stdSimplex.{u}.δ_comp_σ_succ (n := 0) (i := 0)
  have h00 : SSet.stdSimplex.{u}.δ (0 : Fin 2) ≫ SSet.stdSimplex.σ 0 = 𝟙 _ :=
    SSet.stdSimplex.{u}.δ_comp_σ_self (n := 0) (i := 0)
  have hf : SSet.horn.IsCompatible f := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    change SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 1 ≫ e =
      SSet.stdSimplex.δ 1 ≫ e
    rw [reassoc_of% h10]
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  have h1 : SSet.stdSimplex.δ 1 ≫ φ = c := hφ 1 (by decide)
  have h2 : SSet.stdSimplex.δ 2 ≫ φ = e := hφ 2 (by decide)
  refine ⟨SSet.stdSimplex.δ 0 ≫ φ, ?_, ?_⟩
  · rw [← h2]
    have := SSet.stdSimplex.{u}.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)
    exact ((reassoc_of% this) φ).symm
  · have := SSet.stdSimplex.{u}.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide)
    have h3 : SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 0 ≫ φ =
        SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 1 ≫ φ := ((reassoc_of% this) φ).symm
    rw [h3, h1]
    change SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 1 ≫ e = _
    rw [reassoc_of% h00]

/-- The simplicial interval `Δ[1]` is not a Kan complex: its edge from `0` to `1` cannot be
reversed. -/
theorem not_kanComplex_stdSimplex_one : ¬ SSet.KanComplex (Δ[1] : SSet.{u}) := by
  intro h
  obtain ⟨e', h1, h0⟩ := exists_reverse_edge (Δ[1] : SSet.{u}) (𝟙 _)
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.{u}.map_surjective e'
  rw [Category.comp_id] at h1 h0
  have h1' : SimplexCategory.δ 1 ≫ g = SimplexCategory.δ 0 :=
    SSet.stdSimplex.{u}.map_injective ((SSet.stdSimplex.{u}.map_comp _ _).trans h1)
  have h0' : SimplexCategory.δ 0 ≫ g = SimplexCategory.δ 1 :=
    SSet.stdSimplex.{u}.map_injective ((SSet.stdSimplex.{u}.map_comp _ _).trans h0)
  have a := congrArg (fun t : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => t.toOrderHom 0) h1'
  have b := congrArg (fun t : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => t.toOrderHom 0) h0'
  have m := g.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  have a' : g.toOrderHom 0 = 1 := a
  have b' : g.toOrderHom 1 = 0 := b
  rw [a', b'] at m
  exact absurd m (by decide)

end HigherCat
