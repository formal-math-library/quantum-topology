import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Invertible arrows and paths of objects

In a simplicial space `X` whose levels are Kan complexes, the sets of classes of arrows depend
on the objects only up to paths: paths of objects from `x` to `x'` and from `y` to `y'` give a
bijection `mapSpace.pathEquiv` between the classes of arrows from `x` to `y` and from `x'` to
`y'`. This file shows that these bijections are compatible with composition of classes
(`isComposite_pathEquiv_iff`), carry identity classes to identity classes
(`mapSpace.pathEquiv_mk_idPoint`), and carry the class of an arrow `a`, with constant paths, to
the class of `a` with the two given paths (`mapSpace.pathEquiv_mk_ofEdge`).

Consequently an arrow `a` is invertible exactly when its class with any two paths, from its
source to `x` and from its target to `y`, has a right inverse and a left inverse among the
classes of arrows from `y` to `x` (`isInvertible_iff_pathPoint`).

The general fact behind the third statement is `hoPullback.pathEquiv_mk_lift_eq_mk`: for a map
`f` of Kan complexes, a vertex `a` and a path `γ` starting at `f a`, the point `a` with the
constant path and the point `a` with the path `γ` are joined, in the homotopy fibre product of
`f` and `γ`, by the family of initial segments of `γ`, built from the minimum map of the
interval.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section Min

variable {Z : SSet.{u}}

/-- The minimum with the end point `1` on the left is the identity. -/
theorem lift_const_one_id_intervalMin :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ intervalMin =
      𝟙 _ := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((min (1 : Fin 2) (x i) : Fin 2) : ℕ) = ((x i : Fin 2) : ℕ)
  have h : x i ≤ (1 : Fin 2) := (x i).le_last
  exact congrArg Fin.val (min_eq_right h)

/-- The family of paths `t ↦ (s ↦ ρ (min s t))` starts, at `t = 0`, at the constant path at the
starting point of `ρ`. -/
theorem pathSpace.vertex_zero_comp_curry_intervalMin (ρ : Δ[1] ⟶ Z) :
    intervalVertex 0 ≫ MonoidalClosed.curry (intervalMin ≫ ρ) =
      (intervalVertex 0 ≫ ρ) ≫ pathSpace.const Z := by
  rw [← MonoidalClosed.curry_natural_left, pathSpace.const, ← MonoidalClosed.curry_natural_left,
    whiskerLeft_intervalVertex, Category.assoc, reassoc_of% lift_id_const_zero_intervalMin,
    whiskerLeft_snd, ← Category.assoc, SSet.comp_const, ← Category.assoc (snd _ _),
    SSet.comp_const]

/-- The family of paths `t ↦ (s ↦ ρ (min s t))` ends, at `t = 1`, at the path along `ρ`. -/
theorem pathSpace.vertex_one_comp_curry_intervalMin (ρ : Δ[1] ⟶ Z) :
    intervalVertex 1 ≫ MonoidalClosed.curry (intervalMin ≫ ρ) = pathSpace.ofHom ρ := by
  rw [← MonoidalClosed.curry_natural_left, pathSpace.ofHom, whiskerLeft_intervalVertex,
    Category.assoc, reassoc_of% lift_id_const_one_intervalMin]

end Min

section PathEquiv

variable {X Z : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Z]

/-- Let `f : X ⟶ Z` be a map of Kan complexes, `a` a vertex of `X` and `γ` a path in `Z` that
starts at `f a`. The vertex `a` with the constant path is a point of the homotopy fibre of `f`
over the start of `γ`, the vertex `a` with the path `γ` is a point of the homotopy fibre over
the end of `γ`, and the path components of these two points correspond along `γ`: they are
joined, in the homotopy fibre product of `f` and `γ`, by the family of the initial segments
of `γ`. -/
theorem hoPullback.pathEquiv_mk_lift_eq_mk (f : X ⟶ Z) (a : X _⦋0⦌) (γ : Δ[1] ⟶ Z)
    {g₀ g₁ : Δ[0] ⟶ Z} (h₀ : g₀ ≫ 𝟙 Z = intervalVertex 0 ≫ γ)
    (h₁ : g₁ ≫ 𝟙 Z = intervalVertex 1 ≫ γ)
    (w₀ : (SSet.const a : Δ[0] ⟶ X) ≫ f = 𝟙 _ ≫ g₀)
    (c₀ : (SSet.const a : Δ[0] ⟶ X) ≫ f = pathSpace.ofHom γ ≫ pathSpace.ev Z 0)
    (c₁ : 𝟙 Δ[0] ≫ g₁ = pathSpace.ofHom γ ≫ pathSpace.ev Z 1) :
    hoPullback.pathEquiv f γ h₀ h₁ (SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift w₀))) =
      SSet.π₀.mk (SSet.yonedaEquiv
        (hoPullback.mk (SSet.const a) (𝟙 Δ[0]) (pathSpace.ofHom γ) c₀ c₁)) := by
  have hγ₀ : (SSet.const a : Δ[0] ⟶ X) ≫ f = intervalVertex 0 ≫ γ := by
    rw [w₀, Category.id_comp, ← h₀, Category.comp_id]
  have cE₀ : (SSet.const a : Δ[1] ⟶ X) ≫ f =
      MonoidalClosed.curry (intervalMin ≫ γ) ≫ pathSpace.ev Z 0 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_zero_id_intervalMin,
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) a, Category.assoc, hγ₀,
      ← Category.assoc, SSet.comp_const]
  have cE₁ : 𝟙 Δ[1] ≫ γ = MonoidalClosed.curry (intervalMin ≫ γ) ≫ pathSpace.ev Z 1 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_one_id_intervalMin, Category.id_comp]
  have e₀ : intervalVertex 0 ≫ hoPullback.mk (f := f) (g := γ) (SSet.const a) (𝟙 Δ[1])
        (MonoidalClosed.curry (intervalMin ≫ γ)) cE₀ cE₁ =
      hoPullback.lift w₀ ≫ hoPullback.map (f := f) (g := g₀) (f' := f) (g' := γ) (𝟙 X)
        (intervalVertex 0) (𝟙 Z) (by simp) h₀ := by
    rw [hoPullback.lift_eq_mk, hoPullback.mk_map]
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
    · rw [SSet.comp_const, Category.comp_id]
    · rw [Category.comp_id, Category.id_comp]
    · rw [pathSpace.vertex_zero_comp_curry_intervalMin, (ihom (Δ[1] : SSet.{u})).map_id,
        Category.comp_id, ← hγ₀, Category.assoc]
  have e₁ : intervalVertex 1 ≫ hoPullback.mk (f := f) (g := γ) (SSet.const a) (𝟙 Δ[1])
        (MonoidalClosed.curry (intervalMin ≫ γ)) cE₀ cE₁ =
      hoPullback.mk (SSet.const a) (𝟙 Δ[0]) (pathSpace.ofHom γ) c₀ c₁ ≫
        hoPullback.map (f := f) (g := g₁) (f' := f) (g' := γ) (𝟙 X)
          (intervalVertex 1) (𝟙 Z) (by simp) h₁ := by
    rw [hoPullback.mk_map]
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
    · rw [SSet.comp_const, Category.comp_id]
    · rw [Category.comp_id, Category.id_comp]
    · rw [pathSpace.vertex_one_comp_curry_intervalMin, (ihom (Δ[1] : SSet.{u})).map_id,
        Category.comp_id]
  rw [hoPullback.pathEquiv_eq_iff, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
    ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← e₀, ← e₁, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, ← SSet.mapπ₀_mk,
    ← SSet.mapπ₀_mk]
  exact congrArg _ (Subsingleton.elim _ _)

end PathEquiv

section Transport

variable (X : SimplicialObject SSet.{u}) [SSet.KanComplex (X _⦋1⦌)]
  [SSet.KanComplex (X _⦋0⦌ ⊗ X _⦋0⦌)]

/-- The bijection between the sets of classes of arrows from `x` to `y` and from `x'` to `y'`
given by a path `p` of objects from `x` to `x'` and a path `q` from `y` to `y'`. -/
noncomputable def mapSpace.pathEquiv (p q : Δ[1] ⟶ X _⦋0⦌) {x y x' y' : (X _⦋0⦌) _⦋0⦌}
    (hp₀ : intervalVertex 0 ≫ p = SSet.const x) (hp₁ : intervalVertex 1 ≫ p = SSet.const x')
    (hq₀ : intervalVertex 0 ≫ q = SSet.const y) (hq₁ : intervalVertex 1 ≫ q = SSet.const y') :
    SSet.π₀ (mapSpace X x y) ≃ SSet.π₀ (mapSpace X x' y') :=
  hoPullback.pathEquiv _ (lift p q) (by rw [Category.comp_id, comp_lift, hp₀, hq₀])
    (by rw [Category.comp_id, comp_lift, hp₁, hq₁])

/-- Along paths from the source of an arrow `a` to `x` and from its target to `y`, the class of
`a` with constant paths corresponds to the class of `a` with these two paths. -/
theorem mapSpace.pathEquiv_mk_ofEdge {x y : (X _⦋0⦌) _⦋0⦌} (a : (X _⦋1⦌) _⦋0⦌)
    (p q : Δ[1] ⟶ X _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y) :
    mapSpace.pathEquiv X p q hp₀ hp₁ hq₀ hq₁ (SSet.π₀.mk (mapSpace.ofEdge X a)) =
      SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint X a p q hp₀ hp₁ hq₀ hq₁)) :=
  hoPullback.pathEquiv_mk_lift_eq_mk _ a (lift p q) _ _ (mapSpace.ofEdge_comm X a) _ _

/-- Along a path of objects from `x` to `x'`, used at both ends, the class of the identity
arrow of `x` corresponds to the class of the identity arrow of `x'`. -/
theorem mapSpace.pathEquiv_mk_idPoint (p : Δ[1] ⟶ X _⦋0⦌) {x x' : (X _⦋0⦌) _⦋0⦌}
    (hp₀ : intervalVertex 0 ≫ p = SSet.const x) (hp₁ : intervalVertex 1 ≫ p = SSet.const x') :
    mapSpace.pathEquiv X p p hp₀ hp₁ hp₀ hp₁ (SSet.π₀.mk (mapSpace.idPoint X x)) =
      SSet.π₀.mk (mapSpace.idPoint X x') := by
  have e : lift p p = (p ≫ X.σ 0) ≫ lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    rw [comp_lift, Category.assoc, Category.assoc, σ_comp_map_const, σ_comp_map_const,
      Category.comp_id]
  have key : ∀ (γ : Δ[1] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌) (_ : γ = (p ≫ X.σ 0) ≫
      lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (h₀ : lift (SSet.const x) (SSet.const x) ≫ 𝟙 _ = intervalVertex 0 ≫ γ)
      (h₁ : lift (SSet.const x') (SSet.const x') ≫ 𝟙 _ = intervalVertex 1 ≫ γ),
      hoPullback.pathEquiv _ γ h₀ h₁ (SSet.π₀.mk (mapSpace.idPoint X x)) =
        SSet.π₀.mk (mapSpace.idPoint X x') := by
    rintro γ rfl h₀ h₁
    exact hoPullback.pathEquiv_mk_lift _ (p ≫ X.σ 0)
      (by rw [← Category.assoc, hp₀, SSet.const_comp])
      (by rw [← Category.assoc, hp₁, SSet.const_comp]) h₀ h₁
      (mapSpace.idPoint_comm X x) (mapSpace.idPoint_comm X x')
  exact key _ e _ _

variable [SSet.KanComplex (X _⦋2⦌)] [SSet.KanComplex (X _⦋0⦌ ⊗ (X _⦋0⦌ ⊗ X _⦋0⦌))]

/-- Composition of classes of arrows is compatible with the change of objects along three
paths. -/
theorem isComposite_pathEquiv_iff (px py pz : Δ[1] ⟶ X _⦋0⦌) {x y z x' y' z' : (X _⦋0⦌) _⦋0⦌}
    (hx : intervalVertex 0 ≫ px = SSet.const x) (hx' : intervalVertex 1 ≫ px = SSet.const x')
    (hy : intervalVertex 0 ≫ py = SSet.const y) (hy' : intervalVertex 1 ≫ py = SSet.const y')
    (hz : intervalVertex 0 ≫ pz = SSet.const z) (hz' : intervalVertex 1 ≫ pz = SSet.const z')
    (u₁ : SSet.π₀ (mapSpace X x y)) (u₂ : SSet.π₀ (mapSpace X y z))
    (u₃ : SSet.π₀ (mapSpace X x z)) :
    IsComposite X u₁ u₂ u₃ ↔ IsComposite X (mapSpace.pathEquiv X px py hx hx' hy hy' u₁)
      (mapSpace.pathEquiv X py pz hy hy' hz hz' u₂)
      (mapSpace.pathEquiv X px pz hx hx' hz hz' u₃) :=
  hoPullback.exists_mk_app_map_eq_iff_pathEquiv _ (lift px (lift py pz))
    (g₀ := lift (SSet.const x) (lift (SSet.const y) (SSet.const z)))
    (g₁ := lift (SSet.const x') (lift (SSet.const y') (SSet.const z')))
    (by simp [hx, hy, hz]) (by simp [hx', hy', hz'])
    _ _ _ _ (X.δ 2) (lift (fst _ _) (snd _ _ ≫ fst _ _)) _ (by simp)
    (compSpace.first_comm X x y z) (compSpace.first_comm X x' y' z')
    _ _ _ _ (X.δ 0) (snd _ _) _ (by simp)
    (compSpace.second_comm X x y z) (compSpace.second_comm X x' y' z')
    _ _ _ _ (X.δ 1) (lift (fst _ _) (snd _ _ ≫ snd _ _)) _ (by simp)
    (compSpace.composite_comm X x y z) (compSpace.composite_comm X x' y' z') u₁ u₂ u₃

end Transport

section Invertible

variable (X : SimplicialObject SSet.{u})

/-- In a simplicial space whose levels are Kan complexes, let `a` be an arrow, `p` a path of
objects from its source to `x` and `q` a path from its target to `y`. Then `a` is invertible
exactly when the class of `a` with these two paths, a class of arrows from `x` to `y`, has a
right inverse and a left inverse for the composition of classes. -/
theorem isInvertible_iff_pathPoint (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    {x y : (X _⦋0⦌) _⦋0⦌} (a : (X _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ X _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y) :
    IsInvertible X a ↔
      (∃ g : SSet.π₀ (mapSpace X y x),
        IsComposite X (SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint X a p q hp₀ hp₁ hq₀ hq₁)))
          g (SSet.π₀.mk (mapSpace.idPoint X x))) ∧
      ∃ h : SSet.π₀ (mapSpace X y x),
        IsComposite X h (SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint X a p q hp₀ hp₁ hq₀ hq₁)))
          (SSet.π₀.mk (mapSpace.idPoint X y)) := by
  have := hX 0
  have := hX 1
  have := hX 2
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌ ⊗ X _⦋0⦌)
  unfold IsInvertible
  refine and_congr ?_ ?_
  · refine Equiv.exists_congr (mapSpace.pathEquiv X q p hq₀ hq₁ hp₀ hp₁) (fun g => ?_)
    have h := isComposite_pathEquiv_iff X p q p hp₀ hp₁ hq₀ hq₁ hp₀ hp₁
      (SSet.π₀.mk (mapSpace.ofEdge X a)) g (SSet.π₀.mk (mapSpace.idPoint X (edgeSource X a)))
    rwa [mapSpace.pathEquiv_mk_ofEdge, mapSpace.pathEquiv_mk_idPoint] at h
  · refine Equiv.exists_congr (mapSpace.pathEquiv X q p hq₀ hq₁ hp₀ hp₁) (fun g => ?_)
    have h := isComposite_pathEquiv_iff X q p q hq₀ hq₁ hp₀ hp₁ hq₀ hq₁
      g (SSet.π₀.mk (mapSpace.ofEdge X a)) (SSet.π₀.mk (mapSpace.idPoint X (edgeTarget X a)))
    rwa [mapSpace.pathEquiv_mk_ofEdge, mapSpace.pathEquiv_mk_idPoint] at h

end Invertible

end HigherCat
