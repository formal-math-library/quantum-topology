import Canon.Lemmas.LanglandsStatement.RankOne.PoincareDerivedPart.LineCocycle
import Canon.Lemmas.RingTheory.UnitCocycle.Gluing

/-!
# The cocycle comparing two functorial lines

Two functorial lines on a diagram of algebras that are isomorphic index by index differ along
every arrow by a unit; these units form a cocycle, and if it is a coboundary the isomorphisms can
be rescaled to commute with the maps.

## Main definitions

* `RankOne.SemilinearLines.IsFunctorial`: the maps compose on the nose.
* `RankOne.SemilinearLines.comparison`: the unit of an arrow.

## Main results

* `RankOne.SemilinearLines.comparison_isCocycle`.
* `RankOne.SemilinearLines.exists_natural_of_isCoboundaryOn`.
-/

universe w v u

open CategoryTheory UnitCocycle

noncomputable section

namespace RankOne.SemilinearLines

attribute [local instance] SemilinearLines.invertible

variable {k : Type u} [CommRing k] {I : Type w} [Category.{v} I] {B : I ⥤ CommAlgCat.{u} k}
  (L L' : SemilinearLines B)

/-- The maps of the lines compose on the nose. -/
def IsFunctorial : Prop :=
  ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z) (m : L.line x), L.map (f ≫ g) m = L.map g (L.map f m)

theorem exists_comparison (φ : ∀ x, L.line x ≃ₗ[B.obj x] L'.line x) {x y : I} (f : x ⟶ y) :
    ∃ u : (B.obj y)ˣ, ∀ m, L'.map f (φ x m) = (u : B.obj y) • φ y (L.map f m) := by
  let σ := (B.map f).hom.toRingHom
  let g₁ : L.line x →ₛₗ[σ] L'.line y :=
    { toFun := fun m => φ y (L.map f m)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun a m => by rw [LinearMap.map_smulₛₗ, map_smul] }
  let g₂ : L.line x →ₛₗ[σ] L'.line y :=
    { toFun := fun m => L'.map f (φ x m)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun a m => by rw [map_smul, LinearMap.map_smulₛₗ] }
  refine Module.Invertible.exists_unit_smul_eq (f := g₁) (g := g₂) ?_ ?_
  · refine eq_top_iff.2 fun n _ => ?_
    have hn : (φ y).symm n ∈ Submodule.span (B.obj y) (Set.range (L.map f)) :=
      L.span_map f ▸ Submodule.mem_top
    have h := Submodule.mem_map_of_mem (f := (φ y).toLinearMap) hn
    rw [Submodule.map_span, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨m, rfl⟩
  · refine eq_top_iff.2 ((L'.span_map f).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨n, rfl⟩
    exact ⟨(φ x).symm n, congrArg (L'.map f) ((φ x).apply_symm_apply n)⟩

variable (φ : ∀ x, L.line x ≃ₗ[B.obj x] L'.line x)

/-- The unit by which the isomorphisms fail to commute with the maps of an arrow. -/
def comparison ⦃x y : I⦄ (f : x ⟶ y) : (B.obj y)ˣ :=
  (exists_comparison L L' φ f).choose

theorem map_comparison {x y : I} (f : x ⟶ y) (m : L.line x) :
    L'.map f (φ x m) = (comparison L L' φ f : B.obj y) • φ y (L.map f m) :=
  (exists_comparison L L' φ f).choose_spec m

/-- The comparison is determined by the maps. -/
theorem comparison_eq {x y : I} (f : x ⟶ y) {u : (B.obj y)ˣ}
    (h : ∀ m, L'.map f (φ x m) = (u : B.obj y) • φ y (L.map f m)) :
    comparison L L' φ f = u := by
  refine Units.ext (Module.Invertible.eq_of_smul_eq (L.span_map f) fun m => (φ y).injective ?_)
  rw [map_smul, map_smul, ← map_comparison, ← h]

/-- **The comparison is a cocycle.** -/
theorem comparison_isCocycle (hL : L.IsFunctorial) (hL' : L'.IsFunctorial) :
    IsCocycle B (comparison L L' φ) := by
  intro x y z f g
  refine comparison_eq L L' φ (f ≫ g) fun m => ?_
  rw [hL', map_comparison L L' φ f, LinearMap.map_smulₛₗ, map_comparison L L' φ g,
    ← hL f g m, smul_smul]
  rfl

/-- **If the comparison is a coboundary the lines are naturally isomorphic.** -/
theorem exists_natural_of_isCoboundaryOn {P : I → Prop}
    (h : IsCoboundaryOn B P (comparison L L' φ)) :
    ∃ ψ : ∀ x, L.line x ≃ₗ[B.obj x] L'.line x, ∀ ⦃x y : I⦄ (f : x ⟶ y), P x → P y → ∀ m,
      ψ y (L.map f m) = L'.map f (ψ x m) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun x => (φ x).trans (LinearEquiv.smulOfUnit (u x)), fun x y f hx hy m => ?_⟩
  change u y • φ y (L.map f m) = L'.map f (u x • φ x m)
  rw [Units.smul_def, Units.smul_def, LinearMap.map_smulₛₗ, map_comparison L L' φ f, smul_smul,
    hu f hx hy]
  congr 1
  exact congrArg Units.val (mul_inv_cancel_left (push B f (u x)) (u y)).symm

end RankOne.SemilinearLines

end
