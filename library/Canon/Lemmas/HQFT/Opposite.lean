/-
The homotopy quantum field theory with all orientations reversed.
-/
import Canon.Lemmas.Supplements.StateSumTheory.OppositeOrientation

/-!
# The theory with all orientations reversed

A homotopy quantum field theory gives another one, whose module and operators are those of the
manifolds and cobordisms with the opposite orientation.

## Main definitions

* `HQFT.opposite`: the theory with all orientations reversed.
-/

universe u v w

noncomputable section

namespace HQFT

open scoped Manifold
open Supplements.StateSumTheory (opposite)

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- A map that preserves two orientations preserves the opposite ones. -/
theorem ManifoldOrientation.IsPreserving.reverse {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I 1 N] {o : ManifoldOrientation I M}
    {o' : ManifoldOrientation I N} {f : M → N} (h : o.IsPreserving o' f) :
    o.reverse.IsPreserving o'.reverse f := fun m => by
  simpa only [ManifoldOrientation.reverse, neg_mul_neg] using h m

/-- The X-manifold with the opposite orientation. -/
def XManifold.opposite (M : XManifold.{u} X x n) : XManifold.{u} X x n :=
  { M with orientation := M.orientation.reverse }

/-- An X-homeomorphism of the X-manifolds with the opposite orientations. -/
def XManifold.XHomeomorph.opposite {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) :
    M.opposite.XHomeomorph N.opposite :=
  { f with isPreserving := f.isPreserving.reverse }

/-- An X-homeomorphism of the X-cobordisms with the opposite orientations. -/
def XCobordism.XHomeomorph.opposite {W W' : XCobordism.{u} X x n} (F : W.XHomeomorph W') :
    (opposite W).XHomeomorph (opposite W') :=
  { F with
    isPreserving := F.isPreserving.reverse
    base₀ := F.base₀.opposite
    base₁ := F.base₁.opposite }

/-- Gluing data of the X-cobordisms with the opposite orientations. -/
def XCobordism.Gluing.opposite {W₀ W₁ W : XCobordism.{u} X x n}
    {f : W₀.xBase₁.XHomeomorph W₁.xBase₀} (G : XCobordism.Gluing W₀ W₁ W f) :
    XCobordism.Gluing (opposite W₀) (opposite W₁) (opposite W) f.opposite :=
  { G with
    isPreserving₀ := G.isPreserving₀.reverse
    isPreserving₁ := G.isPreserving₁.reverse
    base₀ := G.base₀.opposite
    base₁ := G.base₁.opposite }

/-- Disjoint union data of the X-manifolds with the opposite orientations. -/
def XManifold.DisjointUnion.opposite {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) :
    M.opposite.DisjointUnion N.opposite L.opposite :=
  { D with
    isPreserving_i := D.isPreserving_i.reverse
    isPreserving_j := D.isPreserving_j.reverse }

/-- Disjoint union data of the X-cobordisms with the opposite orientations. -/
def XCobordism.DisjointUnion.opposite {W₁ W₂ W : XCobordism.{u} X x n}
    (D : W₁.DisjointUnion W₂ W) : (opposite W₁).DisjointUnion (opposite W₂) (opposite W) :=
  { D with
    isPreserving_i := D.isPreserving_i.reverse
    isPreserving_j := D.isPreserving_j.reverse
    base₀ := D.base₀.opposite
    base₁ := D.base₁.opposite }

/-- A cylinder over an X-manifold with the opposite orientation. -/
def XManifold.Cylinder.opposite {M : XManifold.{u} X x n} {W : XCobordism.{u} X x n}
    (C : M.Cylinder W) : M.opposite.Cylinder (Supplements.StateSumTheory.opposite W) :=
  { C with
    base₀ := C.base₀.opposite
    base₁ := C.base₁.opposite }

end HQFT

open HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [CommRing K]

/-- The theory with all orientations reversed: the modules and operators of the X-manifolds and
X-cobordisms with the opposite orientations. -/
def HQFT.opposite (H : HQFT.{u} X x n K) : HQFT.{u} X x n K where
  space M := H.space M.opposite
  act f := H.act f.opposite
  τ W := H.τ (Supplements.StateSumTheory.opposite W)
  projective _ := H.projective _
  finite _ := H.finite _
  act_comp f g h hfg := H.act_comp f.opposite g.opposite h.opposite hfg
  act_isotopic _ _ := fun ⟨F, hF, h₀, h₁, ht⟩ => H.act_isotopic _ _
    ⟨F, hF, h₀, h₁, fun t => (ht t).elim fun h hh => ⟨h.opposite, hh⟩⟩
  tensorIso D := H.tensorIso D.opposite
  tensorIso_natural D D' f g h hi hj :=
    H.tensorIso_natural D.opposite D'.opposite f.opposite g.opposite h.opposite hi hj
  tensorIso_swap D D' hi hj := H.tensorIso_swap D.opposite D'.opposite hi hj
  tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ :=
    H.tensorIso_assoc D₁.opposite D₂.opposite E₁.opposite E₂.opposite h₁ h₂ h₃
  unitIso M hM := H.unitIso M.opposite hM
  tensorIso_unit_right D hN e he := H.tensorIso_unit_right D.opposite hN e.opposite he
  tensorIso_unit_left D hM e he := H.tensorIso_unit_left D.opposite hM e.opposite he
  τ_natural F := H.τ_natural F.opposite
  τ_disjointUnion D := H.τ_disjointUnion D.opposite
  τ_gluing _ G := H.τ_gluing _ G.opposite
  τ_cylinder C := H.τ_cylinder C.opposite
  τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁ :=
    H.τ_homotopy (Supplements.StateSumTheory.opposite W) g h₀ h₁ hg e₀.opposite e₁.opposite he₀
      he₁

end
