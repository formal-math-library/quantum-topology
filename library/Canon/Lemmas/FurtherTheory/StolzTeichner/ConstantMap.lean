import Canon.Lemmas.FurtherTheory.StolzTeichner.EmptyCollar
import Canon.Lemmas.FurtherTheory.StolzTeichner.GermOver

/-!
# Constant maps to a manifold

## Main definitions

* `FurtherTheory.CSManifold.SmoothMap.const S I x`: the constant map to the point `x` of a manifold.

## Main results

* `FurtherTheory.CSManifold.Germ.isOver_const`: germs are compatible with constant maps.
* A supermanifold without points has one smooth map to every manifold.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {M N : CSManifold.{u}}

/-- The constant map to a point of a manifold. -/
def SmoothMap.const (S : CSManifold.{u}) (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [IsManifold I ∞ X] (x : X) : S.SmoothMap I X where
  pullback := (Algebra.ofId ℝ (S.functions ⊤)).comp
    { ContMDiffMap.evalRingHom x with commutes' := fun _ => rfl }
  parity_pullback _ := (S.functions ⊤).parity.commutes _

theorem SmoothMap.const_comp (f : Hom M N) (x : X) :
    (SmoothMap.const N I x).comp f = .const M I x :=
  SmoothMap.ext (AlgHom.ext fun a => (f.onGlobal.toAlgHom.restrictScalars ℝ).commutes (a x))

/-- Germs are compatible with constant maps. -/
theorem Germ.isOver_const {A : Set M.space} {B : Set N.space} (φ : Germ A B) (x : X) :
    φ.IsOver (.const M I x) (.const N I x) := by
  obtain ⟨ψ, rfl⟩ := Quot.exists_rep φ
  exact ⟨ψ, rfl, (SmoothMap.const_comp _ x).trans (SmoothMap.const_comp _ x).symm⟩

/-- There is one smooth map from a supermanifold without points to a manifold. -/
instance [IsEmpty M.space] : Unique (M.SmoothMap I X) where
  default :=
    { pullback :=
        { toFun := fun _ => 0
          map_one' := Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_zero' := rfl
          map_add' := fun _ _ => Subsingleton.elim _ _
          commutes' := fun _ => Subsingleton.elim _ _ }
      parity_pullback := fun _ => Subsingleton.elim _ _ }
  uniq _ := SmoothMap.ext (AlgHom.ext fun _ => Subsingleton.elim _ _)

/-- A germ along the empty set is compatible with all maps to a manifold. -/
theorem Germ.isOver_of_isEmpty {A : Set M.space} {B : Set N.space} [IsEmpty A] (φ : Germ A B)
    (v' : M.SmoothMap I X) (v : N.SmoothMap I X) : φ.IsOver v' v := by
  obtain rfl := Subsingleton.elim default φ
  exact ⟨_, rfl, Subsingleton.elim _ _⟩

end FurtherTheory.CSManifold

end
