import Canon.Lemmas.ComplementaryLemmas.PointDefects.Shells
import Canon.Lemmas.FurtherTheory.PointDefects.PointAlgebra

/-!
# The algebra of labels of points on a stratum

In a defect theory that is complete for points, the labels of the points on a stratum are the
invariant states on the boundary of the ball around a point of the stratum.  So they form an
algebra, the algebra of point insertions for the theory without points.

## Main definitions and results

* `FurtherTheory.IsPointLabelAlgebra Z B e`: the labels of points on a stratum as an algebra.
* `FurtherTheory.IsPointAlgebra.exists_equiv`: it is the algebra of point insertions.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  FurtherTheory.PointDefects
open scoped TensorProduct

noncomputable section

universe u v w

namespace FurtherTheory

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} (n + 1)} [IsEmpty (D.Label 0)] {P : Type u}

/-- The labels of the points that are surrounded by the decorated sphere `S`. -/
abbrev PointLabel (σ : P → PointSphere D) (S : PointSphere D) : Type u :=
  {u : P // Class.mk (σ u).1.complex = Class.mk S.1.complex}

variable {σ : P → PointSphere D} {S : PointSphere D}

/-- Every label of points with the sphere `S` is that of a ball on `S`. -/
theorem PointLabel.exists_isPointBall (u : PointLabel σ S) :
    ∃ C : DefectBordism (DefectObj.empty (withPoints σ)) ((addPoints σ).functor.obj S.1),
      IsPointBall C (D := withPoints σ) u.1 1 :=
  _root_.FurtherTheory.exists_isPointBall ((addPoints σ).functor.obj S.1) u.1 1
    ((class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 u.2.symm).mapLabel _)).trans
      (adjacency_withPoints_one (σ := σ) u.1).symm)

/-- The bordism `M` is the ball `B` with points of the labels `u` and `v` at two places of its
stratum: the balls around these points are glued into what remains of `B` when two smaller balls
of the same kind are removed. -/
def IsBallWithPoints (B : DefectBordism (DefectObj.empty D) S.1) (u v : PointLabel σ S)
    (M : DefectBordism (DefectObj.empty (withPoints σ)) ((addPoints σ).functor.obj S.1)) : Prop :=
  ∃ W, IsTwicePunctured B.toHom W ∧
    ∃ C C' : DefectBordism (DefectObj.empty (withPoints σ)) ((addPoints σ).functor.obj S.1),
      IsPointBall C (D := withPoints σ) u.1 1 ∧ IsPointBall C' (D := withPoints σ) v.1 1 ∧
        M.toHom = C.toHom ≫ fillWith (addPoints σ).functor C'.toHom ((addPoints σ).functor.map W)

variable {k : Type w} [Field k]

/-- The labels of the points on the stratum of the ball `B` form, by the bijection `e`, the algebra
`A`, for a theory `Z` that is complete for points: the vector space is that of the states of the
balls around the points, the unit has the state of `B` itself, and the product of two labels has
the state of `B` with points of these labels at two places of its stratum. -/
structure IsPointLabelAlgebra (Z : DefectObj (withPoints σ) ⥤ ModuleCat.{w} k) [Z.LaxMonoidal]
    (B : DefectBordism (DefectObj.empty D) S.1) {A : Type v} [Ring A] [Algebra k A]
    (e : A ≃ PointLabel σ S) : Prop where
  linear : ∃ f : A →ₗ[k] Z.obj ((addPoints σ).functor.obj S.1), ∀ a C,
    IsPointBall C (D := withPoints σ) (e a).1 1 → stateOf Z C = f a
  one : ∀ C, IsPointBall C (D := withPoints σ) (e 1).1 1 →
    stateOf Z C = stateOf ((addPoints σ).functor ⋙ Z) B
  mul : ∀ a b M, IsBallWithPoints B (e a) (e b) M →
    ∀ C, IsPointBall C (D := withPoints σ) (e (a * b)).1 1 → stateOf Z C = stateOf Z M

variable {Z : DefectObj (withPoints σ) ⥤ ModuleCat.{w} k} [Z.LaxMonoidal]

/-- Isomorphisms of the sphere take the state of a ball around a positive point to that of every
other ball around a positive point of this label on the sphere. -/
theorem map_stateOf_of_isPointBall {u : P}
    {C C' : DefectBordism (DefectObj.empty (withPoints σ)) ((addPoints σ).functor.obj S.1)}
    (hC : IsPointBall C (D := withPoints σ) u 1) (hC' : IsPointBall C' (D := withPoints σ) u 1)
    (e : Iso S.1.complex S.1.complex) :
    (((addPoints σ).functor ⋙ Z).map (isoHom e)).hom (stateOf Z C) = stateOf Z C' := by
  have h : C.toHom ≫ (addPoints σ).functor.map (isoHom e) = C'.toHom := by
    rw [DefectMap.map_isoHom]
    exact toHom_comp_isoHom_of_isPointBall hC hC' (e.mapLabel _)
  rw [stateOf, stateOf, ← h, Z.map_comp]
  rfl

/-- **The labels of points on a stratum are the algebra of point insertions.** -/
theorem IsPointAlgebra.exists_equiv {B : DefectBordism (DefectObj.empty D) S.1} {A : Type v}
    [Ring A] [Algebra k A] {f : A →ₗ[k] ((addPoints σ).functor ⋙ Z).obj S.1}
    (h : IsPointAlgebra ((addPoints σ).functor ⋙ Z) B f) (hZ : IsPointComplete Z) :
    ∃ e : A ≃ PointLabel σ S, IsPointLabelAlgebra Z B e := by
  have hf : ∀ a, f a ∈ invariantStates ((addPoints σ).functor ⋙ Z) S := fun a =>
    h.range_eq ▸ LinearMap.mem_range_self f a
  choose g hg hg' using fun a => hZ S (f a) (hf a)
  have hbij : Function.Bijective fun a => (⟨g a, (hg a).1⟩ : PointLabel σ S) := by
    refine ⟨fun a b hab => h.injective ?_, fun u => ?_⟩
    · have hab : g a = g b := congrArg Subtype.val hab
      obtain ⟨C, hC⟩ := PointLabel.exists_isPointBall ⟨g a, (hg a).1⟩
      exact ((hg a).2 C hC).symm.trans ((hg b).2 C (hab ▸ hC))
    · obtain ⟨C, hC⟩ := PointLabel.exists_isPointBall u
      obtain ⟨a, ha⟩ : stateOf Z C ∈ LinearMap.range f := by
        rw [h.range_eq, ComplementaryLemmas.PointDefects.mem_invariantStates_iff]
        exact fun e => map_stateOf_of_isPointBall hC hC e
      refine ⟨a, Subtype.ext (hg' a u.1 ⟨u.2, fun C' hC' => ?_⟩).symm⟩
      refine (map_stateOf_of_isPointBall hC hC' (Iso.refl _)).symm.trans (Eq.trans ?_ ha.symm)
      rw [isoHom_refl, CategoryTheory.Functor.map_id]
      rfl
  refine ⟨Equiv.ofBijective _ hbij, ⟨f, fun a C hC => (hg a).2 C hC⟩, fun C hC => ?_,
    fun a b M hM C hC => ?_⟩
  · exact ((hg 1).2 C hC).trans h.map_one
  · obtain ⟨W, hW, Ca, Cb, ha, hb, hM⟩ := hM
    refine ((hg (a * b)).2 C hC).trans ((h.map_mul W hW a b).trans ?_)
    have hs : stateOf Z M = (Z.map (fillWith (addPoints σ).functor Cb.toHom
        ((addPoints σ).functor.map W))).hom (stateOf Z Ca) := by
      rw [stateOf, hM, Z.map_comp]
      rfl
    rw [hs, map_fillWith, ← (hg a).2 Ca ha, ← (hg b).2 Cb hb]
    rfl

end FurtherTheory
