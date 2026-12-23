import Canon.ClassicalLanglands.Pinning
import Canon.ClassicalLanglands.Representation.Character
import Canon.ClassicalLanglands.TorsorBundle
import Canon.DerivedGeometry.AffineLinePrestack
import Canon.LanglandsStatement.BunUnipotent
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PointEval
import Canon.Lemmas.LanglandsStatement.BunUnipotent.TrivialPoint

/-!
# The pinned multiplicative group and its trivial bundle on a point

The multiplicative group has no roots, so it has a unique pinning.  Over the curve `Spec k` its
trivial bundle is a point of the stack of Borel bundles, with a rational point above it.

## Main definitions

* `ClassicalLanglands.MultiplicativeGroup.pinning`: the pinning.
* `ClassicalLanglands.MultiplicativeGroup.pointBundle`: the trivial point over `Spec k`.
* `DerivedGeometry.ClassicalPrestack.constantMap`: a constant function on a prestack.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- The constant map with value `c` from a prestack to the affine line. -/
def constantMap (Y : ClassicalPrestack k) (c : k) :
    Y.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory where
  obj y := affineLine.point k (Y.p.obj y) (algebraMap k _ c)
  map f := CategoryOfElements.homMk _ _ (Y.p.map f) ((Y.p.map f).hom.commutes c)
  map_id _ := CategoryOfElements.ext _ _ _ (Y.p.map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Y.p.map_comp _ _)
  w := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => by
    change Y.p.map f = 𝟙 _ ≫ Y.p.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

end DerivedGeometry.ClassicalPrestack

namespace ClassicalLanglands.MultiplicativeGroup

open AddMonoidAlgebra HopfAlgebra

variable (k : Type) [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem pointConjugation_eq (g : AddMonoidAlgebra k ℤ →ₐ[k] k) :
    pointConjugation g = AlgHom.id k (AddMonoidAlgebra k ℤ) := by
  refine AlgHom.ext fun f => ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single n c => ?_
  rw [show (single n c : AddMonoidAlgebra k ℤ) = c • single n 1 by rw [smul_single, smul_eq_mul, mul_one],
    map_smul, map_smul]
  congr 1
  have h := congrArg (fun φ : WithConv (AddMonoidAlgebra k ℤ →ₐ[k] k) => φ.ofConv (single n 1))
    (show WithConv.toConv g * WithConv.toConv (pointInv g) = 1 from mul_inv_cancel _)
  simp [AlgHom.convMul_apply, AlgHom.convOne_def] at h
  simp [pointConjugation, leftShift, rightShift, smul_smul, mul_comm, h]

variable [CharZero k]

theorem simpleRoots_eq_empty : (borelTorus k).simpleRoots = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun α hα => ?_
  obtain ⟨h0, hne⟩ := hα.1
  refine hne (eq_bot_iff.2 fun ξ hξ => Submodule.mem_bot k |>.2 ?_)
  by_contra hξ0
  refine h0 (BorelTorus.eq_of_forall_character (k := k) fun s => ?_)
  have h1 := ((borelTorus k).mem_weightSpace.1 hξ.1) s
  have h2 : PointDerivation.adjoint ((borelTorus k).torusPoint s) ξ = ξ := by
    refine PointDerivation.ext fun a => ?_
    rw [PointDerivation.adjoint_apply, pointConjugation_eq]
    rfl
  rw [h2] at h1
  have h3 : (s (Multiplicative.ofAdd α) - 1) • ξ = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
  rw [ofAdd_zero, map_one]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hξ0)

/-- The pinning of the multiplicative group. -/
def pinning : Pinning k (AddMonoidAlgebra k ℤ) ℤ where
  toBorelTorus := borelTorus k
  rootVector _ := 0
  rootVector_mem _ := zero_mem _
  rootVector_ne_zero_iff α := by simp [simpleRoots_eq_empty k]

/-- The trivial point over `k` for the curve `Spec k`. -/
def pointBundle : LanglandsStatement.BunUnipotentPoint (pinning k).toBorelTorus
    ((Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k)))
    (SchemeTorsor.trivial (borelTorus k).torusGroup _) :=
  ⟨⟨CommAlgCat.of k k, SchemeTorsor.trivial (borelTorus k).borelGroup _⟩, trivialToTrivial k (fst _ _),
    inducesTorusTorsor k _, SchemeTorsor.trivial (borelTorus k).ambientGroup _,
    trivialToGroup k (𝟙 _), inducesGroupTorsor k _⟩

/-- The unit above the rational point. -/
def pointUnit : (Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k)) ⟶
    (pointBundle k).borel.torsor.tot :=
  lift (lift (𝟙 _) (Over.homMk (𝟙 _))) 1

theorem pointUnit_over :
    (pointUnit k).left ≫ (pointBundle k).borel.torsor.proj.left ≫
        ((Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k)) ⊗
          (algSpec (CommRingCat.of k)).obj (Opposite.op (pointBundle k).borel.algebra)).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
  rw [← Category.assoc, ← Over.comp_left, Over.w]
  rfl

end ClassicalLanglands.MultiplicativeGroup

end
