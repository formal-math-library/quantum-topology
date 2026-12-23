import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.Pinning
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.PowerCurve
import Canon.Lemmas.ClassicalLanglands.CanonicalBundle.LineRoot
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.LanglandsStatement.CentralTwistFixtures
import Canon.Lemmas.LanglandsStatement.TrivialGroup
import Canon.Lemmas.StatementNotions.RankOne

/-!
# The trivial group with its pinning, and a pointed curve with a theta characteristic

The trivial group over an algebraically closed field is connected and reductive, it is a torus,
and its pinning is dual to itself.  A smooth projective curve over such a field has a rational
point, and in characteristic zero the projective line is one with a theta characteristic.

## Main results

* `LanglandsSpectral.TrivialGroup.isReductive`, `LanglandsSpectral.TrivialGroup.isDual_pinning`.
* `LanglandsSpectral.nonempty_curvePoint`.
* `LanglandsSpectral.exists_curve_thetaCharacteristic`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

open HopfAlgebra

namespace LanglandsSpectral.TrivialGroup

section Surjective

variable {K B : Type u} [Field K] [CommRing B] [HopfAlgebra K B]
  (hB : Function.Surjective (algebraMap K B))

include hB in
/-- If the scalars are all the functions, the counit is injective. -/
theorem ker_counit : RingHom.ker (Bialgebra.counitAlgHom K B) = ⊥ := by
  refine (RingHom.injective_iff_ker_eq_bot _).1 fun a b h => ?_
  obtain ⟨a, rfl⟩ := hB a
  obtain ⟨b, rfl⟩ := hB b
  rw [AlgHom.commutes, AlgHom.commutes] at h
  exact congrArg (algebraMap K B) h

include hB in
/-- If the scalars are all the functions, the whole group is smooth, connected and normal. -/
theorem isSmoothConnectedNormal_bot : IsSmoothConnectedNormal K (⊥ : Ideal B) := by
  have hinj : Function.Injective (Bialgebra.counitAlgHom K B) :=
    (RingHom.injective_iff_ker_eq_bot _).2 (ker_counit hB)
  let e : B ≃ₐ[K] K :=
    AlgEquiv.ofBijective (Bialgebra.counitAlgHom K B)
      ⟨hinj, fun c => ⟨algebraMap K B c, AlgHom.commutes _ c⟩⟩
  let f : (B ⧸ (⊥ : Ideal B)) ≃ₐ[K] K := (AlgEquiv.quotientBot K B).trans e
  refine ⟨?_, Algebra.Smooth.of_equiv f.symm, ?_, fun R _ _ g h _ b hb => ?_⟩
  · exact
      { counit_eq_zero := fun x hx => by rw [(Submodule.mem_bot B).1 hx, map_zero]
        map_mkQ_comul_eq_zero := fun x hx => by
          rw [(Submodule.mem_bot B).1 hx, map_zero, map_zero]
        antipode_mem := fun x hx => by
          rw [(Submodule.mem_bot B).1 hx, map_zero]; exact zero_mem _ }
  · let φ := PrimeSpectrum.homeomorphOfRingEquiv f.toRingEquiv.symm
    exact φ.surjective.connectedSpace φ.continuous
  · rw [(Submodule.mem_bot _).1 hb, map_zero]

include hB in
/-- If the scalars are all the functions, every point is unipotent. -/
theorem isUnipotentPoint (h : B →ₐ[K] K) : IsUnipotentPoint K h := fun b => ⟨1, by
  obtain ⟨c, rfl⟩ := hB b
  simp⟩

end Surjective

variable (k : Type u) [Field k]

/-- The functions on the base change of the trivial group are the scalars. -/
theorem surjective_algebraMap (K : Type u) [Field K] [Algebra k K] :
    Function.Surjective (algebraMap K (K ⊗[k] k)) := fun z => by
  refine ⟨Algebra.TensorProduct.rid k K K z, ?_⟩
  apply (Algebra.TensorProduct.rid k K K).injective
  rw [AlgEquiv.commutes]
  rfl

/-- The trivial group is reductive. -/
theorem isReductive : HopfAlgebra.IsReductive k k := by
  have hB := surjective_algebraMap k (AlgebraicClosure k)
  refine ⟨inferInstance, ?_⟩
  rw [ker_counit hB]
  exact ⟨⟨isSmoothConnectedNormal_bot hB, fun h _ => isUnipotentPoint hB h⟩, fun _ _ => bot_le⟩

variable [IsAlgClosed k] (X : Type u) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Subsingleton X]

/-- The trivial group is its own Borel subgroup and maximal torus, whatever names the characters. -/
def borelTorus : BorelTorus k k X where
  borel := ⊥
  torus := Bialgebra.unitBialgHom k _
  radical := ⊥
  torus_surjective f := ⟨f.coeff 0, AddMonoidAlgebra.coeff_injective (Finsupp.ext fun x => by
    obtain rfl : x = 0 := Subsingleton.elim x 0
    simp [Bialgebra.unitBialgHom, AddMonoidAlgebra.coe_algebraMap])⟩
  borel_le_ker_torus := bot_le
  isBorel := (LanglandsStatement.TrivialGroup.borelTorus k).isBorel
  isMaximalTorus := by
    have h : ∀ (Y : Type u) [AddCommGroup Y], RingHom.ker
        ((Bialgebra.unitBialgHom k (AddMonoidAlgebra k Y) : k →ₐ[k] AddMonoidAlgebra k Y)) = ⊥ :=
      fun _ _ => (RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective _)
    have h' := (LanglandsStatement.TrivialGroup.borelTorus k).isMaximalTorus
    dsimp only [LanglandsStatement.TrivialGroup.borelTorus] at h'
    rw [h] at h' ⊢
    exact h'
  isUnipotentRadical := (LanglandsStatement.TrivialGroup.borelTorus k).isUnipotentRadical

/-- The trivial group has no roots. -/
theorem roots_eq_empty : (borelTorus k X).roots = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun α h => h.1 (Subsingleton.elim α 0)

/-- The trivial group has no simple roots. -/
theorem simpleRoots_eq_empty : (borelTorus k X).simpleRoots = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun α h => h.1.1 (Subsingleton.elim α 0)

/-- The pinning of the trivial group. -/
def pinning : Pinning k k X where
  toBorelTorus := borelTorus k X
  rootVector _ := 0
  rootVector_mem _ := zero_mem _
  rootVector_ne_zero_iff α := by simp [simpleRoots_eq_empty k X]

/-- The torus of the trivial group is all of it. -/
theorem injective_torus : Function.Injective (pinning k X).torus :=
  fun _ _ h => RingHom.injective ((Bialgebra.unitBialgHom k (AddMonoidAlgebra k X) :
    k →ₐ[k] AddMonoidAlgebra k X) : k →+* AddMonoidAlgebra k X) h

/-- The pinned trivial group is dual to itself. -/
theorem isDual_pinning [CharZero k] :
    (pinning k PUnit.{u + 1}).IsDual (pinning k (Module.Dual ℤ PUnit.{u + 1})) := by
  let R : RootDatum PEmpty.{u + 1} PUnit.{u + 1} (Module.Dual ℤ PUnit.{u + 1}) :=
    { toLinearMap := Module.Dual.eval ℤ PUnit.{u + 1}
      isPerfPair_toLinearMap := {
        bijective_left := ⟨fun _ _ _ => Subsingleton.elim _ _,
          fun y => ⟨0, Subsingleton.elim _ _⟩⟩
        bijective_right := ⟨fun _ _ _ => Subsingleton.elim _ _,
          fun y => ⟨0, Subsingleton.elim _ _⟩⟩ }
      root := ⟨PEmpty.elim, fun i => i.elim⟩
      coroot := ⟨PEmpty.elim, fun i => i.elim⟩
      root_coroot_two := fun i => i.elim
      reflectionPerm := fun i => i.elim
      reflectionPerm_root := fun i => i.elim
      reflectionPerm_coroot := fun i => i.elim }
  let b : R.Base :=
    { support := ∅
      linearIndepOn_root := by simp
      linearIndepOn_coroot := by simp
      root_mem_or_neg_mem := fun i => i.elim
      coroot_mem_or_neg_mem := fun i => i.elim }
  refine ⟨_, inferInstance, R, b, fun x l => by
    simp [R], ⟨?_, fun i => i.elim, ?_⟩,
    ⟨?_, fun i => i.elim, ?_⟩⟩
  · exact (Set.range_eq_empty _).trans (roots_eq_empty k _).symm
  · exact Eq.trans (by simp [b]) (simpleRoots_eq_empty k _).symm
  · exact (Set.range_eq_empty _).trans (roots_eq_empty k _).symm
  · exact Eq.trans (by simp [b]) (simpleRoots_eq_empty k _).symm

end LanglandsSpectral.TrivialGroup

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A curve over an algebraically closed field has a rational point. -/
theorem nonempty_curvePoint (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    Nonempty (LanglandsStatement.CentralTwistFixtures.spectrum k ⟶ X) := by
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := X.left) Set.univ_nonempty
    isClosed_univ.isLocallyClosed
  exact ⟨Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp X.hom x hx)⟩

/-- Some curve in characteristic zero has a theta characteristic. -/
theorem exists_curve_thetaCharacteristic (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ (X : Over (Spec (CommRingCat.of k))) (_ : IsSmoothProjectiveCurve X.hom)
      (θ : X.left.Modules), Scheme.Modules.IsLocallyFreeOfRank 1 θ ∧
        Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom) := by
  obtain ⟨θ, hθ, e⟩ := ClassicalLanglands.exists_root_canonicalBundle_line k
  exact ⟨_, projectiveLine.isSmoothProjectiveCurve_hom k, θ,
    StatementNotions.isLocallyFreeOfRank_one hθ, e⟩

end LanglandsSpectral

end
