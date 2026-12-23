/-
Restriction of symmetric monoidal functors and homology theories to disks.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.Lemmas.InfinityCat.FunTensorRestriction
import Canon.Lemmas.StratifiedFactorization.DiskSymmetricMonoidal
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace

/-!
# Restriction to disks

There is exactly one restriction functor from the symmetric monoidal functors on `B`-manifolds to
the `Disk(B)`-algebras, and exactly one from the homology theories.  The functor that underlies the
restriction of `F` is the composite of the inclusion of disks and `F`.

## Main results

* `BManifold.existsUnique_isRestriction`, `BManifold.IsRestriction.toHom_app`
* `BManifold.existsUnique_isDiskRestriction`, `BManifold.IsDiskRestriction.toHom_app`
* `BManifold.IsRestriction.restrictsTo_iff`: a functor restricts to the algebras equivalent to its
  image.
-/

open CategoryTheory MonoidalClosed Opposite Simplicial SSet InfinityCat

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop} {V : SSet.{1}}
  (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q]

/-- **There is exactly one restriction functor** from the symmetric monoidal functors on
`B`-manifolds to the `Disk(B)`-algebras. -/
theorem existsUnique_isRestriction [IsManifoldProperty P] :
    ∃! R : _ ⟶ AlgDisk B q P, IsRestriction q R := by
  have h := range_pre_le_funTensor (isSymMonFunctor_diskι B P) q
  exact ⟨ObjectProperty.homMk (Subcomplex.lift _ h), Subcomplex.lift_ι _ h, fun R hR =>
    ObjectProperty.hom_ext _ ((cancel_mono (FunTensor (Disk.proj B P) q).ι).1
      (Eq.trans hR (Subcomplex.lift_ι _ h).symm))⟩

/-- **There is exactly one restriction functor** from the homology theories to the
`Disk(B)`-algebras. -/
theorem existsUnique_isDiskRestriction [IsManifoldProperty P] :
    ∃! R : HomologyTheory B q P ⟶ AlgDisk B q P, IsDiskRestriction q R := by
  obtain ⟨R, hR, h⟩ := existsUnique_isRestriction (B := B) (P := P) q
  refine ⟨ObjectProperty.homMk ((InfinityCat.fullSubcomplex _ _).ι ≫ R.hom), ⟨R, hR, rfl⟩, ?_⟩
  rintro S ⟨R', hR', e⟩
  obtain rfl := h R' hR'
  exact ObjectProperty.hom_ext _ e

variable {q}

/-- The functor that underlies the restriction of a symmetric monoidal functor `F` is the composite
of the inclusion of disks and `F`. -/
theorem IsRestriction.toHom_app {R} (h : IsRestriction (B := B) (P := P) q R)
    (F : (FunTensor (mfldTensor.proj B P) q : SSet.{1}) _⦋0⦌) :
    AlgDisk.toHom q (R.hom.app _ F) = (Disk B P).ι ≫ (homVertexEquiv _ V).symm F.1 :=
  congrArg (homVertexEquiv _ V).symm (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) F)

/-- **A functor on `B`-manifolds restricts to an algebra** exactly when it underlies a symmetric
monoidal functor whose image under the restriction functor `R` is equivalent to the algebra. -/
theorem IsRestriction.restrictsTo_iff {R : _ ⟶ AlgDisk B q P} (h : IsRestriction q R)
    {F : mfldTensor B P ⟶ V} {A : (AlgDisk B q P).obj _⦋0⦌} :
    RestrictsTo q F A ↔ ∃ G : (FunTensor (mfldTensor.proj B P) q : SSet.{1}) _⦋0⦌,
      (homVertexEquiv _ V).symm G.1 = F ∧
        ∃ e : Edge (R.hom.app (op ⦋0⦌) G) A, IsInvertibleEdge e := by
  have hR (G : (FunTensor (mfldTensor.proj B P) q : SSet.{1}) _⦋0⦌) :
      (R.hom.app (op ⦋0⦌) G).1 = ((MonoidalClosed.pre (Disk B P).ι).app V).app _ G.1 :=
    (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) G :)
  refine ⟨fun ⟨G, A', hG, hA, he⟩ => ⟨G, hG, ?_⟩, fun ⟨G, hG, he⟩ => ⟨G, _, hG, hR G, he⟩⟩
  obtain rfl : A' = R.hom.app (op ⦋0⦌) G := Subtype.ext (hA.trans (hR G).symm)
  exact he

/-- The functor that underlies the restriction of a homology theory `F` is the composite of the
inclusion of disks and the functor that underlies `F`. -/
theorem IsDiskRestriction.toHom_app {res : HomologyTheory B q P ⟶ AlgDisk B q P}
    (h : IsDiskRestriction q res) (F : (HomologyTheory B q P).obj _⦋0⦌) :
    AlgDisk.toHom q (res.hom.app _ F) = (Disk B P).ι ≫ HomologyTheory.toHom q F := by
  obtain ⟨R, hR, e⟩ := h
  rw [e]
  exact hR.toHom_app F.1

end BManifold
