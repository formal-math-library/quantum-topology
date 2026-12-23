import Canon.DerivedGeometry.SchemePoints
import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.AlgebraicGeometry.QuasiFiniteFibres
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties

/-!
# Quasi-finite charts of schemes

For the points of a scheme locally of finite type over an algebraically closed field, an affine
variety over the scheme has finitely many rational points over each rational point exactly when its
map to the scheme is quasi-finite.

## Main results

* `LanglandsStatement.hasFiniteRationalFibres_iff_locallyQuasiFinite`
* `LanglandsStatement.isSmoothQuasiFiniteChart_iff`: the smooth quasi-finite charts of a scheme.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Over (Spec (CommRingCat.of k))}

/-- **Quasi-finite varieties over a scheme.**  An affine variety over a scheme locally of finite
type has finitely many rational points over each rational point exactly when its map to the scheme
is quasi-finite. -/
theorem hasFiniteRationalFibres_iff_locallyQuasiFinite [LocallyOfFiniteType Y.hom]
    (a : (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (.of k)).obj Y)).obj)
    [Algebra.FiniteType k a.1] :
    HasFiniteRationalFibres _ a ↔ LocallyQuasiFinite a.2.left := by
  let S : Over (Spec (CommRingCat.of k)) := (algSpec _).obj (op a.1)
  let g : S ⟶ Y := a.2
  have : LocallyOfFiniteType S.hom := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom (algebraMap k a.1))).2 (RingHom.finiteType_algebraMap.2 inferInstance)
  have : IsNoetherianRing a.1 := Algebra.FiniteType.isNoetherianRing k a.1
  have : QuasiCompact g.left :=
    have : TopologicalSpace.NoetherianSpace S.left :=
      inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum a.1))
    inferInstance
  refine Iff.trans ?_ (locallyQuasiFinite_iff_finite_rationalPoints (K := k) g).symm
  rw [show Over.mk (𝟙 (Spec (.of k))) = (algSpec (.of k)).obj (op (.of k k)) from
    congrArg Over.mk (Spec.map_id (.of k)).symm]
  let F := algSpec.fullyFaithful (R := CommRingCat.of k)
  let M := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (.of k)).obj Y)
  refine ⟨fun h y => ?_, fun h b ⟨e⟩ => ?_⟩
  · let b : M.obj := ⟨.of k k, y⟩
    have := h b ⟨Iso.refl _⟩
    refine Finite.of_injective (β := {f : M.p.obj a ⟶ M.p.obj b // ∃ φ : a ⟶ b, M.p.map φ = f})
      (fun x => ⟨(F.preimage x.1).unop, ⟨(F.preimage x.1).unop, ?_⟩, rfl⟩) fun x x' h => ?_
    · exact (congrArg (· ≫ g) (F.map_preimage x.1)).trans x.2
    · have := F.homEquiv.symm.injective (Quiver.Hom.unop_inj (congrArg Subtype.val h))
      exact Subtype.ext this
  · let y : (algSpec (.of k)).obj (op (.of k k)) ⟶ Y := (algSpec (.of k)).map e.hom.op ≫ b.2
    have := h y
    refine Finite.of_injective (β := {x : (algSpec (.of k)).obj (op (.of k k)) ⟶ S // x ≫ g = y})
      (fun f => ⟨(algSpec (.of k)).map (f.1 ≫ e.hom).op, ?_⟩) fun f f' h => ?_
    · obtain ⟨_, φ, rfl⟩ := f
      refine (congrArg (· ≫ g) (Functor.map_comp (algSpec (.of k)) e.hom.op φ.1.op)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg ((algSpec (.of k)).map e.hom.op ≫ ·) φ.2)
    · have := Quiver.Hom.op_inj (F.map_injective (congrArg Subtype.val h))
      exact Subtype.ext ((cancel_mono e.hom).1 this)

/-- **Smooth quasi-finite charts of a scheme** `Y` locally of finite type: the charts of dimension
`d` are the maps to `Y` from smooth affine varieties of dimension `d` that are quasi-finite. -/
theorem isSmoothQuasiFiniteChart_iff [CharZero k] [LocallyOfFiniteType Y.hom] {d : ℕ}
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham
      (.ofFunctor ((Scheme.schemePoints (.of k)).obj Y))) : SSet.{u + 1}) _⦋0⦌} :
    IsSmoothQuasiFiniteChart _ d y ↔
      IsSmoothIntegralOfDimension (algebraOf ((Prestack.dgPoints.algebra _).app _ y)).1 d ∧
        LocallyQuasiFinite (deRhamPointObject _ y).2.left := by
  refine and_congr_right fun h => ?_
  have := h.smooth
  have : Algebra.FiniteType k (deRhamPointObject _ y).1 := by
    have e := ClassicalPrestack.obj_classicalPointAt (x := y) rfl
    refine (congrArg (fun A : CommAlgCat.{u} k => Algebra.FiniteType k A) e).mpr ?_
    exact .of_surjective ((reducedPiZeroEquiv _).toAlgHom.comp (Ideal.Quotient.mkₐ k _))
      ((reducedPiZeroEquiv _).surjective.comp Ideal.Quotient.mk_surjective)
  exact hasFiniteRationalFibres_iff_locallyQuasiFinite _

end LanglandsStatement
