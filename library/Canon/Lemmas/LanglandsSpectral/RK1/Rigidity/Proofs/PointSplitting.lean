import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PointShiftedField
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.DGModule.GroundDual
import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive

/-!
# Maps onto shifts of the field split

Over a field every non-zero map from a D-module on the point to a shift of the field is a split
epimorphism: a cycle on which its functional does not vanish gives a section up to a scalar.

## Main results

* `LanglandsSpectral.exists_homComp_ne_zero`: in complexes.
* `LanglandsSpectral.isSplitEpi_shiftedField`: on the point.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat DerivedGeometry
  DerivedGeometry.Prestack
open DerivedGeometry.DGModule (homClass homCycles homHomology homComp gradedHom homD)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k]

attribute [local instance] GroundDual.carrierModule

/-- A non-zero class of maps into a shift of the field has non-zero composite with a class from
the shift. -/
theorem exists_homComp_ne_zero (M : DGModule (groundAlgebra k).obj) (n : ℤ)
    (y : homHomology M (GroundDual.shiftedField n) 0) (hy : y ≠ 0) :
    ∃ s : homHomology (GroundDual.shiftedField n) M 0, homComp (add_zero 0) y s ≠ 0 := by
  let : Module k (M.homology n) :=
    Module.compHom _ (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)))
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 (show GroundDual.homFunctional M n (fun _ _ => rfl)
    (homClass f) ≠ 0 from fun h => hy ((GroundDual.injective_homFunctional M n fun _ _ => rfl)
      (h.trans (map_zero _).symm)))
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  let g : (GroundDual.shiftedField (k := k) n).carrier →+ M.carrier :=
    AddMonoidHom.mk' (fun w => GroundDual.coef n w • x.1) fun v w => by rw [map_add, add_smul]
  have hg : g ∈ gradedHom (GroundDual.shiftedField n) M 0 := by
    refine ⟨fun {m w} hw => ?_, fun {e a} ha w => ?_⟩
    · change GroundDual.coef n w • x.1 ∈ M.deg (m + 0)
      rcases eq_or_ne m n with rfl | h
      · simpa using M.smul_mem (GroundDual.mem_groundDeg_zero (GroundDual.coef m w)) x.2.1
      · rw [GroundDual.coef_eq_zero n h hw, zero_smul]
        exact zero_mem _
    · rcases eq_or_ne e 0 with rfl | he
      · change GroundDual.coef n (a • w) • x.1 = _
        rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, GroundDual.coef_smul n a w]
        exact mul_smul a _ x.1
      · obtain rfl : a = 0 := eq_zero_of_mem_groundDeg k he ha
        simp
  have hd : g ∈ (homD (GroundDual.shiftedField n) M 0).ker := AddMonoidHom.ext fun w => by
    rw [DGModule.homD_apply, GroundDual.d_eq_zero, map_zero, smul_zero, sub_zero]
    exact (GroundDual.d_smul' M _ x.1).trans
      ((congrArg (GroundDual.coef n w • ·) (x.2.2 : M.d x.1 = 0)).trans (smul_zero _))
  let c : homCycles (GroundDual.shiftedField n) M 0 := ⟨g, hg, hd⟩
  refine ⟨homClass c, fun h => hz ?_⟩
  let N := GroundDual.shiftedField (k := k) n
  let : Module k (N.homology n) :=
    Module.compHom _ (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)))
  have h1 : GroundDual.homFunctional N n (fun _ _ => rfl)
      (homComp (add_zero 0) (homClass f) (homClass c))
      (QuotientAddGroup.mk ⟨GroundDual.mult n 1, GroundDual.mult_mem n 1,
        GroundDual.d_eq_zero n _⟩) = 0 := by
    rw [h, map_zero, LinearMap.zero_apply]
  change GroundDual.coef n (f.1 x.1) = 0
  rw [DGModule.homComp_homClass] at h1
  refine Eq.trans ?_ h1
  change _ = GroundDual.coef n (f.1 (GroundDual.coef n (GroundDual.mult n (1 : k)) • x.1))
  rw [show GroundDual.coef n (GroundDual.mult (k := k) n 1) = 1 from Finsupp.single_eq_same,
    one_smul]

variable [CharZero k]

/-- **A non-zero map to a shift of the field on the point splits.** -/
theorem isSplitEpi_shiftedField {n : ℤ}
    {v u : hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1})} (hu : IsShiftedField n u)
    (y : v ⟶ u) :
    letI := hoPreadditive (isStableCategory_qcoh (deRham (point k)))
    y ≠ 0 → IsSplitEpi y := by
  intro hy
  have hR := isStableCategory_moduleCategory (GroundModules.ground k)
  let := hoPreadditive (isStableCategory_qcoh (deRham (point k)))
  let := hoPreadditive hR
  have : HasFiniteBiproducts (hoFunctor.obj (moduleCategory (GroundModules.ground k))) :=
    hasFiniteBiproducts_hoFunctor hR
  have := hasBinaryBiproducts_of_finite_biproducts
    (hoFunctor.obj (moduleCategory (GroundModules.ground k)))
  let E := hoEvaluation k
  have : E.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingEvaluation_groundDeRhamPoint k)
  obtain ⟨i⟩ := hu
  obtain ⟨M, hM⟩ := exists_hoObj_eq (E.obj v)
  let j := eqToIso hM
  have hy' : j.hom ≫ E.map y ≫ i.hom ≠ 0 := fun h => hy (E.map_injective ((cancel_epi j.hom).1
    ((cancel_mono i.hom).1 (by
      rw [Category.assoc, h, E.map_zero, comp_zero, zero_comp]))))
  obtain ⟨f, hf⟩ := hoClass_bijective.2 (j.hom ≫ E.map y ≫ i.hom)
  obtain ⟨s, hs⟩ := exists_homComp_ne_zero M.toDGModule n f (fun h => hy' (by
    rw [← hf, h]; exact hoClass_zero))
  obtain ⟨c, hc⟩ := (bijective_hoScalar (Iso.refl _)).2 (hoClass (homComp (add_zero 0) f s))
  have hc0 : c ≠ 0 := by
    rintro rfl
    refine hs (hoClass_bijective.1 (hc.symm.trans (Eq.trans ?_ hoClass_zero.symm)))
    exact NatTrans.congr_app (((scalarCenter (GroundModules.ground k)).comp
      (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)))).map_zero) _
  let t := hoScalar c⁻¹ (hoObj (moduleObject (GroundModules.ground k)
    ((SemifreeModule.unit (groundAlgebra k).obj).shift n))) ≫ hoClass s ≫ j.hom
  have ht : t ≫ E.map y ≫ i.hom = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, ← hf, ← hoClass_homComp, ← hc]
    let S := (scalarCenter (GroundModules.ground k)).comp
      (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)))
    refine Eq.trans ?_ (NatTrans.congr_app (S.map_one) _)
    rw [← mul_inv_cancel₀ hc0]
    exact (NatTrans.congr_app (S.map_mul c c⁻¹) _).symm
  obtain ⟨r, hr⟩ := E.map_surjective (i.hom ≫ t)
  exact ⟨⟨⟨r, E.map_injective (by
    rw [E.map_comp, hr, E.map_id, Category.assoc, ← cancel_mono i.hom, Category.assoc,
      Category.assoc, ht, Category.comp_id, Category.id_comp])⟩⟩⟩

end LanglandsSpectral
