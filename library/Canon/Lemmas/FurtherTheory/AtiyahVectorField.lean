import Canon.DerivedGeometry.DG.Connection
import Canon.Lemmas.FurtherTheory.AtiyahContraction
import Canon.Lemmas.DerivedGeometry.DGHom.Derivation
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Derivations

/-!
# Contracting the Atiyah class with a vector field

A derivation `v` of degree zero of a commutative dg algebra `R` is a map `Ω → R`, and the
contraction of the Atiyah class of a semifree module `F` with it is the obstruction to a connection
on `F` along `v` that commutes with the differential.

* `FurtherTheory.AtiyahVectorField.exists_cycle`: the map `Ω → R` of a derivation;
* `FurtherTheory.AtiyahVectorField.contractAtiyah_eq_zero_iff`: the obstruction.
-/

universe u v

open CategoryTheory DirectSum DerivedGeometry DerivedGeometry.DGModule DerivedGeometry.DG

namespace FurtherTheory.AtiyahVectorField

section Boundary

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} (F : SemifreeModule R.obj)

/-- On a generator the boundary of the jets has the differentials of the matrix of the
differential as components. -/
theorem boundaryMap_single (i j : F.basis) :
    (show F.basis →₀ (differentials R).carrier from boundaryMap F (Finsupp.single i 1)) j =
      universalDerivation R (F.differential i j) := by
  let S := (firstNeighbourhood R).obj
  let δ : F.basis → (F.basis →₀ S.carrier) :=
    (F.baseChange (derivationSection R).hom).differential
  let s : (F.basis →₀ R.obj.carrier) →+ (F.basis →₀ S.carrier) := sectionMap F
  change retraction ((SemifreeModule.extendD S δ (s (Finsupp.single i 1)) -
    ((0 : ℤ).negOnePow : ℤ) • s (SemifreeModule.extendD R.obj F.differential
      (Finsupp.single i 1))) j) = _
  have hs : s (Finsupp.single i 1) = Finsupp.single i 1 :=
    (Finsupp.mapRange_single (hf := map_zero (zeroSection R).hom.toAlgHom) ..).trans
      (congrArg _ (map_one (zeroSection R).hom.toAlgHom))
  rw [hs, Int.negOnePow_zero, Units.val_one, one_smul, SemifreeModule.extendD_single,
    SemifreeModule.extendD_single, DGAlgCat.d_unit, DGAlgCat.d_unit, Finsupp.single_zero,
    Finsupp.single_zero, zero_add, zero_add,
    Twist.twist_apply (SetLike.one_mem_graded S.deg),
    Twist.twist_apply (SetLike.one_mem_graded R.obj.deg), Int.negOnePow_zero, Units.val_one,
    one_smul, one_smul, one_smul, one_smul, Finsupp.sub_apply]
  refine Subtype.ext ?_
  change ((derivationSection R).hom.toAlgHom (F.differential i j) -
      (zeroSection R).hom.toAlgHom (F.differential i j)) -
    (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom
      ((derivationSection R).hom.toAlgHom (F.differential i j) -
        (zeroSection R).hom.toAlgHom (F.differential i j))) = _
  rw [map_sub (augmentation R).hom.toAlgHom, augmentation_derivationSection_apply,
    augmentation_zeroSection_apply, sub_self, map_zero, sub_zero]
  rfl

end Boundary

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (δ : DGDerivation R)

/-- A derivation of degree zero that commutes with the differential is a map `Ω → R`. -/
theorem exists_cycle : ∃ ξ : homCycles (differentials R) (DGModule.self R.obj) 0,
    ∀ a, ξ.1 (universalDerivation R a) = δ.toLinearMap a := by
  have hδ : (δ.toLinearMap.toAddMonoidHom : R.obj.carrier →+ (DGModule.self R.obj).carrier) ∈
      SatakeTheory.DerivedFoundations.gradedDerivations (DGModule.self R.obj) 0 := by
    refine ⟨fun ha => by rw [add_zero]; exact δ.map_mem ha, fun c => ?_, fun {m a} ha b => ?_⟩
    · exact (congrArg δ.toLinearMap (Algebra.algebraMap_eq_smul_one c)).trans
        ((map_smul δ.toLinearMap c 1).trans (by rw [δ.map_one, smul_zero]; rfl))
    · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, add_zero]
      refine (δ.map_mul a b).trans (congrArg (· + _) ?_)
      exact Twist.mul_eq_twistPow_mul (δ.map_mem ha) b
  obtain ⟨f, hf, h⟩ := SatakeTheory.DerivedFoundations.exists_comp_universalDerivation hδ
  have h' : ∀ a, (f (universalDerivation R a) : R.obj.carrier) = δ.toLinearMap a :=
    fun a => DFunLike.congr_fun h a
  refine ⟨⟨f, (SatakeTheory.DerivedFoundations.mem_homCycles_iff hf).2 fun a => ?_⟩, h'⟩
  change R.obj.d (f (universalDerivation R a) : R.obj.carrier) =
    ((0 : ℤ).negOnePow : ℤ) • (f (universalDerivation R (R.obj.d a)) : R.obj.carrier)
  rw [h', h', Int.negOnePow_zero, Units.val_one]
  exact (δ.map_d a).symm.trans (one_smul ℤ _).symm

variable (F : SemifreeModule R.obj)

/-- The derivation applied to the coefficients. -/
noncomputable def onCoefficients : F.toDGModule.carrier →+ F.toDGModule.carrier :=
  Finsupp.mapRange.addMonoidHom δ.toLinearMap.toAddMonoidHom

theorem onCoefficients_smul (a : R.obj.carrier) (x : F.toDGModule.carrier) :
    onCoefficients δ F (a • x) = δ.toLinearMap a • x + a • onCoefficients δ F x :=
  Finsupp.ext fun i => δ.map_mul a ((show F.basis →₀ R.obj.carrier from x) i)

theorem onCoefficients_mem {n : ℤ} {x : F.toDGModule.carrier} (hx : x ∈ F.toDGModule.deg n) :
    onCoefficients δ F x ∈ F.toDGModule.deg n :=
  fun i => δ.map_mem (hx i)

theorem homD_onCoefficients_mem :
    homD F.toDGModule F.toDGModule 0 (onCoefficients δ F) ∈
      gradedHom F.toDGModule F.toDGModule (-1) := by
  have hd : ∀ (a : R.obj.carrier) (x : F.toDGModule.carrier), F.toDGModule.d (a • x) =
      R.obj.d a • x + Twist.twist R.obj a • F.toDGModule.d x := fun a x => d_smul_twist _ a x
  refine ⟨fun {m x} hx => ?_, fun {e a} ha x => ?_⟩
  · rw [homD_apply]
    exact sub_mem (F.toDGModule.d_mem (onCoefficients_mem δ F hx))
      (zsmul_mem (onCoefficients_mem δ F (F.toDGModule.d_mem hx)) _)
  · simp only [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul, onCoefficients_smul, hd,
      map_add, δ.map_twist, δ.map_d]
    rw [Twist.twist_apply ha, Twist.twist_apply (δ.map_mem ha),
      show (-1 * e).negOnePow = e.negOnePow by rw [neg_one_mul, Int.negOnePow_neg]]
    simp only [smul_assoc, smul_sub]
    abel

variable {δ}

theorem contraction_boundaryMap_single {ξ : homCycles (differentials R) (DGModule.self R.obj) 0}
    (hξ : ∀ a, ξ.1 (universalDerivation R a) = δ.toLinearMap a) (i : F.basis) :
    contraction F ξ.1 (boundaryMap F (F.gen i).val) =
      onCoefficients δ F (F.toDGModule.d (F.gen i).val) := by
  refine Finsupp.ext fun j => ?_
  refine (congrArg ξ.1 (boundaryMap_single F i j)).trans ((hξ _).trans ?_)
  change _ = δ.toLinearMap (SemifreeModule.extendD R.obj F.differential (Finsupp.single i 1) j)
  rw [SemifreeModule.extendD_single, DGAlgCat.d_unit, Finsupp.single_zero, zero_add,
    Twist.twist_apply (SetLike.one_mem_graded R.obj.deg), Int.negOnePow_zero, Units.val_one,
    one_smul, one_smul]

/-- The contraction with the map of a derivation is its commutator with the differential. -/
theorem contraction_comp_boundaryMap {ξ : homCycles (differentials R) (DGModule.self R.obj) 0}
    (hξ : ∀ a, ξ.1 (universalDerivation R a) = δ.toLinearMap a) :
    (contraction F ξ.1).comp (boundaryMap F) =
      -homD F.toDGModule F.toDGModule 0 (onCoefficients δ F) := by
  have hmem : (contraction F ξ.1).comp (boundaryMap F) ∈
      gradedHom F.toDGModule F.toDGModule (-1) :=
    (comp_mem_homCycles (add_zero (-1 : ℤ)) (AtiyahContraction.contraction_mem_homCycles F ξ.2)
      (boundaryMap_mem F)).1
  refine F.gradedHom_ext hmem (neg_mem (homD_onCoefficients_mem δ F)) fun i => ?_
  have h0 : onCoefficients δ F (F.gen i).val = 0 :=
    (Finsupp.mapRange_single (hf := map_zero _) ..).trans
      ((congrArg (Finsupp.single i) δ.map_one).trans (Finsupp.single_zero i))
  rw [AddMonoidHom.neg_apply, homD_apply, h0, map_zero, Int.negOnePow_zero, Units.val_one,
    one_smul, zero_sub, neg_neg]
  exact contraction_boundaryMap_single F hξ i

/-- The contraction of the Atiyah class with a vector field vanishes exactly when the module has a
connection along it that commutes with the differential. -/
theorem contractAtiyah_eq_zero_iff {ξ : homCycles (differentials R) (DGModule.self R.obj) 0}
    (hξ : ∀ a, ξ.1 (universalDerivation R a) = δ.toLinearMap a) :
    contractAtiyah F (q := 0) (homClass ξ) = 0 ↔ ∃ M : ConnectionModule δ, M.toSemifree = F := by
  have key := contraction_comp_boundaryMap F hξ
  have hclass : contractAtiyah F (q := 0) (homClass ξ) = 0 ↔
      ∃ g ∈ gradedHom F.toDGModule F.toDGModule 0, homD F.toDGModule F.toDGModule 0 g =
        (contraction F ξ.1).comp (boundaryMap F) :=
    homClass_eq_zero_iff (n := -1) _
  rw [hclass, key]
  constructor
  · rintro ⟨g, hg, h⟩
    have h' : ∀ x, F.toDGModule.d (g x + onCoefficients δ F x) =
        g (F.toDGModule.d x) + onCoefficients δ F (F.toDGModule.d x) := fun x => by
      have := DFunLike.congr_fun h x
      rw [AddMonoidHom.neg_apply, homD_apply, homD_apply, Int.negOnePow_zero, Units.val_one,
        one_smul, one_smul] at this
      rw [map_add, ← sub_eq_zero, ← sub_eq_zero.2 this]
      abel
    refine ⟨⟨F, g + onCoefficients δ F, fun {n u} hu => ?_, fun r u => ?_,
      fun u => (h' u).symm⟩, rfl⟩
    · exact add_mem (by simpa using hg.1 hu) (onCoefficients_mem δ F hu)
    · have hgs : g (r • u) = r • g u := by
        rw [DGModule.map_smul_twist hg]
        congr 1
      rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, hgs, onCoefficients_smul, smul_add]
      abel
  · rintro ⟨M, rfl⟩
    refine ⟨M.del - onCoefficients δ M.toSemifree, ⟨fun {m x} hx => ?_, fun {e a} _ x => ?_⟩, ?_⟩
    · rw [add_zero]
      exact sub_mem (M.del_mem hx) (onCoefficients_mem δ M.toSemifree hx)
    · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, AddMonoidHom.sub_apply,
        AddMonoidHom.sub_apply, M.del_smul, onCoefficients_smul, smul_sub]
      abel
    · rw [map_sub, sub_eq_neg_self]
      refine AddMonoidHom.ext fun x => ?_
      rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul, M.del_d, sub_self]
      rfl

end FurtherTheory.AtiyahVectorField
