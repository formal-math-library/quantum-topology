import Canon.Lemmas.DerivedGeometry.FreeSheaf
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.CrystalModule
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.StableBaseChange

/-!
# Derivations and maps of crystals on affine space

Base change of the value of a crystal at the identity of affine space is natural in the crystal.  So
the annihilator of a map of crystals there is closed under derivations, as that of the homology of
one crystal is.  On the line it is zero or everything: the values of maps out of a line bundle are
injective or zero.

## Main results

* `LanglandsStatement.smul_map_eq_zero`: the annihilator of a map.
* `LanglandsStatement.eq_zero_of_unit_iso`: maps out of line bundles on the line.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat SatakeTheory

noncomputable section

namespace DerivedGeometry

open DGModule SemifreeModule

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The shifts of the unit are free on one generator. -/
theorem SemifreeModule.shift_unit {k : Type u} [CommRing k] (A : DGAlgCat.{u} k) (l : ℤ) :
    (unit A).shift l = free A fun _ : PUnit.{u + 1} => l := by
  unfold SemifreeModule.shift free
  congr 1
  · exact funext fun _ => zero_add l
  · exact funext fun i => d_gen_unitShift (A := A) (n := l) i

/-- The endomorphisms of a shift of the algebra are scalars. -/
theorem exists_eq_smul_id {n : ℤ} (g : (stableUnit R)⟦n⟧ ⟶ (stableUnit R)⟦n⟧) :
    ∃ r : R.1.zeroHomology, g = r • 𝟙 _ := by
  obtain ⟨j⟩ := nonempty_shift_stableModule_iso (SemifreeModule.unit R.1.obj) n
  let U := (SemifreeModule.unit R.1.obj).shift n
  let i : U.basis := PUnit.unit
  obtain ⟨h, hh⟩ := exists_moduleClass_eq (P := U) (Q := U) (j.inv ≫ g ≫ j.hom)
  let z : PUnit.{u + 1} →₀ R.1.obj.carrier := h.toLinearMap (U.gen i).val
  have hz := map_mem_cycles h (gen_mem_cycles_unitShift (A := R.1.obj) (n := n) i)
  have hz₀ : z = Finsupp.single i (z i) := Finsupp.unique_single z
  have hz₁ : z i ∈ R.1.obj.deg 0 := by
    have := hz.1 i
    rwa [degree_unitShift, sub_self] at this
  have hz₂ : R.1.obj.d (z i) = 0 := by
    have h₁ : extendD R.1.obj U.differential (Finsupp.single i (z i)) = 0 := hz₀ ▸ hz.2
    rw [extendD_zero_single _ _ (fun i => d_gen_unitShift (A := R.1.obj) (n := n) i)] at h₁
    exact Finsupp.single_eq_zero.1 h₁
  obtain ⟨s, hs, hs'⟩ := exists_smul_id_eq (R := R) ⟨z i, hz₁, hz₂⟩ U
  have hsh : h = s := hom_ext _ fun l => by
    refine Eq.trans ?_ (hs _).symm
    exact hz₀.trans ((Finsupp.smul_single _ _ _).trans (congrArg _ (mul_one _))).symm
  refine ⟨CommDGAlgCat.toZeroHomology R.1 ⟨z i, hz₁, hz₂⟩,
    (cancel_epi j.inv).1 ((cancel_mono j.hom).1 ?_)⟩
  rw [Category.assoc, Linear.comp_smul, Category.comp_id, Linear.smul_comp, j.inv_hom_id, hs',
    ← hsh]
  exact hh.symm

namespace Prestack

variable {Y : Prestack k} {y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)

/-- The value at a point is the evaluation there. -/
theorem underlyingEvaluation_incl :
    underlyingEvaluation Y y ≫ (underlying (modProj _)).ι ≫ (Mod _).ι =
      pointValue hy ≫ moduleCategoryIncl R := by
  rw [pointValue_incl, underlyingEvaluation, SSet.Subcomplex.lift_ι_assoc, Category.assoc]
  refine (congrArg ((QCoh Y).ι ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans ?_
  ext d z
  rfl

/-- Along maps of points with the same ends the value of a sheaf has the same base changes,
naturally in the sheaf. -/
theorem areNaturallyEquivalent_pointValue_baseChange {φ ψ : R.1 ⟶ S.1} (e e' : SSet.Edge y z)
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge)
    (he' : (dgPoints.algebra Y).app _ e'.edge = (algebraEdge ψ).edge) :
    AreNaturallyEquivalent (pointValue hy ≫ moduleCategoryBaseChange φ)
      (pointValue hy ≫ moduleCategoryBaseChange ψ) := by
  have hz : (dgPoints.algebra Y).app _ z = algebraVertex S := by
    rw [← e.tgt_eq, SSet.δ_naturality_apply, he, (algebraEdge φ).tgt_eq]
  have := quasicategory_moduleCategory S
  exact (areNaturallyEquivalent_pointValue φ hy hz e he).symm.trans
    (areNaturallyEquivalent_pointValue ψ hy hz e' he')

end Prestack

end DerivedGeometry

namespace LanglandsStatement

open DerivedGeometry Prestack

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

theorem affineSpaceValue_eq_pointValue :
    affineSpaceValue k n = pointValue (Y := (affineSpacePrestack k n).deRham)
      (y := affineSpaceChart k n) (R := polynomialDGAlgebra k n) rfl :=
  (cancel_mono (moduleCategoryIncl (polynomialDGAlgebra k n))).1 (underlyingEvaluation_incl rfl)

variable (k n) in
/-- The value of `O[l]` at the identity of affine space is a shift of the algebra. -/
theorem nonempty_unit_iso_freeSheaf (l : ℤ) :
    Nonempty ((stableUnit (polynomialDGAlgebra k n))⟦l⟧ ≅
      (crystalModule k n).obj (stableObj _ (freeSheaf (affineSpacePrestack k n).deRham l))) := by
  obtain ⟨M, hF, hM⟩ := exists_crystalModule_eq (freeSheaf (affineSpacePrestack k n).deRham l)
  have h : M = (SemifreeModule.unit (polynomialDGAlgebra k n).1.obj).shift l := by
    rw [SemifreeModule.shift_unit]
    injection hM.symm.trans (valueTuple_freeSheaf _ l _) with _ _ h
    exact congrFun h (⟨0, Nat.one_pos⟩ : Fin 1)
  rw [hF, h]
  exact nonempty_shift_stableModule_iso _ l

/-- **The annihilator of a map of crystals is closed under derivations.** -/
theorem smul_map_eq_zero {F G : StableCrystals k n} (φ : F ⟶ G)
    (D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))
    {f : MvPolynomial (Fin n) k}
    (hf : (polynomialHomologyEquiv k n).symm f • (crystalModule k n).map φ = 0) {m : ℤ}
    (u : (stableUnit (polynomialDGAlgebra k n))⟦m⟧ ⟶ (crystalModule k n).obj F) :
    u ≫ ((polynomialHomologyEquiv k n).symm (D f) • (crystalModule k n).map φ) = 0 := by
  obtain ⟨S, p, q, z, e₁, e₂, ε, l, hp, -, he₁, he₂, hpq, hl, hε⟩ := exists_dualNumbers D
  have h := areNaturallyEquivalent_pointValue_baseChange (R := polynomialDGAlgebra k n) rfl
    e₁ e₂ he₁ he₂
  rw [← affineSpaceValue_eq_pointValue] at h
  let E := crystalModule k n
  obtain ⟨θ⟩ : Nonempty (E ⋙ hoBaseChange p ≅ E ⋙ hoBaseChange q) := by
    have := StableHomotopy.nonempty_iso
      (hC := (SheafSuspensions.qcoh_stable_colimits (affineSpacePrestack k n).deRham).1)
      (hD := FurtherNotions.PerfectModules.isStableCategory_moduleCategory S) h
    rwa [StableHomotopy.map_comp, StableHomotopy.map_comp] at this
  have h₁ : CommDGAlgCat.zeroHomologyMap q ((polynomialHomologyEquiv k n).symm f) •
      (hoBaseChange p).map (E.map φ) = 0 := by
    have h₂ : (hoBaseChange p).map (E.map φ) =
        θ.hom.app F ≫ (hoBaseChange q).map (E.map φ) ≫ θ.inv.app G := by
      rw [← Category.assoc]
      exact (Iso.eq_comp_inv (θ.app G)).2 (θ.hom.naturality φ)
    rw [h₂, ← Linear.comp_smul, ← Linear.smul_comp, ← hoBaseChange_map_smul, hf,
      Functor.map_zero, zero_comp, comp_zero]
  rw [hpq, add_smul, ← hoBaseChange_map_smul, hf, Functor.map_zero, zero_add, mul_smul,
    ← hoBaseChange_map_smul] at h₁
  refine eq_zero_of_smul_hoBaseChange hp l hl hε ?_
  rw [Functor.map_comp, ← Linear.comp_smul, h₁, comp_zero]

/-- **Maps out of line bundles on the line** are injective on homology or zero on it. -/
theorem eq_zero_of_unit_iso {F Y : StableCrystals k 1} {m : ℤ}
    (i : (stableUnit (polynomialDGAlgebra k 1))⟦m⟧ ≅ (crystalModule k 1).obj F) {q : F ⟶ Y}
    (hq : (crystalModule k 1).map q ≠ 0)
    {g : (stableUnit (polynomialDGAlgebra k 1))⟦m⟧ ⟶ (crystalModule k 1).obj F}
    (hg : g ≫ (crystalModule k 1).map q = 0) : g = 0 := by
  let A := MvPolynomial (Fin 1) k
  let v := (crystalModule k 1).map q
  let ψ : A ≃ₐ[k] Polynomial k := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  let e := (polynomialHomologyEquiv k 1).trans ψ
  let D : Derivation k A A := Derivation.mk'
    (ψ.symm.toLinearMap ∘ₗ Polynomial.derivative ∘ₗ ψ.toLinearMap) fun a b => by
      simp [Polynomial.derivative_mul]
      ring
  let I : Ideal (Polynomial k) := Ideal.comap e.symm
    (LinearMap.ker (LinearMap.toSpanSingleton (polynomialDGAlgebra k 1).1.zeroHomology _ v))
  have hI {r : (polynomialDGAlgebra k 1).1.zeroHomology} (hr : r • v = 0) : e r ∈ I :=
    (congrArg (· • v) (e.symm_apply_apply r)).trans hr
  obtain ⟨f, hf⟩ := IsPrincipalIdealRing.principal I
  have hfI : f ∈ I := hf ▸ Submodule.mem_span_singleton_self f
  have hD : Polynomial.derivative f ∈ I := by
    have h := (cancel_epi i.hom).1 ((smul_map_eq_zero q D (f := ψ.symm f) hfI i.hom).trans
      comp_zero.symm)
    rwa [show D (ψ.symm f) = ψ.symm (Polynomial.derivative f) from
      congrArg (fun x => ψ.symm (Polynomial.derivative x)) (ψ.apply_symm_apply f)] at h
  have hf₀ : f = 0 := by
    rw [hf] at hD
    have h := Polynomial.derivative_eq_zero.1
      (Polynomial.dvd_derivative_iff.1 (Ideal.mem_span_singleton.1 hD))
    by_contra hne
    have h₁ : (1 : Polynomial k) ∈ I := (Ideal.eq_top_iff_one I).1 (Ideal.eq_top_of_isUnit_mem I hfI
      (Polynomial.isUnit_iff_degree_eq_zero.2 ((Polynomial.degree_eq_iff_natDegree_eq hne).2 h)))
    refine hq ?_
    rw [← one_smul (polynomialDGAlgebra k 1).1.zeroHomology ((crystalModule k 1).map q),
      ← map_one e.symm]
    exact h₁
  obtain ⟨r, hr⟩ := exists_eq_smul_id (g ≫ i.inv)
  have hg' : g = r • i.hom := by
    rw [← Category.comp_id g, ← i.inv_hom_id, ← Category.assoc, hr, Linear.smul_comp,
      Category.id_comp]
  have hr₀ : e r ∈ I := hI ((cancel_epi i.hom).1 (by
    rw [Linear.comp_smul, ← Linear.smul_comp, ← hg', hg, comp_zero]))
  rw [hf, hf₀, Submodule.span_zero_singleton] at hr₀
  rw [hg', (map_eq_zero_iff e e.injective).1 hr₀, zero_smul]

end LanglandsStatement
