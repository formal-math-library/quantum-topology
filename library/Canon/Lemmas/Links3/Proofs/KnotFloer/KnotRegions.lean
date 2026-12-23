import Canon.Lemmas.KnotFloer.SurgeryFormula.HookModel
import Canon.Lemmas.KnotFloer.SurgeryFormula.RegionMaps
import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapNormalisation
import Canon.Published2.KnotComplex.Column
import Canon.Published3.KnotFloer.ExchangeBasepoints
import Canon.Published3.KnotFloer.RegionMap

/-!
# Subcomplexes and quotients of a knot complex

The proofs of the surgery formula carry the subcomplex `C{i ≤ 0, j ≤ s}` of a knot complex as a free
module over `F₂[U]` on the generators, write the map that a map of knot complexes induces on a
region as a block of a matrix, and take the line `i = 0` on the generators themselves. All of them
are the official complexes and maps.

## Main definitions

* `Published3.Links.KnotRegions.hookEquiv`: the free module as the chains of the subcomplex.
* `Published3.Links.KnotRegions.columnEquiv`: the generators as the basis of the line `i = 0`.

## Main results

* `Published3.Links.KnotRegions.hookEquiv_hookDifferential`
* `Published3.Links.KnotRegions.onRegion_eq`
* `Published3.Links.KnotRegions.swap_eq`
* `Published3.Links.KnotRegions.knotColumn_eq`
-/

open Finsupp KnotFloer KnotFloer.SurgeryFormula

noncomputable section

namespace Published3.Links.KnotRegions

/-- The coefficient ring `F₂[U]`. -/
private abbrev R : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {G G' : Type*}

/-- **Exchanging the basepoints.** The exchanged complex of the proofs is the official one. -/
theorem swap_eq (C : KnotComplex G) : C.swap = exchangeBasepoints C := rfl

/-- **Maps of regions.** The map of a region that a map over `F₂[U]` induces is the official one. -/
theorem onRegion_eq (C : KnotComplex G) (C' : KnotComplex G') {S : Set (ℤ × ℤ)}
    (hS : S.OrdConnected) (f : (G →₀ R) →ₗ[R] (G' →₀ R)) :
    onRegion C C' S f = Published3.regionMap C C' hS f := by
  refine lhom_ext_one fun p => ?_
  simp [Published3.regionMap, block, FloerAnalysis.Surgery.infinityMap_single]

/-- The generators as the basis elements `[x, 0]` of the line `i = 0`. -/
def columnEquiv {G : Type} (C : KnotComplex G) :
    (knotColumn C).Generator ≃ (Published2.KnotComplex.column C).Generator where
  toFun x := ⟨(x, 0), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.2.symm)

/-- **The knot filtration.** The column of the proofs is the official filtered complex: the
generators correspond, with their gradings, their levels and the entries of the differential. -/
theorem knotColumn_eq {G : Type} (C : KnotComplex G) (x y : (knotColumn C).Generator) :
    (Published2.KnotComplex.column C).maslov (columnEquiv C x) = (knotColumn C).maslov x ∧
      (Published2.KnotComplex.column C).level (columnEquiv C x) = (knotColumn C).level x ∧
      (Published2.KnotComplex.column C).d (single (columnEquiv C x) 1) (columnEquiv C y) =
        (knotColumn C).d (single x 1) y :=
  ⟨add_eq_left.2 (mul_zero 2), zero_add _,
    (projection_apply_single _ _ _ _ _).trans
      (FloerAnalysis.Surgery.columnDifferential_single _ x y).symm⟩

section Hook

variable (C : KnotComplex G) (s : ℤ)

/-- The subcomplex `C{i ≤ 0, j ≤ s}`. -/
abbrev hookComplex : GradedUComplex (G × ℤ) :=
  region C (Set.Iic (0, s)) Set.ordConnected_Iic

/-- A term `U ^ k · v` of the free module as the basis element `[v, -max (0, A v - s) - k]`. -/
def hookMap : (G →₀ R) →ₗ[ZMod 2] (hookComplex C s).Chain :=
  lsubtypeDomain (hookComplex C s).basis ∘ₗ (toInfinity 0).toZModLinearMap 2 ∘ₗ
    (hookInclusion C.alexander s).restrictScalars (ZMod 2)

variable {C s}

/-- The coefficients of an element of the free module, read on the full complex. -/
theorem toInfinity_hookInclusion_apply (u : G →₀ R) (v : G) (b : ℤ) :
    toInfinity 0 (hookInclusion C.alexander s u) (v, b) =
      if b ≤ 0 ∧ b + C.alexander v ≤ s then
        (u v).coeff (single 0 (-b - (C.alexander v - s).toNat).toNat) else 0 := by
  classical
  rw [toInfinity_apply_eq, hookInclusion_apply, MvPolynomial.coeff_monomial_mul', one_mul]
  simp only [hookExponent, zero_sub, ← ite_and]
  refine if_congr ?_ ?_ rfl
  · rw [Finsupp.single_le_iff]
    simp only [single_eq_same]
    omega
  · congr 1
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0, Finsupp.tsub_apply]
    simp only [single_eq_same]
    omega

/-- The terms of an element of the free module lie in the subcomplex. -/
theorem mapDomain_hookMap (u : G →₀ R) :
    mapDomain Subtype.val (hookMap C s u) = toInfinity 0 (hookInclusion C.alexander s u) := by
  classical
  have h := extendDomain_subtypeDomain (P := (· ∈ (hookComplex C s).basis))
    (toInfinity 0 (hookInclusion C.alexander s u)) fun p hp => by
      rw [mem_support_iff, toInfinity_hookInclusion_apply] at hp
      exact (ite_ne_right_iff.1 hp).1
  rw [extendDomain_eq_embDomain_subtype, embDomain_eq_mapDomain] at h
  exact h

/-- **The free module is the subcomplex.** -/
theorem bijective_hookMap : Function.Bijective (hookMap C s) := by
  refine ⟨fun u w h => ?_, fun w => ?_⟩
  · exact hookInclusion_injective (toInfinity_injective 0 (by
      rw [← mapDomain_hookMap, ← mapDomain_hookMap, h]))
  · induction w using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add u w hu hw =>
      obtain ⟨u, rfl⟩ := hu
      obtain ⟨w, rfl⟩ := hw
      exact ⟨u + w, map_add _ _ _⟩
    | single p c =>
      refine ⟨single p.1.1 (MvPolynomial.monomial
        (single 0 (-p.1.2 - (C.alexander p.1.1 - s).toNat).toNat) c), ?_⟩
      refine mapDomain_injective Subtype.val_injective ?_
      obtain ⟨h₀, h₁⟩ : p.1.2 ≤ 0 ∧ p.1.2 + C.alexander p.1.1 ≤ s := p.2
      rw [mapDomain_hookMap, mapDomain_single, hookInclusion, linearCombination_single, smul_single,
        smul_eq_mul, MvPolynomial.monomial_mul, mul_one, toInfinity_single_monomial]
      refine congrArg (fun q => single q c) (Prod.ext rfl ?_)
      simp only [hookExponent, Finsupp.add_apply, single_eq_same]
      omega

variable (C s) in
/-- The free module on the generators as the chains of the subcomplex `C{i ≤ 0, j ≤ s}`. -/
def hookEquiv : (G →₀ R) ≃ₗ[ZMod 2] (hookComplex C s).Chain :=
  LinearEquiv.ofBijective (hookMap C s) bijective_hookMap

/-- **The differential of the model** is that of the subcomplex `C{i ≤ 0, j ≤ s}`. -/
theorem hookEquiv_hookDifferential (u : G →₀ R) :
    hookEquiv C s (hookDifferential s C u) =
      (region C (Set.Iic (0, s)) Set.ordConnected_Iic).differential (hookEquiv C s u) := by
  have h := LinearMap.congr_fun (hookInclusion_comp_hookDifferential s C) u
  simp only [LinearMap.comp_apply] at h
  refine Eq.trans ?_ (congrArg (fun w => lsubtypeDomain (R := ZMod 2) (hookComplex C s).basis
    (infinityDifferential C.differential w)) (mapDomain_hookMap u)).symm
  rw [infinityDifferential_toInfinity, ← h]
  rfl

/-- The variable acts on the model as on the subcomplex. -/
theorem hookEquiv_X_smul (u : G →₀ R) :
    hookEquiv C s ((MvPolynomial.X 0 : R) • u) =
      (region C (Set.Iic (0, s)) Set.ordConnected_Iic).U (hookEquiv C s u) := by
  refine Eq.trans ?_ (congrArg (fun w => lsubtypeDomain (R := ZMod 2) (hookComplex C s).basis
    (infinityShift G 1 w)) (mapDomain_hookMap u)).symm
  have h : toInfinity (0 - 1) (hookInclusion C.alexander s u) =
      toInfinity 0 (hookInclusion C.alexander s ((MvPolynomial.X 0 : R) • u)) := by
    rw [map_smul, MvPolynomial.X, toInfinity_monomial_smul, one_smul, single_eq_same, Nat.cast_one]
  rw [infinityShift_toInfinity, h]
  rfl

end Hook

end Published3.Links.KnotRegions
