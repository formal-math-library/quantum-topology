/-
The coefficients of a differential over a polynomial ring.
-/
import Canon.Lemmas.FloerAnalysis.LINK.SquareVanishing
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.Width

/-!
# The coefficients of a differential

An endomorphism of a free module over a polynomial ring with coefficients in the field with two
elements is a sum of monomials times endomorphisms of the vector space of the same generators.  When
its square is zero the coefficients of the variables commute with the constant one.  So they carry
cycles of the constant coefficient to cycles.

## Main definitions

* `FurtherProofs.TautFoliation.coefficientMap`: the coefficient of a monomial.

## Main results

* `FurtherProofs.TautFoliation.coefficientMap_comp_comm`: the coefficients of the variables.
* `FurtherProofs.TautFoliation.HasWidth.prod_apply_mem_range`: their composites.
-/

open FloerAnalysis FloerAnalysis.Link MvPolynomial

noncomputable section

namespace FurtherProofs.TautFoliation

variable {G : Type*} {k : ℕ}
  {δ : (G →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
    (G →₀ MvPolynomial (Fin k) (ZMod 2))}

/-- The coefficient of a monomial in an endomorphism. -/
def coefficientMap (δ : (G →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
    (G →₀ MvPolynomial (Fin k) (ZMod 2))) (e : Fin k →₀ ℕ) :
    (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    (δ (Finsupp.single x 1)).mapRange (coeff e) (coeff_zero e)

/-- The entries of a coefficient are the coefficients of the entries. -/
@[simp]
theorem coefficientMap_single_apply (e : Fin k →₀ ℕ) (x y : G) :
    coefficientMap δ e (Finsupp.single x 1) y = coeff e (δ (Finsupp.single x 1) y) := by
  rw [coefficientMap, Finsupp.linearCombination_single, one_smul, Finsupp.mapRange_apply]

/-- **The coefficients of the variables commute with the constant one** when the square is zero. -/
theorem coefficientMap_comp_comm [Finite G] (h : δ ∘ₗ δ = 0) (i : Fin k) :
    coefficientMap δ (Finsupp.single i 1) ∘ₗ coefficientMap δ 0 =
      coefficientMap δ 0 ∘ₗ coefficientMap δ (Finsupp.single i 1) := by
  classical
  have := Fintype.ofFinite G
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
  have h0 := congrArg (coeff (Finsupp.single i 1))
    (DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single x 1)) z)
  rw [LinearMap.comp_apply, comp_apply_single, coeff_sum] at h0
  simp only [coeff_single_one_mul, Finset.sum_add_distrib, constantCoeff_eq, LinearMap.zero_apply,
    Finsupp.zero_apply, coeff_zero] at h0
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, comp_apply_single,
    coefficientMap_single_apply]
  rw [← sub_eq_zero, CharTwo.sub_eq_add, h0]

/-- **A composite of many coefficients carries cycles to boundaries.**  When the coefficients of the
variables raise the degree by one and the homology of the constant coefficient has width at most
`n`, a composite of more than `n` of them carries a homogeneous cycle to a boundary. -/
theorem HasWidth.prod_apply_mem_range [Finite G] {deg : G → G → ℤ → Prop} {n : ℤ}
    (hw : HasWidth (coefficientMap δ 0) deg n) (h : δ ∘ₗ δ = 0)
    (htrans : ∀ x y z a b, deg x y a → deg y z b → deg x z (a + b))
    (hdeg : ∀ i x y, coeff (Finsupp.single i 1) (δ (Finsupp.single x 1) y) ≠ 0 → deg y x 1)
    {u : G →₀ ZMod 2} (hu : coefficientMap δ 0 u = 0)
    (hh : ∀ x ∈ u.support, ∀ y ∈ u.support, deg x y 0) {l : List (Fin k)} (hl : n < l.length) :
    (l.map fun i => coefficientMap δ (Finsupp.single i 1)).prod u ∈
      LinearMap.range (coefficientMap δ 0) := by
  have hcomm : Commute (l.map fun i => coefficientMap δ (Finsupp.single i 1)).prod
      (coefficientMap δ 0) := Commute.list_prod_left _ _ fun f hf => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
    exact coefficientMap_comp_comm h i
  have hsupp : ∀ l : List (Fin k), ∀ y ∈
      ((l.map fun i => coefficientMap δ (Finsupp.single i 1)).prod u).support,
      ∀ x ∈ u.support, deg y x l.length := by
    intro l
    induction l with
    | nil => exact hh
    | cons i l ih =>
      intro y hy x hx
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply] at hy
      obtain ⟨y', hy', hyy⟩ := exists_mem_support _ hy
      rw [Finsupp.mem_support_iff, coefficientMap_single_apply] at hyy
      rw [List.length_cons, Nat.cast_add_one, add_comm]
      exact htrans y y' x _ _ (hdeg i y' y hyy) (ih y' hy' x hx)
  by_contra hv
  refine hl.not_ge (hw _ u l.length ?_ hv hu ?_ (hsupp l))
  · rw [← Module.End.mul_apply, ← hcomm.eq, Module.End.mul_apply, hu, map_zero]
  · rintro ⟨b, rfl⟩
    exact hv ⟨(l.map fun i => coefficientMap δ (Finsupp.single i 1)).prod b, by
      rw [← Module.End.mul_apply, ← hcomm.eq, Module.End.mul_apply]⟩

end FurtherProofs.TautFoliation

end
