/-
The Euler characteristics on the Hilbert schemes of the plane as sums over the fixed points.
-/
import Canon.AlgebraicGeometry.HilbertScheme.FixedPoints
import Canon.Lemmas.FurtherNotions.HilbertAction.EulerCharacteristic.ExteriorForms
import Canon.Lemmas.FurtherNotions.HilbertAction.EulerCharacteristic.Skyscrapers
import Canon.Lemmas.FurtherNotions.HilbertAction.FixedPointExpansion

/-!
# Localisation of the Euler characteristics

The equivariant Euler characteristic of a coherent sheaf on the Hilbert scheme is a sum over the
fixed points.  So is the generating polynomial of the Euler characteristics of its products with
the exterior powers of the dual of the tautological bundle.

## Main definitions and results

* `Supplements.HilbertKTheory.eulerCharacteristic_eq_sum`: the sum over the fixed points.
* `Supplements.HilbertKTheory.eulerPolynomial q t F`: the generating polynomial for `F`.
* `Supplements.HilbertKTheory.exteriorEulerSeries_eq`: the linear function of the K-theory with
  these values is `HilbertScheme.exteriorEulerSeries`.
-/

noncomputable section

open CategoryTheory Polynomial

namespace Supplements.HilbertKTheory

open Functions Site YoungDiagram

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] {q t : K} {F : Site {n} ⥤ ModuleCat.{0} ℂ}

open scoped Classical in
/-- The Euler characteristic is the sum over the fixed points. -/
theorem eulerCharacteristic_eq_sum (hqt : AlgebraicIndependent ℚ ![q, t])
    {χ : FixedFlag {n} → (Site {n} ⥤ ModuleCat.{0} ℂ) → K} (hχ : ∀ c, IsAdditive q t (χ c))
    (hχ' : ∀ c c', χ c c'.skyscraper = if c = c' then 1 else 0) (hF : IsCoherent F) :
    eulerCharacteristic q t F = ∑ ν : ofCard n, χ (diagramFlag ν) F := by
  have := Fintype.ofFinite (FixedFlag {n})
  rw [(isAdditive_eulerCharacteristic hqt).eq_sum_skyscraper hqt hχ hχ' hF,
    ← (Equiv.ofBijective _ bijective_diagramFlag).sum_comp]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Equiv.ofBijective_apply, eulerCharacteristic_skyscraper hqt, smul_eq_mul, mul_one]

variable (q t) in
/-- The generating polynomial of the Euler characteristics of the products of a sheaf with the
exterior powers of the dual of the tautological bundle. -/
def eulerPolynomial (F : Site {n} ⥤ ModuleCat.{0} ℂ) : K[X] :=
  ∑ i ∈ Finset.range (n + 1), C (eulerCharacteristic q t (exteriorForms n i F)) * (-X) ^ i

open scoped Classical in
/-- The generating polynomial is a sum over the fixed points. -/
theorem eulerPolynomial_eq_sum (hqt : AlgebraicIndependent ℚ ![q, t])
    {χ : FixedFlag {n} → (Site {n} ⥤ ModuleCat.{0} ℂ) → K} (hχ : ∀ c, IsAdditive q t (χ c) ∧
      (∀ F G, IsCoherent F → IsCoherent G → IsoOver c.frames F G → χ c F = χ c G) ∧
      ∀ c', χ c c'.skyscraper = if c = c' then 1 else 0) (hF : IsCoherent F) :
    eulerPolynomial q t F = ∑ ν : ofCard n, χ (diagramFlag ν) F •
      ∏ b ∈ ν.1.cells, (1 - C (q ^ b.2 * t ^ b.1) * X) := by
  have h1 (i : ℕ) : eulerCharacteristic q t (exteriorForms n i F) = ∑ ν : ofCard n,
      (∑ S ∈ ν.1.cells.powersetCard i, ∏ b ∈ S, q ^ b.2 * t ^ b.1) * χ (diagramFlag ν) F := by
    rw [eulerCharacteristic_eq_sum hqt (fun c => (hχ c).1) (fun c => (hχ c).2.2)
      (hF.exteriorForms (Finset.mem_singleton_self n) i)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [(hχ _).1.eq_exteriorForms (hqt.ne_zero 0) (hqt.ne_zero 1) (hχ _).2.1 hF
      (Finset.mem_singleton_self n) ⟨_, mem_frames (Finset.mem_singleton_self ν.1)⟩
      (mem_ofCard.1 ν.2) i]
    simp [Functions.degree]
  have h2 (ν : ofCard n) : ∏ b ∈ ν.1.cells, (1 - C (q ^ b.2 * t ^ b.1) * X) =
      ∑ i ∈ Finset.range (n + 1),
        C (∑ S ∈ ν.1.cells.powersetCard i, ∏ b ∈ S, q ^ b.2 * t ^ b.1) * (-X) ^ i := by
    simp only [sub_eq_add_neg, Finset.prod_one_add]
    rw [Finset.sum_powerset, show ν.1.cells.card = n from mem_ofCard.1 ν.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [← mul_neg]
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hS).2, map_prod]
  simp only [eulerPolynomial, h1, map_sum (C : K →+* K[X]) _ (Finset.univ : Finset (ofCard n)),
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [h2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, C_mul, smul_eq_C_mul]
  ring

omit [CharZero K] in
/-- A linear function of the K-theory is determined by its values at the coherent sheaves. -/
theorem linearMap_ext_sheafClass {V : Type*} [AddCommGroup V] [Module K V]
    {φ ψ : HilbertKTheory q t →ₗ[K] V} (h : ∀ n (F : Site {n} ⥤ ModuleCat.{0} ℂ), IsCoherent F →
      φ (.of (fun d => KTheory q t {d}) n (sheafClass q t F)) =
        ψ (.of (fun d => KTheory q t {d}) n (sheafClass q t F))) : φ = ψ := by
  refine DirectSum.linearMap_ext _ fun n => LinearMap.ext fun x => ?_
  obtain ⟨r, rfl⟩ := KTheory.mk_surjective q t x
  let ι := DirectSum.lof K ℕ (fun d => KTheory q t {d}) n ∘ₗ KTheory.mk q t {n}
  refine DFunLike.congr_fun (f := φ ∘ₗ ι) (g := ψ ∘ₗ ι)
    (Finsupp.lhom_ext' fun F => LinearMap.ext_ring ?_) r
  have h1 := h n F.1 F.2
  rw [sheafClass, dif_pos F.2] at h1
  exact h1

/-- There is exactly one linear function of the K-theory with the values `∑ (-a)^i χ(F ⊗ Λ^i V^∨)`
at the coherent sheaves `F`. -/
theorem existsUnique_eulerPolynomial (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃! φ : HilbertKTheory q t →ₗ[K] K[X], ∀ n (F : Site {n} ⥤ ModuleCat.{0} ℂ), IsCoherent F →
      φ (.of (fun d => KTheory q t {d}) n (sheafClass q t F)) = eulerPolynomial q t F := by
  classical
  choose χ hχ using exists_pointFunctions hqt
  choose ψ hψ using fun n (ν : ofCard n) => (hχ {n} (diagramFlag ν)).1.exists_linearMap
  obtain ⟨φ, hφ⟩ : ∃ φ : HilbertKTheory q t →ₗ[K] K[X], ∀ n (F : Site {n} ⥤ ModuleCat.{0} ℂ),
      IsCoherent F → φ (.of (fun d => KTheory q t {d}) n (sheafClass q t F)) =
        eulerPolynomial q t F := by
    refine ⟨DirectSum.toModule K ℕ _ fun n => ∑ ν : ofCard n, (ψ n ν).smulRight
      (∏ b ∈ ν.1.cells, (1 - C (q ^ b.2 * t ^ b.1) * X)), fun n F hF => ?_⟩
    refine (DirectSum.toModule_lof K n _).trans ?_
    rw [eulerPolynomial_eq_sum hqt (hχ {n}) hF, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun ν _ => by rw [LinearMap.smulRight_apply, hψ n ν F hF]
  exact ⟨φ, hφ, fun φ' hφ' =>
    linearMap_ext_sheafClass fun n F hF => (hφ' n F hF).trans (hφ n F hF).symm⟩

/-- **The sum over the fixed points is the equivariant Euler characteristic**: the linear function
with the values `∑ (-a)^i χ(F ⊗ Λ^i V^∨)` at the coherent sheaves `F` takes the class with the
coefficients `c` at the fixed points to `HilbertScheme.exteriorEulerSeries q t c`. -/
theorem exteriorEulerSeries_eq (hqt : AlgebraicIndependent ℚ ![q, t])
    {φ : HilbertKTheory q t →ₗ[K] K[X]} (hφ : ∀ n (F : Site {n} ⥤ ModuleCat.{0} ℂ), IsCoherent F →
      φ (.of (fun d => KTheory q t {d}) n (sheafClass q t F)) = eulerPolynomial q t F)
    (c : YoungDiagram →₀ K) : HilbertScheme.exteriorEulerSeries q t c =
      φ (Finsupp.linearCombination K (fixedPointClass q t) c) := by
  classical
  rw [HilbertScheme.exteriorEulerSeries, Finsupp.apply_linearCombination]
  refine congrArg (Finsupp.linearCombination K · c) (funext fun μ => ?_)
  obtain ⟨χ, hχ⟩ := exists_pointFunctions hqt {μ.card}
  let ν : ofCard μ.card := ⟨μ, mem_ofCard.2 rfl⟩
  have h := hφ _ _ (diagramFlag ν).isCoherent_skyscraper
  rw [eulerPolynomial_eq_sum hqt hχ (diagramFlag ν).isCoherent_skyscraper,
    Finset.sum_eq_single ν (fun ν' _ h' => by
      rw [(hχ _).2.2, if_neg (bijective_diagramFlag.1.ne h'), zero_smul]) (by simp),
    (hχ _).2.2, if_pos rfl, one_smul] at h
  exact h.symm.trans (congrArg φ (lof_skyscraper ν))

end Supplements.HilbertKTheory

end
