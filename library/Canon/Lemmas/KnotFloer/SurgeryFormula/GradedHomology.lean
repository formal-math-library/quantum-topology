/-
Maps of complexes on graded bases and the graded pieces of their homology.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereTower

/-!
# Graded equivalences of homology modules from chain maps

A homogeneous map of degree `c` between complexes on graded bases that commutes with the
differentials and the variables, and is bijective on homology, gives an isomorphism of the
homology modules over `F₂[U]` that carries the piece of degree `k` onto that of degree `k + c`.

## Main results

* `SurgeryFormula.exists_linearEquiv_of_quasiIso`: the isomorphism on classes of cycles.
* `SurgeryFormula.exists_gradedEquiv_of_quasiIso`, `hasRelativelyGradedEquiv_of_quasiIso`: it
  keeps the graded pieces.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology
open scoped Polynomial

namespace KnotFloer.SurgeryFormula

variable {B B' : Type*} {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)}
  {U' δ' : Module.End (ZMod 2) (B' →₀ ZMod 2)} {gr : B → ℤ} {gr' : B' → ℤ}

/-- A map commuting with differentials and variables that is bijective on homology gives an
isomorphism of the homology modules. -/
theorem exists_linearEquiv_of_quasiIso (h : Commute U δ) (h' : Commute U' δ')
    (f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) (hfd : ∀ v, f (δ v) = δ' (f v))
    (hfU : ∀ v, f (U v) = U' (f v))
    (hinj : ∀ v, δ v = 0 → f v ∈ LinearMap.range δ' → v ∈ LinearMap.range δ)
    (hsurj : ∀ w, δ' w = 0 → ∃ v, δ v = 0 ∧ f v - w ∈ LinearMap.range δ') :
    ∃ Φ : polynomialHomology U δ ≃ₗ[(ZMod 2)[X]] polynomialHomology U' δ',
      ∀ v hv, Φ (cycleClass h v hv) =
        cycleClass h' (f v) (by rw [← hfd, hv, map_zero]) := by
  obtain ⟨Φ, hΦ⟩ := FloerAnalysis.PolynomialHomology.exists_map h h' f
    (fun v hv => by rw [← hfd, hv, map_zero]) (fun v => ⟨f v, (hfd v).symm⟩)
    fun v _ => by rw [hfU, sub_self]; exact zero_mem _
  refine ⟨LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).2 fun a ha => ?_,
    fun b => ?_⟩, hΦ⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h a
    rw [hΦ] at ha
    exact (cycleClass_eq_zero h).2 (hinj v hv ((cycleClass_eq_zero h').1 ha))
  · obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq h' b
    obtain ⟨v, hv, hvw⟩ := hsurj w hw
    exact ⟨cycleClass h v hv, (hΦ v hv).trans (cycleClass_eq h' hvw)⟩

/-- A homogeneous map that is bijective on homology carries the pieces onto those of the shifted
degrees. -/
theorem exists_gradedEquiv_of_quasiIso {c : ℤ} (h : Commute U δ) (h' : Commute U' δ')
    (hδ : IsHomogeneous gr gr (-1) δ) (hδ' : IsHomogeneous gr' gr' (-1) δ')
    (f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) (hfd : ∀ v, f (δ v) = δ' (f v))
    (hfU : ∀ v, f (U v) = U' (f v)) (hf : IsHomogeneous gr gr' c f)
    (hinj : ∀ v, δ v = 0 → f v ∈ LinearMap.range δ' → v ∈ LinearMap.range δ)
    (hsurj : ∀ w, δ' w = 0 → ∃ v, δ v = 0 ∧ f v - w ∈ LinearMap.range δ') :
    ∃ φ : polynomialHomology U δ ≃ₗ[(ZMod 2)[X]] polynomialHomology U' δ',
      ∀ k a, a ∈ homologyPiece U δ gr k ↔ φ a ∈ homologyPiece U' δ' gr' (k + c) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_of_quasiIso h h' f hfd hfU hinj hsurj
  refine ⟨Φ, fun k a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece h ha
    rw [hΦ]
    exact cycleClass_mem_piece h' (apply_mem_supported hf hs)
  · obtain ⟨w, hw, hs, hwa⟩ := exists_of_mem_piece h' ha
    obtain ⟨v, hv, e, he⟩ := hsurj w hw
    have hv' : δ (v.filter (gr · = k)) = 0 := by
      rw [← filter_apply hδ, hv, Finsupp.filter_zero]
    have hfv : f (v.filter (gr · = k)) - w ∈ LinearMap.range δ' := by
      refine ⟨e.filter (gr' · = k + c + 1), ?_⟩
      rw [← filter_apply hδ', he, add_neg_cancel_right, filter_sub, filter_apply hf,
        (filter_eq_self_iff (fun q => gr' q = k + c) w).2
          fun q hq => hs (mem_support_iff.2 hq)]
    have : a = cycleClass h (v.filter (gr · = k)) hv' := by
      apply Φ.injective
      rw [← hwa, hΦ]
      exact (cycleClass_eq h' hfv).symm
    rw [this]
    refine cycleClass_mem_piece h fun q hq => ?_
    rw [Finset.mem_coe, support_filter] at hq
    exact (Finset.mem_filter.1 hq).2

/-- A homogeneous map that is bijective on homology keeps the graded pieces. -/
theorem hasRelativelyGradedEquiv_of_quasiIso {c : ℤ} (h : Commute U δ) (h' : Commute U' δ')
    (hδ : IsHomogeneous gr gr (-1) δ) (hδ' : IsHomogeneous gr' gr' (-1) δ')
    (f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) (hfd : ∀ v, f (δ v) = δ' (f v))
    (hfU : ∀ v, f (U v) = U' (f v)) (hf : IsHomogeneous gr gr' c f)
    (hinj : ∀ v, δ v = 0 → f v ∈ LinearMap.range δ' → v ∈ LinearMap.range δ)
    (hsurj : ∀ w, δ' w = 0 → ∃ v, δ v = 0 ∧ f v - w ∈ LinearMap.range δ') :
    HasRelativelyGradedEquiv (R := ZMod 2) (homologyPiece U δ gr) (homologyPiece U' δ' gr') :=
  let ⟨φ, hφ⟩ := exists_gradedEquiv_of_quasiIso h h' hδ hδ' f hfd hfU hf hinj hsurj
  ⟨φ, c, hφ⟩

end KnotFloer.SurgeryFormula
