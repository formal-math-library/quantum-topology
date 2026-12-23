/-
Supported families of a vector space implanted as compactly supported isotopies of a manifold.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Manifold.CompactIsotopy

/-!
# Implanted isotopies with compact support

A family of diffeomorphisms supported in an open set of a vector space, read through a
parametrisation of an open set of a manifold, is a compactly supported isotopy of the manifold.

## Main results

* `FurtherNotions.exists_isCompactlySupportedIsotopy`: the implanted isotopy.
* `FurtherNotions.isCompactlySupportedIsotopy_trans`: isotopies are composed stage by stage.
-/

open Set Function Manifold
open scoped Manifold ContDiff

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Compactly supported isotopies are composed stage by stage. -/
theorem isCompactlySupportedIsotopy_trans {ψ ψ' : ℝ → M ≃ₘ⟮I, I⟯ M}
    (h : IsCompactlySupportedIsotopy I ψ) (h' : IsCompactlySupportedIsotopy I ψ') :
    IsCompactlySupportedIsotopy I fun t => (ψ t).trans (ψ' t) := by
  obtain ⟨h1, h2, K, hK, h3⟩ := h
  obtain ⟨h1', h2', K', hK', h3'⟩ := h'
  refine ⟨h1'.comp (contMDiff_fst.prodMk h1), by simp only [h2, h2']; rfl, K ∪ K',
    hK.union hK', fun t x hx => ?_⟩
  rw [Diffeomorph.coe_trans, comp_apply, h3 t x fun h => hx (Or.inl h),
    h3' t x fun h => hx (Or.inr h)]

variable [T2Space M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The implanted isotopy.**  It reads the family through the parametrisation `q` of the open set
`q '' U` and fixes all other points. -/
theorem exists_isCompactlySupportedIsotopy {Θ : ℝ → V → V} {q : V → M} {U : Set V}
    (h : IsSupportedFamily U Θ) (hU : IsOpen U)
    (hq : ∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ q z) (hinj : InjOn q U) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧ (∀ t, ∀ y ∉ q '' U, ψ t y = y) ∧
      ∀ t, ∀ z ∈ U, ψ t (q z) = q (Θ t z) := by
  obtain ⟨-, -, -, C, hC, hCU, hid⟩ := id h
  obtain ⟨Θ', hΘ', hinv⟩ := h.exists_inverse
  obtain ⟨-, -, -, C', hC', hC'U, hid'⟩ := id hΘ'
  have hs1 := contMDiff_implantOn (V := ℝ) hU hq hinj hC hCU h.1 hid fun t z hz => h.mapsTo t hz
  have hs2 := contMDiff_implantOn (V := ℝ) hU hq hinj hC' hC'U hΘ'.1 hid'
    fun t z hz => hΘ'.mapsTo t hz
  have hinv' : ∀ {A B : ℝ → V → V} (t : ℝ), IsSupportedFamily U B → (∀ z, A t (B t z) = z) →
      ∀ y, implantOn q U (A t) (implantOn q U (B t) y) = y := by
    intro A B t hB hAB y
    by_cases hy : y ∈ q '' U
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [implantOn_apply hinj _ hz, implantOn_apply hinj _ (hB.mapsTo t hz), hAB]
    · rw [implantOn_of_notMem _ hy, implantOn_of_notMem _ hy]
  let ψ : ℝ → M ≃ₘ⟮I, I⟯ M := fun t =>
    { toFun := implantOn q U (Θ t)
      invFun := implantOn q U (Θ' t)
      left_inv := hinv' t h fun z => (hinv t z).1
      right_inv := hinv' t hΘ' fun z => (hinv t z).2
      contMDiff_toFun := hs1.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
      contMDiff_invFun := hs2.comp ((contMDiff_const (c := t)).prodMk contMDiff_id) }
  refine ⟨ψ, ⟨hs1, Diffeomorph.ext fun x => ?_, q '' C, ?_, fun t x hx => ?_⟩, fun t y hy =>
    implantOn_of_notMem _ hy, fun t z hz => implantOn_apply hinj _ hz⟩
  · exact implantOn_of_notMem_image (C := ∅) hinj (fun z _ => h.2.1 z) (by simp)
  · exact hC.image_of_continuousOn fun z hz =>
      (hq z (hCU hz)).contMDiffAt.continuousAt.continuousWithinAt
  · exact implantOn_of_notMem_image hinj (hid t) hx

end FurtherNotions
