/-
Supported families of a vector space implanted as isotopies of a manifold.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Isotopy
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Implanted isotopies

A family of diffeomorphisms supported in an open set of a vector space, read through a
parametrisation of an open set of the interior of a manifold, is an isotopy of the manifold which
fixes the boundary and every point outside the parametrised set.  No orientation of the
parametrisation is asked for.

## Main results

* `Manifold.IsSupportedFamily.exists_isFixingIsotopy`: the implanted isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The implanted isotopy.**  It reads the family through the parametrisation `q` of the open
set `q '' U` and fixes all other points. -/
theorem IsSupportedFamily.exists_isFixingIsotopy {Θ : ℝ → V → V} {q : V → M} {U : Set V}
    (h : IsSupportedFamily U Θ) (hU : IsOpen U)
    (hq : ∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ q z) (hinj : InjOn q U)
    (hint : ∀ z ∈ U, I.IsInteriorPoint (q z)) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, Lasagna.IsFixingIsotopy ψ ∧
      (∀ t, ∀ y ∉ q '' U, ψ t y = y) ∧ (∀ t, ∀ z ∈ U, ψ t (q z) = q (Θ t z)) := by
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
  let ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M := fun t =>
    { toEquiv :=
        { toFun := implantOn q U (Θ t)
          invFun := implantOn q U (Θ' t)
          left_inv := hinv' t h fun z => (hinv t z).1
          right_inv := hinv' t hΘ' fun z => (hinv t z).2 }
      contMDiff_toFun := hs1.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
      contMDiff_invFun := hs2.comp ((contMDiff_const (c := t)).prodMk contMDiff_id) }
  have hoff : ∀ t, ∀ y ∉ q '' U, ψ t y = y := fun t y hy => implantOn_of_notMem _ hy
  have hon : ∀ t, ∀ z ∈ U, ψ t (q z) = q (Θ t z) := fun t z hz => implantOn_apply hinj _ hz
  refine ⟨ψ, ⟨hs1, fun x => ?_, fun t x hx => ?_⟩, hoff, hon⟩
  · exact implantOn_of_notMem_image (C := ∅) hinj (fun z _ => h.2.1 z) (by simp)
  · refine hoff t x ?_
    rintro ⟨z, hz, rfl⟩
    rw [← I.compl_interior] at hx
    exact hx (hint z hz)

end Manifold
