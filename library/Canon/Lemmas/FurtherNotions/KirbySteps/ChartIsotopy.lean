/-
Framed links moved by a family of diffeomorphisms of a chart.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# Isotopies of framed links in a chart

A family of diffeomorphisms with compact support in an open set of a vector space, read through a
parametrisation of an open set of a manifold, moves the framed links of the manifold.

## Main results

* `FurtherNotions.exists_isotopicB_of_isSupportedFamily`: the moved link is isotopic to the given one.
-/

open Set Function Manifold Skein
open scoped Manifold ContDiff

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Isotopies in a chart.**  A family `Θ` supported in the open set `U`, read through the
parametrisation `q` of an open set of the manifold, carries a framed link `L` to an isotopic one. -/
theorem exists_isotopicB_of_isSupportedFamily {Θ : ℝ → V → V} {q : V → M} {U : Set V}
    (h : IsSupportedFamily U Θ) (hU : IsOpen U)
    (hq : ∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ q z) (hinj : InjOn q U)
    (L : FramedLink I M) :
    ∃ L' : FramedLink I M, L.IsotopicB L' ∧ (∀ z ∈ U, q (Θ 1 z) ∈ L' ↔ q z ∈ L) ∧
      ∀ x ∉ q '' U, x ∈ L' ↔ x ∈ L := by
  have := L.t2Space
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
  have hGF := fun t => hinv' t h fun z => (hinv t z).1
  have hFG := fun t => hinv' t hΘ' fun z => (hinv t z).2
  have hF : ∀ t, ContMDiff I I ∞ (implantOn q U (Θ t)) := fun t =>
    hs1.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  have hG : ∀ t, ContMDiff I I ∞ (implantOn q U (Θ' t)) := fun t =>
    hs2.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let L' : FramedLink I M :=
    { isManifold := L.isManifold
      t2Space := L.t2Space
      carrier := implantOn q U (Θ 1) '' L
      exists_bands := by
        refine L.exists_bands_image (hF 1) (LeftInverse.injective (hGF 1)).injOn
          (fun x _ => injective_mfderiv_of_leftInverse ((hF 1).mdifferentiable hn x)
            ((hG 1).mdifferentiable hn _) (hGF 1)) fun x hx => ?_
        obtain ⟨n, b, hb, hL⟩ := L.exists_bands
        have hx' : x ∈ bandSet b := hL ▸ hx
        obtain ⟨i, s, t, ht, rfl⟩ := hx'
        exact isInteriorPoint_of_rightInverse ((hF 1).mdifferentiable hn)
          ((hG 1).mdifferentiable hn) (hGF 1) (hFG 1) (hb.2.2.2.2 i s t ht) }
  have hmem : ∀ x, implantOn q U (Θ 1) x ∈ L' ↔ x ∈ L := fun x =>
    (LeftInverse.injective (hGF 1)).mem_set_image (s := (L : Set M))
  refine ⟨L', (FramedLink.bandIsotopic_of_inverse_families (L := L)
    (fun t => implantOn q U (Θ t)) (fun t => implantOn q U (Θ' t)) hs1 (fun t _ => hG t)
    (fun t _ => hGF t) (fun t _ => hFG t) ?_ rfl).isotopic, fun z hz => ?_, fun x hx => ?_⟩
  · have h0 : implantOn q U (Θ 0) = id := funext fun x =>
      implantOn_of_notMem_image (C := ∅) hinj (fun z _ => h.2.1 z) (by simp)
    rw [h0, image_id]
  · rw [← hmem, implantOn_apply hinj _ hz]
  · rw [← hmem, implantOn_of_notMem _ hx]

end FurtherNotions
