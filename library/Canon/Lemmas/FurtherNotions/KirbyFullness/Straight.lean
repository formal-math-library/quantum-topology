/-
Bands are isotoped to bands that are straight near a page of a box.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Crossing
import Canon.Lemmas.Skein.BandGerm

/-!
# Bands that are straight near a page

Bands are straight at a page of a box when near each of their crossings with the page they are the
products of the page coordinate with given curves.  Bands whose cores cross the page transversely
become straight by an isotopy in the box.

## Main definitions

* `FurtherNotions.KirbyFullness.IsStraightAt U χ b r γ`: near the page `r` the bands `b` are the
  products with the curves `γ j`.

## Main results

* `FurtherNotions.KirbyFullness.IsBox.exists_isStraightAt_ncard`: the isotopy.
-/

open Set Function Filter Topology Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyFullness

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {J : Set ℝ} {U : Set E2} {χ : ℝ × E2 → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {r : ℝ}
  {ι : Type*} {γ : ι → ℝ → E2}

variable (U χ b r γ) in
/-- The bands `b` are **straight** at the page `r` of the box: their cores cross the page at the
points `γ j 0`, once for each `j`, and near this crossing the band is the product with the curve
`γ j`. -/
def IsStraightAt : Prop :=
  ∃ (i : ι → Fin n) (σ : ι → ℝ) (ρ : ι → ℝ × ℝ → ℝ),
    (∀ j, ContDiffAt ℝ ∞ (ρ j) (σ j, 0) ∧ ρ j (σ j, 0) = r ∧ fderiv ℝ (ρ j) (σ j, 0) (1, 0) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (σ j, 0), b (i j) q = χ (ρ j q, γ j q.2)) ∧
    ∀ i' s, b i' (s, 0) ∈ χ '' ({r} ×ˢ U) → ∃ j, i' = i j ∧ ∃ m : ℤ, s = σ j + m

namespace IsBox

variable [T2Space M]

/-- **Straightening at a page.**  Bands whose cores cross a page of a box transversely become
straight at this page, for any given family of curves, by an isotopy in the box that keeps the page.
The number of curves is the number of crossings. -/
theorem exists_isStraightAt_ncard (h : IsBox I J U χ) (hb : IsBandGerm I b) (hr : r ∈ J)
    (ht : IsTransverseTo J U χ b r) {K : Set E2} (hK : IsCompact K) (hKU : K ⊆ U)
    (hbK : ∀ i s, b i (s, 0) ∈ χ '' ({r} ×ˢ U) → b i (s, 0) ∈ χ '' ({r} ×ˢ K))
    {γ : ∀ k, Fin k → ℝ → E2} (hγ : ∀ k j, ContDiff ℝ ∞ (γ k j))
    (hγ0 : ∀ k, Injective fun j => γ k j 0) (hγU : ∀ k j, γ k j 0 ∈ U)
    (hγ' : ∀ k j, deriv (γ k j) 0 ≠ 0) :
    ∃ F : M → M, IsIsotopyEnd I (χ '' (J ×ˢ U)) F ∧
      (∃ C, IsCompact C ∧ C ⊆ J ×ˢ U ∧ ∀ y ∉ χ '' C, F y = y) ∧
      (∀ y, F y ∈ χ '' ({r} ×ˢ U) ↔ y ∈ χ '' ({r} ×ˢ U)) ∧
      IsStraightAt U χ (fun i q => F (b i q)) r (γ (crossings U χ b r).ncard) := by
  have hfin := h.finite_crossings hb.1 hr ht hK hKU hbK
  have : Finite (crossings U χ b r) := hfin
  have e : crossings U χ b r ≃ Fin (crossings U χ b r).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  generalize (crossings U χ b r).ncard = k at e ⊢
  let i : Fin k → Fin n := fun j => (e.symm j).1.1
  let σ : Fin k → ℝ := fun j => (e.symm j).1.2
  let β : Fin k → ℝ × ℝ → ℝ × E2 := fun j q => invFunOn χ (J ×ˢ U) (b (i j) q)
  have hmem : ∀ j, b (i j) (σ j, 0) ∈ χ '' ({r} ×ˢ U) := fun j => (e.symm j).2.2
  have hsub : χ '' ({r} ×ˢ U) ⊆ χ '' (J ×ˢ U) :=
    image_mono (prod_mono (singleton_subset_iff.2 hr) subset_rfl)
  have hβ : ∀ j, ∃ x ∈ U, b (i j) (σ j, 0) = χ (r, x) ∧ β j (σ j, 0) = (r, x) := fun j => by
    obtain ⟨⟨_, x⟩, ⟨rfl, hx⟩, e⟩ := hmem j
    refine ⟨x, hx, e.symm, ?_⟩
    show invFunOn χ (J ×ˢ U) (b (i j) (σ j, 0)) = _
    rw [← e, h.injOn.leftInvOn_invFunOn ⟨hr, hx⟩]
  have hev := fun j => h.eventually_contDiffAt_coord (hb.1 (i j)) (hsub (hmem j))
  have hinj : Injective fun j => (β j (σ j, 0)).2 := fun j j' hjj => by
    obtain ⟨x, -, h1, h2⟩ := hβ j
    obtain ⟨x', -, h1', h2'⟩ := hβ j'
    have hx : x = x' := by simpa only [h2, h2'] using hjj
    rw [← hx, ← h1] at h1'
    obtain ⟨h3, m, hm⟩ := hb.2.2.2.1 _ _ _ _ h1'.symm
    refine e.symm.injective (Subtype.ext (Prod.ext h3 ?_))
    have h4 : Int.fract (σ j') = Int.fract (σ j) := by rw [hm, Int.fract_add_intCast]
    rw [Int.fract_eq_self.2 (e.symm j').2.1, Int.fract_eq_self.2 (e.symm j).2.1] at h4
    exact h4.symm
  have hβU : ∀ j, (β j (σ j, 0)).1 = r ∧ (β j (σ j, 0)).2 ∈ U := fun j => by
    obtain ⟨x, hx, -, e⟩ := hβ j
    rw [e]
    exact ⟨rfl, hx⟩
  obtain ⟨Θ, hΘ, hpage, hΘγ⟩ := exists_isSupportedFamily_page h.isOpen_fst hr h.isOpen_snd
    h.isPreconnected (b := β) (σ := σ) (fun j => (hev j).mono fun q hq => hq.2)
    (fun j => h.injective_fderiv_coord (hb.1 (i j)) (hsub (hmem j)) (hb.2.2.1 _ _))
    (fun j => ht _ _ (hmem j)) (fun j => (hβU j).1) hinj (fun j => (hβU j).2) (hγ k) (hγ0 k) (hγU k)
    (hγ' k)
  obtain ⟨F, hF, hFΘ, C, hC, hCU, hFC⟩ := h.exists_isIsotopyEnd hΘ
  have hFp : ∀ y, F y ∈ χ '' ({r} ×ˢ U) ↔ y ∈ χ '' ({r} ×ˢ U) := fun y => by
    have key : ∀ {w}, w ∈ J ×ˢ U → (χ w ∈ χ '' ({r} ×ˢ U) ↔ w.1 = r) := fun {w} hw => by
      refine ⟨?_, fun h1 => ⟨w, ⟨h1, hw.2⟩, rfl⟩⟩
      rintro ⟨w', ⟨hw1, hw2⟩, e⟩
      rw [← h.injOn ⟨mem_singleton_iff.1 hw1 ▸ hr, hw2⟩ hw e]
      exact hw1
    by_cases hy : y ∈ χ '' (J ×ˢ U)
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hFΘ z hz, key (hΘ.mapsTo 1 hz), key hz, hpage]
    · rw [hFC _ fun h => hy (image_mono hCU h)]
  refine ⟨F, hF, ⟨C, hC, hCU, hFC⟩, hFp, i, σ, fun j q => (β j q).1,
    fun j => ⟨?_, (hβU j).1, ?_, ?_⟩, fun i' s hs => ?_⟩
  · exact contDiff_fst.contDiffAt.comp _ (hev j).self_of_nhds.2
  · have h1 : HasFDerivAt (fun q => (β j q).1) _ (σ j, 0) :=
      hasFDerivAt_fst.comp _ ((hev j).self_of_nhds.2.differentiableAt (by simp)).hasFDerivAt
    rw [h1.fderiv]
    exact ht _ _ (hmem j)
  · filter_upwards [hev j, hΘγ j] with q h1 h2
    show F (b (i j) q) = _
    rw [← h2, ← hFΘ _ (invFunOn_mem h1.1)]
    exact congrArg F (invFunOn_eq h1.1).symm
  · have hmem' : ((i', Int.fract s) : Fin n × ℝ) ∈ crossings U χ b r := by
      refine ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩
      have h1 : b i' (Int.fract s, 0) = b i' (s, 0) := by
        rw [← apply_add_int_of_periodic (hb.2.1 i') ⌊s⌋ (Int.fract s) 0, Int.fract_add_floor]
      show b i' (Int.fract s, 0) ∈ _
      rw [h1]
      exact (hFp _).1 hs
    refine ⟨e ⟨_, hmem'⟩, ?_, ⌊s⌋, ?_⟩
    · show i' = (e.symm (e _)).1.1
      rw [e.symm_apply_apply]
    · show s = (e.symm (e _)).1.2 + _
      rw [e.symm_apply_apply, Int.fract_add_floor]

end IsBox

end FurtherNotions.KirbyFullness

end
