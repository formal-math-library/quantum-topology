/-
A neighbourhood of two regions and the circle between them, cut into two sides.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateRegions
import Mathlib.Topology.Separation.Regular

/-!
# A neighbourhood cut into two sides

Two arcs of a circle with the same ends and nothing else in common make up the circle.  Two closed
regions on the two sides of a circle have, together with the circle, a neighbourhood whose part
off the circle splits into two open sets, one with the positive heights.

## Main results

* `FloerTheory.AbsoluteGrading.range_subset_arcs`: the two arcs make up the circle.
* `FloerTheory.AbsoluteGrading.exists_two_sided_nhds`: the neighbourhood.
-/

open scoped Topology Real
open Set Function Filter

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*}

/-- **Two arcs with the same ends make up the circle.** -/
theorem range_subset_arcs {δ : ℝ → S} (hp : Periodic δ (2 * π))
    (hi : ∀ s t, δ s = δ t → ∃ k : ℤ, s - t = k * (2 * π)) {c c' e e' : ℝ} (hc : c < c')
    (hc' : c' < c + 2 * π) (he : e < e') (he' : e' < e + 2 * π)
    (hset : ({δ c, δ c'} : Set S) = {δ e, δ e'})
    (hd : Disjoint (δ '' Ioo c c') (δ '' Ioo e e')) :
    range δ ⊆ δ '' Icc c c' ∪ δ '' Icc e e' := by
  rcases pair_eq_pair_iff.1 hset with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the arcs would be the same
    exfalso
    obtain ⟨n, hn⟩ := hi _ _ h1
    obtain ⟨m, hm⟩ := hi _ _ h2
    have hnm : (n : ℝ) - m < (1 : ℤ) ∧ ((-1 : ℤ) : ℝ) < (n : ℝ) - m := by
      constructor
      · refine lt_of_mul_lt_mul_right (a := 2 * π) ?_ Real.two_pi_pos.le
        push_cast
        linarith
      · refine lt_of_mul_lt_mul_right (a := 2 * π) ?_ Real.two_pi_pos.le
        push_cast
        linarith
    obtain rfl : m = n := by
      have h3 : n - m < 1 := by exact_mod_cast hnm.1
      have h4 : -1 < n - m := by exact_mod_cast hnm.2
      omega
    refine disjoint_left.1 hd ⟨(c + c') / 2, ⟨by linarith, by linarith⟩, rfl⟩
      ⟨(c + c') / 2 + ((-m : ℤ) : ℝ) * (2 * π),
        ⟨by push_cast; linarith, by push_cast; linarith⟩, hp.int_mul _ _⟩
  · obtain ⟨n, hn⟩ := hi _ _ h1
    obtain ⟨m, hm⟩ := hi _ _ h2
    have hmn : ((0 : ℤ) : ℝ) < (m : ℝ) - n ∧ (m : ℝ) - n < (2 : ℤ) := by
      constructor
      · refine lt_of_mul_lt_mul_right (a := 2 * π) ?_ Real.two_pi_pos.le
        push_cast
        linarith
      · refine lt_of_mul_lt_mul_right (a := 2 * π) ?_ Real.two_pi_pos.le
        push_cast
        linarith
    have hmn' : (m : ℝ) - n = 1 := by
      have h3 : 0 < m - n := by exact_mod_cast hmn.1
      have h4 : m - n < 2 := by exact_mod_cast hmn.2
      exact_mod_cast (show m - n = 1 by omega)
    rintro _ ⟨x, rfl⟩
    obtain ⟨s, hs, hsx⟩ := hp.exists_mem_Ico Real.two_pi_pos x c
    rw [hsx]
    rcases le_total s c' with hle | hle
    · exact Or.inl ⟨s, ⟨hs.1, hle⟩, rfl⟩
    · refine Or.inr ⟨s + ((-m : ℤ) : ℝ) * (2 * π), ⟨?_, ?_⟩, hp.int_mul _ _⟩
      · push_cast
        linarith
      · have e1 : ((m : ℝ) - n) * (2 * π) = 2 * π := by rw [hmn', one_mul]
        push_cast
        linarith [hs.2]

variable [TopologicalSpace S] [T2Space S] [CompactSpace S]

/-- **A neighbourhood cut into two sides.** -/
theorem exists_two_sided_nhds {Γ Rp Rm : Set S} {g : S → ℝ} {OG : Set S} (hΓ : IsClosed Γ)
    (hOG : IsOpen OG) (hΓO : Γ ⊆ OG) (hg : ContinuousOn g OG)
    (h0 : ∀ x ∈ OG, g x = 0 ↔ x ∈ Γ) (hp : ∀ x ∈ Γ, ∀ᶠ y in 𝓝 x, y ∈ Rp → 0 < g y)
    (hm : ∀ x ∈ Γ, ∀ᶠ y in 𝓝 x, y ∈ Rm → g y < 0)
    (hd : closure Rp ∩ closure Rm ⊆ Γ) :
    ∃ O Np Nm, IsOpen O ∧ Γ ⊆ O ∧ O ⊆ OG ∧ IsOpen Np ∧ IsOpen Nm ∧ Disjoint Np Nm ∧
      (∀ x ∈ O, 0 < g x → x ∈ Np) ∧ (∀ x ∈ O, g x < 0 → x ∈ Nm) ∧
      O \ Γ ⊆ Np ∪ Nm ∧ closure Rp \ Γ ⊆ Np ∧ closure Rm \ Γ ⊆ Nm := by
  set M := interior ({y | (y ∈ Rp → 0 < g y) ∧ (y ∈ Rm → g y < 0)} ∩ OG)
  have hΓM : Γ ⊆ M := fun x hx => mem_interior_iff_mem_nhds.2
    (inter_mem ((hp x hx).and (hm x hx)) (hOG.mem_nhds (hΓO hx)))
  have hMO : M ⊆ OG := interior_subset.trans inter_subset_right
  obtain ⟨O, hO, hΓO', hOM⟩ := normal_exists_closure_subset hΓ isOpen_interior hΓM
  have hgc : ∀ {x}, x ∈ M → ContinuousAt g x := fun hx =>
    hg.continuousAt (hOG.mem_nhds (hMO hx))
  -- in the neighbourhood the closed regions are on their sides
  have hside : ∀ x ∈ M, (x ∈ closure Rp → 0 ≤ g x) ∧ (x ∈ closure Rm → g x ≤ 0) := by
    intro x hx
    constructor <;> intro hc <;> by_contra hcon
    · obtain ⟨y, ⟨hy, hyg⟩, hyR⟩ := mem_closure_iff_nhds.1 hc _
        (inter_mem (isOpen_interior.mem_nhds hx) ((hgc hx).eventually (gt_mem_nhds (not_le.1 hcon))))
      exact lt_asymm hyg ((interior_subset hy).1.1 hyR)
    · obtain ⟨y, ⟨hy, hyg⟩, hyR⟩ := mem_closure_iff_nhds.1 hc _
        (inter_mem (isOpen_interior.mem_nhds hx) ((hgc hx).eventually (lt_mem_nhds (not_le.1 hcon))))
      exact lt_asymm hyg ((interior_subset hy).1.2 hyR)
  set Ap := closure Rp \ O
  set Am := closure Rm \ O
  have hAp : IsClosed Ap := isClosed_closure.sdiff hO
  have hAm : IsClosed Am := isClosed_closure.sdiff hO
  have hcl : ∀ {σ : ℝ} {x}, x ∈ closure (O ∩ {y | 0 < σ * g y}) → x ∈ M ∧ 0 ≤ σ * g x :=
    fun {σ x} hx => by
      have hxM : x ∈ M := hOM (closure_mono inter_subset_left hx)
      refine ⟨hxM, not_lt.1 fun hlt => ?_⟩
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hx _
        (((hgc hxM).const_mul σ).eventually (gt_mem_nhds hlt))
      exact lt_asymm (show σ * g y < 0 from hy1) hy2.2
  have hne : ∀ {x}, x ∈ M → x ∉ O → g x ≠ 0 := fun {x} hx hxO h' =>
    hxO (hΓO' ((h0 x (hMO hx)).1 h'))
  obtain ⟨Up, Vp, hUp, hVp, hApU, hVpC, hdp⟩ := normal_separation hAp
    (hAm.union (isClosed_closure (s := O ∩ {y | 0 < (-1 : ℝ) * g y}))) (disjoint_left.2 fun x hx hx' => by
      rcases hx' with hx' | hx'
      · exact hx.2 (hΓO' (hd ⟨hx.1, hx'.1⟩))
      · obtain ⟨hxM, hxg⟩ := hcl hx'
        exact hne hxM hx.2 (le_antisymm (by linarith) ((hside x hxM).1 hx.1)))
  obtain ⟨Um, Vm, hUm, hVm, hAmU, hVmC, hdm⟩ := normal_separation hAm
    (isClosed_closure (s := O ∩ {y | 0 < (1 : ℝ) * g y})) (disjoint_left.2 fun x hx hx' => by
      obtain ⟨hxM, hxg⟩ := hcl hx'
      exact hne hxM hx.2 (le_antisymm ((hside x hxM).2 hx.1) (by linarith)))
  have hOc : ContinuousOn g O := hg.mono (subset_closure.trans (hOM.trans hMO))
  refine ⟨O, O ∩ g ⁻¹' Ioi 0 ∪ Up, O ∩ g ⁻¹' Iio 0 ∪ Um ∩ Vp, hO, hΓO',
    subset_closure.trans (hOM.trans hMO), (hOc.isOpen_inter_preimage hO isOpen_Ioi).union hUp,
    (hOc.isOpen_inter_preimage hO isOpen_Iio).union (hUm.inter hVp), ?_,
    fun x hx h' => Or.inl ⟨hx, h'⟩, fun x hx h' => Or.inl ⟨hx, h'⟩, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · refine disjoint_left.2 fun x hx hx' => ?_
    rcases hx with ⟨hxO, hxg⟩ | hx <;> rcases hx' with ⟨hxO', hxg'⟩ | hx'
    · exact lt_asymm (show 0 < g x from hxg) (show g x < 0 from hxg')
    · exact disjoint_left.1 hdm hx'.1 (hVmC (subset_closure ⟨hxO, by simpa using hxg⟩))
    · exact disjoint_left.1 hdp hx
        (hVpC (Or.inr (subset_closure ⟨hxO', by simpa using hxg'⟩)))
    · exact disjoint_left.1 hdp hx hx'.2
  · rcases (show g x ≠ 0 from fun h' => hx.2 ((h0 x (hMO (hOM (subset_closure hx.1)))).1 h'))
      |>.lt_or_gt with h' | h'
    · exact Or.inr (Or.inl ⟨hx.1, h'⟩)
    · exact Or.inl (Or.inl ⟨hx.1, h'⟩)
  · by_cases hxO : x ∈ O
    · have hxM := hOM (subset_closure hxO)
      exact Or.inl ⟨hxO, ((hside x hxM).1 hx.1).lt_of_ne fun h' =>
        hx.2 ((h0 x (hMO hxM)).1 h'.symm)⟩
    · exact Or.inr (hApU ⟨hx.1, hxO⟩)
  · by_cases hxO : x ∈ O
    · have hxM := hOM (subset_closure hxO)
      exact Or.inl ⟨hxO, ((hside x hxM).2 hx.1).lt_of_ne fun h' =>
        hx.2 ((h0 x (hMO hxM)).1 h')⟩
    · exact Or.inr ⟨hAmU ⟨hx.1, hxO⟩, hVpC (Or.inl ⟨hx.1, hxO⟩)⟩

end FloerTheory.AbsoluteGrading
