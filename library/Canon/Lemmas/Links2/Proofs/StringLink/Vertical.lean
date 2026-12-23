/-
String links in vertical position among all string links in a thickened surface.
-/
import Canon.Lemmas.Clasper.HalfSqueeze
import Canon.Lemmas.Clasper.VerticalStringLinkLink

/-!
# String links in vertical position

A string link in vertical position is given by curves that are vertical near both ends. It traces a
string link in the thickened manifold. Here it is shown that it is determined by the traced link,
and that every string link which is vertical near its ends is traced.

## Main results

* `Published2.Links.VerticalStringLink.toStringLink_injective`
* `Published2.Links.VerticalStringLink.exists_toStringLink_eq_iff`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.VerticalStringLink

open Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} {x : Fin n ↪ I.interior S}

/-- A string link in vertical position is determined by the link that it traces. -/
theorem toStringLink_injective :
    Function.Injective (Clasper.VerticalStringLink.toStringLink (I := I) (x := x)) := by
  intro γ γ' h0
  have h1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ.strand i t = γ'.strand i t ∧
      γ.height i t = γ'.height i t := fun i t ht => by
    have h2 : γ.toStringLink.arc i ⟨t, ht⟩ = γ'.toStringLink.arc i ⟨t, ht⟩ := by rw [h0]
    exact ⟨congrArg Prod.fst h2, by
      rw [← γ.coe_toStringLink_arc_snd i ⟨t, ht⟩, ← γ'.coe_toStringLink_arc_snd i ⟨t, ht⟩, h2]⟩
  have h3 : ∀ i t, γ.strand i t = γ'.strand i t ∧ γ.height i t = γ'.height i t := fun i t => by
    rcases le_or_gt t 0 with ht | ht
    · rw [γ.strand_of_nonpos i ht, γ'.strand_of_nonpos i ht, γ.height_of_nonpos i ht,
        γ'.height_of_nonpos i ht]
      exact ⟨rfl, rfl⟩
    rcases le_or_gt 1 t with ht1 | ht1
    · rw [γ.strand_of_one_le i ht1, γ'.strand_of_one_le i ht1, γ.height_of_one_le i ht1,
        γ'.height_of_one_le i ht1]
      exact ⟨rfl, rfl⟩
    exact h1 i t ⟨ht.le, ht1.le⟩
  exact Clasper.VerticalStringLink.ext (fun i t => (h3 i t).1) fun i t => (h3 i t).2

/-- A string link that is vertical near its ends is traced by a string link in vertical position. -/
theorem exists_toStringLink_eq (L : StringLink I fun i => (x i : S)) {ε : ℝ} (hε : 0 < ε)
    (hv : ∀ i (t : unitInterval), (t : ℝ) ≤ ε ∨ 1 - ε ≤ t → L.arc i t = ((x i : S), t)) :
    ∃ γ : Clasper.VerticalStringLink I x, γ.toStringLink = L := by
  classical
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hP : ∀ t ∈ Icc (0 : ℝ) 1, (P t : ℝ) = t := fun t ht => coe_projIcc_of_mem ht
  have hPv : ∀ s : unitInterval, P s = s := projIcc_val zero_le_one
  let σ : Fin n → ℝ → S := fun i t => if t ∈ Icc (0 : ℝ) 1 then (L.arc i (P t)).1 else x i
  let k : Fin n → ℝ → ℝ := fun i t => if t ∈ Icc (0 : ℝ) 1 then ((L.arc i (P t)).2 : ℝ) else t
  have hcol : ∀ i t, t ≤ ε ∨ 1 - ε ≤ t → σ i t = x i ∧ k i t = t := fun i t ht => by
    by_cases h0 : t ∈ Icc (0 : ℝ) 1
    · have h1 := hv i (P t) (by rwa [hP t h0])
      exact ⟨(if_pos h0).trans (congrArg Prod.fst h1),
        (if_pos h0).trans (by rw [h1]; exact hP t h0)⟩
    · exact ⟨if_neg h0, if_neg h0⟩
  -- near a parameter outside the open interval the curves are vertical
  have hend : ∀ i, ∀ t ∉ Ioo (0 : ℝ) 1, σ i =ᶠ[𝓝 t] (fun _ => (x i : S)) ∧ k i =ᶠ[𝓝 t] id := by
    intro i t ht
    have : ∀ᶠ s in 𝓝 t, s ≤ ε ∨ 1 - ε ≤ s := by
      rcases le_or_gt t 0 with h0 | h0
      · filter_upwards [gt_mem_nhds (h0.trans_lt hε)] with s hs using Or.inl hs.le
      · have h1 : 1 ≤ t := not_lt.1 fun h1 => ht ⟨h0, h1⟩
        filter_upwards [lt_mem_nhds (show 1 - ε < t by linarith)] with s hs using Or.inr hs.le
    exact ⟨this.mono fun s hs => (hcol i s hs).1, this.mono fun s hs => (hcol i s hs).2⟩
  have hin : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, σ i =ᶠ[𝓝 t] (fun s => (L.arc i (P s)).1) ∧
      k i =ᶠ[𝓝 t] fun s => ((L.arc i (P s)).2 : ℝ) := fun i t ht =>
    ⟨by filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using if_pos hs,
      by filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using if_pos hs⟩
  have hint : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      L.arc i (P t) ∈ (I.prod (𝓡∂ 1)).interior (S × unitInterval) := fun i t ht => by
    rw [← ModelWithCorners.compl_boundary]
    intro hb
    have h0 := (L.arc_mem_boundary_iff i _).1 hb
    rw [hP t (Ioo_subset_Icc_self ht)] at h0
    exact h0.elim ht.1.ne' ht.2.ne
  have hsm : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, ContMDiffAt 𝓘(ℝ, ℝ) (I.prod (𝓡∂ 1)) ∞
      (fun s => L.arc i (P s)) t := fun t ht i =>
    (L.arc_contMDiff i (P t)).comp t ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞) t
      (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2))
  have hσ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (σ i) := fun i t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · exact (contMDiffAt_fst.comp t (hsm t ht i)).congr_of_eventuallyEq (hin i t ht).1
    · exact contMDiffAt_const.congr_of_eventuallyEq (hend i t ht).1
  have hk : ∀ i, ContDiff ℝ ∞ (k i) := fun i => contMDiff_iff_contDiff.1 fun t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · exact ((contMDiff_subtypeVal_Icc (n := ∞)).contMDiffAt.comp t
        (contMDiffAt_snd.comp t (hsm t ht i))).congr_of_eventuallyEq (hin i t ht).2
    · exact contMDiffAt_id.congr_of_eventuallyEq (hend i t ht).2
  have hk01 : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, k i t ∈ Ioo (0 : ℝ) 1 := fun i t ht => by
    rw [(hin i t ht).2.self_of_nhds]
    exact snd_mem_Ioo_of_mem_interior (hint i t ht)
  have hγ : IsVerticalStringLink I x σ k := by
    refine ⟨hσ, hk, ⟨ε, hε, hcol⟩, fun i t => ?_, fun i t h0 h1 => hk01 i t ⟨h0, h1⟩,
      fun i t => ?_, fun i j t t' hs hh => ?_⟩
    · by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [(hin i t ht).1.self_of_nhds]
        have h0 := hint i t ht
        rw [ModelWithCorners.interior_prod] at h0
        exact h0.1
      · rw [(hend i t ht).1.self_of_nhds]
        exact (x i).2
    · by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · by_contra! hz
        apply L.arc_mfderiv_ne_zero i (P t)
        have hval : ((P t : unitInterval) : ℝ) = t := hP t (Ioo_subset_Icc_self ht)
        have he : L.arc i = (fun r : ℝ => ((σ i r, P (k i r)) : S × unitInterval)) ∘ Subtype.val :=
          funext fun s => by
            have h1 : (s : ℝ) ∈ Icc (0 : ℝ) 1 := s.2
            simp only [Function.comp_apply, σ, k, if_pos h1, hPv]
        have hPk : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ P (k i t) :=
          (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞) _
            (Ioo_subset_Icc_self (hk01 i t ht))).contMDiffAt
            (Icc_mem_nhds (hk01 i t ht).1 (hk01 i t ht).2)
        have hPk' : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (P ∘ k i) t = 0 := by
          rw [mfderiv_comp t (hPk.mdifferentiableAt (by simp))
            ((hk i).contMDiff.mdifferentiableAt (by simp))]
          have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (k i) t = 0 := by
            rw [mfderiv_eq_fderiv]
            exact ContinuousLinearMap.ext_ring hz.2
          rw [h0]
          exact ContinuousLinearMap.comp_zero _
        have hF : mfderiv 𝓘(ℝ, ℝ) (I.prod (𝓡∂ 1))
            (fun r : ℝ => ((σ i r, (P ∘ k i) r) : S × unitInterval)) t = 0 := by
          rw [mfderiv_prodMk ((hσ i).mdifferentiableAt (by simp))
            ((hPk.comp t ((hk i).contMDiff t)).mdifferentiableAt (by simp)), hz.1, hPk']
          rfl
        rw [he, mfderiv_comp (P t) (g := fun r : ℝ => ((σ i r, P (k i r)) : S × unitInterval))
          (by rw [hval]; exact (((hσ i).mdifferentiableAt (by simp)).prodMk
            ((hPk.comp t ((hk i).contMDiff t)).mdifferentiableAt (by simp))))
          ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)), hval]
        rw [show mfderiv 𝓘(ℝ, ℝ) (I.prod (𝓡∂ 1))
          (fun r : ℝ => ((σ i r, P (k i r)) : S × unitInterval)) t = 0 from hF]
        exact ContinuousLinearMap.zero_comp _
      · rw [(hend i t ht).2.deriv_eq, deriv_id]
        exact Or.inr one_ne_zero
    · by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> by_cases ht' : t' ∈ Ioo (0 : ℝ) 1
      · rw [(hin i t ht).1.self_of_nhds, (hin j t' ht').1.self_of_nhds] at hs
        rw [(hin i t ht).2.self_of_nhds, (hin j t' ht').2.self_of_nhds] at hh
        obtain ⟨hij, h0⟩ := L.arc_injective (Prod.ext hs (Subtype.ext hh))
        exact ⟨hij, by rw [← hP t (Ioo_subset_Icc_self ht), h0, hP t' (Ioo_subset_Icc_self ht')]⟩
      · have h0 := hk01 i t ht
        rw [hh, (hend j t' ht').2.self_of_nhds] at h0
        exact absurd h0 ht'
      · have h0 := hk01 j t' ht'
        rw [← hh, (hend i t ht).2.self_of_nhds] at h0
        exact absurd h0 ht
      · rw [(hend i t ht).1.self_of_nhds, (hend j t' ht').1.self_of_nhds] at hs
        rw [(hend i t ht).2.self_of_nhds, (hend j t' ht').2.self_of_nhds] at hh
        exact ⟨x.injective (Subtype.ext hs), hh⟩
  let γ : Clasper.VerticalStringLink I x := ⟨(σ, k), hγ⟩
  refine ⟨γ, Link.ext (fun i t => (γ.toStringLink_arc i t).trans ?_) fun j => j.elim0⟩
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.2
  exact Prod.ext ((if_pos ht).trans (by rw [hPv]))
    ((congrArg P (if_pos ht)).trans (by rw [hPv, hPv]))

/-- The string links traced by string links in vertical position are those that are vertical near
both ends, with the height as parameter there. -/
theorem exists_toStringLink_eq_iff (L : StringLink I fun i => (x i : S)) :
    (∃ γ : Clasper.VerticalStringLink I x, γ.toStringLink = L) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ i (t : unitInterval), (t : ℝ) ≤ ε ∨ 1 - ε ≤ t →
        L.arc i t = ((x i : S), t) := by
  refine ⟨?_, fun ⟨_, hε, hv⟩ => exists_toStringLink_eq L hε hv⟩
  rintro ⟨γ, rfl⟩
  obtain ⟨ε, hε, -, hc⟩ := γ.exists_collar
  refine ⟨ε, hε, fun i t ht => Prod.ext (hc i t ht).1 (Subtype.ext ?_)⟩
  rw [γ.coe_toStringLink_arc_snd, (hc i t ht).2]

end Published2.Links.VerticalStringLink
