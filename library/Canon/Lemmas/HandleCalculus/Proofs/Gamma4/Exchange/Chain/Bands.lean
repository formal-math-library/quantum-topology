/-
Admissible levels of a ball changed inside a band of heights.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Chain.Vertical
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Extremum
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Straighten

/-!
# Changes inside a band

A ball is changed by a diffeomorphism resting outside a band between two levels, and the levels
are changed inside the band. The sheets outside the band are those of the first ball, so the
levels are admissible for the new ball if they are regular in the band and the tangencies of
every sheet there have one sign, and one width of straightness serves both.

## Main results

* `HandleCalculus.Gamma4.IsAdmissible.of_band`, `HandleCalculus.Gamma4.width_of_band`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {A A' : Finset ℝ} {B : Set (ℂ × ℝ)} {L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {o h w : ℝ}

/-- Where a diffeomorphism rests the boundary is kept. -/
theorem mem_frontier_image_of_eq {p : ℂ × ℝ} (hp : L p = p) :
    p ∈ frontier (L '' B) ↔ p ∈ frontier B := by
  rw [show frontier (L '' B) = L '' frontier B from (L.toHomeomorph.image_frontier B).symm]
  conv_lhs => rw [← hp]
  exact (EquivLike.injective L).mem_set_image

/-- Tangencies of the changed ball outside the band are those of the first. -/
theorem IsTangency.of_outside (hL : ∀ p : ℂ × ℝ, h ≤ |p.2 - o| → L p = p) {x : ℂ × ℝ}
    (hx : h < |x.2 - o|) {τ : ℝ} (ht : IsTangency (L '' B) x τ) : IsTangency B x τ := by
  refine ht.of_image_of_eqOn ?_
  filter_upwards [(continuous_snd.sub continuous_const).abs.continuousAt.eventually_const_lt hx]
    with p hp
  exact hL p hp.le

/-- **Admissible levels of a ball changed in a band.** -/
theorem IsAdmissible.of_band (hadm : IsAdmissible A B) (hh : h < w)
    (hL : ∀ p : ℂ × ℝ, h ≤ |p.2 - o| → L p = p) (hlo : o - w ∈ A) (hhi : o + w ∈ A)
    (hA : ∀ z, w ≤ |z - o| → (z ∈ A' ↔ z ∈ A))
    (hreg : ∀ a ∈ A', |a - o| < w → IsRegularLevel (L '' B) a)
    (hsign : ∀ y τ y' τ', IsTangency (L '' B) y τ → IsTangency (L '' B) y' τ' →
      |y.2 - o| < w → |y'.2 - o| < w → y' ∈ sheet A' (L '' B) y → 0 < τ * τ') :
    IsAdmissible A' (L '' B) := by
  refine ⟨fun a ha => ?_, fun x hx hxA => ?_⟩
  · rcases lt_or_ge |a - o| w with haw | haw
    · exact hreg a ha haw
    · intro y τ hy hya
      exact hadm.1 a ((hA a haw).1 ha) y τ (hy.of_outside hL (by rw [hya]; linarith)) hya
  have hlo' : o - w ∈ A' := (hA _ (by rw [sub_sub_cancel_left, abs_neg]; exact le_abs_self w)).2 hlo
  have hhi' : o + w ∈ A' := (hA _ (by rw [add_sub_cancel_left]; exact le_abs_self w)).2 hhi
  rcases lt_or_ge |x.2 - o| w with hxw | hxw
  · left
    have hin : ∀ y ∈ sheet A' (L '' B) x, |y.2 - o| < w := fun y hy => by
      by_contra! hyw
      obtain ⟨h1, h2⟩ := abs_lt.1 hxw
      rcases le_abs'.1 hyw with h3 | h3
      · exact notMem_uIcc_of_mem_sheet hy
          (mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)) hlo'
      · exact notMem_uIcc_of_mem_sheet hy
          (mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)) hhi'
    by_cases hex : ∃ y ∈ sheet A' (L '' B) x, ∃ τ, IsTangency (L '' B) y τ
    · obtain ⟨y, hy, τ, hτ⟩ := hex
      refine ⟨τ, fun y' hy' τ' hτ' => hsign y τ y' τ' hτ hτ' (hin y hy) (hin y' hy') ?_⟩
      rwa [sheet, ← connectedComponentIn_eq hy]
    · exact ⟨1, fun y hy τ hτ => absurd ⟨y, hy, τ, hτ⟩ hex⟩
  · have hxA' : x.2 ∉ A := fun hmem => hxA ((hA _ hxw).2 hmem)
    have hfr : ∀ {p : ℂ × ℝ}, w ≤ |p.2 - o| → (p ∈ frontier (L '' B) ↔ p ∈ frontier B) := fun hp =>
      mem_frontier_image_of_eq (hL _ (hh.le.trans hp))
    have hxB : x ∈ frontier B := (hfr hxw).1 hx
    -- a sheet from outside the band stays outside
    have hout : ∀ {C : Finset ℝ} {B' : Set (ℂ × ℝ)}, o - w ∈ C → o + w ∈ C →
        ∀ y ∈ sheet C B' x, w < |y.2 - o| := fun {C B'} hC1 hC2 y hy => by
      by_contra! hyw
      obtain ⟨h1, h2⟩ := abs_le.1 hyw
      rcases le_abs'.1 hxw with h3 | h3
      · exact notMem_uIcc_of_mem_sheet hy (mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)) hC1
      · exact notMem_uIcc_of_mem_sheet hy (mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)) hC2
    have heq : sheet A' (L '' B) x = sheet A B x := by
      refine Subset.antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn ⟨hx, hxA⟩) fun y hy => ?_)
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn ⟨hxB, hxA'⟩) fun y hy => ?_)
      · have hyw := (hout hlo' hhi' y hy).le
        obtain ⟨h1, h2⟩ := connectedComponentIn_subset _ _ hy
        exact ⟨(hfr hyw).1 h1, fun hmem => h2 ((hA _ hyw).2 hmem)⟩
      · have hyw := (hout hlo hhi y hy).le
        obtain ⟨h1, h2⟩ := connectedComponentIn_subset _ _ hy
        exact ⟨(hfr hyw).2 h1, fun hmem => h2 ((hA _ hyw).1 hmem)⟩
    have htan : ∀ y ∈ sheet A B x, ∀ τ, IsTangency (L '' B) y τ → IsTangency B y τ :=
      fun y hy τ hτ => hτ.of_outside hL (hh.trans (hout hlo hhi y hy))
    have hcl : ∀ p ∈ closure (sheet A B x), p.2 ∈ A' → p.2 ∈ A := fun p hp hpA => by
      refine (hA _ ?_).1 hpA
      exact le_on_closure (f := fun _ => w) (g := fun q : ℂ × ℝ => |q.2 - o|)
        (fun q hq => (hout hlo hhi q hq).le) continuousOn_const
        (continuous_snd.sub continuous_const).abs.continuousOn hp
    rcases hadm.2 x hxB hxA' with ⟨σ, hσ⟩ | ⟨z₀, ε, h1, h2, h3⟩
    · exact .inl ⟨σ, fun y hy τ hτ => hσ y (heq ▸ hy) τ (htan y (heq ▸ hy) τ hτ)⟩
    · refine .inr ⟨z₀, ε, by rwa [heq], fun y hy τ hτ => h2 y (heq ▸ hy) τ
        (htan y (heq ▸ hy) τ hτ), ?_⟩
      rw [heq]
      exact h3.imp (fun hg p hp hpA => hg p hp (hcl p hp hpA))
        fun hg p hp hpA => hg p hp (hcl p hp hpA)

/-- **The width of straightness of a ball changed in a band.** -/
theorem width_of_band {r : ℝ} (hr : r ≤ w - h)
    (hB : ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ r →
      ((x, z) ∈ frontier B ↔ (x, a) ∈ frontier B))
    (hL : ∀ p : ℂ × ℝ, h ≤ |p.2 - o| → L p = p) (hA : ∀ z, w ≤ |z - o| → (z ∈ A' ↔ z ∈ A))
    {O : Set (ℂ × ℝ)} (hO : IsOpen O) (hc : IsConstantOn (L '' B) O)
    (hin : ∀ a ∈ A', |a - o| < w → ∀ (x : ℂ) (z : ℝ), |z - a| ≤ r → (x, z) ∈ O) :
    ∀ a ∈ A', ∀ (x : ℂ) (z : ℝ), |z - a| ≤ r →
      ((x, z) ∈ frontier (L '' B) ↔ (x, a) ∈ frontier (L '' B)) := by
  intro a ha x z hz
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hz
  rcases lt_or_ge |a - o| w with haw | haw
  · exact hc.frontier_iff hO fun u hu => hin a ha haw x u <| by
      rw [uIcc_comm] at hu
      exact (abs_sub_left_of_mem_uIcc hu).trans hz
  · have h1 := abs_sub_abs_le_abs_sub (a - o) (z - o)
    rw [sub_sub_sub_cancel_right, abs_sub_comm a z] at h1
    rw [mem_frontier_image_of_eq (hL (x, z) (by show h ≤ |z - o|; linarith)),
      mem_frontier_image_of_eq (hL (x, a) (by show h ≤ |a - o|; linarith))]
    exact hB a ((hA a haw).1 ha) x z hz

end HandleCalculus.Gamma4

end
