/-
The crossings of nearby small translates are nearby.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Diagram

/-!
# Crossings of nearby translates

When small translates tend to a small translate, locally uniformly in the angle, the height of
each wound crossing tends to that of the limit: a limit height is on the wound circle, at the
same level as the wound angle stays within the gap of the shift, and inside the piece as the
angle is outside the gap.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.tendsto_crossingHeight`
* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.tendsto_crossingPoint`: the crossings.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate

open FloerAnalysis FloerAnalysis.Surgery

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {n : ℤ} {h : Fin d → ℝ → ℝ} (hh : F.IsSmallTranslate n h) {ι : Type*}
  {L : Filter ι} {g : ι → Fin d → ℝ → ℝ} (hg : ∀ᶠ ζ in L, F.IsSmallTranslate n (g ζ))

include hh hg

/-- **The height of a wound crossing** tends to that of the limit. -/
theorem tendsto_crossingHeight {i : Fin k}
    (hlim : ∀ s, Tendsto (fun p : ι × ℝ => g p.1 (F.idx i) p.2) (L ×ˢ 𝓝 s) (𝓝 (h (F.idx i) s)))
    {P : Piece} {a : Fin d} {x : ℝ} {l : ℤ} (hx : x ∈ Ico 0 (2 * π))
    (hxP : x ∈ F.pieceLevel P i a) (hl : l ∈ P.levels n) :
    Tendsto (fun ζ => F.crossingHeight n (g ζ) i P x l) L
      (𝓝 (F.crossingHeight n h i P x l)) := by
  set u := fun ζ => F.crossingHeight n (g ζ) i P x l
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (s := Icc P.lo P.hi)
    (hg.mono fun ζ hζ => Ioo_subset_Icc_self (hζ.crossingHeight_spec hx hxP hl).1) ?_
  intro t ht hcl
  obtain ⟨U, hU, htU⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have ht40 : |t| < 39 / 40 := Piece.abs_lt_of_mem_Icc ht
  have hgU : ∀ᶠ ζ in (U : Filter ι), F.IsSmallTranslate n (g ζ) := hg.filter_mono hU
  -- the wound circle of the limit passes through the limit
  have hi : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x = F.windAngle n h i t + m * (2 * π) := by
    have hex : ∀ᶠ ζ in (U : Filter ι), ∃ s ∈ Icc (-π) π,
        F.windBand Finset.univ n (F.idx i) (s, g ζ (F.idx i) s) = F.dual i (x, u ζ) := by
      filter_upwards [hgU] with ζ hζ
      obtain ⟨h1, h2⟩ := hζ.crossingHeight_spec hx hxP hl
      obtain ⟨v, hv⟩ := (hζ.dual_mem_family_iff hi (p := (x, u ζ))
        (Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self h1))).2 ⟨-l, by
          simp only [u, h2]; push_cast; ring⟩
      exact ⟨_, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, hv⟩
    obtain ⟨σ, hσ⟩ := Filter.skolem.1 hex
    obtain ⟨s, -, hs⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map σ)
      (le_principal_iff.2 (hσ.mono fun ζ hζ => hζ.1))
    replace hs : Tendsto σ U (𝓝 s) := hs
    have hgs : Tendsto (fun ζ => g ζ (F.idx i) (σ ζ)) U (𝓝 (h (F.idx i) s)) :=
      (hlim s).comp ((tendsto_id'.2 hU).prodMk hs)
    have e : F.windBand Finset.univ n (F.idx i) (s, h (F.idx i) s) = F.dual i (x, t) :=
      tendsto_nhds_unique
        ((((F.isBand_windBand _ n _).contMDiff.continuous.tendsto _).comp
          (hs.prodMk_nhds hgs)).congr' (hσ.mono fun ζ hζ => hζ.2))
        (((F.isBand_dual i).contMDiff.continuous.tendsto _).comp
          (tendsto_const_nhds.prodMk_nhds htU))
    exact (hh.dual_mem_family_iff hi (p := (x, t)) ht40).1
      ⟨Circle.exp s, (F.family_exp _ n (hh.periodic _) s).trans e⟩
  -- the level and the piece stay
  have hshift : |x + l * (2 * π) - turnShift n t| ≤ F.gap := by
    refine le_of_tendsto (((tendsto_const_nhds (x := x + l * (2 * π))).sub
      (((contDiff_const.mul (contDiff_turns n)).continuous.tendsto t).comp htU)).abs)
      (hgU.mono fun ζ hζ => ?_)
    obtain ⟨h1, h2⟩ := hζ.crossingHeight_spec hx hxP hl
    have := hζ.abs_windAngle_sub_lt (i := i)
      (Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self h1))
    rw [h2] at this
    exact this.le
  have hout := F.gap_lt_of_mem_pieceLevel hxP
  have hm' : m = -l := by
    have h1 := _root_.abs_lt.1 (hh.abs_windAngle_sub_lt (i := i) ht40)
    have h2 := abs_le.1 hshift
    have : |((m + l : ℤ) : ℝ)| < 1 := by
      rw [← mul_lt_iff_lt_one_left Real.two_pi_pos, ← abs_of_pos Real.two_pi_pos, ← abs_mul,
        abs_of_pos Real.two_pi_pos, _root_.abs_lt]
      push_cast
      constructor <;> linarith [F.gap_lt]
    have := Int.abs_lt_one_iff.1 (show |m + l| < 1 by exact_mod_cast this)
    omega
  have hw : F.windAngle n h i t = x + l * (2 * π) := by
    rw [hm'] at hm
    push_cast at hm
    linarith
  have hint : ∀ q : ℤ, turns n t ≠ q := fun q hq => by
    rw [turnShift, hq, show x + l * (2 * π) - 2 * π * q = x - ((q - l : ℤ) : ℝ) * (2 * π) by
      push_cast; ring] at hshift
    exact (hout (q - l)).not_ge hshift
  have htP : t ∈ P.heights :=
    ⟨lt_of_le_of_ne ht.1 fun e => hint (P.first n) (by rw [← e, P.turns_lo]),
      lt_of_le_of_ne ht.2 fun e => hint (P.last n) (by rw [e, P.turns_hi])⟩
  exact (hh.existsUnique_height i P (F.mem_Ioo_of_gap hx hout) hl).unique ⟨htP, hw⟩
    (hh.crossingHeight_spec hx hxP hl)

/-- **The crossings** tend to those of the limit, where the bands are those of the limit. -/
theorem tendsto_crossingPoint {A A' : Finset (Fin k)} {j a : Fin d}
    (hlim : ∀ s, Tendsto (fun p : ι × ℝ => g p.1 j p.2) (L ×ˢ 𝓝 s) (𝓝 (h j s)))
    (hband : F.windBand A' n j = F.windBand A n j) {c : Crossing k}
    (hc : c ∈ F.crossings A n j a) :
    Tendsto (fun ζ => F.crossingPoint A' n (g ζ) j c) L (𝓝 (F.crossingPoint A n h j c)) := by
  rcases c with s | ⟨i, P, x, l⟩
  · simp only [crossingPoint, hband]
    exact ((F.isBand_windBand A n j).contMDiff.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds
        ((hlim s).comp (tendsto_id.prodMk (tendsto_const_nhds (x := s)))))
  · obtain ⟨-, rfl, hx, hxP, hl⟩ := hc
    exact ((F.isBand_dual i).contMDiff.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (hh.tendsto_crossingHeight hg hlim hx hxP hl))

end FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate

end
