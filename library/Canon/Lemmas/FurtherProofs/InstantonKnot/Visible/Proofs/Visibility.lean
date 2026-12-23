/-
Theories that measure surfaces see the fibres of maps to the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Additive
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Sheets
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.SeamCollar
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.SeamConnected
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.SeamCurves

/-!
# The bound is taken

In a theory that measures surfaces the fibre of a map to the circle is visible when its complexity
is a value of the theory, for every closed curve that is odd on it.  This is a visibility.  The
only law with a proof is that for doubles: the complexity is taken on a surface that has many sheets
parallel to a seam.  Two of these can be taken away, and what remains obeys the bound, so the bound
is taken on the seam too.

## Main results

* `FurtherProofs.InstantonKnot.IsSurfaceTheory.exists_apply_angle`
* `FurtherProofs.InstantonKnot.IsSurfaceTheory.isVisibility`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open AlgebraicTopology PropertyP

variable {B : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.Orientation (𝓡 3) N → Set N → ((N → ℂ) → ℂ) → Prop}
  {odd : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N],
      Set N → (N → ℂ) → Prop}

/-- A collar that meets the seam of a double has a shorter one, without the fibre over `-1`, that
meets it too. -/
theorem _root_.FurtherProofs.PropertyP.IsCollar.exists_lt_pi {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E : N → ℂ} {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {J : S × ℝ → N} {ρ r : ℝ} (hJ : IsCollar E J ρ)
    (H : IsFold 3 E r) (hr : Real.pi - ρ < r) :
    ∃ ρ' ≤ ρ, ρ' < Real.pi ∧ Real.pi - ρ' < r ∧ IsCollar E J ρ' := by
  have hr2 := H.mem_Ioo
  refine ⟨min ρ (Real.pi - r / 2), min_le_left _ _, (min_le_right _ _).trans_lt (by
    linarith [hr2.1]), ?_, hJ.mono (lt_min hJ.pos (by linarith [hr2.2, hr2.1])) (min_le_left _ _)⟩
  rcases min_choice ρ (Real.pi - r / 2) with h | h <;> rw [h] <;> linarith [hr2.1]

/-- **Sheets at a seam.**  A function of the theory that takes its bound on a map with many sheets
along the seams takes it on the seams. -/
theorem IsSurfaceTheory.exists_apply_angle (hB : IsSurfaceTheory B odd) {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [CompactSpace N] {E : N → ℂ} {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] {J : S × ℝ → N} {ρ : ℝ} (hJ : IsCollar E J ρ) {g g' b : S → ℂ}
    (hg : IsCrossing g b) (hg' : IsCrossing g' b) {r : ℝ}
    (H : IsFold 3 E r) (hr : Real.pi - ρ < r) (hD : ConnectedSpace H.Double) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ κ : ℂ, ‖κ‖ = 1 → ∀ G : H.Double → ℂ, IsConnectedFibre G →
      (∀ y s, ∀ t ∈ Ioo 0 ρ, H.proj y = J (s, t) → G y = κ * g s * H.angle y ^ (2 * k + 1)) →
      (∀ y s, ∀ t ∈ Ioo (-ρ) 0, H.proj y = J (s, t) → G y = κ * g' s * H.angle y ^ (2 * k + 1)) →
      ∀ (o' : Manifold.Orientation (𝓡 3) H.Double) (w' : Set H.Double), odd H.Double w' G →
      ∀ K, B H.Double o' w' K → K G = complexity G → ∀ n : ℤ, K H.angle = n → n ≤ complexity E →
        n = complexity E := by
  have hr2 := H.mem_Ioo
  obtain ⟨ρ', hρρ, hρ, hr', hJ'⟩ := hJ.exists_lt_pi H hr
  obtain ⟨K₁, hK₁⟩ := hJ'.exists_hasDualCurves H hr' hg 3
  obtain ⟨c, δ, hδ, hc, hcJ⟩ := hJ'.exists_isCollar_double hρ H hr'
  have hF : IsCircleMap (fun y : H.Double => -I * H.angle y) :=
    ⟨(contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ => -I * z).contMDiff.comp
      H.contMDiff_angle, fun y => by rw [norm_mul, norm_neg, norm_I, one_mul, H.norm_angle]⟩
  obtain ⟨K₂, hK₂⟩ := hc.exists_fewer_sheets hF (hδ.trans (by linarith [Real.pi_pos])) hg' 2
  refine ⟨max K₁ K₂, fun k hk κ hκ G hG hG₁ hG₂ o' w' hw' K hK hKG n₁ hn₁ hle => ?_⟩
  have hn : max K₁ K₂ ≤ 2 * k + 1 := by omega
  obtain ⟨L, G', f, hL, hG', hf, hGL, hLF, hL1, hreg, hconn', hχ⟩ := hK₂ (2 * k + 1)
    ((le_max_right _ _).trans hn) (κ := κ * I ^ (2 * k + 1)) (G := G)
    (by rw [norm_mul, hκ, norm_pow, norm_I, one_pow, one_mul]) hG.toIsCircleMap hG.mfderiv_ne_zero
    hG.isConnected fun s t ht => by
      obtain ⟨t', ht', h1⟩ := hcJ s t ht
      have h2 : H.angle (c (s, t)) = I * exp (t * I) := by
        rw [← hc.apply_eq s t ht, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
      rw [hG₂ _ s t' ⟨(neg_le_neg hρρ).trans_lt ht'.1, ht'.2⟩ h1, h2, mul_pow, ← exp_nat_mul]
      push_cast
      ring_nf
  -- the values on the sheets that are removed
  have hangle : IsCircleMap H.angle := ⟨H.contMDiff_angle, H.norm_angle⟩
  have hKadd := hB.isAdditive hK
  have hwG' : odd H.Double w' G' := hB.odd_of_mul hG' hF hf (by
    convert hw' using 2 with x
    rw [hGL, hLF])
  have hdual : HasDualCurves {y | G' y = 1} 3 := hK₁ (2 * k + 1) ((le_max_left _ _).trans hn) κ hκ
    G' fun y s t ht hy => by
      have h1 : L y = 1 := hL1 y ?_
      · rw [← hG₁ y s t ⟨ht.1, ht.2.trans_le hρρ⟩ hy, hGL, h1, mul_one]
      · refine hδ.le.trans (le_of_lt (not_le.1 fun h2 => ?_))
        rw [abs_arg_le_pi_div_two_iff] at h2
        have h3 : arg (-E (H.proj y)) = t - Real.pi := by
          rw [hy, hJ'.apply_eq s t ⟨by linarith [ht.1, ht.2], ht.2⟩, show -exp (t * I) =
            exp ((t - Real.pi : ℝ) * I) by
              rw [ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one]]
          rw [arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
          exact ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
        have h4 : (H.angle y).im = (t - Real.pi) / r := by rw [← h3]; rfl
        have h5 : (-I * H.angle y).re = (H.angle y).im := by simp
        rw [h5, h4, div_nonneg_iff] at h2
        rcases h2 with h2 | h2
        · linarith [h2.1, ht.2]
        · linarith [h2.2, hr2.1]
  obtain ⟨m, hm, hmle⟩ := hB.isBounded hK ⟨hG', hreg, hconn', hdual⟩ hwG'
  have hsum : K G = K G' + 2 • K H.angle := by
    have h1 : (fun y : H.Double => -I * H.angle y) =
        fun y => exp ((-(Real.pi / 2) : ℝ) * I) * H.angle y := by
      have h3 : exp ((-(Real.pi / 2) : ℝ) * I) = -I := by
        rw [ofReal_neg, ofReal_div, ofReal_ofNat, neg_mul, exp_neg, exp_pi_div_two_mul_I, inv_I]
      rw [h3]
    have h2 : K (fun y : H.Double => -I * H.angle y) = K H.angle := by
      rw [h1, hKadd.mul (.exp contMDiff_const) hangle, hKadd.exp contMDiff_const, zero_add]
    rw [show G = fun x => G' x * L x from funext hGL, hKadd.mul hG' hL,
      show L = fun x => (-I * H.angle x) ^ 2 * exp (f x * I) from funext hLF,
      hKadd.mul (hF.pow 2) (.exp hf), hKadd.exp hf, add_zero, hKadd.pow hF, h2]
  have hJχ := hJ.complexity_eq
  rw [hKG, hm, hn₁, hχ] at hsum
  have hsum' : complexity G' - 2 * eulerCharacteristic S = m + 2 * n₁ := by
    have : ((complexity G' - 2 * eulerCharacteristic S : ℤ) : ℂ) = ((m + 2 * n₁ : ℤ) : ℂ) := by
      push_cast at hsum ⊢
      simpa [two_smul, two_mul] using hsum
    exact_mod_cast this
  linarith

/-- **The fibres on which the bound is taken are visible.** -/
theorem IsSurfaceTheory.isVisibility (hB : IsSurfaceTheory B odd) :
    IsVisibility fun N _ _ _ _ E => ∀ [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) N) w,
      odd N w E → ∃ K, B N o w K ∧ K E = complexity E where
  congr := by
    intro N _ _ _ _ _ _ _ a b E E' hE hE' h1 h2 h _ o w hw
    have hE₀ := hE.isConnectedFibre.toIsCircleMap
    have hE₀' := hE'.isConnectedFibre.toIsCircleMap
    obtain ⟨f, hf, he⟩ := hE₀.exists_eq_mul_exp hE₀' h1 h2
    obtain ⟨K, hK, hKE⟩ := h o w (hB.odd_of_mul (F := fun _ => 1) (f := fun x => -f x) hE₀'
      ⟨contMDiff_const, fun _ => norm_one⟩ hf.neg (by
        convert hw using 2 with x
        rw [he, one_pow, one_mul, mul_assoc, ← exp_add, ofReal_neg, neg_mul, add_neg_cancel,
          exp_zero, mul_one]))
    have h3 := (hB.isAdditive hK).congr hE₀ hE₀' h1 h2
    refine ⟨K, hK, h3.symm.trans (hKE.trans ?_)⟩
    have : {x | E' x = 1} = {x | E x = 1} :=
      Subset.antisymm h1 fun x hx => (h2 x hx).self_of_nhds.trans hx
    rw [complexity, complexity, this]
  of_mfderiv_ne_zero := by
    intro N _ _ _ _ _ _ _ a b E hE h _ o w hw
    exact hB.of_mfderiv_ne_zero o hE.isConnectedFibre hw h
  of_double := by
    intro N _ _ _ _ _ _ _ a b E hE S _ _ _ _ _ _ J ρ hJ g g' hg hg' r H hr
    by_cases hD : ConnectedSpace H.Double
    · obtain ⟨K₀, hK₀⟩ := hB.exists_apply_angle hJ hg hg' H hr hD
      refine ⟨K₀, fun k hk G hG hG₁ hG₂ hV _ o w hw => ?_⟩
      obtain ⟨o', w', hw', ho'⟩ := hB.of_double o hE.isConnectedFibre hw hJ H hr hD hg'
        (hE.contMDiff_right.comp (hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)))
        (fun s => hE.norm_right _) k hG.isConnectedFibre hG₂
      obtain ⟨K, hK, hKG⟩ := hV o' w' hw'
      obtain ⟨n, hn, hle, htop⟩ := ho' K hK
      exact htop (hK₀ k hk 1 norm_one G hG.isConnectedFibre (by simpa using hG₁)
        (by simpa using hG₂) o' w' hw' K hK hKG n hn hle)
    · obtain ⟨ρ', hρρ, hρ, hr', hJ'⟩ := hJ.exists_lt_pi H hr
      exact ⟨0, fun k _ G hG hG₁ hG₂ => absurd (hJ'.connectedSpace_of_fibre hρ H hr' hg hg'
        hG.isConnected (fun y s t ht => hG₁ y s t ⟨ht.1, ht.2.trans_le hρρ⟩)
        fun y s t ht => hG₂ y s t ⟨(neg_le_neg hρρ).trans_lt ht.1, ht.2⟩) hD⟩

end FurtherProofs.InstantonKnot
