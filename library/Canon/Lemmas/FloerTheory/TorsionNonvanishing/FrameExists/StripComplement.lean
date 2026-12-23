/-
A strip about a dual circle does not separate the complement of its circle.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.SURG.BandShift

/-!
# Cutting along a dual strip

Let the radius of a band at the angle zero be an arc of a closed curve, the core of a second band,
in a set whose complement is connected.  Taking a closed strip of the first band away
leaves the complement connected: the two sides of the strip are joined along a parallel of the
closed curve.

## Main results

* `FloerTheory.TorsionNonvanishing.isPreconnected_diff_strip`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis.Isotopy (IsBand isBandSystem)

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {G H : ℝ × ℝ → S}
  {D : Set S} {u : ℝ → ℝ} {c : ℝ}

/-- **Cutting along a dual strip.** -/
theorem isPreconnected_diff_strip (hG : IsBand G) (hH : IsBand H)
    (hconn : IsPreconnected Dᶜ)
    (hrad : ∀ p : ℝ × ℝ, |p.2| < 1 → (G p ∈ D ↔ ∃ k : ℤ, p.1 = k * (2 * π)))
    (hHD : ∀ s, H (s, 0) ∈ D) (hcore : ∀ p : ℝ × ℝ, |p.2| < 1 → H p ∈ D → p.2 = 0)
    (huc : ContinuousOn u (Ioo (-1) 1))
    (hu : StrictMonoOn u (Ioo (-1) 1))
    (hGu : ∀ t ∈ Ioo (-1 : ℝ) 1, H (u t, 0) = G (0, t)) (hc : 0 ≤ c) (hc1 : c < 1) :
    IsPreconnected (D ∪ G '' (univ ×ˢ Icc (-c) c))ᶜ := by
  set M := G '' (univ ×ˢ Icc (-c) c)
  have hM : IsClosed M := hG.isClosed_image_middle
  set c' := (c + 1) / 2 with hc'
  have hcc' : c < c' := by simp only [hc']; linarith
  have hc'1 : c' < 1 := by simp only [hc']; linarith
  have hm₁ : c' ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hc'1⟩
  have hm₂ : -c' ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the arc of the closed curve off the strip
  have hlen : u c' ≤ u (-c') + 2 * π := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (f := u) (a := -c') (b := c') (by linarith)
      (huc.mono fun x hx => ⟨by linarith [hx.1, hm₂.1], by linarith [hx.2]⟩)
      (show u (-c') + 2 * π ∈ Icc (u (-c')) (u c') from ⟨by linarith [Real.pi_pos], hlt.le⟩)
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1, hm₂.1], by linarith [ht.2]⟩
    have e : G (0, t) = G (0, -c') := by rw [← hGu t ht', hte, hH.periodic, hGu _ hm₂]
    have h2 : t = -c' :=
      (hG.injective (0, t) (0, -c') (abs_lt.2 ht') (abs_lt.2 hm₂) e).1
    rw [h2] at hte
    linarith [Real.pi_pos]
  have harc : ∀ x ∈ Icc (u c') (u (-c') + 2 * π), H (x, 0) ∉ M := by
    rintro x hx ⟨⟨s, t⟩, ⟨-, ht⟩, e⟩
    have ht1 : |t| < 1 := (abs_le.2 ht).trans_lt hc1
    have hD0 : H (x, 0) ∈ D := hHD x
    obtain ⟨k, hk⟩ := (hrad (s, t) ht1).1 (e ▸ hD0)
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 ht1
    have e' : H (x, 0) = H (u t, 0) := by
      rw [hGu t ht', ← e, show s = 0 + k * (2 * π) by simpa using hk, hG.periodic_int]
    obtain ⟨-, m, hm⟩ := hH.injective (x, 0) (u t, 0) (by simp) (by simp) e'
    have h₁ := hu hm₂ ht' (by linarith [ht.1] : -c' < t)
    have h₂ := hu ht' hm₁ (by linarith [ht.2] : t < c')
    simp only at hm
    have h3 : (0 : ℝ) < m * (2 * π) := by linarith [hx.1]
    have h4 : (m : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [hx.2]
    have h5 : (0 : ℤ) < m := by exact_mod_cast (pos_of_mul_pos_left h3 Real.two_pi_pos.le)
    have h6 : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h4 Real.two_pi_pos.le
    omega
  -- a parallel off the strip
  set O := G '' (univ ×ˢ Ioo c 1) with hO
  set O' := G '' (univ ×ˢ Ioo (-1) (-c)) with hO'
  have hBS := isBandSystem (n := Unit) (G := fun _ => G) (fun _ => hG) fun _ _ _ _ _ _ _ => rfl
  have hopen : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → IsOpen (G '' (univ ×ˢ Ioo a b)) := fun a b ha hb =>
    hBS.isOpen_image () _ (isOpen_univ.prod isOpen_Ioo) fun p hp =>
      ⟨trivial, ha.trans_lt hp.2.1, hp.2.2.trans_le hb⟩
  obtain ⟨h, hh0, hh1, hpar, hend₁, hend₂⟩ : ∃ h : ℝ, h ≠ 0 ∧ |h| < 1 ∧
      (∀ x ∈ Icc (u c') (u (-c') + 2 * π), H (x, h) ∉ M) ∧ H (u c', h) ∈ O ∧
        H (u (-c') + 2 * π, h) ∈ O' := by
    have hcont := hH.contMDiff.continuous
    have e1 : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x ∈ Icc (u c') (u (-c') + 2 * π), H (x, h) ∉ M :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun x hx =>
        (show Continuous fun p : ℝ × ℝ => H (p.2, p.1) from
          hcont.comp continuous_swap).continuousAt (x := ((0 : ℝ), x)) |>.eventually
            (hM.isOpen_compl.mem_nhds (harc x hx))
    have e2 : ∀ᶠ h in 𝓝 (0 : ℝ), H (u c', h) ∈ O :=
      (hcont.comp (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
        ((hopen c 1 (by linarith) le_rfl).mem_nhds
          ⟨(0, c'), ⟨mem_univ _, hcc', hc'1⟩, (hGu c' hm₁).symm⟩)
    have e3 : ∀ᶠ h in 𝓝 (0 : ℝ), H (u (-c') + 2 * π, h) ∈ O' :=
      (hcont.comp (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
        ((hopen (-1) (-c) le_rfl (by linarith)).mem_nhds
          ⟨(0, -c'), ⟨mem_univ _, by linarith, by linarith⟩,
            ((hH.periodic _ _).trans (hGu _ hm₂)).symm⟩)
    have e4 : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < 1 :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
    obtain ⟨h, ⟨a, b, c, d⟩, hne⟩ := (((e1.and (e2.and (e3.and e4))).filter_mono
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).and self_mem_nhdsWithin).exists
    exact ⟨h, hne, d, a, b, c⟩
  set C := (fun x => H (x, h)) '' Icc (u c') (u (-c') + 2 * π)
  have hC : IsPreconnected C :=
    isPreconnected_Icc.image _ (hH.contMDiff.continuous.comp (by fun_prop)).continuousOn
  have hCB : C ⊆ (D ∪ M)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ (hd | hm)
    exacts [hh0 (hcore (x, h) hh1 hd), hpar x hx hm]
  -- the two shells
  set E := G '' (Ioo 0 (2 * π) ×ˢ Ioo c 1)
  set E' := G '' (Ioo 0 (2 * π) ×ˢ Ioo (-1) (-c))
  have hoff : ∀ s t, s ∈ Ioo (0 : ℝ) (2 * π) → |t| < 1 → G (s, t) ∉ D := fun s t hs ht hd => by
    obtain ⟨k, hk⟩ := (hrad (s, t) ht).1 hd
    simp only at hk
    have h3 : (0 : ℝ) < k * (2 * π) := hk ▸ hs.1
    have h4 : (k : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [hs.2]
    have h5 : (0 : ℤ) < k := by exact_mod_cast (pos_of_mul_pos_left h3 Real.two_pi_pos.le)
    have h6 : k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h4 Real.two_pi_pos.le
    omega
  have hshift : ∀ s t, |t| < 1 → G (s, t) ∉ D →
      ∃ s' ∈ Ioo (0 : ℝ) (2 * π), G (s', t) = G (s, t) := fun s t ht hd => by
    have e := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 s
    have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 s
    rw [zero_add] at hm
    rw [zsmul_eq_mul] at e
    have hper : G (toIcoMod Real.two_pi_pos 0 s, t) = G (s, t) := by
      conv_rhs => rw [← e, hG.periodic_int]
    exact ⟨_, ⟨hm.1.lt_of_ne fun h0 =>
      hd (hper ▸ (hrad (toIcoMod Real.two_pi_pos 0 s, t) ht).2 ⟨0, by simp [← h0]⟩), hm.2⟩, hper⟩
  have hside : ∀ a b : ℝ, c ≤ a ∨ b ≤ -c → -1 ≤ a → b ≤ 1 →
      IsPreconnected (G '' (Ioo 0 (2 * π) ×ˢ Ioo a b)) ∧
        G '' (Ioo 0 (2 * π) ×ˢ Ioo a b) ⊆ (D ∪ M)ᶜ := fun a b hab ha hb => by
    refine ⟨(isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      hG.contMDiff.continuous.continuousOn, ?_⟩
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have ht1 : |t| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rintro (hd | ⟨⟨s', t'⟩, ⟨-, ht'⟩, e⟩)
    · exact hoff s t hs ht1 hd
    · have e2 : t' = t := (hG.injective _ _ ((abs_le.2 ht').trans_lt hc1) ht1 e).1
      subst e2
      rcases hab with h | h <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
  obtain ⟨hEc, hEB⟩ := hside c 1 (Or.inl le_rfl) (by linarith) le_rfl
  obtain ⟨hE'c, hE'B⟩ := hside (-1) (-c) (Or.inr le_rfl) le_rfl (by linarith)
  have hK : IsPreconnected (E ∪ C ∪ E') := by
    refine IsPreconnected.union' ?_ (IsPreconnected.union' ?_ hEc hC) hE'c
    · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, e⟩ := hend₂
      have ht1 : |t| < 1 := abs_lt.2 ⟨ht.1, by linarith [ht.2]⟩
      have hmem : H (u (-c') + 2 * π, h) ∈ C := ⟨_, ⟨hlen, le_rfl⟩, rfl⟩
      obtain ⟨s', hs', e'⟩ := hshift s t ht1 (e ▸ fun hd => hCB hmem (Or.inl hd))
      exact ⟨_, Or.inr hmem, ⟨(s', t), ⟨hs', ht⟩, e'.trans e⟩⟩
    · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, e⟩ := hend₁
      have ht1 : |t| < 1 := abs_lt.2 ⟨by linarith [ht.1], ht.2⟩
      have hmem : H (u c', h) ∈ C := ⟨_, ⟨le_rfl, hlen⟩, rfl⟩
      obtain ⟨s', hs', e'⟩ := hshift s t ht1 (e ▸ fun hd => hCB hmem (Or.inl hd))
      exact ⟨_, ⟨(s', t), ⟨hs', ht⟩, e'.trans e⟩, hmem⟩
  -- a separation would extend over the strip
  intro U V hU hV hBUV hUne hVne
  by_contra hem
  have key : ∀ U V : Set S, IsOpen U → IsOpen V → (D ∪ M)ᶜ ⊆ U ∪ V → ((D ∪ M)ᶜ ∩ V).Nonempty →
      ¬((D ∪ M)ᶜ ∩ (U ∩ V)).Nonempty → E ∪ C ∪ E' ⊆ U → False := by
    intro U V hU hV hBUV hVne hem hsub
    have hcov : Dᶜ ⊆ (U ∪ G '' (univ ×ˢ Ioo (-1) 1)) ∪ (V \ M) := fun x hx => by
      by_cases hxM : x ∈ M
      · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hxM
        exact Or.inl (Or.inr ⟨p, ⟨mem_univ _, by linarith [hp.1], by linarith [hp.2]⟩, rfl⟩)
      · rcases hBUV (show x ∈ (D ∪ M)ᶜ by rintro (h | h) <;> contradiction) with h | h
        exacts [Or.inl (Or.inl h), Or.inr ⟨h, hxM⟩]
    obtain ⟨y, hy, hyV⟩ := hVne
    obtain ⟨x, hxD, hxU, hxV, hxM⟩ := hconn _ _ (hU.union (hopen (-1) 1 le_rfl le_rfl))
      (hV.sdiff hM) hcov
      (by
        exact ⟨G (π, 0), hoff π 0 ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ (by simp),
          Or.inr ⟨(π, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩⟩)
      ⟨y, fun h => hy (Or.inl h), hyV, fun h => hy (Or.inr h)⟩
    have hxB : x ∈ (D ∪ M)ᶜ := by rintro (h | h) <;> contradiction
    refine hem ⟨x, hxB, ?_, hxV⟩
    rcases hxU with h | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    · exact h
    obtain ⟨s', hs', e⟩ := hshift s t (abs_lt.2 ht) hxD
    rcases lt_or_ge t (-c) with h | h
    · exact hsub (Or.inr ⟨(s', t), ⟨hs', ht.1, h⟩, e⟩)
    rcases lt_or_ge c t with h' | h'
    · exact hsub (Or.inl (Or.inl ⟨(s', t), ⟨hs', h', ht.2⟩, e⟩))
    · exact absurd ⟨(s, t), ⟨mem_univ _, h, h'⟩, rfl⟩ hxM
  have hKB : E ∪ C ∪ E' ⊆ (D ∪ M)ᶜ := union_subset (union_subset hEB hCB) hE'B
  by_cases hKU : ((E ∪ C ∪ E') ∩ U).Nonempty
  · by_cases hKV : ((E ∪ C ∪ E') ∩ V).Nonempty
    · obtain ⟨x, hx, hx'⟩ := hK U V hU hV (hKB.trans hBUV) hKU hKV
      exact hem ⟨x, hKB hx, hx'⟩
    · exact key U V hU hV hBUV hVne hem fun x hx => (hBUV (hKB hx)).resolve_right fun h =>
        hKV ⟨x, hx, h⟩
  · exact key V U hV hU (fun x hx => (hBUV hx).symm) hUne (by rwa [inter_comm V U]) fun x hx =>
      (hBUV (hKB hx)).resolve_left fun h => hKU ⟨x, hx, h⟩

end FloerTheory.TorsionNonvanishing

end
