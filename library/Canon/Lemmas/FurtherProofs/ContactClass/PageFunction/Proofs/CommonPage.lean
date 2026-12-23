/-
Two open books with a common piece of a page have common bends off it.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.CommonGerm.PageTurns
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.MovedSlit
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.OpenBookSlit
import Canon.Lemmas.FurtherProofs.ContactClass.Slit.Proofs.CommonBends

/-!
# Open books with a common piece of a page

Let `A` be a closed piece of the pages of angle `π` of two open books, with the same positive side,
and let the rest of either page be joined to the binding off `A`.  Up to an isotopy that fixes `A`,
the lower halves of the two books have common bends off `A`.

## Main results

* `FurtherProofs.ContactClass.IsSmoothTurn.exists_bends`: the common bends.
-/

noncomputable section

open Set Function Filter ContactClass Canon HandleCalculus Relation
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n n' : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} {π π' : M → ℂ}
  {T : Knot.Tube L} {T' : Knot.Tube L'} {H H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- Near a point of the page of angle `π` the page is where the angle is real. -/
theorem IsSmoothTurn.eventually_mem_openPage_iff [T2Space M] (h : IsSmoothTurn π T H) {x : M}
    (hx : x ∈ openPage L π) : ∀ᶠ y in 𝓝 x, y ∈ openPage L π ↔ (π y).im = 0 := by
  have hL : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  have h1 : ContinuousAt (fun y => (π y).re) x :=
    Complex.continuous_re.continuousAt.comp (h.angle x hx.2).1.continuousAt
  filter_upwards [hL.isOpen_compl.mem_nhds hx.2,
    h1.eventually_lt_const (show (π x).re < 0 by rw [hx.1]; norm_num)] with y hy hre
  refine ⟨fun h2 => by rw [h2.1]; simp, fun h2 => ⟨Complex.ext ?_ (by simpa using h2), hy⟩⟩
  have h3 := Complex.abs_re_eq_norm.2 h2
  rw [(h.angle y hy).2.1, abs_of_neg hre] at h3
  rw [Complex.neg_re, Complex.one_re]
  linarith

/-- **Common bends off a common piece of a page.** -/
theorem IsSmoothTurn.exists_bends [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (h : IsSmoothTurn π T H) (h' : IsSmoothTurn π' T' H')
    (o : Manifold.Orientation (𝓡 3) M) {A U : Set M} {m : M → ℝ} (hA : IsClosed A)
    (hne : A.Nonempty) (hAP : A ⊆ openPage L π) (hAP' : A ⊆ openPage L' π')
    (hsign : ∀ᶠ x in 𝓝ˢ A, SignType.sign (π x).im = SignType.sign (π' x).im)
    (hU : IsOpen U) (hAU : A ⊆ U) (hm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ m U)
    (hmA : ∀ x ∈ U ∩ openPage L π, x ∈ A ↔ 1 ≤ m x)
    (hm1 : ∀ x ∈ A, m x = 1 → ∃ v : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x v = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) m x v ≠ 0)
    (hlow : ∀ x ∈ openPage L π \ A, ∃ S ⊆ ((⋃ i, range (L i)) ∪ {q | π q = -1}) \ A,
      IsPreconnected S ∧ x ∈ S ∧ (S ∩ ⋃ i, range (L i)).Nonempty)
    (hlow' : ∀ x ∈ openPage L' π' \ A, ∃ S ⊆ ((⋃ i, range (L' i)) ∪ {q | π' q = -1}) \ A,
      IsPreconnected S ∧ x ∈ S ∧ (S ∩ ⋃ i, range (L' i)).Nonempty) :
    ∃ (ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (V V' : Set M), Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x ∈ A, ψ t x = x) ∧
      ReflTransGen (IsBendOff A) {x | (bookFunction π T x).im < 0} V ∧
      ReflTransGen (IsBendOff A) (ψ 1 '' {x | (bookFunction π' T' x).im < 0}) V' ∧
      IsFlowMovableOff 3 A V V' := by
  -- near `A` the two pages are the same
  obtain ⟨O, hO, hAO, hOP⟩ := mem_nhdsSet_iff_exists.1 <| (hsign.and (hU.mem_nhdsSet.2 hAU)).and <|
    (eventually_nhdsSet_iff_forall.2 fun x hx => h.eventually_mem_openPage_iff (hAP hx)).and
      (eventually_nhdsSet_iff_forall.2 fun x hx => h'.eventually_mem_openPage_iff (hAP' hx))
  have hPP : ∀ x ∈ O, x ∈ openPage L π ↔ x ∈ openPage L' π' := fun x hx => by
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := hOP hx
    rw [h2, h3, ← sign_eq_zero_iff, h1, sign_eq_zero_iff]
  have hm1' : ∀ x ∈ A, m x = 1 → ∃ v : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π' x v = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) m x v ≠ 0 := fun x hx hx1 => by
    obtain ⟨v, hv, hmv⟩ := hm1 x hx hx1
    obtain ⟨X, _, _, _, _, _, ι, hι⟩ := exists_isDoublePage o h
    obtain ⟨p, rfl⟩ := hι.range_eq.superset (.inr (.inr (hAP hx).1))
    obtain ⟨w, rfl⟩ := hι.exists_mfderiv_eq h (hAP hx) hv
    refine ⟨_, ?_, hmv⟩
    refine (mfderiv_comp_apply p ((h'.angle _ (hAP' hx).2).1.mdifferentiableAt (by simp))
      ((hι.contMDiff p).mdifferentiableAt (by simp)) w).symm.trans ?_
    have he : π' ∘ ι =ᶠ[𝓝 p] fun _ => -1 := by
      filter_upwards [hι.eventually_page h (hAP hx),
        hι.contMDiff.continuous.continuousAt.eventually_mem (hO.mem_nhds (hAO hx))] with q hq hqO
      exact ((hPP _ hqO).1 hq).1
    rw [he.mfderiv_eq, mfderiv_const]
    rfl
  obtain ⟨k, -, hk, hW, hWA, hWH⟩ := h.exists_isSlitFunction o hA hne hAP hU hAU hm hmA hm1 hlow
  obtain ⟨k', -, hk', hW', hWA', hWH'⟩ := h'.exists_isSlitFunction o hA hne hAP' hO hAO
    (hm.mono fun x hx => (hOP hx).1.2)
    (fun x hx => hmA x ⟨(hOP hx.1).1.2, (hPP x hx.1).2 hx.2⟩) hm1' hlow'
  -- an isotopy makes the turns of the pages agree near `A`
  obtain ⟨ψ, hψ, -, hψA, hψH⟩ := FarFloer.Contact.exists_isotopy_pageTurn_eq
    (fun x hx => (h.angle x hx).1) (fun x hx => (h'.angle x hx).1) h.contMDiff h'.contMDiff h'.add
    h.isPageTurn h'.isPageTurn hA.isCompact isOpen_univ (subset_univ A)
    (disjoint_left.2 fun x hx => (hAP hx).2) (disjoint_left.2 fun x hx => (hAP' hx).2)
    (fun x hx => (hAP hx).1) (fun x hx => (hAP' hx).1) hsign
  have hfix : ∀ t, ∀ x ∈ A, ψ t x = x := fun t x hx =>
    hψA.self_of_nhdsSet x hx (by rw [(hAP hx).1]; simp) t
  have hsymm : ∀ x, (ψ 1).symm x ∈ A ↔ x ∈ A := fun x =>
    ⟨fun hx => by rwa [← (ψ 1).apply_symm_apply x, hfix 1 _ hx],
      fun hx => by rwa [← hfix 1 x hx, (ψ 1).symm_apply_apply]⟩
  have hslit : {x | 1 + k x • bookFunction π T x ∉ Complex.slitPlane} = A := by
    ext x
    exact (not_congr (hWA x)).trans not_not
  -- near `A` the two functions are known from the times and the feet of the points
  have heq : (fun x => 1 + k' x • bookFunction π' T' x) ∘ (ψ 1).symm =ᶠ[𝓝ˢ A]
      fun x => 1 + k x • bookFunction π T x := by
    refine eventually_nhdsSet_iff_forall.2 fun x₀ hx₀ => ?_
    have hL : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
    have h0 : (-π x₀).arg = 0 := by
      rw [(hAP hx₀).1]
      simp
    have hg : ContinuousAt (fun x => (-π x).arg) x₀ :=
      ContinuousAt.comp (g := Complex.arg)
        (Complex.continuousAt_arg (by rw [(hAP hx₀).1]; simp))
        (h.angle x₀ (hAP hx₀).2).1.continuousAt.neg
    have hG : Tendsto (fun x => ((-π x).arg, H (-(-π x).arg) x)) (𝓝 x₀) (𝓝 (0, x₀)) := by
      have h1 : ContinuousAt (fun x => H (-(-π x).arg) x) x₀ :=
        ContinuousAt.comp (g := fun p : ℝ × M => H p.1 p.2) h.contMDiff.continuous.continuousAt
          (hg.neg.prodMk continuousAt_id)
      have h2 := (hg.prodMk h1).tendsto
      rwa [h0, neg_zero, h.turn_zero] at h2
    have hπ2 : Icc (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝 (0 : ℝ) :=
      Icc_mem_nhds (neg_lt_zero.2 Real.pi_div_two_pos) Real.pi_div_two_pos
    filter_upwards [hG.eventually (eventually_nhdsSet_iff_forall.1 hψH (0, x₀) ⟨rfl, hx₀⟩),
      (continuousAt_snd.tendsto.comp hG).eventually (eventually_nhdsSet_iff_forall.1 hWH x₀ hx₀),
      (continuousAt_snd.tendsto.comp hG).eventually (eventually_nhdsSet_iff_forall.1 hWH' x₀ hx₀),
      (continuousAt_snd.tendsto.comp hG).eventually (hO.mem_nhds (hAO hx₀)),
      (continuousAt_fst.tendsto.comp hG).eventually hπ2, hL.isOpen_compl.mem_nhds (hAP hx₀).2]
      with x h1 h2 h3 h4 h5 h6
    have hq := h.turn_back h6
    have hx : H (-π x).arg (H (-(-π x).arg) x) = x := by
      rw [← h.add, add_neg_cancel, h.turn_zero]
    have h7 := h1 (by rw [hq.1]; simp)
    have h8 := h2 hq _ h5
    have h9 := h3 ((hPP _ h4).1 hq) _ h5
    simp only [comp_apply] at h7 h8 h9 ⊢
    rw [hx] at h7 h8
    have h10 : (ψ 1).symm x = H' (-π x).arg (H (-(-π x).arg) x) :=
      (ψ 1).injective ((ψ 1).apply_symm_apply x |>.trans h7.symm)
    rw [h8, h10, h9]
  obtain ⟨V, V', hV, hV', hVV⟩ := hW.exists_bends (hW'.comp_diffeomorph (ψ 1).symm)
    (fun x => (hWA' _).trans ((not_congr (hsymm x)).trans (hWA x).symm)) (hslit ▸ heq)
  have him : ∀ {k : M → ℝ} {F : M → ℂ} {x : M}, 0 < k x →
      ((1 + k x • F x).im < 0 ↔ (F x).im < 0) := fun {k F x} hk => by
    rw [Complex.add_im, Complex.one_im, zero_add, Complex.smul_im, smul_eq_mul]
    exact ⟨fun h => not_le.1 fun h0 => h.not_ge (mul_nonneg hk.le h0), mul_neg_of_pos_of_neg hk⟩
  rw [hslit] at hV hV' hVV
  refine ⟨ψ, V, V', hψ, hfix, ?_, ?_, hVV⟩
  · convert hV using 2
    ext x
    exact (him (hk x)).symm
  · convert hV' using 2
    ext x
    rw [(ψ 1).image_eq_preimage_symm]
    exact (him (hk' _)).symm

end FurtherProofs.ContactClass
