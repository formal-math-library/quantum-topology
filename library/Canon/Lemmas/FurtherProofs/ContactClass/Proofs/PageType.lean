/-
The type of a page that is cut into a disc.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.PageSurface
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.Surface.PeripheralAroundChart

/-!
# The type of a page that is cut into a disc

The middles of the strips cut the interior of a page into an open disc, so its Euler
characteristic is one less the number of strips.  With the number of binding circles this gives
the genus of the page.

## Main results

* `FurtherProofs.ContactClass.eulerCharacteristic_interior_of_isPageCut`.
* `FurtherProofs.ContactClass.exists_isOfType_of_isPageCut`: the type of the page.
-/

open Set Function Topology Metric AlgebraicTopology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The ends of the sides of a page cut lie over the binding. -/
theorem apply_side_mem_of_isPageCut {M κ : Type*} [TopologicalSpace M] {B : Set M} {π : M → ℂ}
    {Q : ℂ → M} {a : κ × Bool → ℝ → ℂ} {α : κ → ℝ → M} (h : IsPageCut B π Q a α) (i : κ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : α i s ∈ B := by
  have hsI : s ∈ Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [← h.apply_side i true s hsI, h.mem_iff (h.side_mem_closedBall _ hsI)]
  refine ⟨h.norm_side _ s hsI, fun p => ?_⟩
  rintro ⟨t, ht, he⟩
  by_cases hp : p = (i, true)
  · subst hp
    obtain rfl := h.injOn_side _ (Ioo_subset_Icc_self ht) hsI he
    rcases hs with rfl | rfl
    · exact lt_irrefl _ ht.2
    · exact lt_irrefl _ ht.1
  · exact disjoint_left.1 (h.disjoint_side hp) ⟨t, Ioo_subset_Icc_self ht, he⟩ ⟨s, hsI, rfl⟩

/-- **The interior of a page with `d` strips that cut it into a disc has Euler characteristic
`1 - d`.** -/
theorem eulerCharacteristic_interior_of_isPageCut {P : Type} [TopologicalSpace P] [T2Space P]
    [CompactSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P]
    {M : Type*} [TopologicalSpace M] [T2Space M] {B : Set M} {π : M → ℂ} {j : P → M}
    (hj : IsEmbedding j) (hr : range j = B ∪ {q | π q = -1})
    (hb : (𝓡∂ 2).boundary P = j ⁻¹' B) {d : ℕ} {F : Fin d → ℝ × ℝ → M}
    (hFc : ∀ i, ContinuousOn (F i) (Icc 0 1 ×ˢ Icc (-1) 1))
    (hFi : ∀ i, InjOn (F i) (Icc 0 1 ×ˢ Icc (-1) 1))
    (hFd : Pairwise fun i k =>
      Disjoint (F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) (F k '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hFp : ∀ i, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, π (F i p) = -1 ∧ F i p ∉ B)
    {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    (hQ : IsPageCut B π Q a fun i σ => F i ((σ + 1) / 2, 0)) :
    eulerCharacteristic ((𝓡∂ 2).interior P) = 1 - d := by
  have hint : ∀ x : P, x ∈ (𝓡∂ 2).interior P ↔ j x ∉ B := fun x => by
    rw [← ModelWithCorners.compl_boundary, hb]
    rfl
  have hopen : IsOpen ((𝓡∂ 2).interior P) :=
    ModelWithCorners.isOpen_interior (n := ∞) (by simp)
  have hplanar : ∀ x : (𝓡∂ 2).interior P, Surface.IsPlanarAt x := fun x =>
    Surface.IsPlanarAt.comap hopen.isOpenEmbedding_subtypeVal
      ((Surface.interior_eq_setOf_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin).le x.2)
  -- the open boxes of the strips are copies of the plane
  have hπ := Real.pi_pos
  let u : ℂ → ℝ × ℝ := fun z =>
    (Real.arctan z.re / Real.pi + 1 / 2, Real.arctan z.im * (2 / Real.pi))
  have hu : ∀ z, u z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun z => by
    have h1 := Real.arctan_mem_Ioo z.re
    have h2 := Real.arctan_mem_Ioo z.im
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [u]
    · have := (lt_div_iff₀ hπ).2 (show -(1 / 2) * Real.pi < Real.arctan z.re by linarith [h1.1])
      linarith
    · have := (div_lt_iff₀ hπ).2 (show Real.arctan z.re < 1 / 2 * Real.pi by linarith [h1.2])
      linarith
    · rw [mul_div, lt_div_iff₀ hπ]
      linarith [h2.1]
    · rw [mul_div, div_lt_iff₀ hπ]
      linarith [h2.2]
  have hui : Injective u := fun z w hzw => by
    have h1 := congrArg Prod.fst hzw
    have h2 := congrArg Prod.snd hzw
    simp only [u, add_left_inj] at h1 h2
    exact Complex.ext (Real.arctan_injective ((div_left_inj' hπ.ne').1 h1))
      (Real.arctan_injective (mul_right_cancel₀ (by positivity) h2))
  have huI : ∀ z, u z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun z =>
    ⟨Ioo_subset_Icc_self (hu z).1, Ioo_subset_Icc_self (hu z).2⟩
  have huc : Continuous u := by fun_prop
  have hpre : ∀ k z, ∃ x : (𝓡∂ 2).interior P, j x = F k (u z) := fun k z => by
    have h1 := hFp k (u z) ⟨(hu z).1, (huI z).2⟩
    obtain ⟨x, hx⟩ : F k (u z) ∈ range j := hr.ge (Or.inr h1.1)
    exact ⟨⟨x, (hint x).2 (hx ▸ h1.2)⟩, hx⟩
  choose b hbj using hpre
  have hbo : ∀ k, IsOpenEmbedding (b k) := fun k =>
    Surface.isOpenEmbedding_of_injective_of_isPlanarAt hplanar
      (continuous_induced_rng.2 (hj.continuous_iff.2 (by
        rw [show j ∘ Subtype.val ∘ b k = F k ∘ u from funext (hbj k)]
        exact (hFc k).comp_continuous huc huI)))
      fun z w hzw => hui (hFi k (huI z) (huI w) (by rw [← hbj, ← hbj, hzw]))
  -- the middles of the strips
  have hmem : ∀ k (x : (𝓡∂ 2).interior P), x ∈ b k '' {z | z.im = 0} ↔
      j x ∈ F k '' (Icc 0 1 ×ˢ {0}) := fun k x => by
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hbj]
      exact ⟨u z, ⟨(huI z).1, by simp [u, show z.im = 0 from hz]⟩, rfl⟩
    · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, hx⟩
      obtain rfl : q = 0 := hq
      have hend : ∀ s : ℝ, s = 1 ∨ s = -1 → p ≠ (s + 1) / 2 := fun s hs h0 => by
        have h1 := apply_side_mem_of_isPageCut hQ k hs
        simp only [← h0, hx] at h1
        exact (hint x).1 x.2 h1
      have hp0 : 0 < p := lt_of_le_of_ne hp.1 fun h0 =>
        hend (-1) (Or.inr rfl) (by rw [← h0]; norm_num)
      have hp1 : p < 1 := lt_of_le_of_ne hp.2 fun h0 =>
        hend 1 (Or.inl rfl) (by rw [h0]; norm_num)
      refine ⟨⟨Real.tan (Real.pi * (p - 1 / 2)), 0⟩, rfl, ?_⟩
      refine Subtype.ext (hj.injective ?_)
      rw [hbj, ← hx]
      congr 1
      have e1 : Real.arctan (Real.tan (Real.pi * (p - 1 / 2))) = Real.pi * (p - 1 / 2) :=
        Real.arctan_tan (by nlinarith) (by nlinarith)
      ext
      · simp only [u, e1]
        field_simp
        ring
      · simp [u]
  have hline : ∀ k, IsClosed (b k '' {z | z.im = 0}) := fun k => by
    have hc : IsClosed (F k '' (Icc 0 1 ×ˢ {0})) :=
      (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_singleton).image_of_continuousOn
        ((hFc k).mono fun p hp => ⟨hp.1, by rw [mem_singleton_iff.1 hp.2]; norm_num⟩)).isClosed
    convert hc.preimage (hj.continuous.comp continuous_subtype_val) using 1
    ext x
    exact hmem k x
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) P
  obtain ⟨E, -, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 2) (F := P)
  obtain ⟨-, hc⟩ := Surface.eulerCharacteristic_compl_points_union_arcs
    (fun i : Empty => nomatch i) (fun i => nomatch i) (fun i => nomatch i) b hbo
    (fun _ i => nomatch i) (fun k => by simpa [range_eq_empty] using hline k)
    (fun k l hkl => by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, rfl⟩ hz
      obtain ⟨p, hp, hpz⟩ := (hmem l _).1 hz
      refine disjoint_left.1 (hFd hkl) ⟨u z, huI z, (hbj k z).symm⟩ ⟨p, ⟨hp.1, ?_⟩, hpz⟩
      rw [mem_singleton_iff.1 hp.2]
      norm_num)
    (hN.of_homotopyEquiv E)
  set R : Set ((𝓡∂ 2).interior P) := (range fun i : Empty => (nomatch i : ℂ → _) 0) ∪
    ⋃ k, b k '' {z | z.im = 0} with hR
  -- what is left is the open disc
  have hmemR : ∀ x : (𝓡∂ 2).interior P, x ∈ R ↔
      ∃ k, ∃ s ∈ Icc (-1 : ℝ) 1, F k ((s + 1) / 2, 0) = j x := fun x => by
    simp only [hR, range_eq_empty, empty_union, mem_iUnion, hmem]
    refine exists_congr fun k => ⟨?_, fun ⟨s, hs, hx⟩ =>
      ⟨((s + 1) / 2, 0), ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩, hx⟩⟩
    rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, hx⟩
    obtain rfl : q = 0 := hq
    exact ⟨2 * p - 1, ⟨by linarith [hp.1], by linarith [hp.2]⟩, by
      rw [show (2 * p - 1 + 1) / 2 = p by ring, hx]⟩
  have hball : Nonempty (↥Rᶜ ≃ₜ ball (0 : ℂ) 1) := by
    have hin : ∀ z : ball (0 : ℂ) 1, ∃ y : ↥Rᶜ, j y.1 = Q z := fun z => by
      have hz1 : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 z.2
      have hzc : (z : ℂ) ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall z.2
      obtain ⟨x, hx⟩ : Q z ∈ range j := by
        rw [hr, ← hQ.image_eq]
        exact ⟨z, hzc, rfl⟩
      have hxB : j x ∉ B := by
        rw [hx, hQ.mem_iff hzc]
        exact fun h' => hz1.ne h'.1
      refine ⟨⟨⟨x, (hint x).2 hxB⟩, fun hxR => ?_⟩, hx⟩
      obtain ⟨k, s, hs, he⟩ := (hmemR _).1 hxR
      obtain ⟨c, hc⟩ := hQ.exists_eq_side hzc hs (hx.symm.trans he.symm)
      exact hz1.ne (hc ▸ hQ.norm_side _ s hs)
    choose f hf using hin
    have hball_of : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ y : ↥Rᶜ, Q z = j y.1 → z ∈ ball (0 : ℂ) 1 :=
      fun z hz y hy => by
        refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h1 => ?_)
        have hnb := (hint y.1).1 y.1.2
        rw [← hy, hQ.mem_iff hz] at hnb
        push Not at hnb
        obtain ⟨⟨i, c⟩, s, hs, rfl⟩ := hnb h1
        rw [hQ.apply_side i c s (Ioo_subset_Icc_self hs)] at hy
        exact y.2 ((hmemR _).2 ⟨i, s, Ioo_subset_Icc_self hs, hy⟩)
    have hfc : Continuous f := continuous_induced_rng.2 (continuous_induced_rng.2
      (hj.continuous_iff.2 (by
        rw [show j ∘ Subtype.val ∘ Subtype.val ∘ f = fun z : ball (0 : ℂ) 1 => Q z from funext hf]
        exact hQ.continuousOn.comp_continuous continuous_subtype_val
          fun z => ball_subset_closedBall z.2)))
    have hfi : Injective f := fun z w hzw => by
      rcases hQ.eq_or_of_apply_eq (ball_subset_closedBall z.2) (ball_subset_closedBall w.2)
        (by rw [← hf, ← hf, hzw]) with hh | ⟨i, c, s, hs, hh, -⟩
      · exact Subtype.ext hh
      · exact absurd (mem_ball_zero_iff.1 z.2) (by rw [hh, hQ.norm_side _ s hs]; exact lt_irrefl _)
    have hinj : ∀ y y' : ↥Rᶜ, j y.1 = j y'.1 → y = y' := fun y y' h =>
      Subtype.ext (Subtype.ext (hj.injective h))
    have hfs : Surjective f := fun y => by
      have : j y.1 ∈ Q '' closedBall 0 1 := by
        rw [hQ.image_eq, ← hr]
        exact ⟨_, rfl⟩
      obtain ⟨z, hz, hzy⟩ := this
      exact ⟨⟨z, hball_of z hz y hzy⟩, hinj _ _ (by rw [hf]; exact hzy)⟩
    have hfcl : IsClosedMap f := fun C hC => by
      obtain ⟨C', hC', rfl⟩ := isClosed_induced_iff.1 hC
      have hcl : IsClosed (Q '' (C' ∩ closedBall 0 1)) :=
        (((isCompact_closedBall 0 1).inter_left hC').image_of_continuousOn
          (hQ.continuousOn.mono inter_subset_right)).isClosed
      convert (hcl.preimage (hj.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)) : IsClosed
          ((fun y : ↥Rᶜ => j y.1) ⁻¹' _)) using 1
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, ⟨hz, ball_subset_closedBall z.2⟩, (hf z).symm⟩
      · rintro ⟨z, ⟨hz, hzc⟩, hzy⟩
        exact ⟨⟨z, hball_of z hzc y hzy⟩, hz, hinj _ _ (by rw [hf]; exact hzy)⟩
    exact ⟨((IsClosedEmbedding.of_continuous_injective_isClosedMap hfc hfi
      hfcl).isEmbedding.toHomeomorphOfSurjective hfs).symm⟩
  rw [FloerAnalysis.Cells.eulerCharacteristic_of_homeomorph_ball hball] at hc
  simp only [Fintype.card_empty, Fintype.card_fin] at hc
  push_cast at hc
  linarith

/-- **The type of a page that is cut into a disc.**  With `d` strips and `n` binding circles the
genus `g` is given by `d + 1 = 2 g + n`. -/
theorem exists_isOfType_of_isPageCut {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
    {T : Knot.Tube L} (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {d : ℕ}
    {F : Fin d → ℝ × ℝ → M} {δ : ℝ} {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    (hF : IsStripSystem π T δ F)
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a fun i σ => F i ((σ + 1) / 2, 0)) :
    ∃ g, d + 1 = 2 * g + n ∧
      Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | π q = -1}) g n 0 := by
  obtain ⟨P, _, _, _, _, _, _, oP, j, hj, -, -, hr, hb, hcard, -⟩ := exists_pageSurface o hn hsm hπ
  obtain ⟨g, hg⟩ := exists_isOfType_of_orientation oP
  rw [hcard] at hg
  have h1 := (hg.interior (𝓡∂ 2) finrank_euclideanSpace_fin).eulerCharacteristic_eq_of_punctured
  rw [eulerCharacteristic_interior_of_isPageCut hj hr hb hF.continuousOn hF.injOn hF.disjoint
    hF.mem_page hQ] at h1
  push_cast at h1
  exact ⟨g, by omega, hg.of_homeomorph (hj.toHomeomorph.trans (Homeomorph.setCongr hr))⟩

end FurtherProofs.ContactClass
