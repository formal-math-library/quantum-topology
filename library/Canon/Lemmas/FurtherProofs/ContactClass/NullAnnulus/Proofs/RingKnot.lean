/-
Knots in a page of an open book that cross one strip in a straight segment.
-/
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PageKnot
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.PageMiddles
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.PageHomogeneity

/-!
# Knots across a strip

A knot in a page of an open book that crosses the strips once is moved in the page until it crosses
the middle of the strip in a given segment and runs through a given point off the strips.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.exists_ringKnot`: the moved knot.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}
  {K : Knot.Link (𝓡 3) M 1} {i : Fin d} {s₀ : ℝ}

/-- The crossing of a knot in the page with a strip is moved along the strip. -/
theorem IsStripBook.exists_shiftedKnot (h : IsStripBook o T ρ δ F) (hK : IsPageNull L ρ K)
    (hi : ∀ j ≠ i, Disjoint (range (K 0)) (F j '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hKF : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∈ range (K 0) ↔ p.1 = 1 / 2)
    (hs : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ K' : Knot.Link (𝓡 3) M 1, IsPageNull L ρ K' ∧
      (∀ u ∈ Icc (-5 / 8 : ℝ) (5 / 8), F i (s₀, u) ∈ range (K' 0)) ∧
      ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-5 / 8 : ℝ) (5 / 8), F j p ∈ range (K' 0) →
        j = i ∧ p.1 = s₀ := by
  have hF := h.isStripSystem
  have hB := h.isOpenBook.1
  obtain ⟨Θ, hΘ, hΘs⟩ := Manifold.exists_isSupportedFamily_apply_eq isOpen_Ioo isPreconnected_Ioo
    (x := (1 / 2 : ℝ)) (by norm_num) hs
  let b : ContDiffBump (0 : ℝ) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩
  have hb : tsupport b ⊆ Ioo (-1) 1 := by
    rw [b.tsupport_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by norm_num [b]) (by norm_num [b])
  have hG := hΘ.fibre_fst b.contDiff b.hasCompactSupport.isCompact hb
    fun a ha => image_eq_zero_of_notMem_tsupport ha
  set G : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p => (Θ (t * b p.2) p.1, p.2) with hGd
  have hb1 : ∀ u ∈ Icc (-5 / 8 : ℝ) (5 / 8), b u = 1 := fun u hu =>
    b.one_of_mem_closedBall (by
      rw [Real.closedBall_eq_Icc]
      exact ⟨(by norm_num [b] : (0 : ℝ) - b.rIn = -5 / 8).trans_le hu.1,
        hu.2.trans_eq (by norm_num [b] : (5 / 8 : ℝ) = 0 + b.rIn)⟩)
  obtain ⟨C, hC, hCR, hGC⟩ := hG.2.2.2
  let N : Set M := (⋃ j ∈ {j | j ≠ i}, F j '' (Icc 0 1 ×ˢ Icc (-1) 1))ᶜ
  have hN : IsOpen N := by
    refine isOpen_compl_iff.2 (Set.Finite.isClosed_biUnion (toFinite _) fun j _ => ?_)
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hF.continuousOn j)).isClosed
  have hCb : C ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    hCR.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  obtain ⟨ψ, -, hψN, -, hψ, hψF⟩ := exists_isotopy_of_page L.isClosed_carrier hB (ι := Unit)
    (f := fun _ => F i) (isOpen_Ioo.prod isOpen_Ioo) (fun _ => hF.contMDiffOn i)
    (fun _ => hF.mfderiv_injective i)
    (fun _ => (hF.injOn i).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    (fun _ p hp => hF.mem_page i p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) hC hCR hG.1 hG.2.1 hG.bijective
    hG.bijective_fderiv hGC hN fun _ => by
      rintro _ ⟨p, hp, rfl⟩ hx
      obtain ⟨j, hj, q, hq, he⟩ := mem_iUnion₂.1 hx
      exact hj (hF.eq_of_apply_eq hq (hCb hp) he).1
  obtain ⟨K', hK', hK'n⟩ := hK.image (fun x hx => (hB x hx).1.mdifferentiableAt (by simp)) (ψ 1)
    (hψ 1)
  have hmem : ∀ x, ψ 1 x ∈ range (K' 0) ↔ x ∈ range (K 0) := fun x =>
    ⟨fun ⟨u, hu⟩ => ⟨u, (ψ 1).injective ((hK' u).symm.trans hu)⟩,
      fun ⟨u, hu⟩ => ⟨u, (hK' u).trans (congrArg (ψ 1) hu)⟩⟩
  have hb' : ∀ {u : ℝ}, u ∈ Icc (-5 / 8 : ℝ) (5 / 8) → u ∈ Ioo (-1 : ℝ) 1 := fun hu =>
    ⟨lt_of_lt_of_le (by norm_num) hu.1, hu.2.trans_lt (by norm_num)⟩
  refine ⟨K', hK'n, fun u hu => ?_, fun j p hp hpK => ?_⟩
  · have h1 := hψF () (1 / 2, u) ⟨by norm_num, hb' hu⟩
    simp only [hGd, hb1 u hu, mul_one, hΘs] at h1
    rw [← h1, hmem]
    exact (hKF _ ⟨by norm_num, Ioo_subset_Icc_self (hb' hu)⟩).2 rfl
  · have hpb : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨hp.1, Ioo_subset_Icc_self (hb' hp.2)⟩
    have hji : j = i := by
      by_contra hne
      have h1 := hψN 1 (F j p) fun hx => hx (mem_iUnion₂.2 ⟨j, hne, p, hpb, rfl⟩)
      rw [← h1, hmem] at hpK
      exact disjoint_left.1 (hi j hne) hpK ⟨p, hpb, rfl⟩
    subst hji
    refine ⟨rfl, ?_⟩
    have hpR : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
      refine ⟨?_, hb' hp.2⟩
      have h1 := (hK'n.1 hpK).2
      rw [strip_mem_binding_iff hF j hpb, not_or] at h1
      exact ⟨lt_of_le_of_ne hp.1.1 (Ne.symm h1.1), lt_of_le_of_ne hp.1.2 h1.2⟩
    obtain ⟨q, hq⟩ := (hG.bijective 1).2 p
    have hqR : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := (hG.mem_iff 1 q).1 (hq ▸ hpR)
    have hq2 : q.2 = p.2 := by rw [← hq]
    have h1 := hψF () q hqR
    rw [hq] at h1
    rw [← h1, hmem, hKF q ⟨Ioo_subset_Icc_self hqR.1, Ioo_subset_Icc_self hqR.2⟩] at hpK
    have h2 := congrArg Prod.fst hq
    simp only [hGd, hq2, hb1 p.2 hp.2, mul_one, hpK, hΘs] at h2
    exact h2.symm

/-- **Knots across a strip.**  A null knot of the page that crosses the strips once, in the strip
`F i`, is moved in the page until it crosses the middle of this strip in the segment over `s₀` and
runs through `w`. -/
theorem IsStripBook.exists_ringKnot (h : IsStripBook o T ρ δ F) {w : M} (hw : w ∈ openPage L ρ)
    (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) (hK : IsPageNull L ρ K)
    (hi : ∀ j ≠ i, Disjoint (range (K 0)) (F j '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hKF : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∈ range (K 0) ↔ p.1 = 1 / 2)
    (hs : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ K' : Knot.Link (𝓡 3) M 1, IsPageNull L ρ K' ∧ K' 0 π = w ∧
      (∀ β ∈ Icc (-1 / 4 : ℝ) (1 / 4), K' 0 β = F i (s₀, 2 * β)) ∧
      ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2), ∀ β, F j p = K' 0 β →
        j = i ∧ p.1 = s₀ := by
  have hF := h.isStripSystem
  have hB := h.isOpenBook.1
  obtain ⟨K₁, hK₁, hsK, hmem⟩ := h.exists_shiftedKnot hK hi hKF hs
  -- the knot runs along the segment
  have hR : ∀ {β : ℝ}, β ∈ Ioo (-5 / 16 : ℝ) (5 / 16) →
      (s₀, 2 * β) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun hβ =>
    ⟨hs, by linarith [hβ.1], by linarith [hβ.2]⟩
  have hl : ContDiff ℝ ∞ fun β : ℝ => (s₀, 2 * β) :=
    contDiff_const.prodMk (contDiff_const.mul contDiff_id)
  have hd : ∀ β ∈ Ioo (-5 / 16 : ℝ) (5 / 16),
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun β => F i (s₀, 2 * β)) β ≠ 0 := fun β hβ h0 => by
    have h1 : HasDerivAt (fun β : ℝ => (s₀, 2 * β)) ((0, 2) : ℝ × ℝ) β :=
      (hasDerivAt_const β s₀).prodMk (by simpa using (hasDerivAt_id β).const_mul 2)
    have h2 := (((hF.contMDiffOn i).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      (hR hβ))).mdifferentiableAt (by simp)).hasMFDerivAt.comp β h1.hasFDerivAt.hasMFDerivAt
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i) (s₀, 2 * β) ((1 : ℝ) • ((0, 2) : ℝ × ℝ)) = 0 :=
      (DFunLike.congr_fun h2.mfderiv (1 : ℝ)).symm.trans (DFunLike.congr_fun h0 (1 : ℝ))
    rw [one_smul] at h3
    exact two_ne_zero (congrArg Prod.snd
      ((injective_iff_map_eq_zero _).1 (hF.mfderiv_injective i _ (hR hβ)) _ h3))
  obtain ⟨K₂, hK₂, hK₂₁, hK₂e⟩ := hK₁.exists_parameter (α := fun β => F i (s₀, 2 * β))
    (p := -5 / 16) (q := 5 / 16) (a := -1 / 4) (b := 1 / 4)
    ((hF.contMDiffOn i).comp hl.contMDiff.contMDiffOn fun β hβ => hR hβ) hd
    (fun β hβ β' hβ' he => mul_left_cancel₀ two_ne_zero (congrArg Prod.snd (hF.injOn i
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hR hβ))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hR hβ')) he)))
    (by
      rintro _ ⟨β, hβ, rfl⟩
      exact hsK _ ⟨by linarith [hβ.1], by linarith [hβ.2]⟩) (by norm_num) (by norm_num)
    (by norm_num) (by linarith [Real.pi_gt_three])
  -- a point of the knot off the middles of the strips is moved to the given one
  let N : Set M := (⋃ j, F j '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)))ᶜ
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono subset_rfl (Icc_subset_Icc (by norm_num) (by norm_num))
  have hN : IsOpen N := isOpen_compl_iff.2 (isClosed_iUnion_of_finite fun j =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((hF.continuousOn j).mono hsub)).isClosed)
  have hmem' : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ β, F j p = K₂ 0 β →
      j = i ∧ p.1 = s₀ := fun j p hp β he =>
    hmem j p ⟨hp.1, le_trans (by norm_num) hp.2.1, hp.2.2.trans (by norm_num)⟩ (he ▸ hK₂₁ ⟨β, rfl⟩)
  have hπN : K₂ 0 π ∈ N := fun hx => by
    obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 hx
    obtain ⟨rfl, h1⟩ := hmem' j p hp π he
    have h2 : K₂ 0 (p.2 / 2) = K₂ 0 π := by
      rw [← he, hK₂e _
          ⟨(le_div_iff₀ zero_lt_two).2 (le_trans (by norm_num) hp.2.1), (div_le_iff₀ zero_lt_two).2
          (hp.2.2.trans (by norm_num))⟩]
      exact congrArg (F j) (Prod.ext h1.symm (by ring))
    obtain ⟨k, hk⟩ := (K₂.injective h2).2
    have hπ := Real.pi_gt_three
    rcases le_or_gt 0 k with hk0 | hk0
    · have h3 := mul_nonneg (Int.cast_nonneg (R := ℝ) hk0) Real.two_pi_pos.le
      linarith [hp.2.2]
    · have h3 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      linarith [hp.2.1, mul_le_mul_of_nonneg_right h3 Real.two_pi_pos.le]
  have hc := h.isPreconnected_sdiff_middles (r := 1 / 2) (by norm_num)
  obtain ⟨φ, -, hφN, -, hφ, hφw⟩ := exists_isotopy_apply_eq_of_page L.isClosed_carrier hB hN hc
    (x := K₂ 0 π) (y := w) ⟨hK₂.1 ⟨π, rfl⟩, hπN⟩ ⟨hw, fun hx => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact hwF j (image_mono hsub hj)⟩
  obtain ⟨K₃, hK₃, hK₃n⟩ := hK₂.image (fun x hx => (hB x hx).1.mdifferentiableAt (by simp)) (φ 1)
    (hφ 1)
  have hfix : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2), φ 1 (F j p) = F j p :=
    fun j p hp => hφN 1 _ fun hx => hx (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
  refine ⟨K₃, hK₃n, (hK₃ π).trans hφw, fun β hβ => ?_, fun j p hp β he => ?_⟩
  · rw [hK₃, hK₂e β hβ, hfix]
    exact ⟨Ioo_subset_Icc_self hs, by linarith [hβ.1], by linarith [hβ.2]⟩
  · have hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) :=
      ⟨hp.1, le_trans (by norm_num) hp.2.1, hp.2.2⟩
    rw [hK₃, ← hfix j p hp'] at he
    exact hmem' j p hp' β ((φ 1).injective he)

end FurtherProofs.ContactClass
