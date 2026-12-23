/-
A common ribbon about loops in the pages of two open books.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.RibbonFunction
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RibbonInPage

/-!
# Common ribbons

Two open books agree near loops that are dual to strips of the first.  A thin ribbon about the loops
is then a part of a page of each.

## Main results

* `FurtherProofs.ContactClass.exists_isRibbon`: the ribbon.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A smooth function that decreases through `1` at `2 τ` and is constant before `τ`. -/
theorem exists_decreasing {τ : ℝ} (hτ : 0 < τ) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
    (∀ t ≤ τ, ψ t = 2) ∧ (∀ t, 1 ≤ ψ t ↔ t ≤ 2 * τ) ∧
    ∀ t, ψ t = 1 → t = 2 * τ ∧ HasDerivAt ψ (-1) t := by
  let β : ℝ → ℝ := fun t => Real.smoothTransition ((t - τ) * (2 / τ))
  have h0 : ∀ t ≤ τ, β t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (by positivity))
  have h1 : ∀ t, 3 / 2 * τ ≤ t → β t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    rw [← mul_div_assoc, le_div_iff₀ hτ]
    linarith)
  have hlt : ∀ t < 3 / 2 * τ, 1 < 1 + ((2 * τ - t) * β t + (1 - β t)) := fun t ht => by
    have h2 : 0 ≤ β t := Real.smoothTransition.nonneg _
    have h3 : β t ≤ 1 := Real.smoothTransition.le_one _
    rcases h3.lt_or_eq with h | h
    · have := mul_nonneg (show 0 ≤ 2 * τ - t from sub_nonneg.2
        (ht.le.trans (mul_le_mul_of_nonneg_right (by norm_num) hτ.le))) h2
      exact lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos this (sub_pos.2 h))
    · rw [h]
      linarith
  have hge : ∀ t, 3 / 2 * τ ≤ t → 1 + ((2 * τ - t) * β t + (1 - β t)) = 1 + 2 * τ - t :=
    fun t ht => by
      rw [h1 t ht]
      ring
  refine ⟨fun t => 1 + ((2 * τ - t) * β t + (1 - β t)), ?_, fun t ht => ?_, fun t => ?_,
    fun t ht => ?_⟩
  · have : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (by fun_prop)
    fun_prop
  · dsimp only
    rw [h0 t ht]
    norm_num
  · rcases lt_or_ge t (3 / 2 * τ) with h | h
    · exact iff_of_true (hlt t h).le (h.le.trans (mul_le_mul_of_nonneg_right (by norm_num) hτ.le))
    · dsimp only
      rw [hge t h]
      constructor <;> intro <;> linarith
  · rcases lt_or_ge t (3 / 2 * τ) with h | h
    · exact absurd ht (hlt t h).ne'
    · dsimp only at ht
      rw [hge t h] at ht
      obtain rfl : t = 2 * τ := by linarith
      refine ⟨rfl, ((hasDerivAt_id _).const_sub (1 + 2 * τ)).congr_of_eventuallyEq ?_⟩
      filter_upwards [Ioi_mem_nhds (show 3 / 2 * τ < 2 * τ from mul_lt_mul_of_pos_right
          (by norm_num) hτ)] with t ht
      exact hge t (le_of_lt ht)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {π : M → ℂ}

/-- Functions about loops depend only on the page near the loops and on the squares. -/
theorem IsRibbonFunction.congr {κ : Type} {P P' : Set M} {π' : M → ℂ} {F F' : κ → ℝ × ℝ → M}
    {Γ V : Set M} {ε ρ : ℝ} {f : M → ℝ} (h : IsRibbonFunction π P F Γ V ε ρ f)
    (hπ : ∀ x ∈ V, π' x = π x) (hP : V ∩ P' = V ∩ P)
    (hF : ∀ i, ∀ p ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) ×ˢ Icc (-ρ) ρ, F' i p = F i p) :
    IsRibbonFunction π' P' F' Γ V ε ρ f where
  isOpen := h.isOpen
  subset := h.subset
  continuousOn := h.continuousOn
  nonneg := h.nonneg
  eq_zero_iff := hP ▸ h.eq_zero_iff
  isCompact := hP ▸ h.isCompact
  contMDiffAt := h.contMDiffAt
  exists_ne_zero x hx h0 hε := by
    have hπx : π' =ᶠ[𝓝 x] π := eventually_of_mem (h.isOpen.mem_nhds hx.1) hπ
    rw [hπx.mfderiv_eq]
    exact h.exists_ne_zero x (hP ▸ hx) h0 hε
  apply_square i p hp := by
    rw [hP, hF i p hp]
    exact h.apply_square i p hp

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- **A ribbon about loops on the pages of two books.**  Loops dual to the strips `F` of one book
lie on the page of a second book too, with the same angle near them, and there they cross the strips
`F' (j i)`, which near the crossings are the strips `F i`, and no others.  Then both pages have a
common thin ribbon about the loops, and a common closed part `A` with smooth edge about the ribbon
such that every component of the rest of each page reaches the binding and `A`. -/
theorem exists_isRibbon [CompactSpace M] {n' : ℕ} {L' : Knot.Link (𝓡 3) M n'} {π' : M → ℂ}
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    (hB' : Manifold3.IsSupportingOpenBook.IsOpenBook o L' π') (hP : IsPreconnected (openPage L π))
    (hP' : IsPreconnected (openPage L' π')) {T : Knot.Tube L} {T' : Knot.Tube L'}
    {δ δ' : ℝ} {ι κ : Type} [Finite ι] [Finite κ] [Nonempty κ] {F : κ → ℝ × ℝ → M}
    {F' : ι → ℝ × ℝ → M} (hF : IsStripSystem π T δ F) (hF' : IsStripSystem π' T' δ' F') {w : M}
    {g : κ → ℝ → M} (hg : ContactClass.IsDualLoops π L F w g)
    (hgF : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      g i u = F k p → k = i ∧ p.1 = 1 / 2)
    (hπ : ∀ᶠ x in 𝓝ˢ (⋃ i, g i '' Icc 0 1), x ∉ (⋃ i, range (L' i)) ∧ π' x = π x)
    {j : κ → ι} (hj : Injective j)
    (hgF' : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      g i u = F' k p → k = j i ∧ p.1 = 1 / 2)
    (hFF' : ∀ i, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), F' (j i) p = F i p)
    (hreach : ∀ x, π' x = -1 → x ∉ ⋃ i, range (L' i) → x ∉ ⋃ i, g i '' Icc 0 1 →
      ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (C ∩ ⋃ i, range (L' i)).Nonempty ∧
        C ⊆ ((⋃ i, range (L' i)) ∪ {q | π' q = -1}) \ ⋃ i, g i '' Icc 0 1) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) :
    ∃ (ρ τ : ℝ) (Q A U : Set M) (m : M → ℝ), ρ < ρ₀ ∧ 0 < τ ∧ τ < ρ / 8 ∧
      IsRibbon L π F id ρ τ Q ∧ IsRibbon L' π' F' j ρ τ Q ∧ (⋃ i, g i '' Icc 0 1) ⊆ Q ∧
      closure Q ⊆ A ∧ IsClosed A ∧ A ⊆ openPage L π ∧ IsOpen U ∧ A ⊆ U ∧
      (∀ x ∈ U, x ∉ (⋃ i, range (L' i)) ∧ π' x = π x) ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ m U ∧
      (∀ x ∈ U ∩ openPage L π, x ∈ A ↔ 1 ≤ m x) ∧
      (∀ x ∈ A, m x = 1 → ∃ v : TangentSpace (𝓡 3) x,
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x v = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) m x v ≠ 0) ∧
      (∀ x ∈ openPage L π \ A,
        (closure (connectedComponentIn (openPage L π \ A) x) ∩ ⋃ i, range (L i)).Nonempty ∧
        (closure (connectedComponentIn (openPage L π \ A) x) ∩ A).Nonempty) ∧
      ∀ x ∈ openPage L' π' \ A,
        (closure (connectedComponentIn (openPage L' π' \ A) x) ∩ ⋃ i, range (L' i)).Nonempty ∧
        (closure (connectedComponentIn (openPage L' π' \ A) x) ∩ A).Nonempty := by
  have hL : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  have hgP : (⋃ i, g i '' Icc 0 1) ⊆ openPage L π := iUnion_subset fun i => by
    rintro _ ⟨u, -, rfl⟩
    exact hg.mem_page i u
  have hN : {x | (x ∉ (⋃ i, range (L' i)) ∧ π' x = π x) ∧ x ∉ ⋃ i, range (L i)} ∈
      𝓝ˢ (⋃ i, g i '' Icc 0 1) :=
    inter_mem hπ (hL.isOpen_compl.mem_nhdsSet.2 fun x hx => (hgP hx).2)
  -- the squares
  by_contra hG
  obtain ⟨r, hr, hrF⟩ : ∃ r > 0, ∀ p : ℝ × ℝ, dist p (1 / 2, 0) < r → ∀ i, F' (j i) p = F i p :=
    Metric.eventually_nhds_iff.1 (eventually_all.2 hFF') |>.imp fun r h =>
      ⟨h.1, fun p hp => h.2 hp⟩
  obtain ⟨r', hr', hrc⟩ : ∃ r > 0, ∀ s : ℝ, dist s 0 < r →
      ∀ i, ∃ u ∈ Ioo (0 : ℝ) 1, g i u = F i (1 / 2, s) := by
    refine Metric.eventually_nhds_iff.1 (eventually_all.2 fun i => ?_) |>.imp fun r h =>
      ⟨h.1, fun p hp => h.2 hp⟩
    obtain ⟨c, hc, h⟩ := hg.exists_crossing i
    have hs : Tendsto (fun s : ℝ => s / c) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.div_const c).tendsto (0 : ℝ)
    filter_upwards [hs.eventually h, hs.eventually (Ioo_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num))] with s hs1 hs2
    refine ⟨1 / 2 + s / c, ⟨neg_lt_iff_pos_add'.1 hs2.1, lt_sub_iff_add_lt'.1
        (hs2.2.trans_le (by norm_num))⟩, hs1.trans ?_⟩
    rw [mul_div_cancel₀ _ hc.ne']
  obtain ⟨V, ε, ρ, f, hVN, hε, hρ, hρr, h⟩ := exists_isRibbonFunction hB hF hg hN
    (lt_min hρ₀ (lt_min (lt_min hr hr') (show (0 : ℝ) < 1 / 2 by norm_num)))
  obtain ⟨hρ0, hρ1, hρ2⟩ := lt_min_iff.1 hρr |>.imp id lt_min_iff.1
  obtain ⟨hρr, hρr'⟩ := lt_min_iff.1 hρ1
  have hVP : V ∩ openPage L' π' = V ∩ openPage L π := by
    ext x
    refine and_congr_right fun hx => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hVN hx
    simp only [openPage, Set.mem_sdiff, mem_ofPred_eq, h1, h2, h3]
  have hsq : ∀ i, ∀ p ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) ×ˢ Icc (-ρ) ρ, F' (j i) p = F i p :=
    fun i p hp => hrF p (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      constructor <;> constructor <;> dsimp only <;> linarith) i
  have h' := h.congr (F' := fun i => F' (j i)) (fun x hx => (hVN hx).1.2) hVP hsq
  have hc : ∀ i, ∀ s ∈ Icc (-(ρ / 2)) (ρ / 2), ∃ u ∈ Ioo (0 : ℝ) 1, g i u = F i (1 / 2, s) :=
    fun i s hs => hrc s (by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (abs_le.2 hs).trans_lt ((half_le_self hρ.le).trans_lt hρr')) i
  obtain ⟨t₁, ht₁, H₁⟩ := h.exists_forall_isRibbon hB hP hF injective_id
    (fun i => (hg.contMDiff i).continuous) hg.apply_zero hg.apply_one hg.eq_of_eq hgP hε
    (half_pos hρ) (half_lt_self hρ) hρ2 hgF hc hg.exists_reaching
  obtain ⟨t₂, ht₂, H₂⟩ := h'.exists_forall_isRibbon hB' hP' hF' hj
    (fun i => (hg.contMDiff i).continuous) hg.apply_zero hg.apply_one hg.eq_of_eq
    (fun x hx => (hVP.ge ⟨h.subset hx, hgP hx⟩).2) hε (half_pos hρ) (half_lt_self hρ) hρ2 hgF'
    (fun i s hs => by
      rw [hsq i (1 / 2, s) ⟨⟨by linarith, le_add_of_nonneg_right hρ.le⟩,
          (neg_le_neg (half_le_self hρ.le)).trans
          hs.1, hs.2.trans
          (half_le_self hρ.le)⟩]
      exact hc i s hs) hreach
  obtain ⟨a, ha, haε⟩ := exists_between
    (lt_min (lt_min ht₁ ht₂) (lt_min (half_pos hρ) hε) : 0 < min (min t₁ t₂) (min (ρ / 2) ε))
  obtain ⟨⟨ha1, ha2⟩, haρ, haε⟩ := lt_min_iff.1 haε |>.imp lt_min_iff.1 lt_min_iff.1
  obtain ⟨ψ, hψ, hψ0, hψ1, hψ2⟩ := exists_decreasing (τ := a / 8) (by positivity)
  obtain ⟨h1, hA, h2⟩ := H₁ (a / 8) (by positivity) (by linarith) _ rfl
  obtain ⟨h3, -, h4⟩ := H₂ (a / 8) (by positivity) (by linarith) _ rfl
  rw [hVP] at h3 h4
  refine hG ⟨ρ / 2, a / 8, {x ∈ V ∩ openPage L π | f x < a / 8},
    {x ∈ V ∩ openPage L π | f x ≤ 2 * (a / 8)}, V ∩ f ⁻¹' Iio ε, ψ ∘ f, by linarith, by positivity,
    div_lt_div_of_pos_right haρ (by norm_num), h1, h3, fun x hx => ?_, closure_minimal
        (fun x hx => ⟨hx.1, ?_⟩) hA, hA,
    fun x hx => hx.1.2, h.continuousOn.isOpen_inter_preimage h.isOpen isOpen_Iio, fun x hx =>
      ⟨hx.1.1, hx.2.trans_lt (by linarith)⟩, fun x hx => (hVN hx.1).1, fun x hx => ?_,
      fun x hx => ?_, fun x hx hx1 => ?_, h2, h4⟩
  · have hx' : x ∈ V ∩ openPage L π := ⟨h.subset hx, hgP hx⟩
    exact ⟨hx', ((h.eq_zero_iff x hx').2 hx).trans_lt (by positivity)⟩
  · linarith [hx.2]
  · rcases (h.nonneg x hx.1).eq_or_lt with h0 | h0
    · refine (contMDiffAt_const (c := (2 : ℝ)) |>.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(h.continuousOn.continuousAt (h.isOpen.mem_nhds hx.1)).eventually
        (Iio_mem_nhds (h0.symm.trans_lt (show 0 < a / 8 by positivity)))] with y hy
      exact hψ0 _ (le_of_lt hy)
    · exact (hψ.contMDiff.contMDiffAt.comp x (h.contMDiffAt x hx.1 h0 hx.2)).contMDiffWithinAt
  · rw [comp_apply, hψ1]
    exact ⟨fun h => h.2, fun h => ⟨⟨hx.1.1, hx.2⟩, h⟩⟩
  · obtain ⟨h5, h6⟩ := hψ2 _ hx1
    obtain ⟨v, hv, hfv⟩ := h.exists_ne_zero x hx.1 (h5 ▸ by positivity) (h5 ▸ by linarith)
    have h7 := (h.contMDiffAt x hx.1.1 (h5 ▸ by positivity) (h5 ▸ by linarith)).mdifferentiableAt
      (by simp) |>.hasMFDerivAt
    refine ⟨v, hv, ?_⟩
    rw [(h6.hasFDerivAt.hasMFDerivAt.comp x h7).mfderiv]
    refine fun h8 => hfv ?_
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v := ⟨_, rfl⟩
    have h9 : e * -1 = 0 := he ▸ h8
    have h10 : e = 0 := by linarith
    exact he.symm.trans h10

end FurtherProofs.ContactClass
