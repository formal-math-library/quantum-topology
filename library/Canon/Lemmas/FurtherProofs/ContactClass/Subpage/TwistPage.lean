/-
Inner pages of an open book before and after a half twist.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.PageMap
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.InnerPage

/-!
# Inner pages before and after a half twist

An inner page that the twist box misses is an inner page of the open book after the half twist.

## Main results

* `FurtherProofs.ContactClass.IsInnerPage.of_twist`: the inner page after the half twist.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open HalfTwist FloerAnalysis.Contact HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {Φ : ℝ × ℂ → M} {ε θ : ℝ}
  {χ a : ℝ → ℝ} {s : M → ℂ}

/-- **The rest of the page reaches the binding** after a half twist, if it did before. -/
theorem HalfTwist.IsTwistBox.exists_isPreconnected (hΦ : IsTwistBox o s Φ ε) (h : IsTwist 1 ε χ a)
    (hθ : |θ| + ε < Real.pi) {Q : Set M} (hQ : Disjoint Q (Φ '' box ε))
    (hs : ∀ x ∈ closedPage θ s \ Q, ∃ T ⊆ closedPage θ s \ Q,
      IsPreconnected T ∧ x ∈ T ∧ ∃ y ∈ T, s y = 0) :
    ∀ x ∈ closedPage θ (twist χ a s Φ ε) \ Q, ∃ T ⊆ closedPage θ (twist χ a s Φ ε) \ Q,
      IsPreconnected T ∧ x ∈ T ∧ ∃ y ∈ T, twist χ a s Φ ε y = 0 := by
  obtain ⟨t₁, K, ht₁, -, hKc, hK, hKid, hKe, hKi, hK0⟩ := hΦ.exists_pageMap h hθ
  have hε := hΦ.pos
  have hedge : ∀ b, ∀ σ ∈ Icc (-1 : ℝ) 1, edgePoint ε t₁ b σ ∈ oldPage θ ε := fun b σ hσ =>
    edgePoint_mem_oldPage hε ht₁ b hσ
  have hKQ : ∀ x ∈ closedPage θ s, K x ∈ Q → x ∈ Q := by
    intro x hx hxQ
    have h1 : K x ∉ Φ '' box ε := disjoint_left.1 hQ hxQ
    have h3 : K x ∈ closedPage θ s := by
      obtain ⟨r, hr, he⟩ := hK.le (mem_image_of_mem K hx)
      refine ⟨r, hr, ?_⟩
      rwa [hΦ.twist_of_notMem h fun h2 => h1 (image_mono (twistCore_subset_box hε) h2)] at he
    rcases hKi _ h3 _ hx (hKid _ h1) with h4 | ⟨b, σ, hσ, h4, -⟩
    · rwa [← h4]
    · exact absurd ⟨_, (hedge b σ hσ).1, h4.symm⟩ h1
  -- the image of a connected set that reaches a zero of the new function
  have key : ∀ T ⊆ closedPage θ s \ Q, IsPreconnected T → ∀ x ∈ T, (∃ y ∈ T,
      twist χ a s Φ ε (K y) = 0) → ∃ T ⊆ closedPage θ (twist χ a s Φ ε) \ Q,
      IsPreconnected T ∧ K x ∈ T ∧ ∃ y ∈ T, twist χ a s Φ ε y = 0 := by
    rintro T hT hTc x hx ⟨y, hy, hy0⟩
    refine ⟨K '' T, ?_, hTc.image K (hKc.mono fun z hz => (hT hz).1), mem_image_of_mem K hx, K y,
      mem_image_of_mem K hy, hy0⟩
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hK.le (mem_image_of_mem K (hT hz).1), fun h' => (hT hz).2 (hKQ z (hT hz).1 h')⟩
  rintro x' ⟨hx', hxQ⟩
  obtain ⟨x, hx, rfl⟩ := hK.ge hx'
  obtain ⟨T, hT, hTc, hxT, y, hyT, hy⟩ := hs x ⟨hx, fun hxQ' => hxQ (by
    rwa [hKid x (disjoint_left.1 hQ hxQ')])⟩
  by_cases hb : ∀ b, y ∉ (fun σ => Φ (edgePoint ε t₁ b σ)) '' Ioo (-1) 1
  · exact key T hT hTc x hxT ⟨y, hyT, (hK0 y (hT hyT).1).2 ⟨hy, hb⟩⟩
  · push Not at hb
    obtain ⟨b, σ₀, hσ₀, rfl⟩ := hb
    have hE : Icc σ₀ 1 ⊆ Icc (-1) 1 := Icc_subset_Icc_left hσ₀.1.le
    have hEs : ∀ σ ∈ Icc (-1 : ℝ) 1, s (Φ (edgePoint ε t₁ b σ)) = 0 := fun σ hσ => by
      rw [hΦ.apply_eq _ (hedge b σ hσ).1, edgePoint_sq, sub_self, mul_zero]
    have hcont : ContinuousOn (fun σ => Φ (edgePoint ε t₁ b σ)) (Icc σ₀ 1) := by
      have h1 : Continuous fun σ => edgePoint ε t₁ b σ := by
        cases b <;> simp only [edgePoint, cond] <;> fun_prop
      exact fun σ hσ => ((hΦ.isLocalDiffeomorphAt _
        (hedge b σ (hE hσ)).1).contMDiffAt.continuousAt.comp h1.continuousAt).continuousWithinAt
    have h1 : (1 : ℝ) ∈ Icc σ₀ 1 := ⟨hσ₀.2.le, le_rfl⟩
    refine key (T ∪ (fun σ => Φ (edgePoint ε t₁ b σ)) '' Icc σ₀ 1) (union_subset hT ?_)
      (hTc.union _ hyT ⟨σ₀, ⟨le_rfl, hσ₀.2.le⟩, rfl⟩ (isPreconnected_Icc.image _ hcont)) x
      (Or.inl hxT) ⟨Φ (edgePoint ε t₁ b 1), Or.inr ⟨1, h1, rfl⟩, (hK0 _ ?_).2
        ⟨hEs 1 (hE h1), fun b' => ?_⟩⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      exact ⟨⟨0, le_rfl, by simp [hEs σ (hE hσ)]⟩, fun h' =>
        disjoint_left.1 hQ h' (mem_image_of_mem Φ (hedge b σ (hE hσ)).1)⟩
    · exact ⟨0, le_rfl, by simp [hEs 1 (hE h1)]⟩
    · rintro ⟨σ, hσ, he⟩
      have h2 := hΦ.injOn (hedge b' σ (Ioo_subset_Icc_self hσ)).1 (hedge b 1 (hE h1)).1 he
      have h3 := abs_edgePoint_sub (t₁ := t₁) hε b' σ
      rw [h2, abs_edgePoint_sub hε, abs_one, mul_one, mul_right_inj' (by positivity)] at h3
      have h4 := abs_lt.2 hσ
      nlinarith [abs_nonneg σ]

variable {n n' d d' : ℕ} {κ : Type*} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'}
  {π π' : M → ℂ} {F : Fin d → ℝ × ℝ → M} {F' : Fin d' → ℝ × ℝ → M} {j : κ → Fin d}
  {j' : κ → Fin d'} {σ : κ → ℝ → ℝ} {Q : Set M}

open HeegaardFloer.IsContactDiagram (arc)

/-- **The inner page after the half twist.**  The strips of the new page that cross the inner page
may differ from the old ones off the inner page, by a change of their first coordinates. -/
theorem IsInnerPage.of_twist (hQ : IsInnerPage L π F j σ Q) (hΦ : IsTwistBox o s Φ ε)
    (h : IsTwist 1 ε χ a) (hθ : |θ| + ε < Real.pi) (hd : Disjoint (closure Q) (Φ '' box ε))
    (hL : ∀ x, s x = 0 ↔ x ∈ ⋃ i, range (L i))
    (hL' : ∀ x, twist χ a s Φ ε x = 0 ↔ x ∈ ⋃ i, range (L' i))
    (hπ : closedPage θ s = (⋃ i, range (L i)) ∪ {q | π q = -1})
    (hπ' : closedPage θ (twist χ a s Φ ε) = (⋃ i, range (L' i)) ∪ {q | π' q = -1})
    (hj : Injective j') (hF : ∀ k, ∃ τ : ℝ → ℝ, StrictMonoOn τ (Icc 0 1) ∧
      MapsTo τ (Icc 0 1) (Icc 0 1) ∧ EqOn τ id (Icc (σ k 0) (σ k 1)) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F' (j' k) p = F (j k) (τ p.1, p.2))
    (hF' : ∀ i ∉ range j', ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F' i p ∉ closure Q) :
    IsInnerPage L' π' F' j' σ Q := by
  have hpage : ∀ x ∉ Φ '' twistCore ε, (x ∈ {q | π' q = -1} \ ⋃ i, range (L' i)) ↔
      x ∈ {q | π q = -1} \ ⋃ i, range (L i) := by
    intro x hx
    have h1 : x ∈ closedPage θ (twist χ a s Φ ε) ↔ x ∈ closedPage θ s := by
      simp only [closedPage, mem_ofPred_eq, hΦ.twist_of_notMem h hx]
    have h2 := (hL' x).symm.trans ((by rw [hΦ.twist_of_notMem h hx] :
      twist χ a s Φ ε x = 0 ↔ s x = 0).trans (hL x))
    rw [hπ, hπ'] at h1
    simp only [mem_union, Set.mem_sdiff] at h1 ⊢
    tauto
  have hcore : Φ '' twistCore ε ⊆ Φ '' box ε := image_mono (twistCore_subset_box hΦ.pos)
  have hQc : ∀ x ∈ closure Q, x ∉ Φ '' twistCore ε := fun x hx hx' =>
    disjoint_left.1 hd hx (hcore hx')
  choose τ hτ hτm hτid hFτ using hF
  have h01 : ∀ k, σ k 0 ≤ σ k 1 ∧ σ k 0 ∈ Icc (0 : ℝ) 1 ∧ σ k 1 ∈ Icc (0 : ℝ) 1 := fun k =>
    have hσ := hQ.isStripChange k
    ⟨hσ.strictMonoOn.monotoneOn (by simp) (by simp) zero_le_one, hσ.mapsTo (by simp),
      hσ.mapsTo (by simp)⟩
  have hτ0 : ∀ k, τ k (σ k 0) = σ k 0 := fun k => hτid k (left_mem_Icc.2 (h01 k).1)
  have hτ1 : ∀ k, τ k (σ k 1) = σ k 1 := fun k => hτid k (right_mem_Icc.2 (h01 k).1)
  have hbox : ∀ k {p : ℝ × ℝ}, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      (τ k p.1, p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun k p hp => ⟨hτm k hp.1, hp.2⟩
  have hmem : ∀ k, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      F' (j' k) p ∈ Q ↔ p.1 ∈ Ioo (σ k 0) (σ k 1) := fun k p hp => by
    rw [hFτ k p hp, hQ.mem_iff k _ (hbox k hp)]
    refine and_congr ?_ ?_
    · conv_lhs => rw [← hτ0 k]
      exact (hτ k).lt_iff_lt (h01 k).2.1 hp.1
    · conv_lhs => rw [← hτ1 k]
      exact (hτ k).lt_iff_lt hp.1 (h01 k).2.2
  have hold : ∀ x ∈ closedPage θ s \ closure Q, ∃ T ⊆ closedPage θ s \ closure Q,
      IsPreconnected T ∧ x ∈ T ∧ ∃ y ∈ T, s y = 0 := by
    rw [hπ]
    rintro x ⟨hx | hx, hxQ⟩
    · exact ⟨{x}, singleton_subset_iff.2 ⟨Or.inl hx, hxQ⟩, isPreconnected_singleton, rfl, x, rfl,
        (hL x).2 hx⟩
    · obtain ⟨T, hT, hTc, hxT, y, hyT, hy⟩ := hQ.exists_isPreconnected x ⟨hx, hxQ⟩
      exact ⟨T, hT, hTc, hxT, y, hyT, (hL y).2 hy⟩
  refine ⟨?_, fun x hx => ?_, hj, hQ.isStripChange, hmem, fun k p hp hx => ?_, hF', ?_,
    fun x hx => ?_⟩
  · obtain ⟨O, hO, hQO⟩ := hQ.exists_isOpen
    refine ⟨O ∩ (Φ '' twistCore ε)ᶜ, hO.inter hΦ.isClosed_image_twistCore.isOpen_compl, ?_⟩
    ext x
    constructor
    · intro hx
      have hx' := hQc x (subset_closure hx)
      exact ⟨⟨(hQO.le hx).1, hx'⟩, (hpage x hx').2 (hQO.le hx).2⟩
    · exact fun hx => hQO.ge ⟨hx.1.1, (hpage x hx.1.2).1 hx.2⟩
  · exact (hpage x (hQc x hx)).2 (hQ.closure_subset hx)
  · rw [hFτ k p hp] at hx
    have h1 := hQ.mem_of_mem_closure k _ (hbox k hp) hx
    refine ⟨((hτ k).le_iff_le (h01 k).2.1 hp.1).1 ?_, ((hτ k).le_iff_le hp.1 (h01 k).2.2).1 ?_⟩
    · rw [hτ0]
      exact h1.1
    · rw [hτ1]
      exact h1.2
  · convert hQ.isPreconnected using 1
    ext x
    refine and_congr_right fun hx => not_congr ?_
    simp only [mem_iUnion]
    refine exists_congr fun k => ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨τ k t, hτm k ht, (hFτ k (t, 0) ⟨ht, by norm_num⟩).symm⟩
    · rintro ⟨t, ht, rfl⟩
      have h1 := (hQ.mem_iff k (t, 0) ⟨ht, by norm_num⟩).1 hx
      refine ⟨t, ht, (hFτ k (t, 0) ⟨ht, by norm_num⟩).trans ?_⟩
      rw [hτid k (Ioo_subset_Icc_self h1)]
      rfl
  · by_cases hxL : x ∈ ⋃ i, range (L' i)
    · exact ⟨{x}, singleton_subset_iff.2 ⟨Or.inl hxL, hx.2⟩, isPreconnected_singleton, rfl, x, rfl,
        hxL⟩
    · obtain ⟨T, hT, hTc, hxT, y, hy, hy0⟩ := hΦ.exists_isPreconnected h hθ hd hold x
        ⟨hπ'.ge (Or.inr hx.1), hx.2⟩
      rw [hπ'] at hT
      exact ⟨T, hT, hTc, hxT, y, hy, (hL' y).1 hy0⟩

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A change of the first coordinate of a strip that does nothing on a middle part is such a change
of the contact strip. -/
theorem exists_contactStrip_eq {c : ℝ} (hc : |c| < 1 / 4) {r : ℝ → ℝ}
    (hr : StrictMonoOn r (Icc 0 1)) (hr' : MapsTo r (Icc 0 1) (Icc 0 1)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : EqOn r id (Icc (crossShift c a) (crossShift c b))) :
    ∃ τ : ℝ → ℝ, StrictMonoOn τ (Icc 0 1) ∧ MapsTo τ (Icc 0 1) (Icc 0 1) ∧ EqOn τ id (Icc a b) ∧
      ∀ f f' : ℝ × ℝ → M, (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, f' p = f (r p.1, p.2)) →
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
          contactStrip c f' p = contactStrip c f (τ p.1, p.2) := by
  obtain ⟨hmono, himage, -⟩ := crossShift_spec hc
  have hm : MapsTo (crossShift c) (Icc 0 1) (Icc 0 1) := mapsTo_iff_image_subset.2 himage.le
  have hτ : ∀ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, crossShift c t = r (crossShift c s) :=
    fun s hs => himage.ge (hr' (hm hs))
  choose! τ hτm hτ using hτ
  refine ⟨τ, fun s hs t ht hst => ?_, hτm, fun s hs => ?_, fun f f' hf p hp => ?_⟩
  · rw [← hmono.lt_iff_lt (hτm s hs) (hτm t ht), hτ s hs, hτ t ht]
    exact hr (hm hs) (hm ht) (hmono hs ht hst)
  · have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
    refine hmono.injOn (hτm s hs') hs' ((hτ s hs').trans (hab ⟨?_, ?_⟩))
    · exact hmono.monotoneOn ha hs' hs.1
    · exact hmono.monotoneOn hs' hb hs.2
  · have h1 := contactStrip_coord_mem hc hp
    rw [contactStrip, hf _ ⟨h1.1, Icc_subset_Icc (by norm_num) (by norm_num) h1.2⟩, contactStrip,
      hτ _ hp.1]

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Such a change does not change the inner strip. -/
theorem innerStrip_eqOn {σ τ : ℝ → ℝ} (hσ : IsStripChange σ) (hτ : EqOn τ id (Icc (σ 0) (σ 1)))
    {f f' : ℝ × ℝ → M} (hf : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, f' p = f (τ p.1, p.2)) :
    EqOn (innerStrip f' σ) (innerStrip f σ) closedStrip := by
  intro w hw
  have h1 := hσ.mapsTo_changeStrip hw
  rw [innerStrip, hf ((changeStrip σ w).re, (changeStrip σ w).im) ⟨h1.1, h1.2⟩, innerStrip]
  refine congrArg (fun s => f (s, (changeStrip σ w).im)) ?_
  exact hτ ⟨hσ.strictMonoOn.monotoneOn (by simp) hw.1 hw.1.1,
    hσ.strictMonoOn.monotoneOn hw.1 (by simp) hw.1.2⟩

/-- Only the values of the strips of a free page on the closed strip matter. -/
theorem HasFreePage.congr {D : AnalyticDiagram o} {G G' : κ → ℂ → M} (h : HasFreePage D Q G)
    (hG : ∀ k, EqOn (G' k) (G k) closedStrip) : HasFreePage D Q G' := by
  obtain ⟨a, b, j, F, ha, hb, hj, hF, hp⟩ := h.exists_isPage
  exact { h with
    exists_isPage := ⟨a, b, j, F, ha, hb, hj, fun k w hw => (hF k w hw).trans (hG k hw).symm, hp⟩ }

end FurtherProofs.ContactClass
