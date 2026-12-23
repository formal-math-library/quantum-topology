/-
A meridian pushed over a foot of a tube.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.Systems
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.TorusPiece

/-!
# Pushing a meridian

On a surface with tubes a meridian of a piece of a torus is pushed over the foot of a tube.  Two
exchanges lead from the old circle to the new one: by way of a parallel meridian.

## Main definitions and results

* `FurtherNotions.KnotFloer.pushBox ε`: the rectangle in which the push takes place.
* `FurtherNotions.KnotFloer.IsTorusPiece.systemsJoined_push`: the pushed system is joined to the old
  one.
-/

open Set Function Filter FloerAnalysis
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.KnotFloer

/-- The rectangle in which the meridian is pushed. -/
def pushBox (ε : ℝ) : Set (ℝ × ℝ) := Ioo (-(ε / 2)) ε ×ˢ Ioo (-(ε / 2)) (ε / 2)

theorem pushBox_subset_cross {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) : pushBox ε ⊆ cross ε :=
  fun _ hp => mem_cross_of_fst hε hε' (abs_lt.2 ⟨by linarith [hp.1.1], hp.1.2⟩)

namespace IsTorusPiece

variable {D : PointedDiagram} {w z : D.Surface} {ε : ℝ} {G : ℝ × ℝ → D.Surface}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  [CompactSpace S'] {f : OpenPartialHomeomorph D.Surface S'} {R : Set (D.Surface × D.Surface)}
  {n : ℕ} {c : Fin n → Circle → D.Surface} {x₀ : D.Surface}

/-- **One meridian is pushed.** -/
theorem systemsJoined_push (hG : IsTorusPiece D w z ε G) (hε : 0 < ε) (hε' : ε < 1)
    (hf : IsPlumbing f R)
    (hfeet : ∀ x ∈ G '' cross ε, x ∉ f.source → x = w ∨ x = z) (hS : Surface.IsOfType S' n 0 0)
    (h₀ : x₀ ∈ f.source) (h₀w : x₀ ∈ G '' cross ε → x₀ = w)
    (hce : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hs : ∀ i t, c i t ∈ f.source) (hc : MOV.IsSystem {f x₀} fun i => f ∘ c i) {k : Fin n}
    (hk : range (c k) = range fun t => G (0, t))
    (hk' : ∀ i, i ≠ k → Disjoint (range (c i)) (G '' cross ε))
    (ψ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
    (hψ : ∀ x, ψ x ≠ x → x ∈ G '' pushBox ε) (hψz : ψ z ∈ G '' (Ioo (-(ε / 2)) 0 ×ˢ {0})) :
    (∀ i t, ψ.symm (c i t) ∈ f.source) ∧ MOV.IsSystem {f x₀} (fun i => f ∘ ψ.symm ∘ c i) ∧
      MOV.SystemsJoined {f x₀} (fun i => f ∘ c i) fun i => f ∘ ψ.symm ∘ c i := by
  classical
  have hπ := Real.pi_gt_three
  set N := G '' cross ε with hN
  have hNo : IsOpen N := hG.isOpen_image (isOpen_cross ε) subset_rfl
  have hMN : ∀ {a : ℝ}, |a| < ε → range (fun t => G (a, t)) ⊆ N := by
    rintro a ha _ ⟨t, rfl⟩
    exact ⟨_, mem_cross_of_fst hε hε' ha, rfl⟩
  -- points of the piece off a meridian
  have hoff : ∀ {a : ℝ}, |a| < ε → ∀ {p}, p ∈ cross ε → |p.1| ≤ π → p.1 ≠ a →
      G p ∉ range fun t => G (a, t) := by
    rintro a ha p hp hp' hne ⟨t, ht⟩
    exact hne (hG.fst_eq hε hε' ht.symm hp ha hp')
  have hwc : ((-(ε / 2), 0) : ℝ × ℝ) ∈ cross ε := mem_cross_of_snd hε hε' (by simpa using hε)
  have hzc : ((ε / 2, 0) : ℝ × ℝ) ∈ cross ε := mem_cross_of_snd hε hε' (by simpa using hε)
  have hyc : ((π, 0) : ℝ × ℝ) ∈ cross ε := mem_cross_of_snd hε hε' (by simpa using hε)
  have habs : |(0 : ℝ)| < ε := by simpa using hε
  set b : ℝ := -(3 / 4 * ε) with hb
  have hbε : |b| < ε := abs_lt.2 ⟨by rw [hb]; linarith, by rw [hb]; linarith⟩
  -- the diffeomorphism fixes what is off the box
  have hbox : ∀ {p}, p ∈ cross ε → |p.1| ≤ π → (p.1 ≤ -(ε / 2) ∨ ε ≤ p.1) → ψ (G p) = G p := by
    intro p hp hp' h
    by_contra hne
    obtain ⟨q, hq, hqp⟩ := hψ _ hne
    have h1 := hG.fst_eq hε hε' hqp.symm hp (abs_lt.2 ⟨by linarith [hq.1.1], hq.1.2⟩) hp'
    rcases h with h | h
    · linarith [hq.1.1]
    · linarith [hq.1.2]
  have hfixN : ∀ {x}, x ∉ N → ψ x = x := fun {x} hx => by
    by_contra hne
    exact hx (image_mono (pushBox_subset_cross hε hε') (hψ x hne))
  have hsymm : ∀ {x}, ψ x = x → ψ.symm x = x := fun {x} hx => by
    conv_lhs => rw [← hx]
    exact ψ.symm_apply_apply x
  have hψN : ∀ {x}, ψ.symm x ∈ N ↔ x ∈ N := fun {x} => by
    constructor
    · intro h
      by_contra hx
      exact hx (hsymm (hfixN hx) ▸ h)
    · intro h
      by_contra hx
      have := hfixN hx
      rw [ψ.apply_symm_apply] at this
      exact hx (this ▸ h)
  have hπabs : |(π : ℝ)| ≤ π := (abs_of_pos Real.pi_pos).le
  have hck : ∀ t, c k t ∈ N := fun t => hMN habs (hk ▸ mem_range_self t)
  have hci : ∀ {i}, i ≠ k → ∀ t, c i t ∉ N := fun {i} hi t h =>
    disjoint_left.1 (hk' i hi) ⟨t, rfl⟩ h
  have hx₀ : ∀ i, x₀ ∉ range (c i) := by
    rintro i ⟨t, rfl⟩
    exact disjoint_left.1 (hc.disjoint_avoid i) ⟨t, rfl⟩ rfl
  have hys : G (π, 0) ∈ f.source := by
    by_contra h
    rcases hfeet _ ⟨_, hyc, rfl⟩ h with h | h
    · have := hG.fst_eq hε hε' (h.trans hG.w_eq) hyc (abs_lt.2 ⟨by linarith, by linarith⟩) hπabs
      simp only at this
      linarith
    · have := hG.fst_eq hε hε' (h.trans hG.z_eq) hyc (abs_lt.2 ⟨by linarith, by linarith⟩) hπabs
      simp only at this
      linarith
  have hins : ∀ {m : Circle → D.Surface}, (∀ t, m t ∈ f.source) → ∀ i t,
      update c k m i t ∈ f.source := fun {m} hms i t => by
    rcases eq_or_ne i k with rfl | hi
    · rw [update_self]
      exact hms t
    · rw [update_of_ne hi]
      exact hs i t
  -- a circle of the piece that does not cut it takes the place of the meridian
  have hsys : ∀ m : Circle → D.Surface, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ m →
      (∀ t, m t ∈ N) → (∀ t, m t ∈ f.source) → x₀ ∉ range m → IsPreconnected (N \ range m) →
      G (π, 0) ∉ range m → MOV.IsSystem {f x₀} fun i => f ∘ update c k m i := by
    intro m hme hmN hms hmx hmc hym
    have hA : ∀ {c' : Fin n → Circle → D.Surface}, (∀ i, Continuous (c' i)) →
        IsClosed (⋃ i, range (c' i)) := fun h =>
      isClosed_iUnion_of_finite fun i => (isCompact_range (h i)).isClosed
    have he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (update c k m i) := fun i => by
      rcases eq_or_ne i k with rfl | hi
      · rwa [update_self]
      · rw [update_of_ne hi]
        exact hce i
    have hin := hins hms
    have hNm : ∀ {x}, x ∈ N → (x ∈ ⋃ i, range (update c k m i)) → x ∈ range m := by
      rintro x hxN hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      rcases eq_or_ne i k with rfl | hi
      · rw [update_self]
        exact mem_range_self t
      · rw [update_of_ne hi] at hxN
        exact absurd hxN (hci hi t)
    refine hf.isSystem_comp he (fun i j hij => ?_) hin h₀ (fun i => ?_) ?_
    · simp only
      rcases eq_or_ne i k with rfl | hi
      · rw [update_self, update_of_ne hij.symm]
        refine disjoint_left.2 ?_
        rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
        exact hci hij.symm u (hu ▸ hmN t)
      · rw [update_of_ne hi]
        rcases eq_or_ne j k with rfl | hj
        · rw [update_self]
          refine disjoint_left.2 ?_
          rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
          exact hci hij t (hu ▸ hmN u)
        · rw [update_of_ne hj]
          refine disjoint_left.2 ?_
          rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
          exact disjoint_left.1 (hc.disjoint hij) ⟨t, rfl⟩ ⟨u, congrArg f hu⟩
    · rcases eq_or_ne i k with rfl | hi
      · rwa [update_self]
      · rw [update_of_ne hi]
        exact hx₀ i
    · refine hf.isPreconnected_compl_image (A := ⋃ i, range (c i)) (N := N) (y := G (π, 0))
        (hA fun i => (hce i).isEmbedding.continuous) (hA fun i => (he i).isEmbedding.continuous)
        (iUnion_subset fun i => range_subset_iff.2 (hs i))
        (iUnion_subset fun i => range_subset_iff.2 (hin i)) hNo ?_ ?_ ⟨_, hyc, rfl⟩ ?_
        (fun h => hym (hNm ⟨_, hyc, rfl⟩ h)) hys ?_
      · ext x
        refine and_congr_left fun hxN => ?_
        constructor
        all_goals
          intro hx
          obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
          rcases eq_or_ne i k with rfl | hi
        · exact absurd (hck t) hxN
        · exact mem_iUnion.2 ⟨i, t, by rw [update_of_ne hi]⟩
        · rw [update_self] at hxN
          exact absurd (hmN t) hxN
        · exact mem_iUnion.2 ⟨i, t, by rw [update_of_ne hi]⟩
      · convert hmc using 1
        refine Set.ext fun x => and_congr_right fun hxN => not_congr ⟨hNm hxN, ?_⟩
        rintro ⟨t, rfl⟩
        exact mem_iUnion.2 ⟨k, t, by rw [update_self]⟩
      · intro h
        obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
        rcases eq_or_ne i k with rfl | hi
        · exact hoff habs hyc hπabs Real.pi_pos.ne' (hk ▸ ⟨t, ht⟩)
        · exact hci hi t (ht ▸ ⟨_, hyc, rfl⟩)
      · simpa only [image_iUnion, ← range_comp] using hc.isPreconnected_compl
  -- first to a parallel meridian
  set m : Circle → D.Surface := Manifold.circleDescent fun t => G (b, t) with hm
  have hmr : range m = range fun t => G (b, t) :=
    Manifold.range_circleDescent (hG.periodic_meridian hε hε' hbε)
  have hmb : ∀ u, ∃ t, m u = G (b, t) := fun u => by
    obtain ⟨t, ht⟩ := hmr.subset (mem_range_self u)
    exact ⟨t, ht.symm⟩
  have hbc : ∀ t, (b, t) ∈ cross ε := fun t => mem_cross_of_fst hε hε' hbε
  have hwm : ∀ u, m u ≠ w := fun u h => by
    obtain ⟨t, ht⟩ := hmb u
    have := hG.fst_eq hε hε' (hG.w_eq.symm.trans (h.symm.trans ht)) hwc hbε
      (abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩)
    simp only [hb] at this
    linarith
  have hzm : ∀ u, m u ≠ z := fun u h => by
    obtain ⟨t, ht⟩ := hmb u
    have := hG.fst_eq hε hε' (hG.z_eq.symm.trans (h.symm.trans ht)) hzc hbε
      (abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩)
    simp only [hb] at this
    linarith
  have hmN : ∀ u, m u ∈ N := fun u => hMN hbε (hmr ▸ mem_range_self u)
  have hms : ∀ u, m u ∈ f.source := fun u => by
    by_contra h
    exact (hfeet _ (hmN u) h).elim (hwm u) (hzm u)
  have sys₁ := hsys m (hG.isSmoothEmbedding_meridian hε hε' hbε) hmN hms
    (fun ⟨u, hu⟩ => hwm u (hu.trans (h₀w (hu ▸ hmN u))))
    (hmr ▸ hG.isPreconnected_sdiff_meridian hε hε' hbε)
    (hmr ▸ hoff hbε hyc hπabs (by simp only [hb]; linarith))
  -- then to the pushed one
  have hψw : ∀ u, ψ.symm (c k u) ≠ w := fun u h => by
    have h1 : c k u = w := by
      rw [← ψ.apply_symm_apply (c k u), h, hG.w_eq]
      exact hbox hwc (abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩) (Or.inl le_rfl)
    refine hoff habs hwc (abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩)
      (by simp only; linarith) (hG.w_eq ▸ h1 ▸ hk ▸ mem_range_self u)
  have hψz' : ∀ u, ψ.symm (c k u) ≠ z := fun u h => by
    obtain ⟨q, hq, hqz⟩ := hψz
    have h1 : c k u = G q := by rw [← ψ.apply_symm_apply (c k u), h, hqz]
    refine hoff habs (mem_cross_of_fst hε hε' (abs_lt.2 ⟨by linarith [hq.1.1], hq.1.2.trans hε⟩))
      (abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩) hq.1.2.ne
      (h1 ▸ hk ▸ mem_range_self u)
  have hψk : ∀ u, ψ.symm (c k u) ∈ f.source := fun u => by
    by_contra h
    exact (hfeet _ (hψN.2 (hck u)) h).elim (hψw u) (hψz' u)
  have hψi : ∀ {i}, i ≠ k → ψ.symm ∘ c i = c i := fun {i} hi =>
    funext fun t => hsymm (hfixN (hci hi t))
  have e₂ : (fun i => f ∘ ψ.symm ∘ c i) = fun i => f ∘ update c k (ψ.symm ∘ c k) i :=
    funext fun i => by
      rcases eq_or_ne i k with rfl | hi
      · rw [update_self]
      · rw [update_of_ne hi, hψi hi]
  have sys₂ := hsys (ψ.symm ∘ c k) ((hce k).diffeomorph_comp ψ.symm) (fun t => hψN.2 (hck t)) hψk
    (fun ⟨u, hu⟩ => hψw u (hu.trans (h₀w (hu ▸ hψN.2 (hck u))))) (by
      have h1 := (hG.isPreconnected_sdiff_meridian hε hε' habs).image ψ.symm
        ψ.symm.continuous.continuousOn
      rw [← hk, image_sdiff (f := ψ.symm) ψ.symm.injective, ← range_comp] at h1
      convert h1 using 2
      ext x
      refine ⟨fun hx => ⟨ψ x, ?_, ψ.symm_apply_apply x⟩, ?_⟩
      · rw [← hψN, ψ.symm_apply_apply]
        exact hx
      · rintro ⟨y, hy, rfl⟩
        exact hψN.2 hy) (by
      rintro ⟨u, hu⟩
      have h1 : c k u = G (π, 0) := by
        rw [← ψ.apply_symm_apply (c k u)]
        refine (congrArg ψ hu).trans (hbox hyc hπabs (Or.inr ?_))
        simp only
        linarith
      exact hoff habs hyc hπabs Real.pi_pos.ne' (h1 ▸ hk ▸ mem_range_self u))
  refine ⟨fun i t => ?_, e₂ ▸ sys₂, ?_⟩
  · rcases eq_or_ne i k with rfl | hi
    · exact hψk t
    · show (ψ.symm ∘ c i) t ∈ f.source
      rw [hψi hi]
      exact hs i t
  rw [e₂]
  refine (systemsJoined_of_disjoint hS hc sys₁ hs (hins hms) (fun i hi => update_of_ne hi m c)
    ?_).trans (systemsJoined_of_disjoint hS sys₁ sys₂ (hins hms) (hins hψk) (k := k)
      (fun i hi => by rw [update_of_ne hi, update_of_ne hi]) ?_)
  · rw [update_self, hk]
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ h
    obtain ⟨t, ht⟩ := hmb u
    exact hoff habs (hbc t) (by simp only; linarith) (by simp only [hb]; linarith) (ht ▸ h)
  · rw [update_self, update_self]
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    obtain ⟨t, ht⟩ := hmb v
    have h1 : c k u = G (b, t) := by
      rw [← ψ.apply_symm_apply (c k u)]
      refine (congrArg ψ (hv.symm.trans ht)).trans (hbox (hbc t) (by simp only; linarith)
        (Or.inl ?_))
      simp only [hb]
      linarith
    exact hoff habs (hbc t) (by simp only; linarith) (by simp only [hb]; linarith)
      (h1 ▸ hk ▸ mem_range_self u)

end IsTorusPiece

end FurtherNotions.KnotFloer
