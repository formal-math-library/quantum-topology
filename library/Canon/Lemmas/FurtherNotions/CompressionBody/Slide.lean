/-
A circle moved across the cap of another one.
-/
import Canon.Lemmas.FurtherNotions.CompressionBody.CapChart
import Canon.Lemmas.FurtherNotions.CompressionBody.ExistsBody
import Canon.Lemmas.FurtherNotions.CompressionBody.Isotopy

/-!
# A circle moved across a cap

When a handle has been attached along one circle in the top of a product, the top is capped off
there by two discs.  An isotopy of another circle may cross such a disc, and so the compression
bodies with the circle before and after the isotopy are equivalent.

## Main results

* `FurtherNotions.IsTubeFamily.exists_isEquivalent`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] {κ : Type} {δ : κ → Circle → X}
  {t : κ → Circle × ℝ → X} {b : Circle → X} {c : Circle × ℝ → X}

/-- One more tube. -/
theorem IsTubeFamily.option (h : IsTubeFamily δ t)
    (hc : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ c) (hci : Injective c)
    (hct : ∀ l p, c p ∉ range (t l)) :
    IsTubeFamily (fun o : Option κ => o.elim (fun u => c (u, 0)) δ) fun o => o.elim c t where
  isLocalDiffeomorph := by rintro (_ | l); exacts [hc, h.isLocalDiffeomorph l]
  injective := by rintro (_ | l); exacts [hci, h.injective l]
  disjoint := by
    have hd : ∀ l, Disjoint (range c) (range (t l)) := fun l =>
      disjoint_left.2 fun _ ⟨p, hp⟩ => hp ▸ hct l p
    rintro (_ | l) (_ | k) hlk
    exacts [absurd rfl hlk, hd k, (hd l).symm, h.disjoint fun e => hlk (congrArg some e)]
  range_core := by rintro (_ | l); exacts [rfl, h.range_core l]

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- The circles in the top with one more circle. -/
theorem topCircles_option : (topCircles fun o : Option κ => o.elim b δ) =
    topCircles δ ∪ range b ×ˢ {1} := by
  ext ⟨x, s⟩
  simp only [topCircles, Option.exists, mem_union, mem_prod, mem_singleton_iff, mem_ofPred_eq,
    Option.elim]
  tauto

/-- The last handle. -/
theorem CompressionBody.exists_stage (B₁ : CompressionBody δ)
    (B : CompressionBody fun o : Option κ => o.elim (fun u => c (u, 0)) δ)
    (hB : B.tube = fun o => o.elim c B₁.tube) :
    ∃ j : B₁.carrier → B.carrier, IsHandleAttachment
      (B₁.product '' (range (fun u => c (u, 0)) ×ˢ {1}))
        (fun _ : Unit => B₁.product ∘ attachingMap c) j (fun _ => B.handle none) ∧
      ∀ x ∉ topCircles fun o : Option κ => o.elim (fun u => c (u, 0)) δ,
        j (B₁.product x) = B.product x := by
  have hT := B.isTubeFamily
  have A := B.isHandleAttachment
  rw [hB] at hT
  rw [hB, topCircles_option] at A
  have hd : Disjoint (topCircles δ) (range (fun u => c (u, 0)) ×ˢ {1}) := by
    rw [disjoint_left]
    rintro ⟨x, s⟩ ⟨-, l, hl⟩ ⟨⟨u, hu⟩, -⟩
    rw [← B₁.isTubeFamily.range_core l] at hl
    obtain ⟨v, hv⟩ := hl
    exact disjoint_left.1 (hT.disjoint (Option.some_ne_none l)) ⟨_, hv⟩ ⟨_, hu⟩
  have hc : IsCompact (range fun u => c (u, 0)) := isCompact_range
    ((hT.isLocalDiffeomorph none).contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
  have hcl : IsClosed (B₁.product '' (range (fun u => c (u, 0)) ×ˢ {1})) :=
    ((hc.prod isCompact_singleton).image_of_continuousOn fun p hp =>
      (B₁.isHandleAttachment.isLocalDiffeomorphAt p
        (disjoint_right.1 hd hp)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  obtain ⟨j, hj, hj'⟩ := A.exists_stage hd (Option.some_injective κ)
    (fun k => Option.some_ne_none k) (fun o => by cases o with
      | none => exact Or.inl rfl
      | some k => exact Or.inr ⟨k, rfl⟩) B₁.isHandleAttachment hcl
  exact ⟨j, hj, fun x hx => hj' x (topCircles_option ▸ hx)⟩

/-- **A circle moved across a cap.** -/
theorem IsTubeFamily.exists_isEquivalent [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] [Finite κ]
    (ht : IsTubeFamily δ t) {i : κ} {V : Set ℂ} (hV : IsOpen V) {Q : ℂ → X}
    (hQ : ∀ z ∈ V, z ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q z) (hQi : InjOn Q (V \ {0}))
    (hQδ : ∀ z ∈ V, z ≠ 0 → ∀ l, Q z ∉ range (δ l)) {η : ℝ} (hη : 0 < η)
    (hQt : ∀ (u : Circle) (r : ℝ), 0 < r → r < η → Q (r * u) = t i (u, r)) {L : Set ℂ}
    (hL : IsCompact L) (hLV : L ⊆ V) {D : ℝ → ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} (hD : IsIsotopyOn L D)
    {b : Circle × ℝ → ℂ} (hb : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ b)
    (hbi : Injective b) (hbV : ∀ p, b p ∈ V ∧ 1 / 2 ≤ ‖b p‖ ∧ ∀ l, Q (b p) ∉ range (t l))
    (hbV' : ∀ p, D 1 (b p) ∈ V ∧ 1 / 2 ≤ ‖D 1 (b p)‖ ∧ ∀ l, Q (D 1 (b p)) ∉ range (t l)) :
    ∃ (B : CompressionBody fun o : Option κ => o.elim (fun u => Q (b (u, 0))) δ)
      (B' : CompressionBody fun o : Option κ => o.elim (fun u => Q (D 1 (b (u, 0)))) δ),
      B.IsEquivalent B' := by
  have hn0 : ∀ {z : ℂ}, 1 / 2 ≤ ‖z‖ → z ≠ 0 := fun hz h => by
    rw [h, norm_zero] at hz
    norm_num at hz
  obtain ⟨B₁, rfl⟩ := ht.exists_compressionBody
  obtain ⟨B, hB⟩ := (ht.option (c := Q ∘ b)
    (fun p => (hb p).comp 𝓘(ℝ, ℂ) X (hQ _ (hbV p).1 (hn0 (hbV p).2.1)))
    (fun p r h => hbi (hQi ⟨(hbV p).1, hn0 (hbV p).2.1⟩ ⟨(hbV r).1, hn0 (hbV r).2.1⟩ h))
    fun l p => (hbV p).2.2 l).exists_compressionBody
  obtain ⟨B', hB'⟩ := (ht.option (c := Q ∘ D 1 ∘ b)
    (fun p => ((hb p).comp 𝓘(ℝ, ℂ) ℂ ((D 1).isLocalDiffeomorph _)).comp 𝓘(ℝ, ℂ) X
      (hQ _ (hbV' p).1 (hn0 (hbV' p).2.1)))
    (fun p r h => hbi ((D 1).injective
      (hQi ⟨(hbV' p).1, hn0 (hbV' p).2.1⟩ ⟨(hbV' r).1, hn0 (hbV' r).2.1⟩ h)))
    fun l p => (hbV' p).2.2 l).exists_compressionBody
  obtain ⟨j, hj, hj1⟩ := B₁.exists_stage B hB
  obtain ⟨j', hj', hj1'⟩ := B₁.exists_stage B' hB'
  obtain ⟨E, hE, hEi, hE1, hE0, hE2⟩ := B₁.isHandleAttachment.exists_capChart (i := i) rfl hQ hQi
    (fun z hz h0 s h => hQδ z hz h0 _ h.2.choose_spec) hη hQt
  have hO : IsOpen {p : ℂ × I | p.1 ∈ V ∧ p.2 ≠ 0} :=
    (hV.preimage continuous_fst).inter (isOpen_ne_fun continuous_snd continuous_const)
  obtain ⟨G, hG, hG'⟩ := exists_push hO (fun p hp => hE p hp.1 hp.2) hEi hL
    (fun p hp => ⟨hLV hp.1, fun h => by
      have := hp.2
      rw [h] at this
      norm_num at this⟩) hD
  have hGb : ∀ q (s : I), 3 / 4 ≤ (s : ℝ) →
      G (B₁.product (Q (b q), s)) = B₁.product (Q (D 1 (b q)), s) := fun q s hs => by
    have hs0 : s ≠ 0 := fun h => by
      rw [h] at hs
      norm_num at hs
    rw [← hE2 _ (hbV q).1 (hbV q).2.1 s, hG _ ⟨(hbV q).1, hs0⟩,
      show levelPush hD (b q, s) = (D 1 (b q), s) from
        Prod.ext (by show D (pushTime s) (b q) = D 1 (b q); rw [pushTime_of_ge hs]) rfl,
      hE2 _ (hbV' q).1 (hbV' q).2.1 s]
  have hrange : ∀ f : Circle → X, B₁.product '' (range f ×ˢ {1}) =
      range fun u => B₁.product (f u, 1) := fun f => by
    rw [prod_singleton, ← range_comp, ← range_comp]
    rfl
  have hGK : G '' (B₁.product '' (range (fun u => Q (b (u, 0))) ×ˢ {1}))ᶜ =
      (B₁.product '' (range (fun u => Q (D 1 (b (u, 0)))) ×ˢ {1}))ᶜ := by
    have hbij : Bijective G := G.bijective
    rw [image_compl_eq hbij, hrange, hrange, ← range_comp]
    exact congrArg (fun f => (range f)ᶜ) (funext fun u => hGb _ _ (by norm_num))
  obtain ⟨F, hF⟩ := hj.exists_diffeomorph hj' (G := G) (fun x _ => G.isLocalDiffeomorph x)
    G.injective.injOn hGK (Equiv.refl Unit) (fun _ => Diffeomorph.refl _ _ _)
    (fun _ _ => Iff.rfl) fun _ s => by
      have hev : ∀ᶠ p in 𝓝 ((0 : ℂ), s), 3 / 4 < (cornerLevel p : ℝ) := by
        refine continuousAt_const.eventually_lt
          (continuous_subtype_val.comp continuous_cornerLevel).continuousAt ?_
        rw [cornerLevel_zero]
        norm_num
      filter_upwards [hev] with p hp _
      exact hGb _ (polarCorner p).2 hp.le
  have hb0 : Continuous fun u : Circle => b (u, 0) :=
    hb.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hQc : ContinuousOn Q (V \ {0}) := fun z hz =>
    (hQ z hz.1 hz.2).contMDiffAt.continuousAt.continuousWithinAt
  have hL₁ : IsCompact (Q '' (L \ Metric.ball 0 η)) :=
    (hL.diff Metric.isOpen_ball).image_of_continuousOn (hQc.mono fun z hz => ⟨hLV hz.1, fun h =>
      hz.2 (h ▸ Metric.mem_ball_self hη)⟩)
  have hL₂ : IsCompact (B₁.tube i '' (univ ×ˢ Icc 0 η)) := (isCompact_univ.prod isCompact_Icc).image
    (B₁.isTubeFamily.isLocalDiffeomorph i).contMDiff.continuous
  have hL₃ : IsCompact (⋃ l, range (δ l)) := isCompact_iUnion fun l => by
    rw [← B₁.isTubeFamily.range_core]
    exact isCompact_range ((B₁.isTubeFamily.isLocalDiffeomorph l).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hL₄ : IsCompact (range fun u => Q (b (u, 0))) := isCompact_range
    (hQc.comp_continuous hb0 fun u => ⟨(hbV _).1, hn0 (hbV _).2.1⟩)
  have hL₅ : IsCompact (range fun u => Q (D 1 (b (u, 0)))) := isCompact_range
    (hQc.comp_continuous ((D 1).continuous.comp hb0) fun u => ⟨(hbV' _).1, hn0 (hbV' _).2.1⟩)
  refine ⟨B, B', F, _, (((hL₁.union hL₂).union hL₃).union hL₄).union hL₅, fun x s hxs => ?_⟩
  have hx : ∀ {T : Set X}, (x, s) ∈ T ×ˢ ({1} : Set I) → s = 0 ∨ x ∉ T → False := by
    rintro T ⟨h1, h2⟩ (h | h)
    · exact zero_ne_one (h.symm.trans h2)
    · exact h h1
  simp only [mem_union, not_or] at hxs
  have hx₃ : (x, s) ∉ topCircles δ := fun h => hx (T := ⋃ l, range (δ l))
    ⟨mem_iUnion.2 h.2, h.1⟩ (hxs.imp_right fun h => h.1.1.2)
  have hx₄ := fun h => hx h (hxs.imp_right fun h => h.1.2)
  have hx₅ := fun h => hx h (hxs.imp_right fun h => h.2)
  have hfix : G (B₁.product (x, s)) = B₁.product (x, s) := by
    refine hG' _ ?_
    rintro ⟨⟨z, s'⟩, ⟨hz, hs'⟩, he⟩
    have hs0 : s' ≠ 0 := fun h => by
      rw [h] at hs'
      norm_num at hs'
    by_cases h0 : z = 0
    · subst h0
      obtain ⟨r, hr⟩ := hE0 s' hs0
      exact B₁.isHandleAttachment.apply_ne i r _ hx₃ (he.symm.trans hr)
    · obtain ⟨t', ht', hr⟩ := hE1 z (hLV hz) h0 s' hs0
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (B₁.isHandleAttachment.injOn
        (fun h => hQδ z (hLV hz) h0 _ h.2.choose_spec) hx₃ (hr.symm.trans he))
      rcases hxs with h | h
      · exact ht' (h2.trans h)
      · by_cases hzη : ‖z‖ < η
        · refine h.1.1.1.2 ⟨(PlanarDomain.dir z, ‖z‖), ⟨mem_univ _, norm_nonneg z, hzη.le⟩, ?_⟩
          rw [← hQt _ _ (norm_pos_iff.2 h0) hzη, PlanarDomain.norm_mul_dir h0]
          exact h1
        · exact h.1.1.1.1 ⟨z, ⟨hz, fun h => hzη (mem_ball_zero_iff.1 h)⟩, h1⟩
  have hnot : B₁.product (x, s) ∉ B₁.product '' (range (fun u => Q (b (u, 0))) ×ˢ {1}) := by
    rintro ⟨⟨y, r⟩, hy, he⟩
    have hyδ : (y, r) ∉ topCircles δ := by
      rintro ⟨-, l, hl⟩
      obtain ⟨⟨u, rfl⟩, -⟩ := hy
      exact hQδ _ (hbV _).1 (hn0 (hbV _).2.1) l hl
    exact hx₄ (B₁.isHandleAttachment.injOn hyδ hx₃ he ▸ hy)
  refine (congrArg F (hj1 (x, s) ?_)).symm.trans ((hF _ hnot).trans ((congrArg j' hfix).trans
    (hj1' (x, s) ?_))) <;>
  · rw [topCircles_option]
    exact fun h => h.elim hx₃ (by assumption)

end FurtherNotions

end
