/-
Any two good sides of a good domain are joined off it.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthInsertion
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BendOff
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthOff
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthShrink
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Cuts
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.GenericPath

/-!
# Good sides are joined by moves and bends off the domain

Two Morse functions with the germ of a good domain are joined by a generic family which keeps it.
Between births the good sides move off the domain; an inserted birth is shrunk off the domain to a
point crossed by a cut with the domain below which is there a level of the function, and then it
bends that side or leaves it. So any two good sides are joined by steps off the domain.

## Main results

* `HandleCalculus.IsGoodDomain.eqvGen_isGoodSideStep`: any two good sides are joined.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon Canon.BirthModel

variable {M : ClosedOrientedManifold 3} {g : M.carrier → ℝ} {N : Set M.carrier}

/-- The good sides that are splitting sets of the two functions are joined by steps. -/
def AreGoodSidesJoined (g : M.carrier → ℝ) (N : Set M.carrier) (f f' : M.carrier → ℝ) : Prop :=
  ∀ U V, IsSplittingSet f U → IsSplittingSet f' V → N ⊆ U → N ⊆ V →
    Relation.EqvGen (IsGoodSideStep g N) U V

namespace AreGoodSidesJoined

variable {f f' f'' : M.carrier → ℝ}

/-- Being joined is symmetric. -/
theorem symm (h : AreGoodSidesJoined g N f f') : AreGoodSidesJoined g N f' f :=
  fun U V hU hV hNU hNV => (h V U hV hU hNV hNU).symm

/-- Being joined is transitive through a Morse function with the germ. -/
theorem trans (hg : IsGoodDomain g N) (h : AreGoodSidesJoined g N f f')
    (hf' : IsMorseFunction (𝓡 3) f') (hf'g : ∀ x ∈ N, f' =ᶠ[𝓝 x] g)
    (h' : AreGoodSidesJoined g N f' f'') : AreGoodSidesJoined g N f f'' :=
  fun U V hU hV hNU hNV => by
    obtain ⟨W, hW, hNW⟩ := hg.exists_isSplittingSet hf' hf'g
    exact (h U W hU hW hNU hNW).trans _ _ _ (h' W V hW hV hNW hNV)

/-- Functions whose good sides are moved into each other off the domain are joined. -/
theorem of_isFlowMovableOff (hf : IsMorseFunction (𝓡 3) f) (hfg : ∀ x ∈ N, f =ᶠ[𝓝 x] g)
    (hf' : IsMorseFunction (𝓡 3) f') (hf'g : ∀ x ∈ N, f' =ᶠ[𝓝 x] g)
    (h : ∀ U V, IsSplittingSet f U → IsSplittingSet f' V → N ⊆ U → N ⊆ V →
      IsFlowMovableOff 3 N U V) : AreGoodSidesJoined g N f f' :=
  fun U V hU hV hNU hNV => .rel _ _ ⟨⟨f, hf, hfg, hU, hNU⟩, ⟨f', hf', hf'g, hV, hNV⟩,
    .inl (h U V hU hV hNU hNV)⟩

/-- A birth inserted off a good domain joins the good sides. -/
theorem of_isBirth (hg : IsGoodDomain g N) {G G' : M.carrier → ℝ} {s s' a c : ℝ}
    {ψ : OpenPartialHomeomorph M.carrier Space} (hb : IsBirth G G' s s' a c ψ)
    (hψ : Disjoint ψ.source N) (hG : IsMorseFunction (𝓡 3) G) (hGg : ∀ x ∈ N, G =ᶠ[𝓝 x] g)
    (hG' : IsMorseFunction (𝓡 3) G') (hG'g : ∀ x ∈ N, G' =ᶠ[𝓝 x] g) :
    AreGoodSidesJoined g N G G' := by
  intro U V hU hV hNU hNV
  have hgood : IsGoodSide g N U := ⟨G, hG, hGg, hU, hNU⟩
  have hgoodV : IsGoodSide g N V := ⟨G', hG', hG'g, hV, hNV⟩
  obtain ⟨X₀, k, hs₀, hUk⟩ := id hU
  subst hUk
  obtain ⟨Z, φ, hs, hφ, hdense⟩ := hs₀.exists_dense_crossed hG
  have h0t : (0 : Space) ∈ ψ.target :=
    hb.closedBall_subset (Metric.mem_closedBall_self (by norm_num))
  set O := ψ.source ∩ ψ ⁻¹' Metric.ball 0 1
  have hOo : IsOpen O := ψ.isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨p, hp, hpO⟩ := hdense.exists_mem_open hOo
    ⟨ψ.symm 0, ψ.map_target h0t, by simp [ψ.right_inv h0t]⟩
  have hpN : p ∉ N := disjoint_left.1 hψ hpO.1
  obtain ⟨k', hs', hNk', heq⟩ := hg.exists_eq_sub_nhds hG hGg hs hφ (fun x hx => hNU hx) hp hpN
  have hk' : IsSplittingSet G {x | k' x < 0} := ⟨Z, k', hs', rfl⟩
  refine Relation.EqvGen.trans _ {x | k' x < 0} _ (.rel _ _ ⟨hgood,
    ⟨G, hG, hGg, hk', hNk'⟩,
    .inl (hg.isFlowMovableOff_of_isSplittingSet hG hGg hU hk' hNU hNk')⟩) ?_
  by_cases hss : s = s'
  · -- equal signs: the birth goes to one side of the cut
    have hpc : ¬IsCriticalPoint (𝓡 3) G p := fun hc =>
      hs.cut.field_ne_zero hs.pseudoGradient.contMDiff_field hφ hp
        (hs.pseudoGradient.eq_zero p hc)
    have hmono := hs.pseudoGradient.strictMono_height hφ hG.1 hpc
    have hcont : Tendsto (fun t => φ t p) (𝓝 0) (𝓝 p) :=
      (hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 p (hφ.map_zero p)
    have hnear := hcont.eventually (heq.and (hOo.eventually_mem hpO))
    obtain ⟨t, htO, hside⟩ : ∃ t, φ t p ∈ O ∧ s * k' (φ t p) < 0 := by
      rcases sq_eq_one_iff.1 hb.sq with rfl | rfl
      · obtain ⟨t, ⟨ht, htO⟩, ht0⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
        have := hmono (show t < 0 from ht0)
        simp only [hφ.map_zero] at this
        exact ⟨t, htO, by rw [ht]; linarith⟩
      · obtain ⟨t, ⟨ht, htO⟩, ht0⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
        have := hmono (show (0 : ℝ) < t from ht0)
        simp only [hφ.map_zero] at this
        exact ⟨t, htO, by rw [ht]; linarith⟩
    obtain ⟨ψ', a', c', G'', hb', hsub, -, -, hG'', hG''g, hmove⟩ :=
      hg.exists_shrink hb hG hGg hψ htO.1 (mem_ball_zero_iff.1 htO.2)
        ((isOpen_lt (continuous_const.mul hs'.cut.contMDiff.continuous) continuous_const).mem_nhds
          (hside : φ t p ∈ {x | s * k' x < 0}))
    obtain ⟨Y, hY⟩ := hb'.exists_isSplitting_of_eq hG.1 hG''.1 hs' hss fun x hx => (hsub hx).2
    have hY' : IsSplittingSet G'' {x | k' x < 0} := ⟨Y, k', hY, rfl⟩
    exact .rel _ _ ⟨⟨G'', hG'', hG''g, hY', hNk'⟩, hgoodV,
      .inl (hmove V _ hV hY' hNV hNk').symm⟩
  · -- different signs: the cut goes with the birth
    obtain ⟨ψ', a', c', G'', hb', hsub, hctr, h0, hG'', hG''g, hmove⟩ :=
      hg.exists_shrink hb hG hGg hψ hpO.1 (mem_ball_zero_iff.1 hpO.2) heq
    have hc' : G p = c' := by
      have hpψ : p ∈ ψ'.source := hctr ▸ ψ'.map_target h0
      have h00 : ψ' p = 0 := hctr ▸ ψ'.right_inv h0
      rw [hb'.eq_flat p hpψ, h00]
      simp [flat]
    have hlevel : ∀ x ∈ ψ'.source, k' x = G x - c' := fun x hx => hc' ▸ (hsub hx).2
    obtain ⟨Y, hY⟩ := hb'.exists_isSplitting_of_ne hG.1 hG''.1 hs' hss hlevel
    set W : Set M.carrier := {x | k' x + (G'' x - G x) < 0}
    have hY' : IsSplittingSet G'' W := ⟨Y, _, hY, rfl⟩
    have hNW : N ⊆ W := fun x hx => by
      show k' x + (G'' x - G x) < 0
      rw [(hG''g x hx).eq_of_nhds, (hGg x hx).eq_of_nhds, sub_self, add_zero]
      exact hNk' x hx
    have hψ' : Disjoint ψ'.source N := hψ.mono_left fun x hx => (hsub hx).1
    refine Relation.EqvGen.trans _ W _ (.rel _ _ ⟨⟨G, hG, hGg, hk', hNk'⟩,
      ⟨G'', hG'', hG''g, hY', hNW⟩, .inr (isBendOff_of_isBirth hb' hψ' hss hlevel)⟩) ?_
    exact .rel _ _ ⟨⟨G'', hG'', hG''g, hY', hNW⟩, hgoodV,
      .inl (hmove V W hV hY' hNV hNW).symm⟩

/-- A family with the germ of a good domain which is Morse except at finitely many times of one
birth or death each joins the good sides of its ends. -/
theorem of_family (hg : IsGoodDomain g N) {F : ℝ → M.carrier → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hFg : ∀ t, ∀ x ∈ N, F t =ᶠ[𝓝 x] g) {B : Set ℝ} (hB : B.Finite) {a b : ℝ}
    (hm : ∀ t ∈ Icc a b, t ∉ B → IsMorseFunction (𝓡 3) (F t))
    (hbirth : ∀ c ∈ B, c ∈ Ioo a b → ∃ z, IsBirthPoint 3 F c z ∧
      ∀ x, x ≠ z → IsCriticalPoint (𝓡 3) (F c) x → IsNondegenerateCriticalPoint (𝓡 3) (F c) x)
    (hab : a ≤ b) (ha : a ∉ B) (hb : b ∉ B) : AreGoodSidesJoined g N (F a) (F b) := by
  induction hn : (B ∩ Icc a b).ncard using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  by_cases he : B ∩ Icc a b = ∅
  · have hm' : ∀ t ∈ Icc a b, IsMorseFunction (𝓡 3) (F t) := fun t ht =>
      hm t ht fun htB => (he ▸ ⟨htB, ht⟩ : t ∈ (∅ : Set ℝ))
    exact of_isFlowMovableOff (hm' a (left_mem_Icc.2 hab)) (hFg a) (hm' b (right_mem_Icc.2 hab))
      (hFg b) fun U V hU hV hNU hNV => hg.isFlowMovableOff_of_path isPreconnected_Icc hF hm'
        (fun t _ => hFg t) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hU hV hNU hNV
  obtain ⟨e, heB, hec⟩ := nonempty_iff_ne_empty.2 he
  have hea : a < e := lt_of_le_of_ne hec.1 fun h => ha (h ▸ heB)
  have heb : e < b := lt_of_le_of_ne hec.2 fun h => hb (h.symm ▸ heB)
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1
    (inter_mem ((hB.subset (sdiff_subset (t := {e}))).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl) (Ioo_mem_nhds hea heb))
  obtain ⟨z, hz, hne⟩ := hbirth e heB ⟨hea, heb⟩
  obtain ⟨s, s', a', c', ψ, G, G', t₁, t₂, h₁, h₂, hopp, hins, hψ, hG, hG', hGg, hG'g, hF₁, hF₂,
    hm₁, hm₂⟩ := hg.exists_isBirth hF hFg hz hne hε
  have hj : AreGoodSidesJoined g N (F t₁) (F t₂) :=
    ((of_isFlowMovableOff hF₁ (hFg t₁) hG hGg hm₁).trans hg hG hGg
      (of_isBirth hg hins hψ hG hGg hG' hG'g)).trans hg hG' hG'g
      (of_isFlowMovableOff hF₂ (hFg t₂) hG' hG'g hm₂).symm
  have hgood : ∀ u, |u - e| < ε → u ≠ e → u ∉ B ∧ u ∈ Ioo a b := fun u hu hue => by
    have := hεB (show u ∈ Metric.ball e ε by rwa [Metric.mem_ball, Real.dist_eq])
    exact ⟨fun h => this.1 ⟨h, hue⟩, this.2⟩
  have hside : ∀ u v, u < e → e < v → |u - e| < ε → |v - e| < ε →
      AreGoodSidesJoined g N (F u) (F v) → AreGoodSidesJoined g N (F a) (F b) := by
    intro u v hue hev hu hv huv
    obtain ⟨huB, huI⟩ := hgood u hu hue.ne
    obtain ⟨hvB, hvI⟩ := hgood v hv hev.ne'
    have hfin : (B ∩ Icc a b).Finite := hB.inter_of_left _
    have hless : ∀ x y, Icc x y ⊆ Icc a b → e ∉ Icc x y → (B ∩ Icc x y).ncard < n :=
      fun x y hxy hexy => hn ▸ ncard_lt_ncard
        ⟨inter_subset_inter_right _ hxy, fun h => hexy (h ⟨heB, hec⟩).2⟩ hfin
    have k₁ : AreGoodSidesJoined g N (F a) (F u) := ih _ (hless a u
      (Icc_subset_Icc le_rfl huI.2.le) fun h => h.2.not_gt hue)
      (fun t ht => hm t ⟨ht.1, ht.2.trans huI.2.le⟩)
      (fun t ht htI => hbirth t ht ⟨htI.1, htI.2.trans huI.2⟩) huI.1.le ha huB rfl
    have k₂ : AreGoodSidesJoined g N (F v) (F b) := ih _ (hless v b
      (Icc_subset_Icc hvI.1.le le_rfl) fun h => h.1.not_gt hev)
      (fun t ht => hm t ⟨hvI.1.le.trans ht.1, ht.2⟩)
      (fun t ht htI => hbirth t ht ⟨hvI.1.trans htI.1, htI.2⟩) hvI.2.le hvB hb rfl
    exact (k₁.trans hg (hm u (Ioo_subset_Icc_self huI) huB) (hFg u) huv).trans hg
      (hm v (Ioo_subset_Icc_self hvI) hvB) (hFg v) k₂
  rcases lt_or_gt_of_ne (show t₁ ≠ e from fun h => by simp [h] at hopp) with hlt | hgt
  · exact hside t₁ t₂ hlt (by nlinarith) h₁ h₂ hj
  · exact hside t₂ t₁ (by nlinarith) hgt h₂ h₁ hj.symm

end AreGoodSidesJoined

/-- Any two good sides of a good domain are joined by moves and bends off it. -/
theorem IsGoodDomain.eqvGen_isGoodSideStep (hg : IsGoodDomain g N) {U V : Set M.carrier}
    (hU : IsGoodSide g N U) (hV : IsGoodSide g N V) :
    Relation.EqvGen (IsGoodSideStep g N) U V := by
  obtain ⟨f₀, hf₀, hf₀g, hU', hNU⟩ := hU
  obtain ⟨f₁, hf₁, hf₁g, hV', hNV⟩ := hV
  obtain ⟨F, hF, h0, h1, hFN, T, hT, hTm, hTb⟩ := exists_generic_path_rel hf₀ hf₁ hg.isClosed
    fun x hx => (hf₁g x hx).trans (hf₀g x hx).symm
  exact AreGoodSidesJoined.of_family hg hF (fun t x hx => (hFN t x hx).trans (hf₀g x hx))
    T.finite_toSet (fun t ht htT => hTm t ht htT) (fun c hc _ => hTb c hc) zero_le_one
    (fun h => (hT h).1.false) (fun h => (hT h).2.false) U V (h0.symm ▸ hU') (h1.symm ▸ hV') hNU hNV

end HandleCalculus

end
