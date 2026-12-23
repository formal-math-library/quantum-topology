/-
Any two sides in a frame are joined off it.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Blend
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Births
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BendOff
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthShrink
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.GenericPath

/-!
# Sides in a frame are joined by moves and bends off it

Two Morse functions with the germ of a frame are joined by a generic family which keeps it. Between
births the sides in the frame move off it; an inserted birth is shrunk off the frame to a point
crossed by a side which is there a level of the function, and then it bends that side or leaves it.

## Main definitions and results

* `FurtherTheory.FloerNaturality.IsFrameStep`: moves and bends off a frame;
* `FurtherTheory.FloerNaturality.IsFrame.eqvGen_isFrameStep`: any two sides are joined.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon Canon.BirthModel HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The set `U` is a side between `A` and `B` of a Morse function which is `g` about them. -/
def IsSideOfGerm {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    (g : M → ℝ) (A B : Set M) (w : M) (U : Set M) : Prop :=
  ∃ f : M → ℝ, IsMorseFunction (𝓡 3) f ∧ (∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] g) ∧ IsFrameSide A B w f U

/-- The sides `U` and `V` in a frame are moved into each other off it or bent off it. -/
def IsFrameStep {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    (g : M → ℝ) (A B : Set M) (w : M) (U V : Set M) : Prop :=
  IsSideOfGerm g A B w U ∧ IsSideOfGerm g A B w V ∧
    (IsFlowMovableOff 3 (A ∪ B) U V ∨ IsBendOff (A ∪ B) U V)

variable {M : ClosedOrientedManifold 3} {g : M.carrier → ℝ} {Z : M.carrier → E3}
  {S A B : Set M.carrier} {w : M.carrier}

/-- The sides in a frame of the two functions are joined by steps. -/
def AreFrameSidesJoined (g : M.carrier → ℝ) (A B : Set M.carrier) (w : M.carrier)
    (f f' : M.carrier → ℝ) : Prop :=
  ∀ U V, IsFrameSide A B w f U → IsFrameSide A B w f' V → Relation.EqvGen (IsFrameStep g A B w) U V

namespace AreFrameSidesJoined

variable {f f' f'' : M.carrier → ℝ}

/-- Being joined is symmetric. -/
theorem symm (h : AreFrameSidesJoined g A B w f f') : AreFrameSidesJoined g A B w f' f :=
  fun U V hU hV => (h V U hV hU).symm

/-- Being joined is transitive through a Morse function with the germ. -/
theorem trans (hg : IsFrame g Z S A B w) (h : AreFrameSidesJoined g A B w f f')
    (hf' : IsMorseFunction (𝓡 3) f') (hf'g : ∀ x ∈ A ∪ B, f' =ᶠ[𝓝 x] g)
    (h' : AreFrameSidesJoined g A B w f' f'') : AreFrameSidesJoined g A B w f f'' :=
  fun U V hU hV => by
    obtain ⟨W, hW⟩ := hg.exists_isFrameSide hf' hf'g
    exact (h U W hU hW).trans _ _ _ (h' W V hW hV)

/-- Functions joined by a path of Morse functions with the germ are joined. -/
theorem of_isMorsePath (hg : IsFrame g Z S A B w) (h : IsMorsePath g (A ∪ B) f f') :
    AreFrameSidesJoined g A B w f f' := by
  obtain ⟨K, hK, hKm, hKg, rfl, rfl⟩ := h
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  exact fun U V hU hV => .rel _ _ ⟨⟨_, hKm 0 h0, hKg 0, hU⟩, ⟨_, hKm 1 h1, hKg 1, hV⟩,
    .inl (hg.isFlowMovableOff_of_path isPreconnected_Icc hK hKm (fun t _ => hKg t) h0 h1 hU hV)⟩

/-- A birth inserted off a frame joins the sides in it. -/
theorem of_isBirth (hg : IsFrame g Z S A B w) {G G' : M.carrier → ℝ} {s s' a c : ℝ}
    {ψ : OpenPartialHomeomorph M.carrier Space} (hb : IsBirth G G' s s' a c ψ)
    (hψ : Disjoint ψ.source (A ∪ B)) (hG : IsMorseFunction (𝓡 3) G)
    (hGg : ∀ x ∈ A ∪ B, G =ᶠ[𝓝 x] g) : AreFrameSidesJoined g A B w G G' := by
  intro U V hU hV
  have hUg : IsSideOfGerm g A B w U := ⟨G, hG, hGg, hU⟩
  obtain ⟨X, k₀, hs₀, hXS, hUk, hA₀, hB₀, hw₀⟩ := hU.exists_isSplitting hg hG hGg
  obtain ⟨K, hK, hSK, hKZ, hKc⟩ := hg.exists_compact_seam hG hGg hXS hXS
  obtain ⟨X', φ, hs, hXL, hφ, hdense⟩ := exists_dense_crossed_off hs₀ hG
    (L := {x | k₀ x = 0} ∪ K)
    ((isClosed_eq hs₀.cut.contMDiff.continuous continuous_const).union hK.isClosed)
    (fun p hp hpL => hpL.elim
      (hs₀.cut.ne_zero_of_field_eq_zero (hs₀.pseudoGradient.eq_zero p hp)) (hKc p hp))
    fun x hx => .inl hx
  have hX'S : ∀ x ∈ S, X' =ᶠ[𝓝 x] Z := fun x hx => by
    filter_upwards [isOpen_interior.mem_nhds (hSK hx)] with y hy
    rw [hXL (.inr (interior_subset hy)), (hKZ y (interior_subset hy)).1]
  have h0t : (0 : Space) ∈ ψ.target :=
    hb.closedBall_subset (Metric.mem_closedBall_self (by norm_num))
  set O := ψ.source ∩ ψ ⁻¹' Metric.ball 0 1
  have hOo : IsOpen O := ψ.isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨p, hp, hpO⟩ := hdense.exists_mem_open hOo
    ⟨ψ.symm 0, ψ.map_target h0t, by simp [ψ.right_inv h0t]⟩
  have hpN : p ∉ A ∪ B := disjoint_left.1 hψ hpO.1
  obtain ⟨k', hs', hk', heq⟩ := hg.exists_side_through hG hs hX'S hφ hA₀ hB₀ hw₀ hp hpN
  have hk'g : IsSideOfGerm g A B w {x | k' x < 0} := ⟨G, hG, hGg, hk'⟩
  refine Relation.EqvGen.trans _ {x | k' x < 0} _ (.rel _ _ ⟨hUg, hk'g,
    .inl (hg.isFlowMovableOff hG hGg hU hk')⟩) ?_
  -- the functions of the shrunk births
  have hshrink : ∀ {q : M.carrier}, q ∈ ψ.source → ‖ψ q‖ < 1 → ∀ {W : Set M.carrier}, W ∈ 𝓝 q →
      ∃ ψ' a' c' G'', IsBirth G G'' s s' a' c' ψ' ∧ ψ'.source ⊆ ψ.source ∩ W ∧ ψ'.symm 0 = q ∧
        (0 : Space) ∈ ψ'.target ∧ IsMorseFunction (𝓡 3) G'' ∧ (∀ x ∈ A ∪ B, G'' =ᶠ[𝓝 x] G) ∧
        IsMorsePath g (A ∪ B) G' G'' := fun {q} hq hq1 {W} hW => by
    obtain ⟨F, ψ', a', c', hF, hm, hoff, -, hF0, hb', hsub, hctr, h0⟩ :=
      exists_shrink_path hb hG hq hq1 hW
    have hgerm : ∀ t, ∀ x ∈ A ∪ B, F t =ᶠ[𝓝 x] G := fun t x hx => hoff t x (disjoint_right.1 hψ hx)
    exact ⟨ψ', a', c', F 1, hb', hsub, hctr, h0, hm 1, hgerm 1, F, hF, fun t _ => hm t,
      fun t x hx => (hgerm t x hx).trans (hGg x hx), hF0, rfl⟩
  have hmemw := hg.mem_low.1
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
    obtain ⟨ψ', a', c', G'', hb', hsub, -, -, hG'', hG''G, hpath⟩ :=
      hshrink htO.1 (mem_ball_zero_iff.1 htO.2)
        ((isOpen_lt (continuous_const.mul hs'.cut.contMDiff.continuous) continuous_const).mem_nhds
          (hside : φ t p ∈ {x | s * k' x < 0}))
    obtain ⟨Y, hY⟩ := hb'.exists_isSplitting_of_eq hG.1 hG''.1 hs' hss fun x hx => (hsub hx).2
    have hY' : IsFrameSide A B w G'' {x | k' x < 0} := ⟨⟨Y, k', hY, rfl⟩, hk'.mem_of_low,
      hk'.notMem_of_high, by
        filter_upwards [hk'.mem_iff, hG''G w (.inl hmemw)] with x h1 h2
        rw [h1, h2, (hG''G w (.inl hmemw)).eq_of_nhds]⟩
    exact (of_isMorsePath hg hpath V _ hV hY').symm
  · -- different signs: the cut goes with the birth
    obtain ⟨ψ', a', c', G'', hb', hsub, hctr, h0, hG'', hG''G, hpath⟩ :=
      hshrink hpO.1 (mem_ball_zero_iff.1 hpO.2) heq
    have hG''g : ∀ x ∈ A ∪ B, G'' =ᶠ[𝓝 x] g := fun x hx => (hG''G x hx).trans (hGg x hx)
    have hc' : G p = c' := by
      have hpψ : p ∈ ψ'.source := hctr ▸ ψ'.map_target h0
      have h00 : ψ' p = 0 := hctr ▸ ψ'.right_inv h0
      rw [hb'.eq_flat p hpψ, h00]
      simp [flat]
    have hlevel : ∀ x ∈ ψ'.source, k' x = G x - c' := fun x hx => hc' ▸ (hsub hx).2
    obtain ⟨Y, hY⟩ := hb'.exists_isSplitting_of_ne hG.1 hG''.1 hs' hss hlevel
    have hsame : ∀ x ∈ A ∪ B, k' x + (G'' x - G x) = k' x := fun x hx => by
      rw [(hG''G x hx).eq_of_nhds, sub_self, add_zero]
    have hY' : IsFrameSide A B w G'' {x | k' x + (G'' x - G x) < 0} := by
      refine .of_isSplitting hY (fun x hx hxw => ?_) (fun x hx hxw => ?_) ?_
      · rw [hsame x (.inl hx)]
        exact hk'.mem_of_low x hx hxw
      · rw [hsame x (.inr hx)]
        by_contra hle
        exact hk'.notMem_of_high x hx hxw (mem_closure_of_cut hs'.cut hφ (not_lt.1 hle))
      · filter_upwards [hk'.mem_iff, hG''G w (.inl hmemw)] with x h1 h2
        rw [h2, sub_self, add_zero, (hG''G w (.inl hmemw)).eq_of_nhds]
        exact h1
    have hψ' : Disjoint ψ'.source (A ∪ B) := hψ.mono_left fun x hx => (hsub hx).1
    refine Relation.EqvGen.trans _ _ _ (.rel _ _ ⟨hk'g, ⟨G'', hG'', hG''g, hY'⟩,
      .inr (isBendOff_of_isBirth hb' hψ' hss hlevel)⟩) ?_
    exact (of_isMorsePath hg hpath V _ hV hY').symm

/-- A family with the germ of a frame which is Morse except at finitely many times of one birth or
death each joins the sides of its ends. -/
theorem of_family (hg : IsFrame g Z S A B w) {F : ℝ → M.carrier → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hFg : ∀ t, ∀ x ∈ A ∪ B, F t =ᶠ[𝓝 x] g) {T : Set ℝ} (hT : T.Finite) {a b : ℝ}
    (hm : ∀ t ∈ Icc a b, t ∉ T → IsMorseFunction (𝓡 3) (F t))
    (hbirth : ∀ c ∈ T, c ∈ Ioo a b → ∃ z, IsBirthPoint 3 F c z ∧
      ∀ x, x ≠ z → IsCriticalPoint (𝓡 3) (F c) x → IsNondegenerateCriticalPoint (𝓡 3) (F c) x)
    (hab : a ≤ b) (ha : a ∉ T) (hb : b ∉ T) : AreFrameSidesJoined g A B w (F a) (F b) := by
  induction hn : (T ∩ Icc a b).ncard using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  by_cases he : T ∩ Icc a b = ∅
  · have hm' : ∀ t ∈ Icc a b, IsMorseFunction (𝓡 3) (F t) := fun t ht =>
      hm t ht fun htB => (he ▸ ⟨htB, ht⟩ : t ∈ (∅ : Set ℝ))
    have h0 := left_mem_Icc.2 hab
    have h1 := right_mem_Icc.2 hab
    exact fun U V hU hV => .rel _ _ ⟨⟨_, hm' a h0, hFg a, hU⟩, ⟨_, hm' b h1, hFg b, hV⟩,
      .inl (hg.isFlowMovableOff_of_path isPreconnected_Icc hF hm' (fun t _ => hFg t) h0 h1 hU hV)⟩
  obtain ⟨e, heB, hec⟩ := nonempty_iff_ne_empty.2 he
  have hea : a < e := lt_of_le_of_ne hec.1 fun h => ha (h ▸ heB)
  have heb : e < b := lt_of_le_of_ne hec.2 fun h => hb (h.symm ▸ heB)
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1
    (inter_mem ((hT.subset (sdiff_subset (t := {e}))).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl) (Ioo_mem_nhds hea heb))
  obtain ⟨z, hz, hne⟩ := hbirth e heB ⟨hea, heb⟩
  have hzN : z ∉ A ∪ B := fun hzN => by
    obtain ⟨e', he', hze, hj⟩ := id hz
    obtain ⟨hc, hn'⟩ := (exists_isDegenerateJet_iff hF he' hze).1 hj.1
    exact hn' ((hg.nondegenerate z hzN ((isCriticalPoint_iff_of_eventuallyEq (hFg e z hzN)).1
      hc)).congr_of_eventuallyEq (hFg e z hzN))
  obtain ⟨s, s', a', c', ψ, G, G', H, t₁, t₂, h₁, h₂, hopp, hins, hψ, q₁, q₂, q₃⟩ :=
    exists_isBirth_off (hg.isClosed_low.union hg.isClosed_high) hF hFg hz hzN hne hε
  have hends : ∀ {f f' : M.carrier → ℝ}, IsMorsePath g (A ∪ B) f f' →
      (IsMorseFunction (𝓡 3) f ∧ ∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] g) ∧
        IsMorseFunction (𝓡 3) f' ∧ ∀ x ∈ A ∪ B, f' =ᶠ[𝓝 x] g := fun h => by
    obtain ⟨K, -, hKm, hKg, rfl, rfl⟩ := h
    exact ⟨⟨hKm 0 (left_mem_Icc.2 zero_le_one), hKg 0⟩,
      hKm 1 (right_mem_Icc.2 zero_le_one), hKg 1⟩
  have hj : AreFrameSidesJoined g A B w (F t₁) (F t₂) :=
    (((of_isMorsePath hg q₁).trans hg (hends q₁).2.1 (hends q₁).2.2
      (of_isBirth hg hins hψ (hends q₁).2.1 (hends q₁).2.2)).trans hg (hends q₃).2.1 (hends q₃).2.2
      (of_isMorsePath hg q₃).symm).trans hg (hends q₃).1.1 (hends q₃).1.2 (of_isMorsePath hg q₂)
  have hgood : ∀ u, |u - e| < ε → u ≠ e → u ∉ T ∧ u ∈ Ioo a b := fun u hu hue => by
    have := hεB (show u ∈ Metric.ball e ε by rwa [Metric.mem_ball, Real.dist_eq])
    exact ⟨fun h => this.1 ⟨h, hue⟩, this.2⟩
  have hside : ∀ u v, u < e → e < v → |u - e| < ε → |v - e| < ε →
      AreFrameSidesJoined g A B w (F u) (F v) → AreFrameSidesJoined g A B w (F a) (F b) := by
    intro u v hue hev hu hv huv
    obtain ⟨huB, huI⟩ := hgood u hu hue.ne
    obtain ⟨hvB, hvI⟩ := hgood v hv hev.ne'
    have hfin : (T ∩ Icc a b).Finite := hT.inter_of_left _
    have hless : ∀ x y, Icc x y ⊆ Icc a b → e ∉ Icc x y → (T ∩ Icc x y).ncard < n :=
      fun x y hxy hexy => hn ▸ ncard_lt_ncard
        ⟨inter_subset_inter_right _ hxy, fun h => hexy (h ⟨heB, hec⟩).2⟩ hfin
    have k₁ : AreFrameSidesJoined g A B w (F a) (F u) := ih _ (hless a u
      (Icc_subset_Icc le_rfl huI.2.le) fun h => h.2.not_gt hue)
      (fun t ht => hm t ⟨ht.1, ht.2.trans huI.2.le⟩)
      (fun t ht htI => hbirth t ht ⟨htI.1, htI.2.trans huI.2⟩) huI.1.le ha huB rfl
    have k₂ : AreFrameSidesJoined g A B w (F v) (F b) := ih _ (hless v b
      (Icc_subset_Icc hvI.1.le le_rfl) fun h => h.1.not_gt hev)
      (fun t ht => hm t ⟨hvI.1.le.trans ht.1, ht.2⟩)
      (fun t ht htI => hbirth t ht ⟨hvI.1.trans htI.1, htI.2⟩) hvI.2.le hvB hb rfl
    exact (k₁.trans hg (hm u (Ioo_subset_Icc_self huI) huB) (hFg u) huv).trans hg
      (hm v (Ioo_subset_Icc_self hvI) hvB) (hFg v) k₂
  rcases lt_or_gt_of_ne (show t₁ ≠ e from fun h => by simp [h] at hopp) with hlt | hgt
  · exact hside t₁ t₂ hlt (by nlinarith) h₁ h₂ hj
  · exact hside t₂ t₁ (by nlinarith) hgt h₂ h₁ hj.symm

end AreFrameSidesJoined

/-- Any two sides in a frame are joined by moves and bends off it. -/
theorem IsFrame.eqvGen_isFrameStep (hg : IsFrame g Z S A B w) {U V : Set M.carrier}
    (hU : IsSideOfGerm g A B w U) (hV : IsSideOfGerm g A B w V) :
    Relation.EqvGen (IsFrameStep g A B w) U V := by
  obtain ⟨f₀, hf₀, hf₀g, hU'⟩ := hU
  obtain ⟨f₁, hf₁, hf₁g, hV'⟩ := hV
  obtain ⟨F, hF, h0, h1, hFN, T, hT, hTm, hTb⟩ := exists_generic_path_rel hf₀ hf₁
    (hg.isClosed_low.union hg.isClosed_high) fun x hx => (hf₁g x hx).trans (hf₀g x hx).symm
  exact AreFrameSidesJoined.of_family hg hF (fun t x hx => (hFN t x hx).trans (hf₀g x hx))
    T.finite_toSet (fun t ht htT => hTm t ht htT) (fun c hc _ => hTb c hc) zero_le_one
    (fun h => (hT h).1.false) (fun h => (hT h).2.false) U V (h0.symm ▸ hU') (h1.symm ▸ hV')

end FurtherTheory.FloerNaturality

end
