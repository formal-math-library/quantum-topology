/-
Inserted births are made by moves of nodes and are steps between fields.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Move
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.GenericPoint
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.MiddleBirth
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.SideBirth
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthSteps.Joined
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldChain
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Unique
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence

/-!
# Inserted births are made by moves

A node of the function without the birth is carried along its field to a cut which passes a
generic point of the chart or leaves it on the wanted side; the chart is shrunk about the point
until it is off a guard of the new node, and there the birth is made by moves.  The field of the
new node equals the old field off the chart, so, but for indices two and three, the birth is also
one between the fields.

## Main results

* `HandleCalculus.Cerf.IsFieldNode.exists_move_step`: the moves and the birth between the fields;
* `HandleCalculus.Cerf.hasBirthMoves`: each inserted birth is made by moves of nodes.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open HandleCalculus.BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]

/-- A crossed point is put on either side of a cut dividing the zeros in the same way. -/
theorem IsFieldNode.exists_cut_side {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
    {N : Node M} (hN : IsFieldNode X φ N) {x : M} (hx : x ∈ IsFlowCut.crossed φ N.cut) :
    ∃ h k, IsFlowCut X h ∧ IsFlowCut X k ∧
      (∀ q, X q = 0 → (h q < 0 ↔ N.cut q < 0)) ∧ (∀ q, X q = 0 → (k q < 0 ↔ N.cut q < 0)) ∧
      h x < 0 ∧ 0 < k x := by
  have hφ := hN.isFlow
  have hh := hN.isFlowCut
  have hz : ∀ t q, X q = 0 → (N.cut (φ t q) < 0 ↔ N.cut q < 0) := fun t q hq => by
    rw [hφ.eq_self_of_field_eq_zero hN.contMDiff_field hq]
  have h0 := IsFlowCut.apply_crossTime hx
  set t := -IsFlowCut.crossTime φ N.cut x
  refine ⟨_, _, hh.comp_flow hφ (t - 1), hh.comp_flow hφ (t + 1), hz _, hz _, ?_,
    hh.pos_of_lt hφ h0.ge (by linarith)⟩
  by_contra! hge
  exact (hh.pos_of_lt hφ hge (show t - 1 < t by linarith)).ne' h0

omit [T2Space M] in
/-- A birth of indices other than two and three off the guard of a node, placed as required, is a
birth between the fields. -/
theorem IsGuard.isFieldBirth_of_placed {G G' : M → ℝ} {X Y : M → EuclideanSpace ℝ (Fin 4)}
    {φ φ' : ℝ → M → M} {N N' : Node M} {c : Fin N.count → ℂ × ℂ → M} {T r a b : ℝ} {j : ℕ}
    {ψ : OpenPartialHomeomorph M (Space 3)} (hg : IsGuard X φ N c T r) (hN : IsFieldNode X φ N)
    (hX : IsPseudoGradient G X) (hG : IsMorseFunction (𝓡 4) G)
    (hG' : IsMorseFunction (𝓡 4) G') (hb : IsBirth G G' j a b ψ) (hj : j ≠ 2)
    (hoff : ∀ x ∈ ψ.source, x ∉ guardSet φ c T r) (hY : IsPseudoGradient G' Y)
    (hout : ∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x)
    (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
      differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign j) (ψ x))
    (hN' : IsFieldNode Y φ' N')
    (h0 : j = 0 → closure ψ.source ⊆ N.low)
    (h1 : j = 1 → ∀ x ∈ ψ.source, N.cut x = a * flat (morseSign 1) (ψ x))
    (h3 : j = 3 → ∃ k, IsFlowCut X k ∧ (∀ p i, IsLinearZero X p i → (k p < 0 ↔ i ≤ 2)) ∧
      closure ψ.source ⊆ {x | 0 < N.cut x ∧ 0 < k x})
    (hcut : ∀ x, (j ≠ 1 ∨ x ∉ ψ.source) → N'.cut x = N.cut x)
    (hcut1 : j = 1 → ∀ x ∈ ψ.source, N'.cut x = a * height (morseSign 1) 0 (ψ x)) :
    IsFieldBirth X Y :=
  ⟨G, G', j, a, b, ψ, φ, N, c, T, r, N'.cut, hG, hG', hX, hY, hb, hj, hN, hg, hoff, hout, hread,
    h0, h1, h3, hN'.isFlowCut, hN'.neg_iff, hcut, hcut1⟩

variable [CompactSpace M]

/-- A crossed point which does not run to a zero of index two is above some cut of the field
which separates the zeros of index at most two from the others. -/
theorem IsFieldNode.exists_cut_two {G : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → M → M} {N : Node M} (hN : IsFieldNode X φ N) (hG : IsMorseFunction (𝓡 4) G)
    (hX : IsPseudoGradient G X) {x : M} (hx : x ∈ IsFlowCut.crossed φ N.cut)
    (hxq : ∀ p, IsLinearZero X p 2 → ¬Tendsto (fun t => φ t x) atTop (𝓝 p)) :
    ∃ k, IsFlowCut X k ∧ (∀ p i, IsLinearZero X p i → (k p < 0 ↔ i ≤ 2)) ∧ 0 < k x := by
  have hφ := hN.isFlow
  have hh := hN.isFlowCut
  have hno : HasNoConnection X φ {p | ∃ i, i ≤ 2 ∧ IsLinearZero X p i} := by
    rintro y a b ha - haL ⟨j, hj, hb⟩ hbot htop
    obtain ⟨i, hi⟩ := hN.isLinearZero a ha
    have hi3 : 2 < i := not_le.1 fun h => haL ⟨i, h, hi⟩
    rcases hj.eq_or_lt with rfl | hlt
    · have e := hN.noConnection y a b i hi (by omega) hb hbot htop
      have hfix : Tendsto (fun t => φ t y) atBot (𝓝 b) := tendsto_const_nhds.congr fun t => by
        rw [e, hφ.eq_self_of_field_eq_zero hN.contMDiff_field hb.field_eq_zero]
      have := (tendsto_nhds_unique hfix hbot ▸ hb).unique hi
      omega
    · refine not_tendsto_of_isFlowCut hh hφ ?_ ((hN.neg_iff b j hb).2 (by omega)) hbot htop
      refine (hh.ne_zero_of_field_eq_zero ha).lt_or_gt.resolve_left fun h => ?_
      have := (hN.neg_iff a i hi).1 h
      omega
  have hψ := hX.isLyapunovFlow hG hφ
  obtain ⟨k, hk, hzk, -, -⟩ := hno.exists_isFlowCut hX.contMDiff_field hφ hψ.finite
    hψ.continuous_height hψ.strictMono
  have hneg : ∀ p i, IsLinearZero X p i → (k p < 0 ↔ i ≤ 2) := fun p i hp => by
    rw [hzk p hp.field_eq_zero]
    exact ⟨fun ⟨j, hj, hj'⟩ => (hp.unique hj').trans_le hj, fun hi => ⟨i, hi, hp⟩⟩
  obtain ⟨⟨a, ha, hta⟩, b, hb, htb⟩ := exists_limits hG hX hφ x
  obtain ⟨h1, h2⟩ := (hh.mem_crossed_iff hφ ha hb hta htb).1 hx
  obtain ⟨i, hi⟩ := hN.isLinearZero a ha
  obtain ⟨l, hl⟩ := hN.isLinearZero b hb
  have hi1 := (hN.neg_iff a i hi).1 h1
  have hl2 : ¬l ≤ 1 := fun h => h2.not_gt ((hN.neg_iff b l hl).2 h)
  have hcr : x ∈ IsFlowCut.crossed φ k := by
    refine (hk.mem_crossed_iff hφ ha hb hta htb).2 ⟨(hneg a i hi).2 (by omega),
      (hk.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left fun h => ?_⟩
    have := (hneg b l hl).1 h
    obtain rfl : l = 2 := by omega
    exact hxq b hl htb
  set t := -IsFlowCut.crossTime φ k x
  refine ⟨_, hk.comp_flow hφ (t + 1), fun p i hp => ?_,
    hk.pos_of_lt hφ (IsFlowCut.apply_crossTime hcr).ge (lt_add_one _)⟩
  rw [hφ.eq_self_of_field_eq_zero hN.contMDiff_field hp.field_eq_zero]
  exact hneg p i hp

/-- Cuts which divide the zeros in the same way are crossed by the same orbits. -/
theorem IsFieldNode.crossed_iff_of_cut {G h : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → M → M} {N : Node M} (hN : IsFieldNode X φ N) (hG : IsMorseFunction (𝓡 4) G)
    (hX : IsPseudoGradient G X) (hh : IsFlowCut X h)
    (hz : ∀ q, X q = 0 → (h q < 0 ↔ N.cut q < 0)) {x : M} :
    x ∈ IsFlowCut.crossed φ h ↔ x ∈ IsFlowCut.crossed φ N.cut := by
  obtain ⟨⟨a, ha, hta⟩, b, hb, htb⟩ := exists_limits hG hX hN.isFlow x
  rw [hh.mem_crossed_iff hN.isFlow ha hb hta htb,
    hN.isFlowCut.mem_crossed_iff hN.isFlow ha hb hta htb, hz a ha,
    lt_iff_not_ge (a := 0), lt_iff_not_ge (a := 0), (hh.ne_zero_of_field_eq_zero hb).le_iff_lt,
    (hN.isFlowCut.ne_zero_of_field_eq_zero hb).le_iff_lt, hz b hb]

/-- For an inserted birth and a node of the function without it, a function joined by a path of
Morse functions to the one with it has a field with a node one gets by moves; unless the indices
are two and three it has a birth from the field of the node. -/
theorem IsFieldNode.exists_move_step {G G' : M → ℝ} {j : ℕ} {a c : ℝ}
    {ψ : OpenPartialHomeomorph M (Space 3)} {X : M → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → M → M} {N : Node M} (hN : IsFieldNode X φ N) (hX : IsPseudoGradient G X)
    (hb : IsBirth G G' j a c ψ) (hG : IsMorseFunction (𝓡 4) G) :
    ∃ (G'' : M → ℝ) (Y : M → EuclideanSpace ℝ (Fin 4)) (φ' : ℝ → M → M) (N' : Node M),
      AreMorseHomotopic 4 G' G'' ∧ IsPseudoGradient G'' Y ∧ IsFieldNode Y φ' N' ∧
      Relation.EqvGen Node.IsMove N N' ∧ IsGenericField Y ∧ (j ≠ 2 → IsFieldBirth X Y) := by
  have h0t : (0 : Space 3) ∈ ψ.target := hb.closedBall_subset (mem_closedBall_self (by norm_num))
  obtain ⟨x, ⟨hxs, hx1⟩, hxc, hxq⟩ :=
    (dense_setOf_crossed hN hG hX).inter_open_nonempty _ (ψ.isOpen_inter_preimage isOpen_ball)
      ⟨ψ.symm 0, ψ.map_target h0t, by
        show ψ (ψ.symm 0) ∈ ball (0 : Space 3) 1
        rw [ψ.right_inv h0t]; exact mem_ball_self one_pos⟩
  obtain ⟨h₁, hh₁, hz₁, hpl⟩ : ∃ h₁, IsFlowCut X h₁ ∧
      (∀ q, X q = 0 → (h₁ q < 0 ↔ N.cut q < 0)) ∧
      ((j = 0 ∧ h₁ x < 0) ∨ (j = 3 ∧ 0 < h₁ x) ∨
        ((j = 1 ∨ j = 2) ∧ h₁ =ᶠ[𝓝 x] fun y => G y - G x)) := by
    obtain ⟨h, k, hh, hk, hzh, hzk, hxh, hxk⟩ := hN.exists_cut_side hxc
    obtain ⟨g, hg, hzg, hge⟩ := hN.exists_cut_eq_sub hG hX hxc
    have := hb.le
    interval_cases j
    exacts [⟨h, hh, hzh, .inl ⟨rfl, hxh⟩⟩, ⟨g, hg, hzg, .inr (.inr ⟨.inl rfl, hge⟩)⟩,
      ⟨g, hg, hzg, .inr (.inr ⟨.inr rfl, hge⟩)⟩, ⟨k, hk, hzk, .inr (.inl ⟨rfl, hxk⟩)⟩]
  have hN₁ := hN.recut hG hX hh₁ hz₁
  have hmv₁ := eqvGen_isMove_of_isFieldNode hX hG hN hN₁
  obtain ⟨c₁, T, r, hgd, hxgd⟩ := exists_isGuard hN₁ hxq
  obtain ⟨ε, hε, hεk⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_isFlowCut_add_const hN₁ hgd)
  set W : Set M := (guardSet φ c₁ T r)ᶜ ∩ {y | |G y - G x| < ε}
  have hW : W ∈ 𝓝 x := inter_mem
    (((hgd.isCompact_guardSet hN.isFlow).isClosed.isOpen_compl).mem_nhds hxgd)
    ((continuous_abs.comp (hG.1.continuous.sub continuous_const)).continuousAt
      (eventually_lt_nhds (show |G x - G x| < ε by simpa)))
  suffices ∃ V ∈ 𝓝 x, ∀ (a' : ℝ) (ψ' : OpenPartialHomeomorph M (Space 3)) (G'' : M → ℝ),
      IsBirth G G'' j a' (G x) ψ' → IsMorseFunction (𝓡 4) G'' → ψ'.source ⊆ W ∩ V →
      ∃ Y φ' N', IsPseudoGradient G'' Y ∧ IsFieldNode Y φ' N' ∧
        Relation.EqvGen Node.IsMove (N.recut φ h₁) N' ∧ (j ≠ 2 → IsFieldBirth X Y) by
    obtain ⟨V, hV, hmv⟩ := this
    obtain ⟨ψ', a', G'', hb', hsub, -, -, hG'', hom⟩ :=
      hb.exists_shrink hG hxs (mem_ball_zero_iff.1 hx1) (inter_mem hW hV)
    obtain ⟨Y, φ', N', hY, hN', hmv', hst⟩ := hmv a' ψ' G'' hb' hG'' hsub
    exact ⟨G'', Y, φ', N', hom, hY, hN', .trans _ _ _ hmv₁ hmv', ⟨⟨G'', hG'', hY⟩, φ', N', hN'⟩,
      hst⟩
  have hc₁ := hh₁.contMDiff.continuous
  rcases hpl with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | ⟨hj, hev⟩
  · have hcl := isClosed_le hc₁ (continuous_const (y := h₁ x / 2))
    have hneg : ∀ y, h₁ y ≤ h₁ x / 2 → h₁ y < 0 := fun y hy => by linarith
    refine ⟨{y | h₁ y ≤ h₁ x / 2}, hc₁.continuousAt (eventually_le_nhds (by linarith)),
      fun a' ψ' G'' hb' hG'' hsub => ?_⟩
    have hoff : ∀ y ∈ ψ'.source, y ∉ guardSet φ c₁ T r := fun y hy => (hsub hy).1.1
    obtain ⟨Y, φ', N', hY, hout, hread, hN', hcut', hmv⟩ := hgd.exists_move_of_side hN₁ hX hb' hG.1
      hG''.1 hoff (.inl ⟨rfl, fun y hy => hneg y (hsub hy).2⟩) fun _ hY _ => exists_isFlowOf hY
    exact ⟨Y, φ', N', hY, hN', Node.eqvGen_isMove_of_isKeptMove hmv, fun h2 =>
      hgd.isFieldBirth_of_placed hN₁ hX hG hG'' hb' h2 hoff hY hout hread
      hN' (fun _ y hy => hneg y (closure_minimal (fun z hz => (hsub hz).2) hcl hy)) (by simp)
      (by simp) (fun y _ => congrFun hcut' y) (by simp)⟩
  · obtain ⟨k, hk, hzk, hkx⟩ := hN₁.exists_cut_two hG hX (x := x)
      ((hN.crossed_iff_of_cut hG hX hh₁ hz₁).2 hxc) hxq
    have hcl : IsClosed {y | h₁ x / 2 ≤ h₁ y ∧ k x / 2 ≤ k y} :=
      (isClosed_le continuous_const hc₁).inter
        (isClosed_le continuous_const hk.contMDiff.continuous)
    have hpos : ∀ y, h₁ x / 2 ≤ h₁ y → 0 < h₁ y := fun y hy => by linarith
    refine ⟨{y | h₁ x / 2 ≤ h₁ y ∧ k x / 2 ≤ k y}, inter_mem
      (hc₁.continuousAt (eventually_ge_nhds (by linarith)))
      (hk.contMDiff.continuous.continuousAt (eventually_ge_nhds (by linarith))),
      fun a' ψ' G'' hb' hG'' hsub => ?_⟩
    have hoff : ∀ y ∈ ψ'.source, y ∉ guardSet φ c₁ T r := fun y hy => (hsub hy).1.1
    obtain ⟨Y, φ', N', hY, hout, hread, hN', hcut', hmv⟩ := hgd.exists_move_of_side hN₁ hX hb' hG.1
      hG''.1 hoff (.inr ⟨rfl, fun y hy => hpos y (hsub hy).2.1⟩)
      fun _ hY _ => exists_isFlowOf hY
    refine ⟨Y, φ', N', hY, hN', Node.eqvGen_isMove_of_isKeptMove hmv, fun h2 =>
      hgd.isFieldBirth_of_placed hN₁ hX hG hG'' hb' h2 hoff hY hout hread
      hN' (by simp) (by simp) (fun _ => ⟨k, hk, hzk, fun y hy => ?_⟩)
      (fun y _ => congrFun hcut' y) (by simp)⟩
    obtain ⟨h₂, h₃⟩ := closure_minimal (fun z hz => (hsub hz).2) hcl hy
    exact ⟨hpos y h₂, by linarith⟩
  refine ⟨{y | h₁ y = G y - G x}, hev, fun a' ψ' G'' hb' hG'' hsub => ?_⟩
  have hflat : ∀ y ∈ ψ'.source, h₁ y = a' * flat (morseSign j) (ψ' y) := fun y hy => by
    rw [show h₁ y = G y - G x from (hsub hy).2, hb'.eq_flat y hy]
    ring
  rcases hj with rfl | rfl
  · have hoff : ∀ y ∈ ψ'.source, y ∉ guardSet φ c₁ T r := fun y hy => (hsub hy).1.1
    obtain ⟨Y, φ', N', hY, hout, hread, hN', hcut', A, B, hA, -, hB, -, hmv⟩ :=
      hgd.exists_move_oneTwo hN₁ hX hb' hG hG''.1 hoff hflat
        fun _ hY _ => exists_isFlowOf hY
    exact ⟨Y, φ', N', hY, hN', .trans _ _ _ (.rel _ _ hA)
      (.trans _ _ _ (.rel _ _ hB) (hmv.mono fun _ _ h => h.1)), fun h2 =>
      hgd.isFieldBirth_of_placed hN₁ hX hG hG'' hb' h2 hoff hY hout hread
      hN' (by simp) (fun _ => hflat) (by simp)
      (fun y hy => by simp [hcut', hb'.eq_outside y (hy.resolve_left (by simp))])
      fun _ y hy => by
        simp only [hcut', hb'.eq_flat y hy, hb'.eq_height y hy]
        rw [show (N.recut φ h₁).cut y = h₁ y from rfl, hflat y hy]
        ring⟩
  -- the birth of indices two and three is put just above the cut
  have hsmall : dist (a' * 100000) 0 < ε := by
    have ht : axisPoint 3 128 ∈ ψ'.target := hb'.closedBall_subset (by simp [axisPoint])
    have hy := ψ'.map_target ht
    have hW' : |G (ψ'.symm (axisPoint 3 128)) - G x| < ε := (hsub hy).1.2
    rw [hb'.eq_flat _ hy, ψ'.right_inv ht, add_sub_cancel_right] at hW'
    simp [BirthModel.flat, transForm, abs_mul, abs_of_pos hb'.scale_pos] at hW'
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hb'.scale_pos]
    norm_num at hW' ⊢
    nlinarith [hb'.scale_pos]
  obtain ⟨hh₂, hz₂, hbe, hab⟩ := hεk hsmall
  have hN₂ := hN₁.recut hG hX hh₂ hz₂
  have hg₂ := hgd.recut hN.isFlow (h := fun y => h₁ y + a' * 100000) hbe hab
  have hoff : ∀ y ∈ ψ'.source, y ∉ guardSet φ c₁ T r := fun y hy => (hsub hy).1.1
  have hflat₂ : ∀ y ∈ ψ'.source,
      h₁ y + a' * 100000 = a' * (flat (morseSign 2) (ψ' y) + 100000) := fun y hy => by
    rw [hflat y hy]
    ring
  obtain ⟨Y, φ', N', hY, -, -, hN', -, A, B, hA, -, hB, -, hmv⟩ :=
    hg₂.exists_move_twoThree hN₂ hX hb' hG.1 hG''.1 hoff hflat₂
      fun _ hY _ => exists_isFlowOf hY
  exact ⟨Y, φ', N', hY, hN', .trans _ _ _ (eqvGen_isMove_of_isFieldNode hX hG hN₁ hN₂)
    (.trans _ _ _ (.rel _ _ hA) (.trans _ _ _ (.rel _ _ hB) (hmv.mono fun _ _ h => h.1))),
    fun h2 => absurd rfl h2⟩

variable (M) in
/-- Each inserted birth is made by moves of nodes. -/
theorem hasBirthMoves : HasBirthMoves M := by
  intro G G' j a c ψ hb hG _ N ⟨X, φ, hX, hN⟩
  obtain ⟨G'', Y, φ', N', hom, hY, hN', hmv, -, -⟩ := hN.exists_move_step hX hb hG
  exact ⟨G'', N', hom, ⟨Y, φ', hY, hN'⟩, hmv⟩

end HandleCalculus.Cerf

end
