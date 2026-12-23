/-
Inserted births are made by moves of nodes, on a manifold with standard ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.BirthCuts
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Flow
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Move
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.MiddleBirth
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.SideBirth

/-!
# Inserted births are made by moves, with standard ends

A node of the tame function without the birth is carried to a standard cut through, below or
above a generic point of the chart.  The chart is shrunk about the point, off a guard of the new
node, by a tame path of Morse functions, and there the birth is made by moves.  The new field
agrees with the old one off a compact set, so it is standard and has a flow, and so is the new
cut.

## Main results

* `HandleCalculus.Ends.IsGradient.exists_move_step`: the moves, between the fields;
* `HandleCalculus.Ends.exists_move_step`: each inserted birth is made by moves of nodes.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle HandleCalculus.Cerf
open HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {E : Ends 4 M} {G G' : M → ℝ} {j : ℕ} {a c : ℝ}
  {ψ : OpenPartialHomeomorph M (Space 3)} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {N : Node M}

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The balls of the chart of a birth are compact. -/
theorem isCompact_birthCore (hb : IsBirth G G' j a c ψ) {r : ℝ}
    (hr : r ≤ 128) : IsCompact (ψ.symm '' closedBall 0 r) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (ψ.continuousOn_symm.mono ((closedBall_subset_closedBall hr).trans hb.closedBall_subset))

/-- A path of Morse functions which differ from a tame Morse function on one compact set only is a
tame path. -/
theorem IsMorse.areMorseHomotopic_of_compact (hG : E.IsMorse G) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry H))
    (hm : ∀ t, IsMorseFunction (𝓡 4) (H t)) {K : Set M} (hK : IsCompact K)
    (heq : ∀ t, ∀ x ∉ K, H t x = G x) : E.AreMorseHomotopic (H 0) (H 1) := by
  have hc : E.IsTameFamily fun _ : ℝ => G :=
    ⟨hG.isMorse.1.comp contMDiff_snd, fun _ => hG.isTame,
      fun _ => tendsto_snd.eventually hG.isTame.pos⟩
  exact ⟨H, hc.congr hH hK heq, fun t _ => hm t, rfl, rfl⟩

variable [SigmaCompactSpace M]

/-- For a birth inserted in a tame Morse function, a function joined to the one with the birth by
a tame path of Morse functions has a standard field with a node one gets by moves. -/
theorem IsGradient.exists_move_step (hX : E.IsGradient G X) (hG : E.IsMorse G)
    (hb : IsBirth G G' j a c ψ) (hN : IsFieldNode X φ N) (hs : E.IsStdCut N.cut) :
    ∃ (G'' : M → ℝ) (Y : M → EuclideanSpace ℝ (Fin 4)) (φ' : ℝ → M → M) (N' : Node M),
      E.AreMorseHomotopic G' G'' ∧ E.IsGradient G'' Y ∧ IsFieldNode Y φ' N' ∧
      E.IsStdCut N'.cut ∧ Relation.EqvGen E.IsMove N N' := by
  have hφ := hN.isFlow
  have hGc : Continuous G := hG.isMorse.1.continuous
  have h0t : (0 : Space 3) ∈ ψ.target := hb.closedBall_subset (mem_closedBall_self (by norm_num))
  obtain ⟨x, ⟨hxs, hx1⟩, hxc, hxq⟩ := (hX.dense_setOf_crossed hG hN hs).inter_open_nonempty _
    (ψ.isOpen_inter_preimage isOpen_ball) ⟨ψ.symm 0, ψ.map_target h0t, by
      show ψ (ψ.symm 0) ∈ ball (0 : Space 3) 1
      rw [ψ.right_inv h0t]; exact mem_ball_self one_pos⟩
  obtain ⟨h₁, hh₁, hs₁, hz₁, hbd, hshift, hpl⟩ := hX.exists_cuts_through hG hN hs hxc
    (P := fun h => (j = 0 ∧ h x < 0) ∨ (j = 3 ∧ 0 < h x) ∨
      (j = 1 ∨ j = 2) ∧ h =ᶠ[𝓝 x] fun y => G y - G x) (by
    have := hb.le
    interval_cases j
    exacts [.inl fun h hh => .inl ⟨rfl, hh⟩, .inr (.inr fun h hh => .inr (.inr ⟨.inl rfl, hh⟩)),
      .inr (.inr fun h hh => .inr (.inr ⟨.inr rfl, hh⟩)),
      .inr (.inl fun h hh => .inr (.inl ⟨rfl, hh⟩))])
  have hN₁ := hX.recut hG hN hs hh₁ hs₁ hz₁
  have hmv₁ : Relation.EqvGen E.IsMove N (N.recut φ h₁) :=
    .rel _ _ (.inl (hX.isKeptMove_recut hG hN hs hh₁ hs₁ hz₁))
  obtain ⟨c₁, T, r, hgd, hxgd⟩ := exists_isGuard hN₁ hxq
  obtain ⟨ε, hε, hεk⟩ := Metric.eventually_nhds_iff.1
    ((eventually_isFlowCut_add_const_of_bound hN₁ hgd one_pos hbd).and
      (Metric.ball_mem_nhds (0 : ℝ) one_pos))
  set W : Set M := (guardSet φ c₁ T r)ᶜ ∩ {y | |G y - G x| < ε}
  have hW : W ∈ 𝓝 x := inter_mem
    (((hgd.isCompact_guardSet hφ).isClosed.isOpen_compl).mem_nhds hxgd)
    ((continuous_abs.comp (hGc.sub continuous_const)).continuousAt
      (eventually_lt_nhds (show |G x - G x| < ε by simpa)))
  suffices ∃ V ∈ 𝓝 x, ∀ (a' : ℝ) (ψ' : OpenPartialHomeomorph M (Space 3)) (G'' : M → ℝ),
      IsBirth G G'' j a' (G x) ψ' → IsMorseFunction (𝓡 4) G'' → ψ'.source ⊆ W ∩ V →
      ∃ Y φ' N', IsPseudoGradient G'' Y ∧ (∀ y ∉ ψ'.symm '' closedBall 0 120, Y y = X y) ∧
        IsFieldNode Y φ' N' ∧ E.IsStdCut N'.cut ∧
        Relation.EqvGen E.IsMove (N.recut φ h₁) N' by
    obtain ⟨V, hV, hmv⟩ := this
    obtain ⟨ψ', a', G'', hb', hsub, -, -, H, K, hH, hm, hK, heq, rfl, rfl⟩ :=
      hb.exists_shrink_family hG.isMorse hxs (mem_ball_zero_iff.1 hx1) (inter_mem hW hV)
    obtain ⟨Y, φ', N', hY, hout, hN', hcut', hmv'⟩ := hmv a' ψ' _ hb' (hm 1) hsub
    refine ⟨_, Y, φ', N', hG.areMorseHomotopic_of_compact hH hm hK heq, ⟨hY, ?_⟩, hN', hcut',
      .trans _ _ _ hmv₁ hmv'⟩
    filter_upwards [hX.std, (isCompact_birthCore hb' (r := 120) (by norm_num)).compl_mem_cocompact]
      with y h1 h2
    rw [hout y h2, h1]
  have hflow : ∀ {a' : ℝ} {ψ' : OpenPartialHomeomorph M (Space 3)} {G'' : M → ℝ},
      IsBirth G G'' j a' (G x) ψ' → ∀ Y : M → EuclideanSpace ℝ (Fin 4),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 4) M)) →
        (∀ y ∉ ψ'.symm '' closedBall 0 120, Y y = X y) → ∃ φ', IsFlowOf φ' Y :=
    fun hb' Y hY hout => IsStdField.exists_isFlowOf (E := E) (by
      filter_upwards [hX.std,
        (isCompact_birthCore hb' (r := 120) (by norm_num)).compl_mem_cocompact] with y h1 h2
      rw [hout y h2, h1]) hY
  have hc₁ := hh₁.contMDiff.continuous
  rcases hpl with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | ⟨hj, hev⟩
  · refine ⟨{y | h₁ y < 0}, hc₁.continuousAt (eventually_lt_nhds hlt),
      fun a' ψ' G'' hb' hG'' hsub => ?_⟩
    obtain ⟨Y, φ', N', hY, hout, -, hN', hcut', hmv⟩ := hgd.exists_move_of_side hN₁ hX.pseudo hb'
      hG.isMorse.1 hG''.1 (fun y hy => (hsub hy).1.1) (.inl ⟨rfl, fun y hy => (hsub hy).2⟩)
      (hflow hb')
    exact ⟨Y, φ', N', hY, hout, hN', hcut' ▸ hs₁, eqvGen_isMove_of_isKeptMove hmv⟩
  · refine ⟨{y | 0 < h₁ y}, hc₁.continuousAt (eventually_gt_nhds hlt),
      fun a' ψ' G'' hb' hG'' hsub => ?_⟩
    obtain ⟨Y, φ', N', hY, hout, -, hN', hcut', hmv⟩ := hgd.exists_move_of_side hN₁ hX.pseudo hb'
      hG.isMorse.1 hG''.1 (fun y hy => (hsub hy).1.1) (.inr ⟨rfl, fun y hy => (hsub hy).2⟩)
      (hflow hb')
    exact ⟨Y, φ', N', hY, hout, hN', hcut' ▸ hs₁, eqvGen_isMove_of_isKeptMove hmv⟩
  refine ⟨{y | h₁ y = G y - G x}, hev, fun a' ψ' G'' hb' hG'' hsub => ?_⟩
  have hoff : ∀ y ∈ ψ'.source, y ∉ guardSet φ c₁ T r := fun y hy => (hsub hy).1.1
  have hflat : ∀ y ∈ ψ'.source, h₁ y = a' * flat (morseSign j) (ψ' y) := fun y hy => by
    rw [show h₁ y = G y - G x from (hsub hy).2, hb'.eq_flat y hy]
    ring
  have htail : ∀ {A B N' : Node M},
      Relation.EqvGen (fun A B : Node M => A.IsMove B ∧ A.IsTubeIsotopy B) B N' → E.IsMove A B →
      Relation.EqvGen E.IsMove A N' := fun hiso hAB => .trans _ _ _ (.rel _ _ hAB)
    (hiso.mono fun _ _ h => .inl ⟨h.1.1, h.1.2.1, .inr (.inl h.2)⟩)
  rcases hj with rfl | rfl
  · obtain ⟨Y, φ', N', hY, hout, -, hN', hcut', A, B, hA, hA', hB, hbirth, hiso⟩ :=
      hgd.exists_move_oneTwo hN₁ hX.pseudo hb' hG.isMorse hG''.1 hoff hflat (hflow hb')
    refine ⟨Y, φ', N', hY, hout, hN', ?_,
      .trans _ _ _ (.rel _ _ (.inl ⟨hA.1, hA.2.1, .inr (.inl hA')⟩)) (htail hiso
        (.inr ⟨hB.1, hB.2.1, .inl ⟨⟨G, N.recut φ h₁, hG, ⟨X, φ, hX, hN₁, hs₁⟩, hA'.1.symm,
          hA'.2.1.symm⟩, hbirth⟩⟩))⟩
    have hcore := isCompact_birthCore hb' (r := 46) (by norm_num)
    refine hs₁.of_signs hcore fun y hy => ?_
    have : G'' y = G y := hb'.eq_of_notMem fun hmem => hy
      ⟨ψ' y, ball_subset_closedBall hmem.2, ψ'.left_inv hmem.1⟩
    simp [hcut', this, Node.recut]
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
  obtain ⟨⟨hh₂, hz₂, hbe, hab⟩, hk1⟩ := hεk hsmall
  have hs₂ : E.IsStdCut fun y => h₁ y + a' * 100000 := hshift _ (by simpa using hk1)
  have hN₂ := hX.recut hG hN₁ hs₁ hh₂ hs₂ hz₂
  have hg₂ := hgd.recut hφ (h := fun y => h₁ y + a' * 100000) hbe hab
  have hflat₂ : ∀ y ∈ ψ'.source,
      h₁ y + a' * 100000 = a' * (flat (morseSign 2) (ψ' y) + 100000) := fun y hy => by
    rw [hflat y hy]
    ring
  obtain ⟨Y, φ', N', hY, hout, -, hN', hcut', A, B, hA, hA', hB, hbirth, hiso⟩ :=
    hg₂.exists_move_twoThree hN₂ hX.pseudo hb' hG.isMorse.1 hG''.1 hoff hflat₂ (hflow hb')
  exact ⟨Y, φ', N', hY, hout, hN', hcut' ▸ hs₂,
    .trans _ _ _ (.rel _ _ (.inl (hX.isKeptMove_recut hG hN₁ hs₁ hh₂ hs₂ hz₂)))
      (.trans _ _ _ (.rel _ _ (.inl ⟨hA.1, hA.2.1, .inr (.inl hA')⟩))
        (htail hiso (.inr ⟨hB.1, hB.2.1, .inr hbirth⟩)))⟩

/-- **Each inserted birth is made by moves of nodes**: every node of the tame function without
the birth is joined by moves to a node of a function joined to the one with it by a tame path of
Morse functions. -/
theorem exists_move_step (hb : IsBirth G G' j a c ψ) (hG : E.IsMorse G) (hN : E.IsNodeOf G N) :
    ∃ (G'' : M → ℝ) (N' : Node M), E.AreMorseHomotopic G' G'' ∧ E.IsNodeOf G'' N' ∧
      Relation.EqvGen E.IsMove N N' := by
  obtain ⟨X, φ, hX, hN, hs⟩ := hN
  obtain ⟨G'', Y, φ', N', hom, hY, hN', hs', hmv⟩ := hX.exists_move_step hG hb hN hs
  exact ⟨G'', N', hom, ⟨Y, φ', hY, hN', hs'⟩, hmv⟩

end Ends

end HandleCalculus

end
