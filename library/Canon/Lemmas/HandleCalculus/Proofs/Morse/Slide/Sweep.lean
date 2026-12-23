/-
The sweep from one pseudo-gradient to another with common boxes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Main
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.GeneralPosition
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepCrossing
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepFamily

/-!
# The sweep

From the top to the bottom of the values of the boxes, tubes in a level are kept which are
isotopic there to the upper tubes of the second field and which, beside the lower tubes of the
first field, have the node of the first field up to moves.  Just above a centre isotopic tubes
differ by moves in the level, so the tubes may be taken near those of the second field and the
tube of this centre is added below.  At the bottom the node of the second field is reached.

## Main results

* `HandleCalculus.Cerf.IsSweepFamily.eqvGen_isKeptMove`: the nodes of the two fields are joined.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {g : M → ℝ} {a b v : ℝ}
  {X Y : M → EuclideanSpace ℝ (Fin 4)} {φ ψ : ℝ → M → M} {Φ : ℝ → ℝ → M → M} {m : ℕ}
  {c : Fin m → ℂ × ℂ → M}

namespace IsSweepFamily

variable (F : IsSweepFamily g a X Y φ ψ Φ c)

include F in
/-- The upper tubes of the second field above a centre avoid the disc of this centre. -/
theorem isTubeSystem_upperSides_sdiff {k n : ℕ} {i : Fin m} (L : IsSweepLevel g a c v k)
    (e : k + n = m) :
    IsTubeSystem ({y | g y - v = 0} \ axisDisc (c i)) (upperSides ψ (fun y => g y - v) c e) := by
  have h := F.isTubeSystem_upperSides L e
  refine { h with mem := fun j p => ⟨(h.mem j p).1, ?_⟩ }
  rintro ⟨y, hy, hyx⟩
  refine F.right.not_tendsto_atBot_centre (h.mem j p).2 i ?_
  rw [← hyx]
  exact (F.right.isFlowBox i).tendsto_snd (mem_ball_zero_iff.1 hy)

include F in
/-- The states of the sweep, from the top down. -/
theorem exists_state (hb : ∀ i, g (c i 0) < b)
    (hcentre : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ∈ Ioo a b → ∃ j, c j 0 = p) :
    ∀ (n k : ℕ) (e : k + n = m), ∃ v, IsSweepLevel g a c v k ∧ ∃ T : Fin n → ℝ × ℂ → M,
      IsTubeSystem ({y | g y - v = 0} ∩ IsFlowCut.crossed φ fun y => g y - a) T ∧
      AreIsotopicTubes {y | g y - v = 0} T (upperSides ψ (fun y => g y - v) c e) ∧
      IsStateNode (⟨fun y => g y - a, m, lowerSides φ (fun y => g y - a) c le_rfl⟩ : Node M)
        φ (fun y => g y - a) c (show k ≤ m from e ▸ Nat.le_add_right k n) T := by
  have D := F.left
  choose lo hi hlo hhi hlo' hhi' using D.exists_levels hb hcentre
  intro n
  induction n with
  | zero =>
    intro k e
    obtain rfl : k = m := id e
    obtain ⟨v, L⟩ : ∃ v, IsSweepLevel g a c v k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact ⟨a, h.symm ▸ D.isSweepLevel_bot⟩
      · refine ⟨hi ⟨k - 1, by omega⟩, ?_⟩
        have := hhi ⟨k - 1, by omega⟩
        rwa [show k - 1 + 1 = k by omega] at this
    refine ⟨v, L, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩, ?_, ?_⟩
    · rw [show (Fin.elim0 : Fin 0 → ℝ × ℂ → M) = upperSides ψ (fun y => g y - v) c e from
        funext fun i => i.elim0]
      exact .refl ((F.isTubeSystem_upperSides L e).mono inter_subset_left)
    · have he : (⟨fun y => g y - a, k + 0, shrinkTubes (fun _ => 1)
          (stateTubes φ (fun y => g y - a) c le_rfl Fin.elim0)⟩ : Node M) =
          ⟨fun y => g y - a, k, lowerSides φ (fun y => g y - a) c le_rfl⟩ := by
        refine congrArg (Node.mk _ k) (funext (Fin.addCases (fun j => funext fun p => ?_)
          fun i => i.elim0))
        simp only [shrinkTubes, shrinkDisc_one, stateTubes, Fin.append_left]
        rfl
      refine ⟨fun _ => 1, fun _ => ⟨one_pos, le_rfl⟩, ?_, ?_⟩ <;> rw [he]
      · exact ⟨(D.isFlowCut D.regular).contMDiff, D.mfderiv_ne_zero D.regular,
          D.isTubeSystem_lowerSides le_rfl⟩
      · exact .refl _
  | succ n ih =>
    intro k e
    have e' : k + 1 + n = m := by omega
    have hk : k < m := by omega
    obtain ⟨v, L, T, hT, hiso, hs⟩ := ih (k + 1) e'
    set i₀ : Fin m := ⟨k, hk⟩
    set w := hi i₀
    have Lw : IsSweepLevel g a c w (k + 1) := hhi i₀
    have hh := D.isFlowCut D.regular
    -- to the level just above the centre
    set T₁ : Fin n → ℝ × ℂ → M := fun i p => crossPoint φ (fun y => g y - w) (T i p)
    have hT₁a : ∀ i p, T₁ i p ∈ IsFlowCut.crossed φ fun y => g y - a := fun i p =>
      (hh.crossTime_flow D.isFlow (hT.mem i p).2 _).1
    have hT₁ : IsTubeSystem ({y | g y - w = 0} ∩ IsFlowCut.crossed φ fun y => g y - a) T₁ :=
      { IsTubeSystem.crossPoint (D.isFlowCut Lw.regular) (D.isFlowCut L.regular) D.isFlow
          { hT with mem := fun i p => ⟨(hT.mem i p).1, L.mem_crossed_band Lw D.limits D.contMDiff
              D.pseudo D.isFlow (sub_eq_zero.1 (hT.mem i p).1)⟩ } with
        mem := fun i p => ⟨apply_crossPoint (L.mem_crossed_band Lw D.limits D.contMDiff D.pseudo
          D.isFlow (sub_eq_zero.1 (hT.mem i p).1)), hT₁a i p⟩ }
    have hiso₁ := F.band L Lw e' hiso
    have hs₁ : IsStateNode _ φ (fun y => g y - a) c _ T₁ :=
      hs.band hh D.isFlow fun i p => (hT.mem i p).2
    -- near the tubes of the second field
    have hset := D.setOf_sdiff_tubeCores Lw (Nat.succ_le_of_lt hk)
    have hset' := setOf_sub_eq_zero g w
    have hne : ∀ x, g x = w → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x ≠ 0 := fun x hx h0 =>
      Lw.regular x ⟨(D.contMDiff x).mdifferentiableAt (by simp), h0⟩ hx
    have hK : IsTubeSystem (g ⁻¹' {w})
        (lowerAxes φ (fun y => g y - w) c (Nat.succ_le_of_lt hk)) :=
      hset' ▸ D.isTubeSystem_lowerAxes Lw _
    obtain ⟨T₂, hiso₂, hT₂⟩ := exists_areIsotopicTubes_off D.contMDiff hne hK
      (fun x hx => hset' ▸ hx.1) (F.isTubeSystem_upperSides_sdiff (i := i₀) Lw e')
    have hT₂' : IsTubeSystem ({y | g y - w = 0} ∩ IsFlowCut.crossed φ fun y => g y - a) T₂ :=
      hset ▸ hT₂.mono fun x hx => ⟨hx.1.1, hx.2⟩
    have hmove : Relation.EqvGen (IsLevelMove {y | g y - w = 0}
        (lowerAxes φ (fun y => g y - w) c (Nat.succ_le_of_lt hk))) T₁ T₂ := by
      rw [hset']
      exact eqvGen_isLevelMove D.contMDiff hne hK
        (hset' ▸ hset.symm ▸ hT₁) (hset' ▸ hset.symm ▸ hT₂')
        (hset' ▸ hiso₁.trans (hiso₂.mono fun x hx => hx.1))
    have hs₂ := hs₁.levelMove D Lw hmove
    -- across the centre
    obtain ⟨ρ, hρ, hT₃, hiso₃⟩ := F.step hk Lw (hlo i₀) (hlo' i₀) (hhi' i₀) e e'
      (fun i p => (hT₂'.mem i p).2) hiso₂.symm
    exact ⟨lo i₀, hlo i₀, _, hT₃, hiso₃,
      hs₂.step D (hlo i₀) hρ (fun i p => (hT₂'.mem i p).2) hT₃⟩

include F in
/-- **The sweep**: the nodes of the two fields on the lowest level are joined. -/
theorem eqvGen_isKeptMove (hb : ∀ i, g (c i 0) < b)
    (hcentre : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ∈ Ioo a b → ∃ j, c j 0 = p) :
    Relation.EqvGen Node.IsKeptMove
      (⟨fun y => g y - a, m, fun j => sideTube φ (fun y => g y - a) (c j)⟩ : Node M)
      ⟨fun y => g y - a, m, fun j => sideTube ψ (fun y => g y - a) (c j)⟩ := by
  have D := F.left
  obtain ⟨v, L, T, hT, hiso, hs⟩ := F.exists_state hb hcentre m 0 (zero_add m)
  have hh := D.isFlowCut D.regular
  have La := D.isSweepLevel_bot
  set T₀ : Fin m → ℝ × ℂ → M := fun i p => crossPoint φ (fun y => g y - a) (T i p)
  have hiso₀ : AreIsotopicTubes {y | g y - a = 0} T₀
      (fun j => sideTube ψ (fun y => g y - a) (c j)) := by
    have h := F.band L La (zero_add m) hiso
    rwa [show upperSides ψ (fun y => g y - a) c (zero_add m) =
      fun j => sideTube ψ (fun y => g y - a) (c j) from funext fun j =>
        congrArg (fun i => sideTube ψ (fun y => g y - a) (c i)) (Fin.ext (by simp))] at h
  obtain ⟨H, -, hHt, hH0, -⟩ := id hiso₀
  obtain ⟨l, hl, hreg, hj⟩ := hs
  have e : (⟨fun y => g y - a, 0 + m,
      shrinkTubes l (stateTubes φ (fun y => g y - a) c (Nat.zero_le m) T)⟩ : Node M) =
      ⟨fun y => g y - a, m, shrinkTubes (fun i => l (i.natAdd 0)) T₀⟩ := by
    rw [← Node.mk_comp_cast (fun y => g y - a) (zero_add m)]
    refine congrArg (Node.mk _ _) (funext (Fin.addCases (fun j => j.elim0) fun i => ?_))
    funext p
    rw [show Fin.cast (zero_add m) (Fin.natAdd 0 i) = i from Fin.ext (by simp)]
    simp only [shrinkTubes, stateTubes, Fin.append_right, T₀]
  rw [e] at hj
  have hT₀' : IsTubeSystem {y | g y - a = 0} T₀ := hH0 ▸ hHt 0
  exact hj.trans _ _ _ (eqvGen_isKeptMove_of_areIsotopicTubes hh.contMDiff
    (D.mfderiv_ne_zero D.regular)
    ((hT₀'.areIsotopicTubes_shrinkTubes fun i => hl _).symm.trans hiso₀))

end IsSweepFamily

end HandleCalculus.Cerf

end
