/-
The nodes of the states of a sweep.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.ShrinkTubes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepLevels
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Radial

/-!
# States of a sweep and their nodes

A state of a sweep is a level with the first `k` centres below it and tubes in it which come from
the lowest level.  Its node has the sides of the first `k` boxes and these tubes followed down as
tubes, narrowed enough.  An isotopy of the tubes, the passage to a level with the same centres
below, and the passage across a centre keep this node up to moves.

## Main definitions

* `HandleCalculus.Cerf.lowerSides`, `stateTubes`;
* `HandleCalculus.Cerf.IsStateNode N φ h c T`: the node of the state is joined to `N`.

## Main results

* `HandleCalculus.Cerf.IsSweepData.exists_isRegular_state`;
* `HandleCalculus.Cerf.IsStateNode.joined`, `isotopy`, `band`, `step`.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} {φ : ℝ → M → M} {h : M → ℝ} {m k n : ℕ} {c : Fin m → ℂ × ℂ → M}

/-- The tubes of the first `k` boxes in the level of a cut. -/
def lowerSides (φ : ℝ → M → M) (h : M → ℝ) (c : Fin m → ℂ × ℂ → M) (hk : k ≤ m) :
    Fin k → ℝ × ℂ → M :=
  fun j => sideTube φ h (c (Fin.castLE hk j))

/-- The tubes of the first `k` boxes and given tubes followed to the level of a cut. -/
def stateTubes (φ : ℝ → M → M) (h : M → ℝ) (c : Fin m → ℂ × ℂ → M) (hk : k ≤ m)
    (T : Fin n → ℝ × ℂ → M) : Fin (k + n) → ℝ × ℂ → M :=
  Fin.append (lowerSides φ h c hk) fun i p => crossPoint φ h (T i p)

/-- Narrowed state tubes are narrowed lower tubes and the narrowed tubes followed down. -/
theorem shrinkTubes_stateTubes (l : Fin k → ℝ) (l' : Fin n → ℝ) (hk : k ≤ m)
    (T : Fin n → ℝ × ℂ → M) :
    shrinkTubes (Fin.append l l') (stateTubes φ h c hk T) =
      Fin.append (shrinkTubes l (lowerSides φ h c hk))
        (fun i p => crossPoint φ h (shrinkTubes l' T i p)) := by
  refine funext (Fin.addCases (fun i => ?_) fun i => ?_) <;> funext p <;>
    simp [shrinkTubes, stateTubes]

/-- A narrow enough tube does not see the squeeze. -/
theorem shrinkTubes_squeeze {l : Fin n → ℝ} (hl : ∀ i, l i ∈ Ioc (0 : ℝ) (1 / 2))
    (T : Fin n → ℝ × ℂ → M) :
    shrinkTubes l (fun i p => T i (p.1, squeeze p.2)) = shrinkTubes l T :=
  funext fun i => funext fun p => congrArg (fun w => T i (p.1, w)) (squeeze_of_norm_le
    ((norm_shrinkDisc_le (hl i).1 (hl i).2 p.2).trans (by linarith [(hl i).2])))

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {g : M → ℝ} {a v v' : ℝ}
  {N : Node M} {T T' : Fin n → ℝ × ℂ → M}

/-- The node of the state, narrowed, is joined to `N`. -/
def IsStateNode (N : Node M) (φ : ℝ → M → M) (h : M → ℝ) (c : Fin m → ℂ × ℂ → M) (hk : k ≤ m)
    (T : Fin n → ℝ × ℂ → M) : Prop :=
  ∃ l, (∀ i, l i ∈ Ioc (0 : ℝ) 1) ∧
    Node.IsRegular (⟨h, k + n, shrinkTubes l (stateTubes φ h c hk T)⟩ : Node M) ∧
    Relation.EqvGen Node.IsKeptMove N ⟨h, k + n, shrinkTubes l (stateTubes φ h c hk T)⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Every regular narrowing of the node of the state is joined to `N`. -/
theorem IsStateNode.joined {hk : k ≤ m} (hs : IsStateNode N φ h c hk T) {l : Fin (k + n) → ℝ}
    (hl : ∀ i, l i ∈ Ioc (0 : ℝ) 1)
    (hreg : Node.IsRegular (⟨h, k + n, shrinkTubes l (stateTubes φ h c hk T)⟩ : Node M)) :
    Relation.EqvGen Node.IsKeptMove N ⟨h, k + n, shrinkTubes l (stateTubes φ h c hk T)⟩ :=
  let ⟨_, hl', hreg', hj⟩ := hs
  hj.trans _ _ _ (eqvGen_isKeptMove_shrinkTubes hl' hl hreg' hreg)

variable [T2Space M]

namespace IsSweepData

variable (D : IsSweepData g a X φ c)

omit [T2Space M] in
include D in
/-- The lowest level is a level with no centre below. -/
theorem isSweepLevel_bot : IsSweepLevel g a c a 0 where
  le := le_rfl
  regular := D.regular
  lt_iff j := iff_of_false (D.lt j).not_gt (Nat.not_lt_zero _)
  centre _ _ h := absurd (h.1.trans h.2) (lt_irrefl a)

omit [T2Space M] in
include D in
/-- The zero level of a regular cut. -/
theorem mfderiv_ne_zero (hv : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ v) :
    ∀ x, g x - v = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y => g y - v) x ≠ 0 := fun x hx h0 => by
  have := (D.isFlowCut hv).pos x hx
  simp only [differential, h0] at this
  exact lt_irrefl (0 : ℝ) this

include D in
/-- The lower tubes in the lowest level. -/
theorem isTubeSystem_lowerSides (hk : k ≤ m) :
    IsTubeSystem {y | g y - a = 0} (lowerSides φ (fun y => g y - a) c hk) :=
  D.isTubeSystem_sideTube D.isSweepLevel_bot (Fin.castLE_injective hk) fun _ => Nat.zero_le _

omit [T2Space M] in
include D in
/-- The cores of the lower tubes do not reach the level. -/
theorem lowerSides_core_notMem (L : IsSweepLevel g a c v k) (hk : k ≤ m) (j : Fin k) (s : ℝ) :
    lowerSides φ (fun y => g y - a) c hk j (s, 0) ∉ IsFlowCut.crossed φ fun y => g y - v := by
  intro h
  refine lt_asymm ((D.limits_of_crossed L.regular h).2 _ (D.critical (Fin.castLE hk j)) ?_)
    ((L.lt_iff _).2 j.2)
  rw [lowerSides, sideTube, crossPoint, (tendsto_flow_iff D.isFlow _).1, boxSide, squash_zero]
  exact (D.isFlowBox _).tendsto_fst ((Circle.norm_coe _).trans_lt one_lt_two)

include D in
/-- Bounded tubes followed down are disjoint from narrow enough lower tubes. -/
theorem exists_isRegular_squeezed (L : IsSweepLevel g a c v k) (hk : k ≤ m)
    (hT : IsTubeSystem ({y | g y - v = 0} ∩ IsFlowCut.crossed φ fun y => g y - a) T) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ l : Fin k → ℝ, (∀ j, l j ∈ Ioc 0 δ) →
      Node.IsRegular (⟨fun y => g y - a, k + n,
        Fin.append (shrinkTubes l (lowerSides φ (fun y => g y - a) c hk))
          (fun i p => crossPoint φ (fun y => g y - a) (T i (p.1, squeeze p.2)))⟩ : Node M) := by
  have hh := D.isFlowCut D.regular
  have hk' := D.isFlowCut L.regular
  have hdown := hT.crossPoint hh hk' D.isFlow
  set F : Fin n × ℝ × ℂ → M := fun q => crossPoint φ (fun y => g y - a) (T q.1 q.2)
  have hF : Continuous F :=
    continuous_prod_of_discrete_left.2 fun i => (hdown.contMDiff i).continuous
  set B := F '' (univ ×ˢ Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 2)
  have hB : IsClosed B := ((isCompact_univ.prod (isCompact_Icc.prod
    (isCompact_closedBall _ _))).image hF).isClosed
  have hlow := D.isTubeSystem_lowerSides hk
  obtain ⟨δ, hδ, hδ2, hav⟩ := hlow.exists_shrink_notMem hB fun j s => by
    rintro ⟨⟨i, p⟩, -, e⟩
    refine D.lowerSides_core_notMem L hk j s ?_
    rw [← e]
    exact (crossPoint_crossPoint hk' D.isFlow (hT.mem i p).1).1
  refine ⟨δ, hδ, hδ2, fun l hl => ⟨hh.contMDiff, D.mfderiv_ne_zero D.regular, ?_⟩⟩
  refine IsTubeSystem.append (hlow.shrinkTubes fun j =>
    ⟨(hl j).1, (hl j).2.trans (hδ2.trans (by norm_num))⟩) (hdown.comp_normal
      (contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contDiff_id))
      (injective_squeezeMix (c := 0) (d := 1) le_rfl zero_le_one (by norm_num))
      (injective_fderiv_squeezeMix (c := 0) (d := 1) le_rfl zero_le_one (by norm_num)))
    fun j i p q e => ?_
  obtain ⟨s, hs, es⟩ := hdown.exists_mem_Icc i q.1 (squeeze q.2)
  exact hav (l j) (hl j).1 (hl j).2 j p ⟨(i, s, squeeze q.2), ⟨mem_univ _, hs,
    mem_closedBall_zero_iff.2 (norm_squeeze_lt q.2).le⟩, (e.trans es).symm⟩

include D in
/-- Narrow enough, the node of a state is regular. -/
theorem exists_isRegular_state (L : IsSweepLevel g a c v k) (hk : k ≤ m)
    (hT : IsTubeSystem ({y | g y - v = 0} ∩ IsFlowCut.crossed φ fun y => g y - a) T) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ l : Fin (k + n) → ℝ, (∀ i, l i ∈ Ioc 0 δ) →
      Node.IsRegular (⟨fun y => g y - a, k + n,
        shrinkTubes l (stateTubes φ (fun y => g y - a) c hk T)⟩ : Node M) := by
  obtain ⟨δ, hδ, hδ2, hreg⟩ := D.exists_isRegular_squeezed L hk hT
  refine ⟨δ, hδ, hδ2, fun l hl => ?_⟩
  set l₁ : Fin k → ℝ := fun j => l (j.castAdd n)
  set l₂ : Fin n → ℝ := fun i => l (i.natAdd k)
  have el : l = Fin.append l₁ l₂ := (Fin.append_castAdd_natAdd (f := l)).symm
  have h1 : ∀ j, l₁ j ∈ Ioc (0 : ℝ) δ := fun j => hl _
  have h2 : ∀ i, l₂ i ∈ Ioc (0 : ℝ) (1 / 2) := fun i => ⟨(hl _).1, (hl _).2.trans hδ2⟩
  have hR := hreg l₁ h1
  refine ⟨hR.contMDiff_cut, hR.mfderiv_ne_zero, ?_⟩
  have hu : ∀ i, Fin.append (fun _ : Fin k => (1 : ℝ)) l₂ i ∈ Ioc (0 : ℝ) 1 :=
    Fin.addCases (fun j => by simp) fun i => by
      simpa using ⟨(h2 i).1, (h2 i).2.trans (by norm_num)⟩
  have e : shrinkTubes l (stateTubes φ (fun y => g y - a) c hk T) =
      shrinkTubes (Fin.append (fun _ : Fin k => (1 : ℝ)) l₂)
        (Fin.append (shrinkTubes l₁ (lowerSides φ (fun y => g y - a) c hk))
          (fun i p => crossPoint φ (fun y => g y - a) (T i (p.1, squeeze p.2)))) := by
    rw [el, shrinkTubes_stateTubes, ← shrinkTubes_squeeze h2 T]
    refine funext (Fin.addCases (fun j => ?_) fun i => ?_) <;> funext p <;>
      simp only [shrinkTubes, Fin.append_left, Fin.append_right, shrinkDisc_one]
  show IsTubeSystem _ (shrinkTubes l (stateTubes φ (fun y => g y - a) c hk T))
  rw [e]
  exact hR.isTubeSystem.shrinkTubes hu

end IsSweepData

variable {hk : k ≤ m}

/-- An isotopy of the tubes in the part coming from the lowest level keeps the node. -/
theorem IsStateNode.isotopy (hs : IsStateNode N φ (fun y => g y - a) c hk T)
    (D : IsSweepData g a X φ c) (L : IsSweepLevel g a c v k)
    (hiso : AreIsotopicTubes ({y | g y - v = 0} ∩ IsFlowCut.crossed φ fun y => g y - a) T T') :
    IsStateNode N φ (fun y => g y - a) c hk T' := by
  obtain ⟨H, hH, hHt, rfl, rfl⟩ := hiso
  obtain ⟨δ₀, hδ₀, hδ₀2, hr₀⟩ := D.exists_isRegular_state L hk (hHt 0)
  obtain ⟨δ₁, hδ₁, -, hr₁⟩ := D.exists_isRegular_state L hk (hHt 1)
  set δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (hδ₀2.trans (by norm_num))
  set l : Fin (k + n) → ℝ := Fin.append (fun _ => δ) fun _ => δ
  have hlδ : ∀ i, l i = δ := Fin.addCases (by simp [l]) (by simp [l])
  have hl : ∀ i, l i ∈ Ioc (0 : ℝ) 1 := fun i => by rw [hlδ]; exact ⟨hδ, hδ1⟩
  have hreg₀ := hr₀ l fun i => by rw [hlδ]; exact ⟨hδ, min_le_left _ _⟩
  have hreg₁ := hr₁ l fun i => by rw [hlδ]; exact ⟨hδ, min_le_right _ _⟩
  refine ⟨l, hl, hreg₁, (hs.joined hl hreg₀).trans _ _ _ ?_⟩
  rw [shrinkTubes_stateTubes] at hreg₀ hreg₁ ⊢
  rw [shrinkTubes_stateTubes]
  refine eqvGen_isKeptMove_extend_crossPoint (N := ⟨fun y => g y - a, k,
    shrinkTubes (fun _ => δ) (lowerSides φ (fun y => g y - a) c hk)⟩) (D.isFlowCut D.regular)
    (D.isFlowCut L.regular) D.isFlow rfl
    (fun j s => by simpa [shrinkTubes, shrinkDisc] using D.lowerSides_core_notMem L hk j s)
    ⟨fun u => shrinkTubes (fun _ => δ) (H u), fun i => ?_,
      fun u => (hHt u).shrinkTubes fun _ => ⟨hδ, hδ1⟩, rfl, rfl⟩ hreg₀ hreg₁
  exact (hH i).comp (contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
    ((contDiff_shrinkDisc hδ.le hδ1).contMDiff.comp (contMDiff_snd.comp contMDiff_snd))))

omit [T2Space M] in
/-- Following the tubes to another level keeps the node. -/
theorem IsStateNode.band (hs : IsStateNode N φ h c hk T) (hh : IsFlowCut X h)
    {h' : M → ℝ} (hφ : IsFlowOf φ X) (hT : ∀ i p, T i p ∈ IsFlowCut.crossed φ h) :
    IsStateNode N φ h c hk fun i p => crossPoint φ h' (T i p) := by
  have e : stateTubes φ h c hk (fun i p => crossPoint φ h' (T i p)) = stateTubes φ h c hk T := by
    refine congrArg (Fin.append _) (funext fun i => funext fun p => ?_)
    exact crossPoint_flow hh hφ (hT i p) _
  obtain ⟨l, hl, hreg, hj⟩ := hs
  exact ⟨l, hl, e.symm ▸ hreg, e.symm ▸ hj⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] in
/-- The last of the lower tubes split off. -/
theorem lowerSides_succ (hk : k + 1 ≤ m) : lowerSides φ h c hk =
    Fin.snoc (lowerSides φ h c ((Nat.le_succ k).trans hk)) (sideTube φ h (c ⟨k, hk⟩)) :=
  funext (Fin.lastCases (by rw [Fin.snoc_last]; rfl) fun j => by rw [Fin.snoc_castSucc]; rfl)

/-- The passage down across a centre keeps the node: its box gives one more tube in the level
below, and everything is narrowed. -/
theorem IsStateNode.step {hk : k + 1 ≤ m} (hs : IsStateNode N φ (fun y => g y - a) c hk T)
    (D : IsSweepData g a X φ c) (L : IsSweepLevel g a c v' k) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hT : ∀ i p, T i p ∈ IsFlowCut.crossed φ fun y => g y - a)
    (hT' : IsTubeSystem ({y | g y - v' = 0} ∩ IsFlowCut.crossed φ fun y => g y - a)
      (shrinkTubes (fun _ => ρ) (Fin.cons (sideTube φ (fun y => g y - v') (c ⟨k, hk⟩))
        fun i p => crossPoint φ (fun y => g y - v') (T i p)))) :
    IsStateNode N φ (fun y => g y - a) c ((Nat.le_succ k).trans hk)
      (shrinkTubes (fun _ => ρ) (Fin.cons (sideTube φ (fun y => g y - v') (c ⟨k, hk⟩))
        fun i p => crossPoint φ (fun y => g y - v') (T i p))) := by
  set h := fun y => g y - a
  set T' := shrinkTubes (fun _ => ρ) (Fin.cons (sideTube φ (fun y => g y - v') (c ⟨k, hk⟩))
    fun i p => crossPoint φ (fun y => g y - v') (T i p))
  obtain ⟨δ, hδ, hδ2, hreg⟩ := D.exists_isRegular_state L ((Nat.le_succ k).trans hk) hT'
  set r : Fin (k + 1 + n) → ℝ := Fin.append (Fin.snoc (fun _ => 1) ρ) fun _ => ρ
  have hr : ∀ i, r i ∈ Ioc (0 : ℝ) 1 :=
    Fin.addCases (fun j => by
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [r, hρ.1, hρ.2]) fun i => by
        simp [r, hρ.1, hρ.2]
  have hh := D.isFlowCut D.regular
  have key : shrinkTubes r (stateTubes φ h c hk T) =
      fun i => stateTubes φ h c ((Nat.le_succ k).trans hk) T'
        (Fin.cast (Nat.succ_add_eq_add_succ k n) i) := by
    have e : stateTubes φ h c ((Nat.le_succ k).trans hk) T' =
        Fin.append (lowerSides φ h c ((Nat.le_succ k).trans hk))
          (Fin.cons (fun p => sideTube φ h (c ⟨k, hk⟩) (p.1, shrinkDisc ρ p.2))
            fun i p => crossPoint φ h (T i (p.1, shrinkDisc ρ p.2))) := by
      refine congrArg (Fin.append _) (funext (Fin.cases ?_ fun i => ?_)) <;> funext p <;>
        simp only [T', shrinkTubes, Fin.cons_zero, Fin.cons_succ]
      · exact crossPoint_flow hh D.isFlow ((D.side _).boxSide_mem _) _
      · exact crossPoint_flow hh D.isFlow (hT i _) _
    rw [e, stateTubes, lowerSides_succ hk]
    refine Eq.trans ?_ (Fin.append_left_snoc _ _ _)
    refine funext (Fin.addCases (fun j => ?_) fun i => ?_)
    · induction j using Fin.lastCases <;> funext p <;> simp [shrinkTubes, r, shrinkDisc_one]
    · funext p
      simp [shrinkTubes, r]
  obtain ⟨l, hl, hlreg⟩ : ∃ l : Fin (k + (n + 1)) → ℝ, (∀ i, l i ∈ Ioc (0 : ℝ) 1) ∧
      Node.IsRegular (⟨h, k + (n + 1),
        shrinkTubes l (stateTubes φ h c ((Nat.le_succ k).trans hk) T')⟩ : Node M) :=
    ⟨fun _ => δ, fun _ => ⟨hδ, hδ2.trans (by norm_num)⟩, hreg _ fun _ => ⟨hδ, le_rfl⟩⟩
  refine ⟨l, hl, hlreg, ?_⟩
  set l' : Fin (k + 1 + n) → ℝ := fun i => l (Fin.cast (Nat.succ_add_eq_add_succ k n) i)
  have e : (⟨h, k + 1 + n, shrinkTubes (fun i => r i * l' i) (stateTubes φ h c hk T)⟩ : Node M) =
      ⟨h, k + (n + 1), shrinkTubes l (stateTubes φ h c ((Nat.le_succ k).trans hk) T')⟩ := by
    rw [← shrinkTubes_shrinkTubes hr (fun i => hl _), key]
    exact Node.mk_comp_cast h (Nat.succ_add_eq_add_succ k n)
      (shrinkTubes l (stateTubes φ h c ((Nat.le_succ k).trans hk) T'))
  rw [← e] at hlreg ⊢
  exact hs.joined (fun i => ⟨mul_pos (hr i).1 (hl _).1,
    mul_le_one₀ (hr i).2 (hl _).1.le (hl _).2⟩) hlreg

end HandleCalculus.Cerf

end
