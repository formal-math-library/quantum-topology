/-
The segment between two pseudo-gradients with common boxes, level by level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepBoxes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepStates

/-!
# Isotopies carried along the segment of two fields

Let two pseudo-gradients with common boxes be joined by their segment.  An isotopy in a level is
carried by the members of the segment to an isotopy in a level with the same centres below.
Across one centre it is carried as soon as it avoids the disc of this centre in the box, and a
narrow tube of the box, the same for all members, may then be added.

## Main definitions

* `HandleCalculus.Cerf.IsSweepFamily`: the segment of two fields with common boxes;
* `HandleCalculus.Cerf.upperSides`: the tubes of the boxes above a level;
* `HandleCalculus.Cerf.axisDisc`: the disc of a box which comes from its centre.

## Main results

* `HandleCalculus.Cerf.isSweepFamily_of_flows`;
* `HandleCalculus.Cerf.IsSweepFamily.band`, `step`: isotopies carried down.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle HandleCalculus.GeneralPosition
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} {m k n : ℕ}

/-- The tubes of the boxes above the first `k` in the level of a cut. -/
def upperSides (φ : ℝ → M → M) (h : M → ℝ) (c : Fin m → ℂ × ℂ → M) (e : k + n = m) :
    Fin n → ℝ × ℂ → M :=
  fun j => sideTube φ h (c (Fin.cast e (j.natAdd k)))

/-- The disc of the second axis of a box: the points near the centre which come from it. -/
def axisDisc (d : ℂ × ℂ → M) : Set M := (fun y : ℂ => d (0, y)) '' ball 0 2

/-- The upper tubes above a centre and the tube of this centre are those above the one below. -/
theorem upperSides_succ (φ : ℝ → M → M) (h : M → ℝ) (c : Fin m → ℂ × ℂ → M)
    (e : k + (n + 1) = m) (e' : k + 1 + n = m) :
    upperSides φ h c e =
      Fin.cons (sideTube φ h (c ⟨k, by omega⟩)) (upperSides φ h c e') := by
  refine funext (Fin.cases ?_ fun j => ?_)
  · rw [Fin.cons_zero]
    exact congrArg (fun i => sideTube φ h (c i)) (Fin.ext (by simp))
  · rw [Fin.cons_succ]
    exact congrArg (fun i => sideTube φ h (c i)) (Fin.ext (by simp; omega))

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X Y : M → EuclideanSpace ℝ (Fin 4)} {φ ψ : ℝ → M → M}
  {Φ : ℝ → ℝ → M → M} {g : M → ℝ} {a v v' : ℝ} {c : Fin m → ℂ × ℂ → M}
  {S : Set M} {T : Fin n → ℝ × ℂ → M} {A : ℝ × ℂ → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- A tube disjoint from tubes is added in front. -/
theorem IsTubeSystem.cons (hA : IsTubeSystem S fun _ : Fin 1 => A) (hT : IsTubeSystem S T)
    (hd : ∀ j p q, A p ≠ T j q) : IsTubeSystem S (Fin.cons A T) where
  contMDiff := Fin.cases (hA.contMDiff 0) hT.contMDiff
  periodic := Fin.cases (hA.periodic 0) hT.periodic
  mfderiv_injective := Fin.cases (hA.mfderiv_injective 0) hT.mfderiv_injective
  mem := Fin.cases (hA.mem 0) hT.mem
  injective i j s t w w' e := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact ⟨rfl, (hA.injective 0 0 s t w w' e).2⟩
      | succ j => exact absurd e (hd j _ _)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd e.symm (hd i _ _)
      | succ j =>
        obtain ⟨h, h'⟩ := hT.injective i j s t w w' e
        exact ⟨congrArg Fin.succ h, h'⟩

/-- The segment of two fields with common boxes, and its flows. -/
structure IsSweepFamily (g : M → ℝ) (a : ℝ) (X Y : M → EuclideanSpace ℝ (Fin 4))
    (φ ψ : ℝ → M → M) (Φ : ℝ → ℝ → M → M) (c : Fin m → ℂ × ℂ → M) : Prop where
  /-- The first field has the boxes. -/
  left : IsSweepData g a X φ c
  /-- The second field has the boxes. -/
  right : IsSweepData g a Y ψ c
  /-- The flows of the segment. -/
  isFlow : ∀ u, IsFlowOf (Φ u) (segmentField X Y u)
  /-- The flows depend smoothly on all variables. -/
  smooth : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 4))) (𝓡 4) ∞
    fun q : ℝ × ℝ × M => Φ q.1 q.2.1 q.2.2
  /-- The segment starts at the first flow. -/
  zero : Φ 0 = φ
  /-- It ends at the second flow. -/
  one : Φ 1 = ψ
  /-- The orbits of all members leave every strip or end at critical points. -/
  limits : ∀ u, HasOrbitLimits g (Φ u)
  /-- The boxes are boxes of all members. -/
  isFlowBox : ∀ u i, IsFlowBox (Φ u) (c i)

variable [T2Space M]

omit [T2Space M] in
/-- An orbit out of the centre meets a level just above in the disc of the axis. -/
theorem mem_axisDisc {d : ℂ × ℂ → M} {h : M → ℝ} (hh : IsFlowCut X h) (hφ : IsFlowOf φ X)
    (hd : IsFlowBox φ d) (h0 : h (d 0) < 0) (h1 : ∀ e : ℂ, ‖e‖ = 1 → 0 ≤ h (d (0, e)))
    (hfix : ∀ t, φ t (d 0) = d 0) {x : M} (hx : h x = 0)
    (hlim : Tendsto (fun t => φ t x) atBot (𝓝 (d 0))) : x ∈ axisDisc d := by
  obtain ⟨t, e, he, ht⟩ := exists_flow_eq_axis hd hφ hfix
    (fun e => h0.ne (e ▸ hx)) hlim
  obtain ⟨s, hs, hs0⟩ := exists_boxFlow_axis_eq_zero hd hh.contMDiff.continuous h0 he (h1 e he)
  have h2 := (crossPoint_eq_of_box hh hφ hd (q := ((0 : ℂ), e))
    ⟨by simp, he.trans_lt one_lt_two⟩ hs hs0).2
  have h3 := (crossPoint_eq_of_flow_eq hh hφ (x := φ t x) (t := -t) (hφ.neg_apply t x) hx).2
  refine ⟨Real.exp s • e, mem_ball_zero_iff.2 hs.2, ?_⟩
  rw [← h3, ht, h2]
  simp [boxFlow_apply]

/-- Two fields which agree on common boxes have such a segment, if its flows are given. -/
theorem isSweepFamily_of_flows (hX : IsSweepData g a X φ c) (hY : IsSweepData g a Y ψ c)
    (heq : ∀ i, EqOn Y X (c i '' boxDomain)) (hΦ : ∀ u, IsFlowOf (Φ u) (segmentField X Y u))
    (hΦs : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 4))) (𝓡 4) ∞
      fun q : ℝ × ℝ × M => Φ q.1 q.2.1 q.2.2)
    (hlim : ∀ u, HasOrbitLimits g (Φ u)) : IsSweepFamily g a X Y φ ψ Φ c := by
  have hXs := hX.pseudo.contMDiff_field
  have hYs := hY.pseudo.contMDiff_field
  have hW := isSmoothFieldFamily_segmentField hXs hYs
  refine ⟨hX, hY, hΦ, hΦs, ?_, ?_, hlim, fun u i => ?_⟩
  · exact funext fun t => funext fun x =>
      (flow_eq_of_segment (hΦ 0) hX.isFlow hXs fun s _ => by rw [segmentField_zero]).symm
  · exact funext fun t => funext fun x =>
      (flow_eq_of_segment (hΦ 1) hY.isFlow hYs fun s _ => by rw [segmentField_one]).symm
  · exact isFlowBox_of_eqOn (hX.isFlowBox i) hX.isFlow (hΦ u) (hW.contMDiff_field u)
      fun x hx => segmentField_of_eq (heq i hx).symm u

namespace IsSweepFamily

variable (F : IsSweepFamily g a X Y φ ψ Φ c)

omit [T2Space M] in
include F in
/-- The members are pseudo-gradients. -/
theorem pseudo (u : ℝ) : IsPseudoGradient g (segmentField X Y u) :=
  isPseudoGradient_segmentField F.left.pseudo F.right.pseudo u

omit [T2Space M] in
include F in
/-- A regular level is a cut of all members. -/
theorem isFlowCut (hv : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ v) (u : ℝ) :
    IsFlowCut (segmentField X Y u) fun y => g y - v :=
  isFlowCut_sub_const F.left.contMDiff (F.pseudo u) hv

omit [T2Space M] in
include F in
/-- A side of the second field is followed through the levels which it crosses. -/
theorem crossPoint_upperSides (e : k + n = m)
    (hv : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ v') {i : Fin n} {p : ℝ × ℂ}
    (h : upperSides ψ (fun y => g y - v) c e i p ∈ IsFlowCut.crossed ψ fun y => g y - v') :
    crossPoint ψ (fun y => g y - v') (upperSides ψ (fun y => g y - v) c e i p) =
      upperSides ψ (fun y => g y - v') c e i p := by
  set x := c (Fin.cast e (i.natAdd k)) (boxSide p) with hx
  set τ := IsFlowCut.crossTime ψ (fun y => g y - v) x
  have hh := isFlowCut_sub_const F.right.contMDiff F.right.pseudo hv
  change ψ (-τ) x ∈ IsFlowCut.crossed ψ fun y => g y - v' at h
  have hxm := (hh.crossTime_flow F.right.isFlow h τ).1
  rw [F.right.isFlow.apply_neg] at hxm
  exact crossPoint_flow hh F.right.isFlow hxm _

include F in
/-- The upper tubes of the second field are tubes in the part coming from the lowest level. -/
theorem isTubeSystem_upperSides (L : IsSweepLevel g a c v k) (e : k + n = m) :
    IsTubeSystem ({y | g y - v = 0} ∩ IsFlowCut.crossed ψ fun y => g y - a)
      (upperSides ψ (fun y => g y - v) c e) := by
  have h := F.right.isTubeSystem_sideTube L
    (σ := fun j : Fin n => Fin.cast e (j.natAdd k))
    (fun i j hij => by simpa [Fin.ext_iff] using hij) (fun j => by simp)
  exact { h with mem := fun i p => ⟨h.mem i p,
    ((F.right.isFlowCut F.right.regular).crossTime_flow F.right.isFlow
      ((F.right.side _).boxSide_mem p) _).1⟩ }

include F in
/-- An isotopy in a level is carried to a level with the same centres below. -/
theorem band (L : IsSweepLevel g a c v k) (L' : IsSweepLevel g a c v' k) (e : k + n = m)
    {T : Fin n → ℝ × ℂ → M}
    (hiso : AreIsotopicTubes {y | g y - v = 0} T (upperSides ψ (fun y => g y - v) c e)) :
    AreIsotopicTubes {y | g y - v' = 0} (fun i p => crossPoint φ (fun y => g y - v') (T i p))
      (upperSides ψ (fun y => g y - v') c e) := by
  obtain ⟨H, hH, hHt, rfl, h1⟩ := hiso
  have hc : ∀ u x, g x - v = 0 → x ∈ IsFlowCut.crossed (Φ u) fun y => g y - v' := fun u x hx =>
    L.mem_crossed_band L' (F.limits u) F.left.contMDiff (F.pseudo u) (F.isFlow u) (sub_eq_zero.1 hx)
  have key := AreIsotopicTubes.familyCrossPoint (F.isFlowCut L'.regular) (F.isFlowCut L.regular)
    F.isFlow F.smooth hH fun u =>
      { hHt u with mem := fun i p => ⟨(hHt u).mem i p, hc u _ ((hHt u).mem i p)⟩ }
  rw [F.zero, h1, F.one] at key
  convert key using 1
  refine funext fun i => funext fun p => ?_
  have hmem := hc 1 _ ((hHt 1).mem i p)
  rw [F.one, h1] at hmem
  exact (F.crossPoint_upperSides e L'.regular hmem).symm

include F in
/-- An isotopy in the level just above a centre which avoids its disc is carried below it beside
the tube of this centre, narrowed enough. -/
theorem step {k : ℕ} (hk : k < m) (Lhi : IsSweepLevel g a c v (k + 1))
    (Llo : IsSweepLevel g a c v' k) (hlo : ∀ e : ℂ, ‖e‖ = 1 → g (c ⟨k, hk⟩ (e, 0)) < v')
    (hhi : ∀ e : ℂ, ‖e‖ = 1 → v ≤ g (c ⟨k, hk⟩ (0, e))) (e : k + (n + 1) = m)
    (e' : k + 1 + n = m) {T : Fin n → ℝ × ℂ → M}
    (hTa : ∀ i p, T i p ∈ IsFlowCut.crossed φ fun y => g y - a)
    (hiso : AreIsotopicTubes ({y | g y - v = 0} \ axisDisc (c ⟨k, hk⟩)) T
      (upperSides ψ (fun y => g y - v) c e')) :
    ∃ ρ ∈ Ioc (0 : ℝ) 1,
      IsTubeSystem ({y | g y - v' = 0} ∩ IsFlowCut.crossed φ fun y => g y - a)
        (shrinkTubes (fun _ => ρ) (Fin.cons (sideTube φ (fun y => g y - v') (c ⟨k, hk⟩))
          fun i p => crossPoint φ (fun y => g y - v') (T i p))) ∧
      AreIsotopicTubes {y | g y - v' = 0}
        (shrinkTubes (fun _ => ρ) (Fin.cons (sideTube φ (fun y => g y - v') (c ⟨k, hk⟩))
          fun i p => crossPoint φ (fun y => g y - v') (T i p)))
        (upperSides ψ (fun y => g y - v') c e) := by
  obtain ⟨H, hH, hHt, rfl, h1⟩ := hiso
  set i₀ : Fin m := ⟨k, hk⟩
  set hl := fun y => g y - v'
  set A := sideTube φ hl (c i₀)
  have hgv : g (c i₀ 0) < v := (Lhi.lt_iff i₀).2 (Nat.lt_succ_self k)
  have hv' : v' < g (c i₀ 0) :=
    (not_lt.1 fun h => lt_irrefl _ ((Llo.lt_iff i₀).1 h)).lt_of_ne
      (Llo.regular _ (F.left.critical i₀)).symm
  -- the orbits of the isotopy cross the lower level for every member
  have hc : ∀ w u i p, H w i p ∈ IsFlowCut.crossed (Φ u) hl := fun w u i p =>
    Lhi.mem_crossed_step (i := i₀) Llo (F.limits u) F.left.contMDiff (F.pseudo u) (F.isFlow u)
      (sub_eq_zero.1 ((hHt w).mem i p).1) fun hlim => ((hHt w).mem i p).2
        (mem_axisDisc (F.isFlowCut Lhi.regular u) (F.isFlow u) (F.isFlowBox u i₀)
          (sub_neg.2 hgv) (fun e he => sub_nonneg.2 (hhi e he))
          ((F.pseudo u).flow_eq_self (F.isFlow u) (F.left.critical i₀))
          ((hHt w).mem i p).1 hlim)
  set D : ℝ → Fin n → ℝ × ℂ → M := fun u i p => crossPoint (Φ u) hl (H u i p)
  have hDs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => D q.1 i q.2 := fun i q =>
    (contMDiffAt_familyCrossing (F.isFlowCut Llo.regular) F.isFlow F.smooth
      (hc q.1 q.1 i q.2)).comp q (f := fun q : ℝ × ℝ × ℂ => (q.1, H q.1 i q.2))
        (contMDiffAt_fst.prodMk (hH i q))
  have hDt : ∀ u, IsTubeSystem {y | hl y = 0} (D u) := fun u =>
    IsTubeSystem.crossPoint (F.isFlowCut Llo.regular u) (F.isFlowCut Lhi.regular u) (F.isFlow u)
      { hHt u with mem := fun i p => ⟨((hHt u).mem i p).1, hc u u i p⟩ }
  -- the compact set swept below
  set G : Fin n × ℝ × ℝ × ℂ → M := fun q => D q.2.1 q.1 q.2.2
  have hG : Continuous G := continuous_prod_of_discrete_left.2 fun i => (hDs i).continuous
  set B := G '' (univ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1)
  have hB : IsClosed B := ((isCompact_univ.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_closedBall _ _)))).image hG).isClosed
  have hA : IsTubeSystem {y | hl y = 0} fun _ : Fin 1 => A :=
    F.left.isTubeSystem_sideTube Llo (σ := fun _ : Fin 1 => i₀)
      (fun i j _ => Subsingleton.elim i j) fun _ => le_rfl
  obtain ⟨δ, hδ, hδ1, hbox⟩ := exists_boxFlow_side_eq_zero (F.left.isFlowBox i₀)
    (F.left.isFlowCut Llo.regular).contMDiff.continuous (sub_pos.2 hv')
    fun e he => sub_neg.2 (hlo e he)
  have hcore : ∀ (_ : Fin 1) s, A (s, 0) ∉ B := by
    rintro - s ⟨⟨j, u, q⟩, -, hq⟩
    have hin : boxSide (s, 0) ∈ (boxDomain : Set (ℂ × ℂ)) := boxSide_mem_boxDomain _
    obtain ⟨t, ht, ht0⟩ := hbox (boxSide (s, 0)) (norm_boxSide_fst _) (by simpa [boxSide] using hδ)
    have h2 : c i₀ (boxFlow t (boxSide (s, 0))) = D u j q := by
      rw [← (crossPoint_eq_of_box (F.left.isFlowCut Llo.regular) F.left.isFlow
        (F.left.isFlowBox i₀) hin ht ht0).2]
      exact hq.symm
    -- the orbit of the core ends at the centre, so it stays below the upper level
    have hk' := F.isFlowCut Lhi.regular u
    have h3 : D u j q ∈ IsFlowCut.crossed (Φ u) fun y => g y - v :=
      (crossPoint_crossPoint (h := hl) hk' (F.isFlow u) ((hHt u).mem j q).1).1
    have h5 : Tendsto (fun t => Φ u t (D u j q)) atTop (𝓝 (c i₀ 0)) := by
      rw [← h2, ← (F.isFlowBox u i₀).flow_eq _ hin t ht, (tendsto_flow_iff (F.isFlow u) t).1,
        boxSide, squash_zero]
      exact (F.isFlowBox u i₀).tendsto_fst ((Circle.norm_coe _).trans_lt one_lt_two)
    exact lt_asymm (((F.limits u).mem_crossed_iff F.left.contMDiff (F.pseudo u) (F.isFlow u)
      Lhi.regular).1 h3 |>.2 _ (F.left.critical i₀) h5) hgv
  obtain ⟨τ, hτ, hτ2, hav⟩ := hA.exists_shrink_notMem hB hcore
  set ρ := min (δ / 2) τ
  have hρ : 0 < ρ := lt_min (half_pos hδ) hτ
  have hρ2 : ρ ≤ 1 / 2 := (min_le_right _ _).trans hτ2
  have hρ1 : ρ ≤ 1 := hρ2.trans (by norm_num)
  have hρm : ∀ _ : Fin (n + 1), ρ ∈ Ioc (0 : ℝ) 1 := fun _ => ⟨hρ, hρ1⟩
  set σ := Real.smoothTransition
  set J : ℝ → Fin (n + 1) → ℝ × ℂ → M :=
    fun u => shrinkTubes (fun _ => ρ) (Fin.cons A (D (σ u)))
  have hJt : ∀ u, IsTubeSystem {y | hl y = 0} (J u) := fun u => by
    have h := IsTubeSystem.cons (hA.shrinkTubes (l := fun _ => ρ) fun _ => ⟨hρ, hρ1⟩)
      ((hDt (σ u)).shrinkTubes (l := fun _ => ρ) fun _ => ⟨hρ, hρ1⟩) fun j p q eq => by
        obtain ⟨s, hs, e⟩ := (hDt (σ u)).exists_mem_Icc j q.1 (shrinkDisc ρ q.2)
        exact hav ρ hρ (min_le_right _ _) 0 p ⟨(j, σ u, s, shrinkDisc ρ q.2),
          ⟨mem_univ _, ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩, hs,
            mem_closedBall_zero_iff.2 ((norm_shrinkDisc_le hρ hρ2 _).trans (by linarith))⟩,
          (eq.trans e).symm⟩
    convert h using 1
    exact funext (Fin.cases rfl fun _ => rfl)
  have hJ0 : J 0 = shrinkTubes (fun _ => ρ) (Fin.cons A fun i p => crossPoint φ hl (H 0 i p)) := by
    simp [J, D, σ, F.zero]
  have hJ1 : J 1 = shrinkTubes (fun _ => ρ) (upperSides ψ hl c e) := by
    rw [upperSides_succ ψ hl c e e']
    refine funext (Fin.cases (funext fun p => ?_) fun j => funext fun p => ?_)
    · simp only [J, shrinkTubes, Fin.cons_zero, A, sideTube]
      have hlt : ‖(boxSide (p.1, shrinkDisc ρ p.2)).2‖ < δ := by
        show ‖squash (shrinkDisc ρ p.2)‖ < δ
        rw [squash_shrinkDisc (pow_le_one₀ hρ.le hρ1), norm_smul, Real.norm_of_nonneg hρ.le]
        nlinarith [norm_squash_lt_one p.2, norm_nonneg (squash p.2), min_le_left (δ / 2) τ]
      obtain ⟨t, ht, ht0⟩ := hbox _ (norm_boxSide_fst _) hlt
      exact ((crossPoint_eq_of_box (F.left.isFlowCut Llo.regular) F.left.isFlow
        (F.left.isFlowBox i₀) (boxSide_mem_boxDomain _) ht ht0).2).trans
        ((crossPoint_eq_of_box (F.right.isFlowCut Llo.regular) F.right.isFlow
          (F.right.isFlowBox i₀) (boxSide_mem_boxDomain _) ht ht0).2).symm
    · simp only [J, shrinkTubes, Fin.cons_succ, D, σ, Real.smoothTransition.one, F.one, h1]
      have hmem := hc 1 1 j (p.1, shrinkDisc ρ p.2)
      rw [F.one, h1] at hmem
      exact F.crossPoint_upperSides e' Llo.regular hmem
  have hUY : IsTubeSystem {y | hl y = 0} (upperSides ψ hl c e) :=
    (F.isTubeSystem_upperSides Llo e).mono inter_subset_left
  refine ⟨ρ, ⟨hρ, hρ1⟩, ?_, ?_⟩
  · have hh := F.left.isFlowCut F.left.regular
    refine { hJ0 ▸ hJt 0 with mem := fun i p => ⟨(hJ0 ▸ hJt 0).mem i p, ?_⟩ }
    induction i using Fin.cases with
    | zero =>
      exact (hh.crossTime_flow F.left.isFlow ((F.left.side i₀).boxSide_mem _) _).1
    | succ i =>
      exact (hh.crossTime_flow F.left.isFlow (hTa i _) _).1
  · refine AreIsotopicTubes.trans ⟨J, fun i => ?_, hJt, hJ0, hJ1⟩
      (hUY.areIsotopicTubes_shrinkTubes hρm).symm
    have hin : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)))
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) ∞
        fun q : ℝ × ℝ × ℂ => (σ q.1, q.2.1, shrinkDisc ρ q.2.2) :=
      (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
        ((contMDiff_fst.comp contMDiff_snd).prodMk
          ((contDiff_shrinkDisc hρ.le hρ1).contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))
    induction i using Fin.cases with
    | zero => exact (hA.contMDiff 0).comp (contMDiff_snd.comp hin)
    | succ i => exact (hDs i).comp hin

end IsSweepFamily

end HandleCalculus.Cerf

end
