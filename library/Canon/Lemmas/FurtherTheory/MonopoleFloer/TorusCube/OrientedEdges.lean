/-
The orientations of the rigid reducible trajectories on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TrajectoryBorders
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.EdgeSigns
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.EndFramings
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.OrbitMembers
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.PathSigns
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.PhaseSigns
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.TurningSquares

/-!
# Oriented edges of the cube

Let the sixteen critical classes be oriented.  The trajectories along an edge of the cube are
oriented by borders that depend on the types of its two ends.  All of them give one sign.

## Main definitions

* `TorusCube.IsOriented r f`: points `r` and borders `f` that orient the critical classes.
* `TorusCube.OrientsEdge`: the borders that orient the trajectories along an edge.
* `TorusCube.IsCountOf`: a set is one class of trajectories, with one sign.
* `TorusCube.IsRigidCount`: the same for the rigid reducible trajectories.

## Main results

* `TorusCube.exists_isOriented`: the critical classes can be oriented.
* `TorusCube.IsOriented.exists_isRigidCount`: **the sign of an edge**.
* `TorusCube.IsOriented.exists_isRigidCount_face`: the signs of the edges of a face.
* `TorusCube.IsCountOf.exists_parity`: the parities of the indices at the ends of a trajectory.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Function MonopoleFloer Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot AdditionalLemmas
open Supplements (IsGluingSign OrientsTrajectory)
open SingularInstanton (Border)

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν m : Fin 3 → ℝ} {β s x y : ℝ} {k : Fin 3} {p q : ℍ[ℝ]} {χ : ℝ → ℝ} {z : ℂ}

/-- The points `r` represent the critical classes, and the borders `f` orient them. -/
def IsOriented
    (r : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) →
      BlownUp (FlatTorus 3))
    (f : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) →
      Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) : Prop :=
  ∀ a, a.IsRepresentedBy _ _ _ (r a) ∧ (f a).IsFraming (endOperator isLocalFrameOn_torus
    (torusFrame 0) (cubePerturbation ν β) (r a)) (weightedPaths (FlatTorus 3))
      (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3))

/-- **The sixteen critical classes can be oriented.** -/
theorem exists_isOriented (h0 : HasRates ν β) : ∃ r f, IsOriented (ν := ν) (β := β) r f := by
  have h (a : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)) :
      ∃ c, a.IsRepresentedBy _ _ _ c ∧ ∃ b : Border (ExtendedPath (FlatTorus 3))
        (ExtendedPath (FlatTorus 3)), b.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0)
          (cubePerturbation ν β) c) (weightedPaths _) (weightedPaths _) (evalForms _) := by
    obtain ⟨m, s, p, hm, hp, hs, ha⟩ := exists_isRepresentedBy h0 a
    exact ⟨_, ha, exists_isFraming_endOperator (fun k hk => by simpa [hk] using hm k) hp hs
      (h0 m s hm (sq_eq_one_of_unitI (norm_ne_zero_iff.1 (hp ▸ one_ne_zero)) hs))⟩
  choose r hr f hf using h
  exact ⟨r, f, fun a => ⟨hr a, hf a⟩⟩

/-- A cutoff function which does not vanish at zero. -/
theorem exists_isCutoff : ∃ χ, IsCutoff χ ∧ χ 0 ≠ 0 := by
  obtain ⟨χ, hχ⟩ := exists_cutoff
  obtain ⟨t, ht⟩ := ne_iff.1 hχ.2.2.2
  exact ⟨_, IsCutoff.comp_add hχ t, by simpa using ht⟩

/-- The borders that orient the trajectory `γ` along an edge from a class of rate `x` to one of rate
`y`. -/
def OrientsEdge (ν : Fin 3 → ℝ) (β x y : ℝ) (γ : ℝ → BlownUp (FlatTorus 3))
    (b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) : Prop :=
  if 0 < x ∧ y < 0 then
    IsRigidBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ b ∧
      b.m = 1 ∧ ∀ j, IsObstructingVector γ (b.ψ j)
  else if x < 0 ∧ 0 < y then
    b.IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ
        fun _ => 0) (weightedPaths _) (weightedPaths _) (evalForms _) ∧ b.m = 0 ∧
      ∃ w ∈ weightedPaths _, pathOperator isLocalFrameOn_torus (torusFrame 0)
          (cubePerturbation ν β) γ (fun _ => 0) w = 0 ∧
        (toTangent (torusFrame (d := 3)) (γ 0) (w 0).2).2.1 < 0 ∧
        ∃ h : b.n = 2, 0 < (Matrix.of fun i j : Fin 2 =>
          b.Q ((![velocity γ, w] : Fin 2 → _) j) (Fin.cast h.symm i)).det
  else IsRigidBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ b ∧ b.m = 0

/-- The borders along an edge frame the linearised equation. -/
theorem OrientsEdge.isFraming {γ : ℝ → BlownUp (FlatTorus 3)}
    {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (h : OrientsEdge ν β x y γ b) : b.IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0)
      (cubePerturbation ν β) γ fun _ => 0) (weightedPaths _) (weightedPaths _) (evalForms _) := by
  unfold OrientsEdge at h
  split_ifs at h
  exacts [h.1.1, h.1, h.1.1]

/-- **The borders along an edge** have the fewest unknowns. -/
theorem OrientsEdge.isLeastBorder (hp : ‖p‖ = 1) {τ : ℝ}
    {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (h : OrientsEdge ν β x y (fun t => crossPath m k p (t + τ)) b) :
    IsLeastBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t => crossPath m k p (t + τ)) b := by
  unfold OrientsEdge at h
  split_ifs at h
  · refine hasFewestUnknowns_of_isPositiveOn (U0 := slowPaths (FlatTorus 3) 0)
      (T0 := slowPaths (FlatTorus 3) 0) (isLinearMap_cubeOperator fun _ => hp) h.1.1
      (w := fun _ : Fin 1 => velocity fun t => crossPath m k p (t + τ))
      (fun _ => velocity_crossPath_mem hp τ) ⟨h.1.2.1, ?_⟩
    rw [Matrix.det_fin_one]
    exact h.1.2.2 _
  · exact hasFewestUnknowns_of_m_eq_zero h.1 h.2.1
  · exact hasFewestUnknowns_of_m_eq_zero h.1.1 h.2

/-- From an unstable to a stable class the border has two equations, for the component of the form
that changes its sign and for the normal pointing out of the blow-up. -/
private theorem orientsEdge_normal (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) {h : ℝ → ℝ}
    (hr : HasRatesAt (fun t => s + ν ⬝ᵥ update m k (crossForm t) + β) h x y) (hx : x < 0)
    (hy : 0 < y) : OrientsEdge ν β x y (crossPath m k p)
      (cubeBorder ![] (fun _ => p) ![(Pi.single k 1, 0), (0, -p)]) := by
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hh : IsSlow fun t => ((0, 0, -h t • p) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :=
    (hr.isSlow_self hx hy).of_le (contDiff_const.prodMk (contDiff_const.prodMk
      (hr.contDiff.neg.smul contDiff_const))) 1 fun t => by simp [Prod.norm_def, norm_smul, hp]
  rw [OrientsEdge, if_neg fun h => hx.not_gt h.1, if_pos ⟨hx, hy⟩]
  refine ⟨isFraming_crossPath hm hp hs (fun j => j.elim0) (hr.isSolved_initial hx hy trivial)
    fun y => ⟨y 0, -y 1, fun a => ?_⟩, rfl, _, constantPath_mem hh, ?_, ?_, rfl, ?_⟩
  · simp [Fin.forall_fin_two, neg_eq_iff_eq_neg]
  · refine (cubeOperator_constantPath (fun _ => hp) hh.contDiff).trans ?_
    refine (congrArg constantPath (funext fun t => ?_)).trans (map_zero _)
    rw [((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : Fin 3 → ℝ)).prodMk
      ((hr.hasDerivAt t).fun_neg.smul_const p))).deriv]
    refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
    · simp [constantHessian, real_inner_smul_right, real_inner_comm, inner_self_mul_unitI]
    · simp [constantHessian]
    · simp only [constantHessian, hs, real_inner_smul_right, real_inner_smul_left, hpp,
        mul_smul_comm, smul_mul_assoc, Prod.snd_add]
      change _ = (0 : ℍ[ℝ])
      module
  · change ∫ _, ⟪p, -h 0 • p⟫ ∂_ < 0
    rw [frameVolume_torusFrame_eq_haar]
    simpa [real_inner_smul_right, hp] using hr.pos 0
  · rw [Matrix.det_fin_two]
    change 0 < (Pi.single k 1 ⬝ᵥ (velocity (crossPath m k p) 0).2.1 0 +
        ⟪(0 : ℍ[ℝ]), (velocity (crossPath m k p) 0).2.2 0⟫) * (0 ⬝ᵥ 0 + ⟪-p, -h 0 • p⟫) -
      (Pi.single k 1 ⬝ᵥ 0 + ⟪(0 : ℍ[ℝ]), -h 0 • p⟫) * (0 ⬝ᵥ (velocity (crossPath m k p) 0).2.1 0 +
        ⟪-p, (velocity (crossPath m k p) 0).2.2 0⟫)
    rw [velocity_crossPath]
    simpa [real_inner_smul_right, hp] using hr.pos 0

/-- **All borders of the right kind give one sign.** -/
private theorem exists_orientsEdge {f g : Border (ExtendedPath (FlatTorus 3))
      (ExtendedPath (FlatTorus 3))} (h0 : HasRates ν β) (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) (hχ : IsCutoff χ)
    (ex : s + ν ⬝ᵥ update m k (-1) + β = x) (ey : s + ν ⬝ᵥ update m k 1 + β = y)
    (hf : f.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint (update m k (-1)) 0 p)) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)))
    (hg : g.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint (update m k 1) 0 p)) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3))) :
    OrientsEdge ν β x y (crossPath m k p) (edgeBorder χ p k x y) ∧
      ∃ ε : ℤ, ∀ τ b, OrientsEdge ν β x y (fun t => crossPath m k p (t + τ)) b →
        ∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
          (fun t => crossPath m k p (t + τ)) b f g σ ↔ σ = ε := by
  have hs2 := sq_eq_one_of_unitI (norm_ne_zero_iff.1 (hp ▸ one_ne_zero)) hs
  have hx : x ≠ 0 := ex ▸ h0 _ _ (update_sq_eq_one hm k (by norm_num)) hs2
  have hy : y ≠ 0 := ey ▸ h0 _ _ (update_sq_eq_one hm k (by norm_num)) hs2
  obtain ⟨h, hr⟩ := exists_hasRatesAt_cross ν m β s k
  rw [ex, ey] at hr
  have ne {i : ℕ} (h : i = 0) (j : Fin i) : False := by subst h; exact j.elim0
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · obtain ⟨ε, hε⟩ := exists_forall_isGluingSign_rigid hm hp hs hf hg (N := 0)
      (.inl ⟨rfl, by rw [ex, ey]; exact mul_pos_of_neg_of_neg hx hy⟩)
    rw [edgeBorder, if_neg fun h => hx.not_gt h.1, if_neg fun h => hy.not_gt h.2]
    simp only [OrientsEdge, if_neg fun h : 0 < x ∧ y < 0 => hx.not_gt h.1,
      if_neg fun h : x < 0 ∧ 0 < y => hy.not_gt h.2]
    exact ⟨⟨isRigidBorder_crossPath hm hp hs (fun j => j.elim0)
      (hr.isSolved (mul_pos_of_neg_of_neg hx hy) id), rfl⟩, ε, fun τ b h => hε τ h.1 h.2 fun j =>
        (ne h.2 j).elim⟩
  · obtain ⟨ε, hε⟩ := exists_forall_isGluingSign_normal hm hp hs hf hg (ex ▸ hx) (ey ▸ hy)
    rw [edgeBorder, if_neg fun h => hx.not_gt h.1, if_pos ⟨hx, hy⟩]
    refine ⟨orientsEdge_normal hm hp hs hr hx hy, ε, fun τ b h => ?_⟩
    rw [OrientsEdge, if_neg fun h => hx.not_gt h.1, if_pos ⟨hx, hy⟩] at h
    exact hε τ h.1 h.2.1 h.2.2
  · obtain ⟨ε, hε⟩ := exists_forall_isGluingSign_rigid hm hp hs hf hg (N := 1)
      (.inr ⟨rfl, ex ▸ hx, ey ▸ hy⟩)
    rw [edgeBorder, if_pos ⟨hx, hy⟩]
    simp only [OrientsEdge, if_pos (And.intro hx hy)]
    exact ⟨⟨isRigidBorder_crossPath hm hp hs (χ := ![χ]) (fun j => by simpa using hχ.isSlow.1)
      (hr.isSolved_unknown hx hy id hχ.isSlow.1 hχ.2.2.1 hχ.2.2.2),
        isCompleted_cubeBorder hχ.1 hχ.2.1 hχ.2.2.1 hχ.2.2.2 _ _ _⟩, ε,
          fun τ b h => hε τ h.1 h.2.1 h.2.2⟩
  · obtain ⟨ε, hε⟩ := exists_forall_isGluingSign_rigid hm hp hs hf hg (N := 0)
      (.inl ⟨rfl, by rw [ex, ey]; exact mul_pos hx hy⟩)
    rw [edgeBorder, if_neg fun h => hy.not_gt h.2, if_neg fun h => hx.not_gt h.1]
    simp only [OrientsEdge, if_neg fun h : 0 < x ∧ y < 0 => hy.not_gt h.2,
      if_neg fun h : x < 0 ∧ 0 < y => hx.not_gt h.1]
    exact ⟨⟨isRigidBorder_crossPath hm hp hs (fun j => j.elim0) (hr.isSolved (mul_pos hx hy) id),
      rfl⟩, ε, fun τ b h => hε τ h.1 h.2 fun j => (ne h.2 j).elim⟩

variable {r : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) →
      BlownUp (FlatTorus 3)}
    {f : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) →
      Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
  {a b c c' : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}

variable (r f) in
/-- The set `S` is one class of trajectories from `a` to `b`, and its only sign is `ε`, for the
borders that `B` allows and the orientations `f` at the points `r`. -/
def IsCountOf (S : Set (Set (ℝ → BlownUp (FlatTorus 3)))) (B : (ℝ → BlownUp (FlatTorus 3)) →
      Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) → Prop)
    (a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)) (ε : ℤ) :
    Prop :=
  ∃ P, S = {P} ∧ ∀ σ, (∃ γ ∈ P, ∃ g ∈ gaugeGroup (FlatTorus 3),
      TendsToPoint (torusFrame (d := 3)) atBot γ (r a) ∧
      TendsToPoint (torusFrame (d := 3)) atTop γ ((r b).gauge (e := torusFrame (d := 3))
        isLocalFrameOn_torus (torusFrame 0) g) ∧
      ∃ b', B γ b' ∧ IsTrajectorySign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ
        b' (f a) ((f b).transport (gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus
          (torusFrame 0) g) (gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus
            (torusFrame 0) fun y => (g y)⁻¹)) σ) ↔ σ = ε

variable (r f) in
/-- There is one class of rigid reducible trajectories from `a` to `b`, and its only sign is `ε`. -/
abbrev IsRigidCount (B : (ℝ → BlownUp (FlatTorus 3)) →
      Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) → Prop)
    (a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)) (ε : ℤ) :
    Prop :=
  IsCountOf r f (rigidReducibleTrajectories isLocalFrameOn_torus (torusFrame 0)
    (cubePerturbation ν β) a b) B a b ε

/-- Phases carry the borders along the edges to each other. -/
private theorem phaseBorder_edgeBorder (hz : ‖z‖ = 1) :
    phaseBorder z (edgeBorder χ p k x y) = edgeBorder χ (p * phase z) k x y := by
  simp only [edgeBorder]
  split_ifs <;> refine (phaseBorder_cubeBorder hz _ _ _).trans (congrArg (cubeBorder _ _) ?_)
  · funext i
    fin_cases i
    simp
  · funext i
    fin_cases i <;> simp
  · funext i
    fin_cases i
    simp

variable (r f) in
/-- The border `g` is the orientation of the class `a`, carried to the constant data `m` and `p`. -/
def OrientsAt (a : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β))
    (m : Fin 3 → ℝ) (p : ℍ[ℝ])
    (g : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ r a = cubePoint m 0 (p * phase z) ∧ f a = phaseBorder z g

/-- The factor of the sign of an edge does not depend on the phase. -/
theorem OrientsAt.edgeFactor_eq
    {g : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (h : OrientsAt r f a m p g) : edgeFactor (f a) x y = edgeFactor g x y := by
  obtain ⟨z, -, -, h⟩ := h
  obtain ⟨m, n, ψ, Q, M⟩ := g
  rw [h]
  rfl

section

variable (hr : IsOriented r f) (h0 : HasRates ν β)
include hr h0

/-- **Each class is oriented** at each of its representatives. -/
theorem IsOriented.exists_orientsAt (hp : ‖p‖ = 1)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 p)) :
    ∃ g, OrientsAt r f a m p g ∧ g.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0)
      (cubePerturbation ν β) (cubePoint m 0 p)) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) := by
  obtain ⟨hr, hf⟩ := hr a
  obtain ⟨m', s, p', -, hp', -, h1⟩ := (isCriticalPoint_cube_iff h0).1 hr.choose
  rw [h1] at hr hf
  obtain ⟨rfl, z, hz, rfl⟩ := exists_phase_of_isRepresentedBy hp ha hr
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz ▸ one_ne_zero)
  have h2 := isFraming_gaugePath hp' (z := z⁻¹) (by rw [norm_inv, hz, inv_one]) hf
  rw [mul_assoc, phase_mul_phase, mul_inv_cancel₀ hz0, phase_one, mul_one] at h2
  refine ⟨phaseBorder z⁻¹ (f a), ⟨z, hz, h1, ?_⟩, h2⟩
  rw [phaseBorder_phaseBorder, inv_mul_cancel₀ hz0, phaseBorder_one]

/-- **The orientations of two classes** orient the ends of a trajectory between them. -/
theorem IsOriented.orientsTrajectory {c c' : CriticalClass isLocalFrameOn_torus (torusFrame 0)
      (cubePerturbation ν β)} {γ : ℝ → BlownUp (FlatTorus 3)}
    (hγ : IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) c c' γ)
    (hz : ‖z‖ = 1) (h₀ : TendsToPoint (torusFrame (d := 3)) atBot γ (r a))
    (h₁ : TendsToPoint (torusFrame (d := 3)) atTop γ ((r b).gauge (e := torusFrame (d := 3))
      isLocalFrameOn_torus (torusFrame 0) fun _ => z))
    {b' : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (hb : b'.IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ
      fun _ => 0) (weightedPaths _) (weightedPaths _) (evalForms _)) :
    OrientsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ b' (f a)
      (phaseBorder z (f b)) := by
  obtain ⟨ha, hfa⟩ := hr a
  obtain ⟨hb', hfb⟩ := hr b
  obtain ⟨m, s, p, hm, hp, hs, h⟩ := (isCriticalPoint_cube_iff h0).1 hb'.choose
  rw [h] at hfb h₁
  rw [gauge_cubePoint] at h₁
  exact ⟨contMDiff_torusFrame 0, torusFrame_ne_zero 0, ⟨c, c', hγ⟩, hb, ⟨_, ha.choose, h₀, hfa⟩, _,
    (isCriticalPoint_cube_iff h0).2 ⟨m, s, _, hm, by rw [norm_mul, hp, norm_phase, hz, one_mul],
      by rw [unitI_mul_mul_phase, hs, smul_mul_assoc], rfl⟩, h₁, isFraming_gaugePath hp hz hfb⟩

/-- The sign of an edge, for orientations which are carried to the same spinor. -/
theorem IsOriented.exists_isGluingSign (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) (hχ : IsCutoff χ)
    (ex : s + ν ⬝ᵥ update m k (-1) + β = x) (ey : s + ν ⬝ᵥ update m k 1 + β = y)
    (hb : b.IsRepresentedBy _ _ _ (cubePoint (update m k 1) 0 p)) {g g' : Border
      (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (hg : OrientsAt r f a (update m k (-1)) p g) (hg' : OrientsAt r f b (update m k 1) p g') :
    ∃ ε : ℤ, (∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (crossPath m k p) (edgeBorder χ p k x y) g g' σ ↔ σ = ε) ∧
        IsRigidCount r f (OrientsEdge ν β x y) a b ε := by
  obtain ⟨z, hz, ra, fa⟩ := hg
  obtain ⟨w, hw, rb, gb⟩ := hg'
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ one_ne_zero)
  have hz' : ‖w⁻¹ * z‖ = 1 := by rw [norm_mul, norm_inv, hw, hz, inv_one, one_mul]
  have hp' : ‖p * phase z‖ = 1 := by rw [norm_mul, hp, norm_phase, hz, one_mul]
  have hp0 : p * phase z ≠ 0 := norm_ne_zero_iff.1 (hp' ▸ one_ne_zero)
  have hs' : unitI * (p * phase z) * unitI = s • (p * phase z) := by
    rw [unitI_mul_mul_phase, hs, smul_mul_assoc]
  have hpq : p * phase z = p * phase w * phase (w⁻¹ * z) := by
    rw [mul_assoc, phase_mul_phase, mul_inv_cancel_left₀ hw0]
  have hfa := (hr a).2
  rw [ra] at hfa
  have hfb := (hr b).2
  rw [rb] at hfb
  have hfb := isFraming_gaugePath (by rw [norm_mul, hp, norm_phase, hw, one_mul]) hz' hfb
  rw [← hpq] at hfb
  obtain ⟨h1, ε, h2⟩ := exists_orientsEdge (g := phaseBorder (w⁻¹ * z) (f b)) h0 hm hp' hs' hχ ex ey
    hfa hfb
  have h3 := h2 0 (edgeBorder χ (p * phase z) k x y)
  simp only [add_zero] at h3
  refine ⟨ε, fun σ => ?_, _, rigidReducibleTrajectories_crossPath hm hp' hs' h0 (ra ▸ (hr a).1)
    (isRepresentedBy_of_eigenvalue h0 hp hp' hs hs' hb), fun σ => ⟨?_, fun h => ?_⟩⟩
  · rw [← h3 h1, fa, gb, phaseBorder_phaseBorder, mul_inv_cancel_left₀ hw0,
      ← phaseBorder_edgeBorder hz]
    exact (isGluingSign_phaseBorder_iff (fun _ => hp) hz).symm
  · rintro ⟨γ, hγ, g, hg, h4, h5, b', hB, h6⟩
    rw [ra] at h4
    rw [rb] at h5
    obtain ⟨⟨τ, rfl⟩, rfl⟩ :=
      (mem_unparametrisedOrbit_crossPath_iff hz' hp0 hpq).1 ⟨hγ, hg, h4, h5⟩
    exact (h2 τ b' hB σ).1 ((h6.1.isTrajectorySign_iff (hB.isLeastBorder hp')).1 h6)
  · obtain ⟨h4, h5, h6, h7⟩ := (mem_unparametrisedOrbit_crossPath_iff (m := m) (k := k)
      (γ := crossPath m k (p * phase z)) hz' hp0 hpq).2 ⟨⟨0, by simp⟩, rfl⟩
    rw [← ra] at h6
    rw [← rb] at h7
    have h8 : OrientsEdge ν β x y (fun t => crossPath m k (p * phase z) (t + 0))
      (edgeBorder χ (p * phase z) k x y) := by simpa only [add_zero] using h1
    have h9 := h8.isLeastBorder hp'
    simp only [add_zero] at h9
    exact ⟨_, h4, _, h5, h6, h7, _, h1, ((hr.orientsTrajectory h0 (isTrajectory_crossPath hm hp' hs'
      (ra ▸ (hr a).1) (isRepresentedBy_of_eigenvalue h0 hp hp' hs hs' hb)) hz' h6 h7
        h1.isFraming).isTrajectorySign_iff h9).2 ((h3 h1 σ).2 h)⟩

/-- **The sign of an edge** exists and is unique. -/
theorem IsOriented.exists_isRigidCount (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) (ex : s + ν ⬝ᵥ update m k (-1) + β = x)
    (ey : s + ν ⬝ᵥ update m k 1 + β = y)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint (update m k (-1)) 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint (update m k 1) 0 p)) :
    ∃ ε : ℤ, IsRigidCount r f (OrientsEdge ν β x y) a b ε := by
  obtain ⟨χ, hχ, -⟩ := exists_isCutoff
  obtain ⟨g, hg, -⟩ := hr.exists_orientsAt h0 hp ha
  obtain ⟨g', hg', -⟩ := hr.exists_orientsAt h0 hp hb
  obtain ⟨ε, -, h⟩ := hr.exists_isGluingSign h0 hm hp hs hχ ex ey hb hg hg'
  exact ⟨ε, h⟩

/-- **The signs of the edges of a face** of the cube: with the factors of the differential the
products along the two ways round it cancel. -/
theorem IsOriented.exists_isRigidCount_face {l : Fin 3} (hkl : k ≠ l) (hm : ∀ j, m j ^ 2 = 1)
    (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p) {ra rb rc rc' : ℝ}
    (ea : s + ν ⬝ᵥ update (update m l (-1)) k (-1) + β = ra)
    (ec : s + ν ⬝ᵥ update (update m l (-1)) k 1 + β = rc)
    (ec' : s + ν ⬝ᵥ update (update m l 1) k (-1) + β = rc')
    (eb : s + ν ⬝ᵥ update (update m l 1) k 1 + β = rb)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint (update (update m l (-1)) k (-1)) 0 p))
    (hc : c.IsRepresentedBy _ _ _ (cubePoint (update (update m l (-1)) k 1) 0 p))
    (hc' : c'.IsRepresentedBy _ _ _ (cubePoint (update (update m l 1) k (-1)) 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint (update (update m l 1) k 1) 0 p)) :
    ∃ σ₁ σ₂ σ₃ σ₄ : ℤ, (IsRigidCount r f (OrientsEdge ν β ra rc) a c σ₁ ∧
        IsRigidCount r f (OrientsEdge ν β rc rb) c b σ₂ ∧
        IsRigidCount r f (OrientsEdge ν β ra rc') a c' σ₃ ∧
        IsRigidCount r f (OrientsEdge ν β rc' rb) c' b σ₄) ∧
      edgeFactor (f a) ra rc * σ₁ * (edgeFactor (f c) rc rb * σ₂) +
        edgeFactor (f a) ra rc' * σ₃ * (edgeFactor (f c') rc' rb * σ₄) = 0 := by
  obtain ⟨χ, hχ, h1⟩ := exists_isCutoff
  obtain ⟨fa, ga, la⟩ := hr.exists_orientsAt h0 hp ha
  obtain ⟨fb, gb, lb⟩ := hr.exists_orientsAt h0 hp hb
  obtain ⟨fc, gc, lc⟩ := hr.exists_orientsAt h0 hp hc
  obtain ⟨fc', gc', lc'⟩ := hr.exists_orientsAt h0 hp hc'
  rw [ga.edgeFactor_eq, gc.edgeFactor_eq, ga.edgeFactor_eq, gc'.edgeFactor_eq]
  obtain ⟨σ₁, σ₂, σ₃, σ₄, ⟨h2, h3, h4, h5⟩, h6⟩ :=
    exists_trajectorySigns_edges h0 hm hp hs hχ hkl h1 ea ec ec' eb la lc lc' lb
  have hn : (-1 : ℝ) ^ 2 = 1 := by norm_num
  obtain ⟨ε₁, k1, e1⟩ :=
    hr.exists_isGluingSign h0 (update_sq_eq_one hm l hn) hp hs hχ ea ec hc ga gc
  obtain ⟨ε₄, k4, e4⟩ :=
    hr.exists_isGluingSign h0 (update_sq_eq_one hm l (one_pow 2)) hp hs hχ ec' eb hb gc' gb
  simp only [update_comm hkl.symm] at ea eb ec ec' hb hc' ga gb gc gc'
  obtain ⟨ε₂, k2, e2⟩ :=
    hr.exists_isGluingSign h0 (update_sq_eq_one hm k (one_pow 2)) hp hs hχ ec eb hb gc gb
  obtain ⟨ε₃, k3, e3⟩ :=
    hr.exists_isGluingSign h0 (update_sq_eq_one hm k hn) hp hs hχ ea ec' hc' ga gc'
  obtain rfl : σ₁ = ε₁ := (k1 _).1 ((h2 _).2 rfl)
  obtain rfl : σ₂ = ε₂ := (k2 _).1 ((h3 _).2 rfl)
  obtain rfl : σ₃ = ε₃ := (k3 _).1 ((h4 _).2 rfl)
  obtain rfl : σ₄ = ε₄ := (k4 _).1 ((h5 _).2 rfl)
  exact ⟨_, _, _, _, ⟨e1, e2, e3, e4⟩, h6⟩

end

/-- The parities of the indices at the ends of a trajectory. -/
theorem IsCountOf.exists_parity {S : Set (Set (ℝ → BlownUp (FlatTorus 3)))}
    {B : (ℝ → BlownUp (FlatTorus 3)) →
      Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) → Prop} {ε : ℤ}
    (h : IsCountOf r f S B a b ε) : IsUnit ε ∧ ∃ γ b', B γ b' ∧
      (-1 : ℤ) ^ (b'.n + b'.m) * (-1) ^ ((f a).n + (f a).m) = (-1) ^ ((f b).n + (f b).m) := by
  obtain ⟨P, -, h⟩ := h
  obtain ⟨γ, -, g, -, -, -, b', hb, -, τ, hτ, h1⟩ := (h ε).2 rfl
  exact ⟨hτ ▸ (isUnit_one.neg.pow _).mul h1.1, γ, b', hb, neg_one_pow_mul_of_isGluingSign h1⟩

end FurtherTheory.TorusCube
