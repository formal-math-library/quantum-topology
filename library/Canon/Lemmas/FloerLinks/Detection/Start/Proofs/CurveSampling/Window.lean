/-
Lemmas only: the curve of sampled signs in a window of a signed interface.
-/
import Canon.Lemmas.FloerLinks.Detection.NearClass.WindowClass
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.CurveSampling.Edges
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.CurveWindowExists
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.LevelWindows

/-!
# The curve of sampled signs in a window

In a window the subdivided outside is a corner again, so an edge of the curve either runs along
the third axis or lies on the edge of the corner and advances by half a step in the direction of
the window, between a positive and a negative centre one above the other.  As the function is
monotone along the third axis, each level is crossed once.

## Main results

* `FloerLinks.Lattice.CurveWindow.step`
* `FloerLinks.Lattice.CurveWindow.eq_of_crossing`
-/

noncomputable section

open Set Metric Grid Grid.Cubical
open FloerLinks.Detection (edgeCube edgeSquare sidePlane exists_axis_of_adjacent boundary_swap
  adjacent_of_boundary_ne_zero mem_outerFaces)
open FloerLinks.Sampling (vertexVector)
open scoped InnerProductSpace

namespace FloerLinks.Lattice

/-- A step along an axis in space. -/
theorem latticePoint_translate_sub (p : Plane) (a : Vertex) :
    latticePoint (p.normal.translate a) - latticePoint a =
      EuclideanSpace.single (axisIndex p) (1 : ℝ) := by
  obtain ⟨x, y, z⟩ := a
  ext i
  cases p <;> fin_cases i <;>
    simp [latticePoint, axisIndex, Plane.normal, Vertex.translate]

/-- The coordinates one step along an axis. -/
theorem normalCoord_translate (p q : Plane) (a : Vertex) :
    normalCoord q (p.normal.translate a) = normalCoord q a + if q = p then 1 else 0 := by
  cases p <;> cases q <;> simp [normalCoord, Plane.normal, Vertex.translate]

/-- The turn from the second of two axes to the first is the opposite one. -/
theorem axisTurn_swap {a b : Plane} (h : a ≠ b) : axisTurn b a = -axisTurn a b := by
  cases a <;> cases b <;> simp [axisTurn, axisIndex] at h ⊢

/-- A lattice curve does not keep to one axis. -/
theorem not_forall_axis {S : Finset Vertex} {next : Equiv.Perm Vertex} (hcv : IsCurve S next)
    {v : Vertex} (hv : v ∈ S) (i : Fin 3) (h : ∀ t : ℕ, ∃ up : Bool,
      latticePoint (next^[t + 1] v) - latticePoint (next^[t] v) =
        sideSgn up • EuclideanSpace.single i (1 : ℝ)) : False := by
  choose ε hε using h
  have hS : ∀ t, next^[t] v ∈ S := fun t => (hcv.level_iterate hv t).1
  have hsucc : ∀ t, ε (t + 1) = ε t := fun t => by
    by_contra hne
    have e : sideSgn (ε (t + 1)) = -sideSgn (ε t) := by
      revert hne
      cases ε t <;> cases ε (t + 1) <;> simp [sideSgn]
    refine hcv.not_back _ (hS t) (latticePoint_injective ?_)
    rw [← Function.iterate_succ_apply' next t v, ← Function.iterate_succ_apply' next (t + 1) v]
    have h₁ := hε t
    have h₂ := hε (t + 1)
    rw [e, neg_smul, ← h₁, neg_sub] at h₂
    exact sub_left_inj.1 h₂
  have hconst : ∀ t, ε t = ε 0 := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [hsucc, ih]
  have hcoord : ∀ t : ℕ,
      latticePoint (next^[t] v) i = latticePoint v i + t * sideSgn (ε 0) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      have e := congrArg (fun x : Space => x i) (hε t)
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
        mul_one, hconst t] at e
      push_cast
      linarith
  have h₁ := hcoord (Function.minimalPeriod next v)
  rw [Function.iterate_minimalPeriod, left_eq_add, mul_eq_zero] at h₁
  rcases h₁ with h₁ | h₁
  · have h₂ := FloerLinks.Detection.three_le_minimalPeriod hcv hv
    rw [Nat.cast_eq_zero] at h₁
    omega
  · revert h₁
    cases ε 0 <;> simp [sideSgn]

namespace CurveWindow

variable {N M : ℕ} {P : Finset Vertex} {g : Space → ℝ} {z : Space} {ρ m : ℝ}
  (w : CurveWindow N P g z ρ m)

/-- The subdivided outside in the window is the corner. -/
theorem notMem_fineCubes_iff (hN : 0 < N) (hM : 0 < M) {c : Vertex} {x : ℝ × ℝ × ℝ}
    (hx : x ∈ closedCube c) (hd : dist (latticeSpace (N * M) x) z ≤ ρ) :
    c ∉ fineCubes M P ↔ w.shape.contains
      (decide ((M : ℤ) * normalCoord w.axisA w.corner ≤ normalCoord w.axisA c) == w.sideA)
      (decide ((M : ℤ) * normalCoord w.axisB w.corner ≤ normalCoord w.axisB c) == w.sideB)
        = true := by
  rw [mem_fineCubes hM, w.outside _ _ hd (latticeCoords_mem_closedCube hN hM hx)]
  have e : ∀ q, normalCoord q w.corner ≤ normalCoord q (coarseCube M c) ↔
      (M : ℤ) * normalCoord q w.corner ≤ normalCoord q c := fun q => by
    rw [normalCoord_coarseCube, Int.le_ediv_iff_mul_le (by exact_mod_cast hM), mul_comm]
  simp only [e]

/-- Round an edge across the third axis the outside is on one side of the other axis or the same
everywhere. -/
theorem outside_at_edge (hN : 0 < N) (hM : 0 < M) {a : Vertex} {p q : Plane} {k : Bool}
    (hk : q = sidePlane p k) (hr : w.axisR = sidePlane p (!k))
    (hpq : (p = w.axisA ∧ q = w.axisB) ∨ (p = w.axisB ∧ q = w.axisA))
    (hd : dist (vertexPoint (N * M) a) z ≤ ρ) :
    (∀ i j i' j', edgeCube p a i j ∈ fineCubes M P ↔ edgeCube p a i' j' ∈ fineCubes M P) ∨
      (normalCoord q a = (M : ℤ) * normalCoord q w.corner ∧
        (p = w.axisA → w.shape ≠ .straight) ∧
        ∀ i j, edgeCube p a i j ∉ fineCubes M P ↔
          (!(if k then i else j)) = if q = w.axisA then w.sideA else w.sideB) := by
  have hmem : ∀ i j, edgeCube p a i j ∉ fineCubes M P ↔ _ := fun i j =>
    w.notMem_fineCubes_iff hN hM (vertexVector_mem_edgeCube p a i j)
      (by rwa [← vertexPoint_eq_latticeSpace])
  have hp : ∀ i j, normalCoord p (edgeCube p a i j) = normalCoord p a := fun i j => by
    rw [normalCoord_edgeCube]
    cases p <;> simp [sidePlane]
  have hq : ∀ i j, normalCoord q (edgeCube p a i j) =
      normalCoord q a - if (if k then i else j) = true then 1 else 0 := fun i j => by
    rw [normalCoord_edgeCube, hk]
    cases p <;> cases k <;> simp [sidePlane]
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hc : w.shape.contains
        (decide ((M : ℤ) * normalCoord w.axisA w.corner ≤ normalCoord w.axisA a) == w.sideA) true =
      w.shape.contains
        (decide ((M : ℤ) * normalCoord w.axisA w.corner ≤ normalCoord w.axisA a) == w.sideA) false
    · refine .inl fun i j i' j' => not_iff_not.1 ?_
      rw [hmem, hmem, hp, hp]
      revert hc
      generalize (decide ((M : ℤ) * _ ≤ normalCoord w.axisB (edgeCube _ a i j)) == _) = β
      generalize (decide ((M : ℤ) * _ ≤ normalCoord w.axisB (edgeCube _ a i' j')) == _) = β'
      intro hc
      cases β <;> cases β' <;> simp_all
    by_cases heq : normalCoord w.axisB a = (M : ℤ) * normalCoord w.axisB w.corner
    · refine .inr ⟨heq, fun _ hs => hc (by rw [hs]; rfl), fun i j => ?_⟩
      rw [hmem, hp, hq, if_neg w.ne_ab.symm, heq]
      revert hc
      generalize (decide ((M : ℤ) * _ ≤ normalCoord w.axisA a) == _) = α
      generalize (if k then i else j) = b
      cases b <;> cases α <;> cases w.shape <;> cases w.sideB <;>
        simp [CornerShape.contains]
    · refine .inl fun i j i' j' => not_iff_not.1 ?_
      rw [hmem, hmem, hp, hp, hq, hq]
      have : ∀ b : Bool, decide ((M : ℤ) * normalCoord w.axisB w.corner ≤
          normalCoord w.axisB a - if b = true then 1 else 0) =
          decide ((M : ℤ) * normalCoord w.axisB w.corner ≤ normalCoord w.axisB a) := fun b => by
        rw [decide_eq_decide]
        cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
      rw [this, this]
  · by_cases hc : w.shape.contains true
        (decide ((M : ℤ) * normalCoord w.axisB w.corner ≤ normalCoord w.axisB a) == w.sideB) =
      w.shape.contains false
        (decide ((M : ℤ) * normalCoord w.axisB w.corner ≤ normalCoord w.axisB a) == w.sideB)
    · refine .inl fun i j i' j' => not_iff_not.1 ?_
      rw [hmem, hmem, hp, hp]
      revert hc
      generalize (decide ((M : ℤ) * _ ≤ normalCoord w.axisA (edgeCube _ a i j)) == _) = α
      generalize (decide ((M : ℤ) * _ ≤ normalCoord w.axisA (edgeCube _ a i' j')) == _) = α'
      intro hc
      cases α <;> cases α' <;> simp_all
    by_cases heq : normalCoord w.axisA a = (M : ℤ) * normalCoord w.axisA w.corner
    · refine .inr ⟨heq, fun e => absurd e w.ne_ab.symm, fun i j => ?_⟩
      rw [hmem, hp, hq, if_pos rfl, heq]
      revert hc
      generalize (decide ((M : ℤ) * _ ≤ normalCoord w.axisB a) == _) = β
      generalize (if k then i else j) = b
      cases b <;> cases β <;> cases w.shape <;> cases w.sideA <;>
        simp [CornerShape.contains]
    · refine .inl fun i j i' j' => not_iff_not.1 ?_
      rw [hmem, hmem, hp, hp, hq, hq]
      have : ∀ b : Bool, decide ((M : ℤ) * normalCoord w.axisA w.corner ≤
          normalCoord w.axisA a - if b = true then 1 else 0) =
          decide ((M : ℤ) * normalCoord w.axisA w.corner ≤ normalCoord w.axisA a) := fun b => by
        rw [decide_eq_decide]
        cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
      rw [this, this]

/-- A centre at an edge is within a step of its start. -/
theorem dist_centre_le (n : ℕ) (a : Vertex) (p r : Plane) (b : Bool) :
    dist (vertexPoint n a + (1 / (2 * n) : ℝ) • (EuclideanSpace.single (axisIndex p) (1 : ℝ) +
      sideSgn b • EuclideanSpace.single (axisIndex r) (1 : ℝ))) (vertexPoint n a) ≤ 1 / n := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans (le_of_eq ?_)
  cases b <;> simp [sideSgn] <;> ring

/-- Along the third axis the function does not fall against its direction in the window. -/
theorem sideSgn_mul_le (hg : Differentiable ℝ g) (hm : 0 ≤ m) {y : Space} {t : ℝ} (ht : 0 ≤ t)
    (hy : dist y z + t ≤ ρ) :
    sideSgn w.rising * g y ≤
      sideSgn w.rising * g (y + t • EuclideanSpace.single (axisIndex w.axisR) (1 : ℝ)) := by
  have := (mul_abs_le_abs_sub hg (show |sideSgn w.rising| = 1 by cases w.rising <;> simp [sideSgn])
    (show ‖(EuclideanSpace.single (axisIndex w.axisR) 1 : Space)‖ = 1 by simp)
    (show dist y z + |t| ≤ ρ by rwa [abs_of_nonneg ht]) w.slope).1 ht
  nlinarith

/-- **A step of the curve in a window** runs along the third axis, or advances by half a step
between a positive and a negative centre one above the other. -/
theorem step (hN : 0 < N) (hM : 0 < M) (hP : IsTwoSided P) (hg : Differentiable ℝ g) (hm : 0 ≤ m)
    {v u : Vertex}
    (hvu : interfaceChain (fineCubes M P) (sampledSign (N * M) g) v u = 1)
    (hd : dist (vertexPoint (N * M) v) z + 4 / (N * M : ℕ) ≤ ρ) :
    (⟪latticePoint u - latticePoint v, w.direction⟫_ℝ = 0 ∧ ∃ up,
        latticePoint u - latticePoint v =
          sideSgn up • EuclideanSpace.single (axisIndex w.axisR) (1 : ℝ)) ∨
      (⟪latticePoint u - latticePoint v, w.direction⟫_ℝ = 1 / 2 ∧ ∃ a p,
        (p = w.axisA ∨ p = w.axisB) ∧
        ((a = v ∧ u = p.normal.translate a) ∨ (a = u ∧ v = p.normal.translate a)) ∧
        ∀ b, decide (0 < g (vertexPoint (N * M) a + (1 / (2 * (N * M : ℕ)) : ℝ) •
          (EuclideanSpace.single (axisIndex p) (1 : ℝ) +
            sideSgn b • EuclideanSpace.single (axisIndex w.axisR) (1 : ℝ)))) =
          (b == w.rising)) := by
  obtain ⟨s, -, -, hb, -, -⟩ :=
    (hP.fineCubes hM).exists_of_interfaceChain_ne_zero (σ := sampledSign (N * M) g)
      (show interfaceChain (fineCubes M P) _ v u ≠ 0 by omega)
  obtain ⟨p, a, V, hV, hstep, hends, hda⟩ : ∃ (p : Plane) (a : Vertex) (V : ℤ),
      interfaceChain (fineCubes M P) (sampledSign (N * M) g) a (p.normal.translate a) = V ∧
      latticePoint u - latticePoint v =
        (V : ℝ) • EuclideanSpace.single (axisIndex p) (1 : ℝ) ∧
      (((a = v ∧ u = p.normal.translate a) ∧ V = 1) ∨
        ((a = u ∧ v = p.normal.translate a) ∧ V = -1)) ∧
      dist (vertexPoint (N * M) a) (vertexPoint (N * M) v) ≤ 1 / (N * M : ℕ) := by
    obtain ⟨p, hp | hp⟩ := exists_axis_of_adjacent (adjacent_of_boundary_ne_zero hb)
    · subst hp
      exact ⟨p, v, 1, hvu, by simp [latticePoint_translate_sub], .inl ⟨⟨rfl, rfl⟩, rfl⟩,
        by rw [dist_self]; positivity⟩
    · subst hp
      refine ⟨p, u, -1, by rw [interfaceChain_swap, hvu], ?_, .inr ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
      · rw [Int.cast_neg, Int.cast_one, neg_smul, one_smul, ← latticePoint_translate_sub p u,
          neg_sub]
      · rw [dist_comm, dist_eq_norm, vertexPoint, vertexPoint, ← smul_sub, norm_smul,
          latticePoint_translate_sub]
        simp
  by_cases hpr : p = w.axisR
  · subst hpr
    left
    refine ⟨?_, ?_⟩
    · rw [hstep, w.inner_direction]
      simp [axisIndex_ne w.ne_ar, axisIndex_ne w.ne_br]
    · rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [⟨true, by simpa [sideSgn] using hstep⟩, ⟨false, by simpa [sideSgn] using hstep⟩]
  right
  obtain ⟨q, hpq⟩ : ∃ q, (p = w.axisA ∧ q = w.axisB) ∨ (p = w.axisB ∧ q = w.axisA) := by
    rcases eq_or_eq_or_eq_of_ne w.ne_ab w.ne_ar w.ne_br p with h | h | h
    exacts [⟨_, .inl ⟨h, rfl⟩⟩, ⟨_, .inr ⟨h, rfl⟩⟩, absurd h hpr]
  obtain ⟨k, hk, hkr⟩ : ∃ k, q = sidePlane p k ∧ w.axisR = sidePlane p (!k) := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [exists_eq_sidePlane w.ne_ab w.ne_ar w.ne_br,
      exists_eq_sidePlane w.ne_ab.symm w.ne_br w.ne_ar]
  have hdz : dist (vertexPoint (N * M) a) z + 3 / (N * M : ℕ) ≤ ρ := by
    have e : (4 : ℝ) / (N * M : ℕ) = 3 / (N * M : ℕ) + 1 / (N * M : ℕ) := by ring
    linarith [dist_triangle (vertexPoint (N * M) a) (vertexPoint (N * M) v) z]
  have hn : (0 : ℝ) ≤ 1 / (N * M : ℕ) := by positivity
  have h3 : (3 : ℝ) / (N * M : ℕ) = 3 * (1 / (N * M : ℕ)) := by ring
  rcases w.outside_at_edge hN hM hk hkr hpq
    (show dist (vertexPoint (N * M) a) z ≤ ρ by linarith) with hc | ⟨-, hstr, hc⟩
  · rw [interfaceChain_eq_zero_of_const hc] at hV
    omega
  rw [interfaceChain_edge hc] at hV
  set y : Bool → Space := fun b => vertexPoint (N * M) a + (1 / (2 * (N * M : ℕ)) : ℝ) •
    (EuclideanSpace.single (axisIndex p) (1 : ℝ) +
      sideSgn b • EuclideanSpace.single (axisIndex w.axisR) (1 : ℝ))
  have hσ : ∀ b, sampledSign (N * M) g (edgeSquare p a k b) = decide (0 < g (y (!b))) :=
    fun b => by rw [sampledSign, latticeSpace_squareCentre, ← hkr]
  have hmono : sideSgn w.rising * g (y false) ≤ sideSgn w.rising * g (y true) := by
    have e : y true = y false + (1 / (N * M : ℕ) : ℝ) •
        EuclideanSpace.single (axisIndex w.axisR) (1 : ℝ) := by
      simp only [y, sideSgn, if_true, Bool.false_eq_true, if_false]
      module
    rw [e]
    refine w.sideSgn_mul_le hg hm hn ?_
    have := dist_centre_le (N * M) a p w.axisR false
    linarith [dist_triangle (y false) (vertexPoint (N * M) a) z]
  simp only [hσ, Bool.not_false, Bool.not_true, decide_eq_true_eq] at hV
  have hsigns : (∀ b, decide (0 < g (y b)) = (b == w.rising)) ∧
      V = (if w.rising then 1 else -1) *
        ((if k then -1 else 1) * if (if q = w.axisA then w.sideA else w.sideB) then 1 else -1) := by
    revert hV hmono
    cases w.rising <;> simp only [sideSgn, if_true, Bool.false_eq_true, if_false, Bool.forall_bool,
      beq_self_eq_true, decide_eq_true_eq] <;>
      by_cases ht : 0 < g (y true) <;> by_cases hf : 0 < g (y false) <;>
      simp only [ht, hf, if_true, if_false, sub_self, zero_mul, sub_zero, zero_sub] <;>
      intro hmono hV <;>
      first
      | (exfalso; rcases hends with ⟨-, h⟩ | ⟨-, h⟩ <;> omega)
      | (exfalso; linarith)
      | simp [← hV]
  have hVR : (V : ℝ) = sideSgn w.rising * (axisTurn p q *
      sideSgn (if q = w.axisA then w.sideA else w.sideB)) := by
    rw [hsigns.2, hk, axisTurn_sidePlane]
    simp only [sideSgn]
    push_cast
    split_ifs <;> simp
  refine ⟨?_, a, p, hpq.imp And.left And.left, hends.imp And.left And.left, hsigns.1⟩
  rw [hstep, w.inner_direction, hVR]
  have hAB := axisIndex_ne w.ne_ab
  have hτ : axisTurn w.axisA w.axisB * axisTurn w.axisA w.axisB = 1 := by
    unfold axisTurn
    split_ifs <;> norm_num
  have hr := sideSgn_mul_self w.rising
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, if_true, if_neg hAB.symm,
      if_neg w.ne_ab.symm, if_neg (hstr rfl), mul_one, mul_zero, sub_zero]
    linear_combination (axisTurn w.axisA w.axisB * axisTurn w.axisA w.axisB *
      (sideSgn w.sideB * sideSgn w.sideB) / 2) * hr + (sideSgn w.sideB * sideSgn w.sideB / 2) * hτ +
      (1 / 2 : ℝ) * sideSgn_mul_self w.sideB
  · simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, if_true, if_neg hAB,
      mul_one, mul_zero, zero_sub, axisTurn_swap w.ne_ab]
    linear_combination (axisTurn w.axisA w.axisB * axisTurn w.axisA w.axisB *
      (sideSgn w.sideA * sideSgn w.sideA) / 2) * hr + (sideSgn w.sideA * sideSgn w.sideA / 2) * hτ +
      (1 / 2 : ℝ) * sideSgn_mul_self w.sideA

/-- Twice the level of a vertex is an integer. -/
theorem exists_two_mul_inner (v : Vertex) :
    ∃ j : ℤ, 2 * ⟪latticePoint v, w.direction⟫_ℝ = j := by
  refine ⟨(if w.rising then 1 else -1) *
    (if axisIndex w.axisB = axisIndex w.axisA + 1 then 1 else -1) *
    ((if w.shape = .straight then 0 else if w.sideB then 1 else -1) * normalCoord w.axisA v -
      (if w.sideA then 1 else -1) * normalCoord w.axisB v), ?_⟩
  rw [w.inner_direction]
  have e : ∀ q, latticePoint v (axisIndex q) = normalCoord q v := fun q => by
    cases q <;> simp [latticePoint, axisIndex, normalCoord]
  simp only [e, sideSgn, axisTurn, Int.cast_mul, Int.cast_sub, apply_ite Int.cast, Int.cast_one,
    Int.cast_neg, Int.cast_zero]
  ring

/-- Points of the edge of the corner at one level agree on the two axes. -/
theorem eq_of_onEdge (hN : 0 < N) {x x' : Space}
    (hx : w.shape.OnEdge (w.offA x) (w.offB x)) (hx' : w.shape.OnEdge (w.offA x') (w.offB x'))
    (hl : ⟪x, w.direction⟫_ℝ = ⟪x', w.direction⟫_ℝ) :
    x (axisIndex w.axisA) = x' (axisIndex w.axisA) ∧
      x (axisIndex w.axisB) = x' (axisIndex w.axisB) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hs : ∀ b, sideSgn b ≠ 0 := fun b => by cases b <;> simp [sideSgn]
  rw [w.inner_direction, w.inner_direction,
    mul_right_inj' (by intro h; simpa [h] using w.abs_factor)] at hl
  suffices h : w.offA x = w.offA x' ∧ w.offB x = w.offB x' by
    simp only [offA, offB, mul_right_inj' (hs _), sub_left_inj, mul_left_inj' hN'] at h
    exact h
  revert hx hx' hl
  cases hsh : w.shape <;>
    simp only [CornerShape.OnEdge, if_true, reduceCtorEq, if_false, zero_mul, zero_sub,
      neg_inj, mul_right_inj' (hs _)] <;> intro hx hx' hl
  · exact ⟨hx.trans hx'.symm, by simp only [offB, hl]⟩
  all_goals
    have hd : w.offA x - w.offA x' = w.offB x - w.offB x' := by
      simp only [offA, offB]
      linear_combination (N : ℝ) * sideSgn w.sideA * sideSgn w.sideB * hl -
        N * sideSgn w.sideA * (x (axisIndex w.axisA) - x' (axisIndex w.axisA)) *
          sideSgn_mul_self w.sideB +
        N * sideSgn w.sideB * (x (axisIndex w.axisB) - x' (axisIndex w.axisB)) *
          sideSgn_mul_self w.sideA
    rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hx' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;>
      constructor <;> linarith

/-- **Each level is crossed at one vertex** in a window. -/
theorem eq_of_crossing (hN : 0 < N) (hM : 0 < M) (hP : IsTwoSided P) (hg : Differentiable ℝ g)
    (hm : 0 ≤ m) (hn : 16 / (N * M : ℕ) ≤ ρ) {v u v' u' : Vertex} {c : ℝ}
    (hvu : interfaceChain (fineCubes M P) (sampledSign (N * M) g) v u = 1)
    (hvu' : interfaceChain (fineCubes M P) (sampledSign (N * M) g) v' u' = 1)
    (hd : dist (vertexPoint (N * M) v) z ≤ ρ / 4)
    (hd' : dist (vertexPoint (N * M) v') z ≤ ρ / 4)
    (h₁ : ⟪vertexPoint (N * M) v, w.direction⟫_ℝ ≤ c)
    (h₂ : c < ⟪vertexPoint (N * M) u, w.direction⟫_ℝ)
    (h₁' : ⟪vertexPoint (N * M) v', w.direction⟫_ℝ ≤ c)
    (h₂' : c < ⟪vertexPoint (N * M) u', w.direction⟫_ℝ) : v = v' := by
  set n : ℕ := N * M with hnn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.mul_pos hN hM)
  set μ : ℝ := (n : ℝ)⁻¹
  have hμ : 0 < μ := inv_pos.2 hn0
  have h16 : (16 : ℝ) / n = 16 * μ := div_eq_mul_inv _ _
  rw [h16] at hn
  have hclose : ∀ {v u : Vertex}, interfaceChain (fineCubes M P) (sampledSign n g) v u = 1 →
      dist (vertexPoint n v) z ≤ ρ / 4 → ⟪vertexPoint n v, w.direction⟫_ℝ ≤ c →
      c < ⟪vertexPoint n u, w.direction⟫_ℝ →
      (∃ j : ℤ, 2 * ⟪latticePoint v, w.direction⟫_ℝ = j ∧ (j : ℝ) ≤ 2 * (c / μ) ∧
        2 * (c / μ) < j + 1) ∧
      ⟪latticePoint u - latticePoint v, w.direction⟫_ℝ = 1 / 2 ∧
      dist (vertexPoint n u) z ≤ ρ ∧ ∃ a p, (p = w.axisA ∨ p = w.axisB) ∧
        ((a = v ∧ u = p.normal.translate a) ∨ (a = u ∧ v = p.normal.translate a)) ∧
        dist (vertexPoint n a) z ≤ ρ / 4 + μ ∧
        ∀ b, decide (0 < g (vertexPoint n a + (1 / (2 * n) : ℝ) •
          (EuclideanSpace.single (axisIndex p) (1 : ℝ) +
            sideSgn b • EuclideanSpace.single (axisIndex w.axisR) (1 : ℝ)))) =
          (b == w.rising) := by
    intro v u hvu hd h₁ h₂
    simp only [vertexPoint, real_inner_smul_left] at h₁ h₂
    rcases w.step hN hM hP hg hm hvu (by
      have : (4 : ℝ) / n = 4 * μ := div_eq_mul_inv _ _
      rw [← hnn, this]
      linarith [dist_nonneg (x := vertexPoint n v) (y := z)]) with
      ⟨h0, -⟩ | ⟨hhalf, a, p, hp, hends, hsign⟩
    · rw [inner_sub_left, sub_eq_zero] at h0
      rw [h0] at h₂
      linarith
    obtain ⟨j, hj⟩ := w.exists_two_mul_inner v
    have hone : ∀ (q : Plane) (b : Vertex),
        dist (vertexPoint n (q.normal.translate b)) (vertexPoint n b) = μ := fun q b => by
      rw [dist_eq_norm, vertexPoint, vertexPoint, ← smul_sub, latticePoint_translate_sub]
      simp [norm_smul, μ]
    refine ⟨⟨j, hj, ?_, ?_⟩, hhalf, ?_, a, p, hp, hends, ?_, hsign⟩
    · rw [← hj, mul_le_mul_iff_of_pos_left two_pos, le_div_iff₀ hμ, mul_comm]
      exact h₁
    · rw [inner_sub_left] at hhalf
      rw [show (j : ℝ) + 1 = 2 * ⟪latticePoint u, w.direction⟫_ℝ by linarith,
        mul_lt_mul_iff_of_pos_left two_pos, div_lt_iff₀ hμ, mul_comm]
      exact h₂
    · rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith [dist_triangle (vertexPoint n (p.normal.translate a)) (vertexPoint n a) z,
          hone p a]
      · linarith [dist_triangle_left (vertexPoint n a) z (vertexPoint n (p.normal.translate a)),
          hone p a]
    · rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith
      · linarith [dist_triangle_left (vertexPoint n a) z (vertexPoint n (p.normal.translate a)),
          hone p a]
  obtain ⟨⟨j, hj, hj₁, hj₂⟩, hi, hdu, a, p, hp, hends, hda, hsign⟩ := hclose hvu hd h₁ h₂
  obtain ⟨⟨j', hj', hj₁', hj₂'⟩, hi', hdu', a', p', hp', hends', hda', hsign'⟩ :=
    hclose hvu' hd' h₁' h₂'
  obtain rfl : j = j' := by
    have k₁ : (j : ℝ) < j' + 1 := by linarith
    have k₂ : (j' : ℝ) < j + 1 := by linarith
    norm_cast at k₁ k₂
    omega
  rw [inner_sub_left] at hi hi'
  have hedge : ∀ {x y : Vertex}, interfaceChain (fineCubes M P) (sampledSign n g) x y ≠ 0 →
      dist (vertexPoint n x) z ≤ ρ →
      w.shape.OnEdge (w.offA (vertexPoint n x)) (w.offB (vertexPoint n x)) := fun hne hxz => by
    simpa only [offA, offB, pointCoord_latticeCoords] using
      onEdge_of_mem w.outside (vertexPoint_mem_interfaceSet hP hN hM hne) hxz
  have hsame : ∀ {x x' : Vertex},
      w.shape.OnEdge (w.offA (vertexPoint n x)) (w.offB (vertexPoint n x)) →
      w.shape.OnEdge (w.offA (vertexPoint n x')) (w.offB (vertexPoint n x')) →
      ⟪latticePoint x, w.direction⟫_ℝ = ⟪latticePoint x', w.direction⟫_ℝ →
      normalCoord w.axisA x = normalCoord w.axisA x' ∧
        normalCoord w.axisB x = normalCoord w.axisB x' := fun hx hx' hl => by
    have := w.eq_of_onEdge hN hx hx' (by simp only [vertexPoint, real_inner_smul_left, hl])
    simp only [vertexPoint_apply_axisIndex, div_left_inj' hn0.ne', Int.cast_inj] at this
    exact this
  have hne : ∀ {x y : Vertex}, interfaceChain (fineCubes M P) (sampledSign n g) x y = 1 →
      interfaceChain (fineCubes M P) (sampledSign n g) x y ≠ 0 ∧
        interfaceChain (fineCubes M P) (sampledSign n g) y x ≠ 0 := fun {x y} h => by
    rw [interfaceChain_swap (u := x) (v := y)] at *
    omega
  have hρ : ρ / 4 ≤ ρ := by linarith [dist_nonneg (x := vertexPoint n v) (y := z)]
  obtain ⟨hvA, hvB⟩ := hsame (hedge (hne hvu).1 (hd.trans hρ)) (hedge (hne hvu').1 (hd'.trans hρ))
    (by linarith)
  obtain ⟨huA, huB⟩ := hsame (hedge (hne hvu).2 hdu) (hedge (hne hvu').2 hdu') (by linarith)
  have hAB := w.ne_ab
  obtain ⟨rfl, haA, haB, heq⟩ : p = p' ∧ normalCoord w.axisA a = normalCoord w.axisA a' ∧
      normalCoord w.axisB a = normalCoord w.axisB a' ∧ (a = a' → v = v') := by
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hends' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [normalCoord_translate] at hvA hvB huA huB <;>
      rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl <;>
      simp only [if_true, if_neg hAB, if_neg hAB.symm] at hvA hvB huA huB <;>
      first
      | omega
      | exact ⟨rfl, by omega, by omega, fun e => by rw [e]⟩
  refine heq (by_contra fun hne' => ?_)
  have hr : normalCoord w.axisR a ≠ normalCoord w.axisR a' := fun e =>
    hne' (ext_normalCoord fun q => by
      rcases eq_or_eq_or_eq_of_ne w.ne_ab w.ne_ar w.ne_br q with rfl | rfl | rfl
      exacts [haA, haB, e])
  -- the signs above the lower edge and below the higher one differ from those of the function
  have key : ∀ {a a' : Vertex}, dist (vertexPoint n a) z ≤ ρ / 4 + μ →
      dist (vertexPoint n a') z ≤ ρ / 4 + μ →
      (∀ b, decide (0 < g (vertexPoint n a + (1 / (2 * n) : ℝ) •
        (EuclideanSpace.single (axisIndex p) (1 : ℝ) +
          sideSgn b • EuclideanSpace.single (axisIndex w.axisR) (1 : ℝ)))) = (b == w.rising)) →
      (∀ b, decide (0 < g (vertexPoint n a' + (1 / (2 * n) : ℝ) •
        (EuclideanSpace.single (axisIndex p) (1 : ℝ) +
          sideSgn b • EuclideanSpace.single (axisIndex w.axisR) (1 : ℝ)))) = (b == w.rising)) →
      normalCoord w.axisA a = normalCoord w.axisA a' →
      normalCoord w.axisB a = normalCoord w.axisB a' →
      normalCoord w.axisR a < normalCoord w.axisR a' → False := by
    intro a a' hda hda' hsign hsign' hA hB hlt
    set t : ℝ := ((normalCoord w.axisR a' : ℝ) - normalCoord w.axisR a - 1) / n
    have ht : 0 ≤ t := by
      have : (normalCoord w.axisR a : ℝ) + 1 ≤ normalCoord w.axisR a' := by exact_mod_cast hlt
      exact div_nonneg (by linarith) hn0.le
    set eR : Space := EuclideanSpace.single (axisIndex w.axisR) (1 : ℝ)
    have hy : vertexPoint n a' + (1 / (2 * n) : ℝ) •
          (EuclideanSpace.single (axisIndex p) (1 : ℝ) + sideSgn false • eR) =
        vertexPoint n a + (1 / (2 * n) : ℝ) •
          (EuclideanSpace.single (axisIndex p) (1 : ℝ) + sideSgn true • eR) + t • eR := by
      have e : vertexPoint n a' = vertexPoint n a +
          (((normalCoord w.axisR a' : ℝ) - normalCoord w.axisR a) / n) • eR := by
        ext i
        obtain ⟨q, rfl⟩ : ∃ q, axisIndex q = i := by
          fin_cases i
          exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
        simp only [PiLp.add_apply, PiLp.smul_apply, vertexPoint_apply_axisIndex, eR,
          PiLp.single_apply, smul_eq_mul]
        rcases eq_or_eq_or_eq_of_ne w.ne_ab w.ne_ar w.ne_br q with rfl | rfl | rfl
        · simp [axisIndex_ne w.ne_ar, hA]
        · simp [axisIndex_ne w.ne_br, hB]
        · simp
          ring
      rw [e]
      simp only [t, sideSgn, if_true, Bool.false_eq_true, if_false]
      match_scalars <;> field_simp
      ring
    have h1 : dist (vertexPoint n a + (1 / (2 * n) : ℝ) •
        (EuclideanSpace.single (axisIndex p) (1 : ℝ) + sideSgn true • eR)) (vertexPoint n a) ≤ μ :=
      (dist_centre_le n a p w.axisR true).trans_eq (one_div _)
    have hspan : t ≤ dist (vertexPoint n a') (vertexPoint n a) := by
      refine le_trans ?_ ((le_abs_self _).trans (PiLp.norm_apply_le (p := 2)
        (vertexPoint n a' - vertexPoint n a) (axisIndex w.axisR) |>.trans_eq
          (dist_eq_norm _ _).symm))
      rw [PiLp.sub_apply, vertexPoint_apply_axisIndex, vertexPoint_apply_axisIndex, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hn0.le
    have hle := w.sideSgn_mul_le hg hm ht (y := vertexPoint n a + (1 / (2 * n) : ℝ) •
      (EuclideanSpace.single (axisIndex p) (1 : ℝ) + sideSgn true • eR)) (by
        linarith [dist_triangle (vertexPoint n a + (1 / (2 * n) : ℝ) •
          (EuclideanSpace.single (axisIndex p) (1 : ℝ) + sideSgn true • eR)) (vertexPoint n a) z,
          dist_triangle_right (vertexPoint n a') (vertexPoint n a) z])
    rw [← hy] at hle
    have k₁ := hsign true
    have k₂ := hsign' false
    revert hle k₁ k₂
    cases w.rising <;> simp [sideSgn] <;> intros <;> linarith
  rcases lt_or_gt_of_ne hr with h | h
  · exact key hda hda' hsign hsign' haA haB h
  · exact key hda' hda hsign' hsign haA.symm haB.symm h

end CurveWindow

end FloerLinks.Lattice

end
