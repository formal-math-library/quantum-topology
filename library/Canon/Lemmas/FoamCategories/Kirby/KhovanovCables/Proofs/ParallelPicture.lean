/-
Drawn links that run along parallels of a plane diagram.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ArcGrid
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.StrandParameters
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LaneRuns

/-!
# Pictures of parallels

A drawn link runs along parallels of the curves of a plane diagram, at the heights of these curves.
It may leave some of them for short times away from the crossings.  Then its crossings are those of
the parallels, in a grid for each crossing of the plane diagram.

## Main definitions

* `FoamCat.ribbonPoint`: the points over the parallels.
* `FoamCat.IsParallelPicture`: such drawn links.

## Main results

* `FoamCat.IsParallelPicture.isSingle`: away from the crossings nothing else lies over a parallel.
* `FoamCat.IsParallelPicture.exists_arcGrid`: the grid of a crossing.
-/

noncomputable section

open Canon.LinkHomology Diagram Set Filter KhRTwo
open scoped ContDiff Topology

namespace FoamCat

variable {r : ℕ}

/-- The point of the height `z i θ` over the parallel at the level `s` of the curve `i`. -/
def ribbonPoint (D : PlaneDiagram r) (z : Fin r → ℝ → ℝ) (i : Fin r) (s θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[parallel (D i) s θ 0, parallel (D i) s θ 1, z i θ]

theorem upSign_mul_self (up : Bool) : upSign up * upSign up = 1 := by
  cases up <;> norm_num [upSign]

theorem abs_upSign (up : Bool) : |upSign up| = 1 := by
  cases up <;> norm_num [upSign]

/-- **The drawn link runs along the parallels** of the curves of `D` at the levels `lev i a` for
`a < m i`, at the heights `z`, at all parameters outside `G i a`, which is away from the crossings.
There it has no other points but between two neighbouring parallels that it leaves. -/
structure IsParallelPicture (Z : Canon.DrawnDiagram) (D : PlaneDiagram r) (z : Fin r → ℝ → ℝ)
    (ε δ : ℝ) (m : Fin r → ℕ) (lev : Fin r → ℕ → ℝ) (G : Fin r → ℕ → Set ℝ) : Prop where
  grid : IsFamilyGrid D z ε δ
  contDiff : ∀ i, ContDiff ℝ ∞ (z i)
  periodic : ∀ i, Function.Periodic (z i) (2 * Real.pi)
  height_lt : ∀ i j a b, D.IsCrossingParam i j a b → D.IsOver i a → z j b < z i a
  abs_le : ∀ i, ∀ a < m i, |lev i a| ≤ ε
  lev_lt : ∀ i a b, a < b → b < m i → lev i b < lev i a
  mem : ∀ i, ∀ a < m i, ∀ θ ∉ G i a, ribbonPoint D z i (lev i a) θ ∈ Z.link.image
  exists_level : ∀ P ∈ Z.link.image, ∃ i, ∃ a < m i, ∃ s θ, ribbonPoint D z i s θ = P ∧
    (s = lev i a ∨ a + 1 < m i ∧ s ∈ Icc (lev i (a + 1)) (lev i a) ∧ θ ∈ G i a ∩ G i (a + 1))
  clear : ∀ i a, ∀ θ ∈ G i a, ∀ j b c, D.IsCrossingParam i j b c → δ < |θ - b|

variable {Z : Canon.DrawnDiagram} {D : PlaneDiagram r} {z : Fin r → ℝ → ℝ} {ε δ : ℝ}
  {m : Fin r → ℕ} {lev : Fin r → ℕ → ℝ} {G : Fin r → ℕ → Set ℝ} {i i' : Fin r} {s s' θ θ' : ℝ}

theorem planePoint_ribbonPoint :
    planePoint (ribbonPoint D z i s θ) = (parallel (D i) s θ 0, parallel (D i) s θ 1) := rfl

theorem planePoint_ribbonPoint_eq_iff :
    planePoint (ribbonPoint D z i s θ) = planePoint (ribbonPoint D z i' s' θ') ↔
      parallel (D i) s θ = parallel (D i') s' θ' := by
  rw [planePoint_ribbonPoint, planePoint_ribbonPoint, Prod.mk.injEq]
  constructor
  · rintro ⟨h0, h1⟩
    ext j
    fin_cases j <;> assumption
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

theorem contDiff_ribbonPoint (hz : ContDiff ℝ ∞ (z i)) (s : ℝ) :
    ContDiff ℝ ∞ (ribbonPoint D z i s) := by
  have h := contDiff_parallel_right (D.contDiff i) s
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact contDiff_euclidean.1 h 0
  · exact contDiff_euclidean.1 h 1
  · exact hz

namespace IsParallelPicture

variable (h : IsParallelPicture Z D z ε δ m lev G)
include h

theorem ribbonPoint_eq_of_sameParam (s : ℝ) (hp : SameParam i i' θ θ') :
    ribbonPoint D z i s θ = ribbonPoint D z i' s θ' := by
  obtain ⟨rfl, k, hk⟩ := hp
  obtain rfl : θ = θ' + k * (2 * Real.pi) := by linarith
  have h1 := (parallel_periodic (D.periodic i) s).int_mul k θ'
  have h2 := (h.periodic i).int_mul k θ'
  rw [ribbonPoint, ribbonPoint, h1, h2]

/-- The upper branch at a crossing is the higher one. -/
theorem isOver_iff {a b : ℝ} (hab : D.IsCrossingParam i i' a b) :
    D.IsOver i a ↔ z i' b < z i a := by
  refine ⟨h.height_lt _ _ _ _ hab, fun hlt => ?_⟩
  by_contra ho
  exact (h.height_lt _ _ _ _ hab.symm ((D.isOver_xor hab.symm.1 hab.symm.2).2 ho)).not_gt hlt

theorem height_ne {a b : ℝ} (hab : D.IsCrossingParam i i' a b) : z i a ≠ z i' b := fun he => by
  by_cases ho : D.IsOver i a
  · exact (h.height_lt _ _ _ _ hab ho).ne' he
  · exact (h.height_lt _ _ _ _ hab.symm ((D.isOver_xor hab.symm.1 hab.symm.2).2 ho)).ne he

theorem exists_eq_ribbonPoint {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ Z.link.image) :
    ∃ i s θ, |s| ≤ ε ∧ ribbonPoint D z i s θ = P ∧
      ((∀ a, θ ∉ G i a) → ∃ a < m i, s = lev i a) := by
  obtain ⟨i, a, ha, s, θ, hP, rfl | ⟨ha', hs, hθ⟩⟩ := h.exists_level P hP
  · exact ⟨i, _, θ, h.abs_le i a ha, hP, fun _ => ⟨a, ha, rfl⟩⟩
  · exact ⟨i, s, θ, _root_.abs_le.2 ⟨(_root_.abs_le.1 (h.abs_le i _ ha')).1.trans hs.1,
      hs.2.trans (_root_.abs_le.1 (h.abs_le i a ha)).2⟩, hP, fun h' => absurd hθ.1 (h' a)⟩

/-- Away from the crossings no other point of the link lies over a parallel. -/
theorem isSingle (hs : |s| ≤ ε) (hθ : ∀ j a b, D.IsCrossingParam i j a b → δ ≤ |θ - a|) :
    IsSingle Z (ribbonPoint D z i s θ) := by
  intro Q hQ hQ'
  obtain ⟨j, s', θ', hs', rfl, -⟩ := h.exists_eq_ribbonPoint hQ
  rcases h.grid.complete _ _ _ _ _ _ hs hs' (planePoint_ribbonPoint_eq_iff.1 hQ').symm with
    ⟨rfl, hp⟩ | ⟨a, b, hab, ha, -⟩
  · exact (h.ribbonPoint_eq_of_sameParam s hp).symm
  · exact absurd ha (hθ _ _ _ hab).not_gt

/-- The window of a crossing is outside the exceptional parameters. -/
theorem notMem_of_abs_sub_le {a b : ℝ} (hab : D.IsCrossingParam i i' a b) (hθ : |θ - a| ≤ δ)
    (n : ℕ) : θ ∉ G i n := fun hG => (h.clear i n θ hG i' a b hab).not_ge hθ

/-- Over a window of a crossing only the parallels of the two curves lie over each other. -/
theorem exists_parallel_eq {a b : ℝ} (hab : D.IsCrossingParam i i' a b) (hs : |s| ≤ ε)
    (hθ : |θ - a| ≤ δ) {Q : EuclideanSpace ℝ (Fin 3)} (hQ : Q ∈ Z.link.image)
    (hQ' : planePoint Q = planePoint (ribbonPoint D z i s θ)) (hne : Q ≠ ribbonPoint D z i s θ) :
    |θ - a| < δ ∧ ∃ n < m i', ∃ θ', |θ' - b| < δ ∧ Q = ribbonPoint D z i' (lev i' n) θ' ∧
      parallel (D i) s θ = parallel (D i') (lev i' n) θ' := by
  obtain ⟨j, s', θ', hs', rfl, hlev⟩ := h.exists_eq_ribbonPoint hQ
  have hpar := (planePoint_ribbonPoint_eq_iff.1 hQ').symm
  rcases h.grid.complete _ _ _ _ _ _ hs hs' hpar with ⟨rfl, hp⟩ | ⟨a', b', hab', ha', hb'⟩
  · exact absurd (h.ribbonPoint_eq_of_sameParam s hp).symm hne
  obtain rfl : a' = a := by
    by_contra hne'
    have h1 := h.grid.separated _ _ _ _ _ _ _ hab' hab hne'
    have h2 := abs_sub_le a' θ a
    rw [abs_sub_comm a' θ] at h2
    linarith [h.grid.δ_pos]
  obtain ⟨rfl, k, hk⟩ := hab'.sameParam hab
  obtain ⟨n, hn, rfl⟩ := hlev fun n hG => (h.clear _ n θ' hG _ _ _ hab'.symm).not_gt hb'
  have hp : SameParam j j θ' (θ' - k * (2 * Real.pi)) := ⟨rfl, k, by ring⟩
  have he := h.ribbonPoint_eq_of_sameParam (lev j n) hp
  refine ⟨ha', n, hn, θ' - k * (2 * Real.pi), ?_, he, ?_⟩
  · rwa [show θ' - k * (2 * Real.pi) - b = θ' - b' by linarith]
  · rw [hpar]
    exact planePoint_ribbonPoint_eq_iff.1 (congrArg planePoint he)

/-- The parallel number `a` from the left of the curve `i`, run through upwards from the parameter
`α` on. -/
def _root_.FoamCat.parallelTrack (D : PlaneDiagram r) (z : Fin r → ℝ → ℝ) (m : Fin r → ℕ)
    (lev : Fin r → ℕ → ℝ) (i : Fin r) (up : Bool) (α : ℝ) (a : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ribbonPoint D z i (lev i (laneIndex (m i) up a)) (α + upSign up * t)

theorem upSign_mul_lev_lt (up : Bool) {a b : ℕ} (hab : a < b) (hb : b < m i) :
    upSign up * lev i (laneIndex (m i) up b) < upSign up * lev i (laneIndex (m i) up a) := by
  cases up
  · have := h.lev_lt i (m i - 1 - b) (m i - 1 - a) (by omega) (by omega)
    simpa [upSign, laneIndex] using this
  · simpa [upSign, laneIndex] using h.lev_lt i a b hab hb

/-- The parallels of the other curve are passed in the order of their numbers. -/
theorem mul_lt_mul_of_parallel_eq {α β σ : ℝ} (hab : D.IsCrossingParam i i' α β) (up : Bool)
    (hdet : 0 < σ * upSign up * planeDet (deriv (D i) α) (deriv (D i') β)) (hs : |s| ≤ ε)
    {a b : ℕ} (hlt : a < b) (hb : b < m i') {q q' : ℝ × ℝ} (hq : |q.1 - α| < δ ∧ |q.2 - β| < δ ∧
      parallel (D i) s q.1 = parallel (D i') (lev i' (laneIndex (m i') up a)) q.2)
    (hq' : |q'.1 - α| < δ ∧ |q'.2 - β| < δ ∧
      parallel (D i) s q'.1 = parallel (D i') (lev i' (laneIndex (m i') up b)) q'.2) :
    σ * q.1 < σ * q'.1 := by
  have h1 := h.upSign_mul_lev_lt up hlt hb
  have ha := h.abs_le i' _ (laneIndex_lt up (hlt.trans hb))
  have hb := h.abs_le i' _ (laneIndex_lt up hb)
  have h2 : 0 < upSign up * (q'.1 - q.1) * planeDet (deriv (D i) α) (deriv (D i') β) := by
    cases up
    · have := h.grid.monotone i i' α β hab _ _ _ _ _ _ _ hs ha hb hq.1 hq.2.1 hq'.1 hq'.2.1
        hq.2.2 hq'.2.2 (by simpa [upSign] using h1)
      simp only [upSign, Bool.false_eq_true, if_false]
      linarith
    · have := h.grid.monotone i i' α β hab _ _ _ _ _ _ _ hs hb ha hq'.1 hq'.2.1 hq.1 hq.2.1
        hq'.2.2 hq.2.2 (by simpa [upSign] using h1)
      simpa [upSign] using this
  have h3 := mul_pos hdet h2
  have h4 : 0 < (σ * (q'.1 - q.1)) *
      (upSign up * planeDet (deriv (D i) α) (deriv (D i') β)) ^ 2 := by
    refine h3.trans_eq ?_
    ring
  linarith [pos_of_mul_pos_left h4 (sq_nonneg _)]

/-- The parallels are curves along the drawn link. -/
theorem isTrack {α β : ℝ} (hab : D.IsCrossingParam i i' α β) (up : Bool) {a : ℕ} (ha : a < m i)
    {S : Set ℝ} (hS : ∀ t, |t| < δ → ∀ n < m i', ∀ θ', |θ' - β| < δ →
      parallel (D i) (lev i (laneIndex (m i) up a)) (α + upSign up * t) =
        parallel (D i') (lev i' n) θ' → t ∈ S) :
    IsTrack Z (parallelTrack D z m lev i up α a) δ S := by
  have habs : ∀ t : ℝ, |α + upSign up * t - α| = |t| := fun t => by
    rw [add_sub_cancel_left, abs_mul, abs_upSign, one_mul]
  refine ⟨(contDiff_ribbonPoint (h.contDiff i) _).comp
    (contDiff_const.add (contDiff_const.mul contDiff_id)), fun t ht => ?_,
    fun t ht htS Q hQ hQ' => ?_⟩
  · exact h.mem i _ (laneIndex_lt up ha) _
      (h.notMem_of_abs_sub_le hab ((habs t).trans_le (_root_.abs_le.2 ht)) _)
  · by_contra hne
    obtain ⟨h1, n, hn, θ', h2, -, h3⟩ := h.exists_parallel_eq hab
      (h.abs_le i _ (laneIndex_lt up ha)) ((habs t).trans_le (_root_.abs_le.2 ht)) hQ hQ' hne
    exact htS (hS t ((habs t).symm.trans_lt h1) n hn θ' h2 h3)

omit h in
theorem planePoint_deriv_parallelTrack (hz : ContDiff ℝ ∞ (z i)) (up : Bool) (α t : ℝ) (a : ℕ) :
    planePoint (deriv (parallelTrack D z m lev i up α a) t) =
      (upSign up * deriv (parallel (D i) (lev i (laneIndex (m i) up a))) (α + upSign up * t) 0,
        upSign up * deriv (parallel (D i) (lev i (laneIndex (m i) up a)))
          (α + upSign up * t) 1) := by
  have h1 := (((contDiff_parallel_right (D.contDiff i)
    (lev i (laneIndex (m i) up a))).differentiable (by simp) (α + upSign up * t)).hasDerivAt.scomp t
      (((hasDerivAt_id t).const_mul (upSign up)).const_add α))
  have h2 : DifferentiableAt ℝ (parallelTrack D z m lev i up α a) t :=
    ((contDiff_ribbonPoint hz _).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))).differentiable (by simp) t
  have h3 : ∀ j : Fin 2, deriv (parallelTrack D z m lev i up α a) t (j.castSucc) =
      upSign up * deriv (parallel (D i) (lev i (laneIndex (m i) up a))) (α + upSign up * t) j := by
    intro j
    rw [deriv_euclidean_apply h2]
    have h4 := ((EuclideanSpace.proj j :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h1).deriv
    refine Eq.trans (congrArg (fun f => deriv f t) ?_) (h4.trans ?_)
    · funext u
      fin_cases j <;> rfl
    · simp
  exact Prod.ext (h3 0) (h3 1)

/-- **The grid of the parallels at a crossing.** -/
theorem exists_arcGrid [Nonempty (CodeArc Z.diagram)] {α β : ℝ} (hab : D.IsCrossingParam i i' α β)
    (up up' o : Bool)
    (hdet : 0 < upSign up * upSign up' * planeDet (deriv (D i) α) (deriv (D i') β))
    (ho : o = true ↔ D.IsOver i α) :
    ∃ ξ η : ℕ → ℕ → CodeArc Z.diagram,
      (∀ a < m i, ξ a 0 = arcOver Z (planePoint (parallelTrack D z m lev i up α a (-δ))) ∧
        ξ a (m i') = arcOver Z (planePoint (parallelTrack D z m lev i up α a δ))) ∧
      (∀ b < m i', η b (m i) = arcOver Z (planePoint (parallelTrack D z m lev i' up' β b (-δ))) ∧
        η b 0 = arcOver Z (planePoint (parallelTrack D z m lev i' up' β b δ))) ∧
      ∀ a < m i, ∀ b < m i', ∃ c θ θ', |θ - α| < δ ∧ |θ' - β| < δ ∧
        parallel (D i) (lev i (laneIndex (m i) up a)) θ =
          parallel (D i') (lev i' (laneIndex (m i') up' b)) θ' ∧
        Z.drawing.crossingPoint c =
          planePoint (ribbonPoint D z i (lev i (laneIndex (m i) up a)) θ) ∧
        (∃ s, HasSlots Z (parallelTrack D z m lev i up θ a) (parallelTrack D z m lev i' up' θ' b)
          c s) ∧
        ∀ s, HasSlots Z (parallelTrack D z m lev i up θ a)
          (parallelTrack D z m lev i' up' θ' b) c s →
            IsCornered Z.diagram c s o ![ξ a b, η b (a + 1), ξ a (b + 1), η b a] := by
  have hq : ∀ a b, ∃ q : ℝ × ℝ, a < m i → b < m i' → (|q.1 - α| < δ ∧ |q.2 - β| < δ ∧
      parallel (D i) (lev i (laneIndex (m i) up a)) q.1 =
        parallel (D i') (lev i' (laneIndex (m i') up' b)) q.2) ∧
      ∀ q' : ℝ × ℝ, |q'.1 - α| < δ → |q'.2 - β| < δ →
        parallel (D i) (lev i (laneIndex (m i) up a)) q'.1 =
          parallel (D i') (lev i' (laneIndex (m i') up' b)) q'.2 → q' = q := fun a b => by
    by_cases hh : a < m i ∧ b < m i'
    · obtain ⟨q, hq, hq'⟩ := h.grid.existsUnique i i' α β hab _ _
        (h.abs_le i _ (laneIndex_lt up hh.1)) (h.abs_le i' _ (laneIndex_lt up' hh.2))
      exact ⟨q, fun _ _ => ⟨hq, fun q' h1 h2 h3 => hq' q' ⟨h1, h2, h3⟩⟩⟩
    · exact ⟨0, fun ha hb => absurd ⟨ha, hb⟩ hh⟩
  choose q hq using hq
  have hσ : ∀ (up : Bool) (x : ℝ), upSign up * (upSign up * x) = x := fun up x => by
    rw [← mul_assoc, upSign_mul_self, one_mul]
  have hX : ∀ a b, α + upSign up * (upSign up * ((q a b).1 - α)) = (q a b).1 := fun a b => by
    rw [hσ, add_sub_cancel]
  have hY : ∀ a b, β + upSign up' * (upSign up' * ((q a b).2 - β)) = (q a b).2 := fun a b => by
    rw [hσ, add_sub_cancel]
  have hh : ∀ t t', |t - α| < δ → |t' - β| < δ → (z i' t' < z i t ↔ z i' β < z i α) :=
    fun t t' ht ht' => h.grid.height i' i β α hab.symm t' t ht' ht
  have hdet' : 0 < -upSign up' * upSign up * planeDet (deriv (D i') β) (deriv (D i) α) := by
    rw [planeDet_swap]
    linarith
  obtain ⟨ξ, η, h1, h2, h3⟩ := FoamCat.exists_arcGrid (Z := Z) (A := m i) (B := m i')
    (γ := parallelTrack D z m lev i up α) (κ := parallelTrack D z m lev i' up' β) h.grid.δ_pos
    (X := fun a b => upSign up * ((q a b).1 - α)) (Y := fun a b => upSign up' * ((q a b).2 - β))
    (o := o)
    (fun a ha => h.isTrack hab up ha fun t ht n hn θ' hθ' heq => by
      refine ⟨laneIndex (m i') up' n, laneIndex_lt up' hn, ?_⟩
      have := ((hq a _ ha (laneIndex_lt up' hn)).2 (α + upSign up * t, θ') ?_ hθ' ?_)
      · rw [← this, add_sub_cancel_left, hσ]
      · simpa [abs_mul, abs_upSign] using ht
      · rwa [laneIndex_laneIndex up' hn])
    (fun b hb => h.isTrack hab.symm up' hb fun t ht n hn θ' hθ' heq => by
      refine ⟨laneIndex (m i) up n, laneIndex_lt up hn, ?_⟩
      have := ((hq _ b (laneIndex_lt up hn) hb).2 (θ', β + upSign up' * t) hθ' ?_ ?_)
      · rw [← this, add_sub_cancel_left, hσ]
      · simpa [abs_mul, abs_upSign] using ht
      · rw [laneIndex_laneIndex up hn]
        exact heq.symm)
    (fun a ha b hb => by
      rw [abs_mul, abs_mul, abs_upSign, abs_upSign, one_mul, one_mul]
      exact ⟨(hq a b ha hb).1.1, (hq a b ha hb).1.2.1⟩)
    (fun a ha b b' hbb hb' => by
      have := h.mul_lt_mul_of_parallel_eq hab up' hdet (h.abs_le i _ (laneIndex_lt up ha)) hbb hb'
        (hq a b ha (hbb.trans hb')).1 (hq a b' ha hb').1
      linarith)
    (fun b hb a a' haa ha' => by
      obtain ⟨e1, e2, e3⟩ := (hq a b (haa.trans ha') hb).1
      obtain ⟨e1', e2', e3'⟩ := (hq a' b ha' hb).1
      have := h.mul_lt_mul_of_parallel_eq hab.symm up hdet' (h.abs_le i' _ (laneIndex_lt up' hb))
        haa ha' (q := (q a b).swap) (q' := (q a' b).swap) ⟨e2, e1, e3.symm⟩ ⟨e2', e1', e3'.symm⟩
      simp only [Prod.fst_swap] at this
      linarith)
    (fun a ha b hb => by
      obtain ⟨e1, e2, e3⟩ := (hq a b ha hb).1
      refine ⟨?_, fun he => ?_, ?_, ?_⟩
      · rw [parallelTrack, parallelTrack, hX, hY]
        exact planePoint_ribbonPoint_eq_iff.2 e3
      · have he' := congrFun (congrArg (WithLp.ofLp) he) 2
        rw [parallelTrack, parallelTrack, hX, hY] at he'
        have he'' : z i (q a b).1 = z i' (q a b).2 := he'
        have h5 := h.grid.height i i' α β hab _ _ e1 e2
        have h6 := hh _ _ e1 e2
        rw [he''] at h5 h6
        rcases (h.height_ne hab).lt_or_gt with h7 | h7
        · exact lt_irrefl _ (h5.2 h7)
        · exact lt_irrefl _ (h6.2 h7)
      · rw [parallelTrack, parallelTrack, hX, hY, ho, h.isOver_iff hab]
        exact hh _ _ e1 e2
      · rw [planePoint_deriv_parallelTrack (h.contDiff i),
          planePoint_deriv_parallelTrack (h.contDiff i'), hX, hY]
        have h5 := mul_pos hdet (h.grid.planeDet_pos i i' α β hab _ _ _ _
          (h.abs_le i _ (laneIndex_lt up ha)) (h.abs_le i' _ (laneIndex_lt up' hb)) e1 e2)
        refine pos_of_mul_pos_left (b := planeDet (deriv (D i) α) (deriv (D i') β) ^ 2)
          (h5.trans_eq ?_) (sq_nonneg _)
        simp only [Canon.Link.planeCross, planeDet]
        ring)
  refine ⟨ξ, η, h1, h2, fun a ha b hb => ?_⟩
  obtain ⟨c, hc, hc'⟩ := h3 a ha b hb
  obtain ⟨e1, e2, e3⟩ := (hq a b ha hb).1
  rw [parallelTrack, hX] at hc
  have htrack : ∀ (i : Fin r) (up : Bool) (α x : ℝ) (a : ℕ),
      (fun t => parallelTrack D z m lev i up α a (upSign up * (x - α) + t)) =
        parallelTrack D z m lev i up x a := by
    intro i up α x a
    funext t
    rw [parallelTrack, mul_add, hσ, ← add_assoc, add_sub_cancel]
    rfl
  rw [htrack, htrack] at hc'
  exact ⟨c, _, _, e1, e2, e3, hc, hc'⟩

end IsParallelPicture

end FoamCat

end
