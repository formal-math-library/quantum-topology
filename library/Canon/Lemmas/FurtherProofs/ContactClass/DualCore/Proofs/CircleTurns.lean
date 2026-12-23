/-
The number of turns of a map to the circle along the parallels of a tube.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.LoopConjugation
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Tube

/-!
# Turns along the parallels of a tube

A map of a space to the circle passes the cut of the circle some number of times between two near
points.  These jumps are a local cocycle, whose value on a loop is the number of turns of the map.
The parallels of a tube without its core are freely homotopic, so that a local cocycle has conjugate
values on them, and a map to the circle turns equally often along all of them.

## Main definitions

* `FurtherProofs.ContactClass.DualCore.cutJump`

## Main results

* `FurtherProofs.ContactClass.DualCore.holonomy_cutJump`: the value is the number of turns.
* `FurtherProofs.ContactClass.DualCore.PuncturedTube.exists_conj_parallel`
* `FurtherProofs.ContactClass.DualCore.PuncturedTube.exists_degree`
-/

open scoped Real
open Set Filter Topology Function IsLocalCocycle

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

section Jumps

variable {X : Type*} [TopologicalSpace X] {u : X → Circle}

/-- The number of times that a map to the circle passes its cut between two near points. -/
def cutJump (u : X → Circle) (x y : X) : ℤ :=
  round ((Complex.arg (u x) - Complex.arg (u y)) / (2 * π))

omit [TopologicalSpace X] in
/-- The jump read off from the arguments up to a small error. -/
theorem cutJump_eq {x y : X} {b : ℝ} {m : ℤ}
    (h : Complex.arg (u x) - Complex.arg (u y) = b + m * (2 * π)) (hb : |b| < π) :
    cutJump u x y = m := by
  have h2 := abs_lt.1 hb
  rw [cutJump, round_eq_iff, h, add_div, mul_div_cancel_right₀ _ (by positivity)]
  have h3 : -(1 / 2) < b / (2 * π) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h4 : b / (2 * π) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  constructor <;> linarith

/-- At near points the arguments differ by little up to a multiple of `2π`. -/
theorem eventually_arg_sub (hu : Continuous u) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∃ (b : ℝ) (m : ℤ),
      Complex.arg (u x) - Complex.arg (u y) = b + m * (2 * π) ∧ |b| < ε := by
  have h0 : Continuous fun y => u x / u y := continuous_const.div' hu
  have h1 : ContinuousAt (fun y => Complex.arg (u x / u y : Circle)) x := by
    refine (Complex.continuousAt_arg ?_).comp (f := fun y => ((u x / u y : Circle) : ℂ))
      (continuous_subtype_val.comp h0).continuousAt
    simp
  have h2 : Complex.arg (u x / u x : Circle) = 0 := by simp
  filter_upwards [h1.eventually (eventually_abs_sub_lt _ hε)] with y hy
  have h3 : Circle.exp (Complex.arg (u x) - Complex.arg (u y)) =
      Circle.exp (Complex.arg (u x / u y : Circle)) := by
    rw [Circle.exp_sub, Circle.exp_arg, Circle.exp_arg, Circle.exp_arg]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h3
  exact ⟨_, m, hm, by simpa [h2] using hy⟩

/-- The jumps modulo `n` are a local cocycle. -/
theorem isLocalCocycle_cutJump (hu : Continuous u) (n : ℕ) :
    IsLocalCocycle fun x y => Multiplicative.ofAdd ((cutJump u x y : ℤ) : ZMod n) where
  self x := by simp [cutJump]
  trans x := by
    filter_upwards [eventually_arg_sub hu x (half_pos Real.pi_pos)] with y hy
    filter_upwards [eventually_arg_sub hu y (half_pos Real.pi_pos)] with z hz
    obtain ⟨b, m, h, hb⟩ := hy
    obtain ⟨b', m', h', hb'⟩ := hz
    have h2 : Complex.arg (u x) - Complex.arg (u z) = (b + b') + (m + m' : ℤ) * (2 * π) := by
      push_cast
      linarith
    rw [cutJump_eq h (by linarith [Real.pi_pos]), cutJump_eq h' (by linarith [Real.pi_pos]),
      cutJump_eq h2 ((abs_add_le b b').trans_lt (by linarith)), Int.cast_add, ofAdd_add]

/-- The value of the jumps on a loop is its number of turns. -/
theorem holonomy_cutJump (hu : Continuous u) (n : ℕ) {x : X} (l : Path x x) {θ : unitInterval → ℝ}
    (hθ : Continuous θ) (hθu : ∀ t, Circle.exp (θ t) = u (l t)) {d : ℤ}
    (hd : θ 1 - θ 0 = d * (2 * π)) :
    (isLocalCocycle_cutJump hu n).holonomy x (Path.Homotopic.Quotient.mk l) =
      Multiplicative.ofAdd (-(d : ZMod n)) := by
  have h1 : ∀ t, ∃ m : ℤ, Complex.arg (u (l t)) = θ t + m * (2 * π) := fun t =>
    Circle.exp_eq_exp.1 (by rw [hθu, Circle.exp_arg])
  choose m hm using h1
  have h2 : Follows (fun x y => Multiplicative.ofAdd ((cutJump u x y : ℤ) : ZMod n)) l
      fun t => Multiplicative.ofAdd ((m t : ℤ) : ZMod n) := fun s => by
    filter_upwards [hθ.continuousAt.eventually (eventually_abs_sub_lt _ Real.pi_pos)] with s' hs'
    have h3 : Complex.arg (u (l s)) - Complex.arg (u (l s')) =
        (θ s - θ s') + (m s - m s' : ℤ) * (2 * π) := by
      rw [hm, hm]
      push_cast
      ring
    rw [cutJump_eq h3 (by rwa [abs_sub_comm]), smul_eq_mul, ← ofAdd_add]
    simp
  rw [holonomy_eq_of_follows _ h2]
  have h3 : m 1 - m 0 = -d := by
    have h4 := hm 1
    rw [l.target, ← l.source, hm 0] at h4
    have h5 : ((m 1 - m 0 : ℤ) : ℝ) * (2 * π) = (-d : ℤ) * (2 * π) := by
      push_cast
      linarith
    exact_mod_cast mul_right_cancel₀ (by positivity) h5
  rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, ← Int.cast_sub, h3, Int.cast_neg]

end Jumps

section Parallels

variable {X : Type*} [TopologicalSpace X]

/-- The punctured disc is the image of a half-plane under the exponential, so it is path
connected. -/
theorem PuncturedDisc.pathConnectedSpace : PathConnectedSpace PuncturedDisc := by
  have h1 : PathConnectedSpace {z : ℂ | z.re ≤ 0} := isPathConnected_iff_pathConnectedSpace.1
    ((convex_halfSpace_re_le 0).isPathConnected ⟨0, by simp⟩)
  let e : {z : ℂ | z.re ≤ 0} → PuncturedDisc := fun z => ⟨Complex.exp z,
    by rw [Complex.norm_exp, Real.exp_le_one_iff]; exact z.2, Complex.exp_ne_zero _⟩
  refine Surjective.pathConnectedSpace (f := e) (fun w => ⟨⟨Complex.log w, ?_⟩, ?_⟩) ?_
  · rw [mem_ofPred_eq, Complex.log_re]
    exact Real.log_nonpos (norm_nonneg _) w.2.1
  · exact Subtype.ext (Complex.exp_log w.2.2)
  · exact (by fun_prop : Continuous fun z : {z : ℂ | z.re ≤ 0} => Complex.exp z).subtype_mk _

/-- The values of a cocycle on two parallels of a tube are conjugate. -/
theorem PuncturedTube.exists_conj_parallel (j : PuncturedTube X) {G : Type*} [Group G]
    {ψ : X → X → G} (hψ : IsLocalCocycle ψ) (p p' : ℝ × PuncturedDisc) :
    ∃ g, hψ.holonomy _ (Path.Homotopic.Quotient.mk (j.parallel p')) =
      g * hψ.holonomy _ (Path.Homotopic.Quotient.mk (j.parallel p)) * g⁻¹ := by
  have := PuncturedDisc.pathConnectedSpace
  let σ := PathConnectedSpace.somePath p p'
  let τ := σ.map j.continuous_toFun
  obtain ⟨w, hw, -⟩ := hψ.exists_follows τ.continuous (1 : G)
  let K : C(unitInterval × unitInterval, X) :=
    ⟨fun q => j.toFun ((σ q.2).1 + 2 * π * q.1, (σ q.2).2), j.continuous_toFun.comp (by fun_prop)⟩
  refine ⟨_, hψ.holonomy_eq_conj_of_homotopy K (fun t => ?_) (fun t => ?_) (fun r => ?_)
    (fun r => ?_) hw⟩
  · simp [K, PuncturedTube.parallel]
  · simp [K, PuncturedTube.parallel]
  · simp [K, τ]
  · simp [K, τ, j.periodic]

/-- A map to the circle has the same number of turns along all parallels. -/
theorem PuncturedTube.exists_degree (j : PuncturedTube X) {u : X → Circle} (hu : Continuous u) :
    ∃ d : ℤ, ∀ p, ∃ θ : unitInterval → ℝ, Continuous θ ∧
      (∀ t, Circle.exp (θ t) = u (j.parallel p t)) ∧ θ 1 - θ 0 = d * (2 * π) := by
  have h1 : ∀ p, ∃ (d : ℤ) (θ : unitInterval → ℝ), Continuous θ ∧
      (∀ t, Circle.exp (θ t) = u (j.parallel p t)) ∧ θ 1 - θ 0 = d * (2 * π) := fun p => by
    let l := j.parallel p
    have hl : u (l 1) = u (l 0) := by rw [l.source, l.target]
    obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (u (l 0))
    let θ := Circle.isCoveringMap_exp.liftPath ⟨fun t => u (l t), hu.comp l.continuous⟩ e₀ he₀.symm
    have hθ : ∀ t, Circle.exp (θ t) = u (l t) := fun t =>
      congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ e₀ _) t
    obtain ⟨d, hd⟩ := Circle.exp_eq_exp.1 ((hθ 1).trans (hl.trans (hθ 0).symm))
    exact ⟨d, θ, θ.continuous, hθ, by rw [hd, add_sub_cancel_left]⟩
  choose d θ h1 h2 h3 using h1
  refine ⟨d (0, .ofCircle 1), fun p => ⟨θ p, h1 p, h2 p, ?_⟩⟩
  obtain ⟨g, hg⟩ := j.exists_conj_parallel (isLocalCocycle_cutJump hu 0) p (0, .ofCircle 1)
  rw [holonomy_cutJump hu 0 _ (h1 _) (h2 _) (h3 _), holonomy_cutJump hu 0 _ (h1 _) (h2 _) (h3 _),
    mul_comm g, mul_inv_cancel_right, Equiv.apply_eq_iff_eq, neg_inj] at hg
  rw [h3 p, show d (0, .ofCircle 1) = d p from hg]

end Parallels

end FurtherProofs.ContactClass.DualCore

end
