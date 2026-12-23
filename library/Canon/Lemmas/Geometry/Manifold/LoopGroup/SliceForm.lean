/-
The two-form on connections in a slice, in the language of Sobolev functions.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Mean
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Linearisation
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LoopSlice
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LoopVariation

/-!
# The two-form in a slice, by pairings

For based functions with skew-adjoint values the two-form on connections, on sums of infinitesimal
gauge directions and of variations, consists of pairings of orders `s` and `s - 1` and of its
values on the variations.  The pairings make sense for every `s > 1/2`.

## Main definitions

* `LoopGauge.slicePairing`: the pairing part of the two-form.

## Main results

* `LoopGauge.vals_infAct`: the values of the infinitesimal action.
* `LoopGauge.slicePairing_incl`: the pairings of a higher order.
* `LoopGauge.loopTwoForm_eq_slicePairing`: the two-form.
-/

open Function Set MeasureTheory SobolevCircle QuasiHamiltonian

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A]

variable {T : ℝ} [hT : Fact (0 < T)] {r s : ℝ}

/-- The infinitesimal action at a function with skew-adjoint values is `[v, a] - v'`. -/
theorem vals_infAct (hr : 1 / 2 < r) (h1 : 1 / 2 < r - 1) {v : Vec A r}
    (hv : Vec.map (starMap A) v = -v) (a : Vec A (r - 1)) (x : AddCircle T) :
    Vec.vals h1 (infAct T hr a v) x =
      (commutatorMap A) (Vec.vals hr v x) (Vec.vals h1 a x) - Vec.vals h1 (Vec.deriv T v) x := by
  rw [infAct_apply, hv]
  simp only [map_neg, map_sub, map_add, neg_apply, ContinuousMap.sub_apply,
    ContinuousMap.add_apply, ContinuousMap.neg_apply, Vec.vals_bilin _ _ _ h1, _root_.sub_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
  abel

/-- The pairing part of the two-form in a slice on `(η, α)` and `(θ, β)`. -/
def slicePairing (T : ℝ) [Fact (0 < T)] (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s)
    (a : Vec A (s - 1)) (η : Vec A s) (α : Vec A (s - 1)) (θ : Vec A s) (β : Vec A (s - 1)) : ℝ :=
  -Vec.mean (Vec.bilin B hs (abs_sub_one_le hs) η (infAct T hs a θ)) -
    Vec.mean (Vec.bilin B hs (abs_sub_one_le hs) η β) +
    Vec.mean (Vec.bilin B hs (abs_sub_one_le hs) θ α)

/-- The pairings may be computed in a higher order. -/
theorem slicePairing_incl (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) (hr : 1 / 2 < r) (h : s ≤ r)
    (a : Vec A (r - 1)) (η θ : Vec A r) (α β : Vec A (r - 1)) :
    slicePairing T B hs (Vec.incl (sub_le_sub_right h 1) a) (Vec.incl h η)
        (Vec.incl (sub_le_sub_right h 1) α) (Vec.incl h θ) (Vec.incl (sub_le_sub_right h 1) β) =
      slicePairing T B hr a η α θ β := by
  have h1 : |s - 1| ≤ r := (abs_sub_one_le hs).trans h
  have hrr : |r| ≤ r := abs_self_le hr
  have e : infAct T hs (Vec.incl (sub_le_sub_right h 1) a) (Vec.incl h θ) =
      Vec.incl (sub_le_sub_right h 1) (infAct T hr a θ) := by
    simp only [infAct_apply, map_sub, map_add, Vec.incl_bilin _ hr h1 (abs_sub_one_le hr),
      Vec.deriv_incl, ← Vec.incl_map, Vec.bilin_incl _ hr hs h1 (abs_sub_one_le hs) h]
  simp only [slicePairing, e,
    Vec.mean_bilin_incl B hr hs (abs_sub_one_le hr) (abs_sub_one_le hs) h1 h]

omit hT

/-- **The two-form in a slice.** -/
theorem loopTwoForm_eq_slicePairing (B : A →L[ℝ] A →L[ℝ] ℝ)
    (hs' : ∀ a b, B a b = B b a)
    (hr : 1 / 2 < r) (h1 : 1 / 2 < r - 1) (a α β : Vec A (r - 1))
    (hinv : ∀ (t : AddCircle (1 : ℝ)) b c, B (commutatorMap A (Vec.vals h1 a t) b) c +
      B b (commutatorMap A (Vec.vals h1 a t) c) = 0)
    {η θ : Vec A r}
    (hη : Vec.map (starMap A) η = -η) (hθ : Vec.map (starMap A) θ = -θ)
    (hη0 : Vec.vals (T := 1) hr η 0 = 0) (hθ0 : Vec.vals (T := 1) hr θ 0 = 0) {x y : ℝ → A}
    (hx : IsVariation (commutatorMap A) (fun t => Vec.vals (T := 1) h1 a t)
      (fun t => Vec.vals (T := 1) h1 α t) x)
    (hy : IsVariation (commutatorMap A) (fun t => Vec.vals (T := 1) h1 a t)
      (fun t => Vec.vals (T := 1) h1 β t) y) :
    loopTwoForm B (fun t => -Vec.vals (T := 1) hr η t + x t)
        (fun t => Vec.vals (T := 1) h1 (infAct 1 hr a η + α) t)
        (fun t => -Vec.vals (T := 1) hr θ t + y t)
        (fun t => Vec.vals (T := 1) h1 (infAct 1 hr a θ + β) t) =
      slicePairing 1 B hr a η α θ β +
        loopTwoForm B x (fun t => Vec.vals (T := 1) h1 α t) y
          fun t => Vec.vals (T := 1) h1 β t := by
  have hc : ∀ {ρ : ℝ} (hρ : 1 / 2 < ρ) (v : Vec A ρ),
      Continuous fun t : ℝ => Vec.vals (T := 1) hρ v t := fun hρ v =>
    (map_continuous _).comp (AddCircle.continuous_mk' 1)
  have hper : ∀ v : Vec A r, Vec.vals (T := 1) hr v 0 = 0 →
      Vec.vals (T := 1) hr v ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := fun v hv => by
    rw [AddCircle.coe_period, hv]
  have h := loopTwoForm_slice (br := commutatorMap A) (B := B)
    (fun a b => by simp [commutatorMap]) hs' (fun t => hinv t)
    (A := fun t => Vec.vals (T := 1) h1 a t) (hc h1 a).continuousOn (hc h1 α).continuousOn
    (hc h1 β).continuousOn hx hy
    (η := fun t => Vec.vals (T := 1) hr η t) (ηd := fun t => Vec.vals h1 (Vec.deriv 1 η) t)
    (θ := fun t => Vec.vals (T := 1) hr θ t) (θd := fun t => Vec.vals h1 (Vec.deriv 1 θ) t)
    (hc hr η).continuousOn (hc h1 _).continuousOn (fun t _ => Vec.hasDerivAt_vals h1 hr η t)
    (by simpa using hη0) (hper η hη0)
    (hc hr θ).continuousOn (hc h1 _).continuousOn (fun t _ => Vec.hasDerivAt_vals h1 hr θ t)
    (by simpa using hθ0) (hper θ hθ0)
  have hδ : ∀ {v : Vec A r}, Vec.map (starMap A) v = -v → ∀ γ : Vec A (r - 1),
      (fun t : ℝ => Vec.vals (T := 1) h1 (infAct 1 hr a v + γ) t) =
        (fun t : ℝ => (commutatorMap A) (Vec.vals hr v t) (Vec.vals h1 a t) -
          Vec.vals h1 (Vec.deriv 1 v) t) + fun t : ℝ => Vec.vals h1 γ t := fun hv γ =>
    funext fun t => by simp [vals_infAct hr h1 hv]; rfl
  have hp : ∀ (v : Vec A r) (γ : Vec A (r - 1)),
      Vec.mean (Vec.bilin B hr (abs_sub_one_le hr) v γ) =
        ∫ t in (0 : ℝ)..1, B (Vec.vals h1 γ (t : AddCircle (1 : ℝ))) (Vec.vals hr v t) :=
    fun v γ => by
      rw [Vec.mean_bilin_eq_integral (T := 1) B hr h1, inv_one, one_smul]
      exact intervalIntegral.integral_congr fun t _ => hs' _ _
  rw [hδ hη, hδ hθ, slicePairing, hp, hp, hp]
  refine h.trans ?_
  congr 1
  refine congrArg₂ (· + ·) (congrArg (fun z => -z - _) ?_) rfl
  exact intervalIntegral.integral_congr fun t _ => by simp [vals_infAct hr h1 hθ]

end LoopGauge
