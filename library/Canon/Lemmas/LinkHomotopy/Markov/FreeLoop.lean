/-
Closed curves of loops and their free homotopies inside a set.
-/
import Canon.Knot.LinkHomotopy
import Canon.Lemmas.LinkHomotopy.Relation.Algebra
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Free homotopy of loops inside a set

A loop gives a closed curve of period `2π`.  Homotopic loops give freely homotopic curves, and so
do the two ways of composing two paths to a loop.  Curves moved each inside a set of its own, the
sets being disjoint, are link-homotopic.

## Main definitions and results

* `LinkHomotopy.loopCurve`, `LinkHomotopy.curveLoop`: loops and closed curves.
* `LinkHomotopy.LoopHomotopic`: free homotopy inside a set.
* `LinkHomotopy.LoopHomotopic.linkHomotopic`: curves moved in disjoint sets.
-/

open Set Real
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

variable {X : Type*} [TopologicalSpace X] {x y : X} {S : Set X} {f g h : ℝ → X}

/-- The closed curve of period `2π` of a loop. -/
def loopCurve (γ : Path x x) (θ : ℝ) : X :=
  γ.extend (Int.fract (θ / (2 * π)))

/-- The closed curves of a continuous family of loops form a continuous family. -/
theorem continuous_loopCurve_family {ι : Type*} [TopologicalSpace ι] {a : ι → X}
    (γ : ∀ u, Path (a u) (a u)) (hγ : Continuous fun w : ι × I => γ w.1 w.2) :
    Continuous fun w : ι × ℝ => loopCurve (γ w.1) w.2 := by
  have hc := Path.continuous_uncurry_extend_of_continuous_family γ hγ
  exact (ContinuousOn.comp_fract' (f := fun u t => (γ u).extend t) hc.continuousOn
    fun u => by simp).comp (continuous_fst.prodMk (continuous_snd.div_const _))

/-- The closed curve of a loop is continuous. -/
theorem continuous_loopCurve (γ : Path x x) : Continuous (loopCurve γ) :=
  (continuous_loopCurve_family (fun _ : Unit => γ) (γ.continuous.comp continuous_snd)).comp
    (Continuous.prodMk_right ())

/-- The closed curve of a loop has period `2π`. -/
theorem periodic_loopCurve (γ : Path x x) : Function.Periodic (loopCurve γ) (2 * π) := fun θ => by
  simp only [loopCurve]
  rw [add_div, div_self (by positivity), Int.fract_add_one]

/-- The closed curve of a loop runs in every set that contains the loop. -/
theorem loopCurve_mem {γ : Path x x} (hγ : ∀ t, γ t ∈ S) (θ : ℝ) : loopCurve γ θ ∈ S := by
  rw [loopCurve, Path.extend_apply _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]
  exact hγ _

/-- A closed curve as a loop at its value at zero. -/
def curveLoop (f : ℝ → X) (hc : Continuous f) (hp : Function.Periodic f (2 * π)) :
    Path (f 0) (f 0) where
  toFun t := f (t * (2 * π))
  continuous_toFun := hc.comp (by fun_prop)
  source' := by simp
  target' := by simpa using hp 0

/-- The closed curve of the loop of a closed curve is the curve. -/
theorem loopCurve_curveLoop (f : ℝ → X) (hc : Continuous f) (hp : Function.Periodic f (2 * π)) :
    loopCurve (curveLoop f hc hp) = f := by
  funext θ
  rw [loopCurve, Path.extend_apply _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]
  show f (Int.fract (θ / (2 * π)) * (2 * π)) = f θ
  rw [Int.fract, sub_mul, div_mul_cancel₀ _ (by positivity)]
  exact hp.sub_int_mul_eq _

/-- Closed curves are freely homotopic inside a set. -/
def LoopHomotopic (S : Set X) (f g : ℝ → X) : Prop :=
  ∃ F : ℝ × ℝ → X, Continuous F ∧ (∀ u t, F (u, t + 2 * π) = F (u, t)) ∧ (∀ w, F w ∈ S) ∧
    (∀ t, F (0, t) = f t) ∧ ∀ t, F (1, t) = g t

namespace LoopHomotopic

/-- Free homotopy inside a set is symmetric. -/
theorem symm (hfg : LoopHomotopic S f g) : LoopHomotopic S g f := by
  obtain ⟨F, hc, hp, hm, h0, h1⟩ := hfg
  exact ⟨fun w => F (1 - w.1, w.2), hc.comp (by fun_prop), fun u t => hp _ t, fun w => hm _,
    fun t => by simp [h1], fun t => by simp [h0]⟩

/-- Free homotopy inside a set is transitive. -/
theorem trans (hfg : LoopHomotopic S f g) (hgh : LoopHomotopic S g h) : LoopHomotopic S f h := by
  obtain ⟨F, hc, hp, hm, h0, h1⟩ := hfg
  obtain ⟨G, hc', hp', hm', h0', h1'⟩ := hgh
  refine ⟨fun w => if w.1 ≤ 1 / 2 then F (2 * w.1, w.2) else G (2 * w.1 - 1, w.2),
    Continuous.if_le (hc.comp (by fun_prop)) (hc'.comp (by fun_prop)) continuous_fst
      continuous_const fun w hw => by norm_num [hw, h1, h0'],
    fun u t => ?_, fun w => ?_, fun t => by norm_num [h0], fun t => by norm_num [h1']⟩
  · dsimp only; split_ifs <;> simp [hp, hp']
  · dsimp only
    split_ifs
    exacts [hm _, hm' _]

/-- Free homotopy inside a set is inherited by larger sets. -/
theorem mono {T : Set X} (hfg : LoopHomotopic S f g) (hST : S ⊆ T) : LoopHomotopic T f g := by
  obtain ⟨F, hc, hp, hm, h0, h1⟩ := hfg
  exact ⟨F, hc, hp, fun w => hST (hm w), h0, h1⟩

/-- A continuous closed curve inside a set is freely homotopic to itself there. -/
theorem refl (hc : Continuous f) (hp : Function.Periodic f (2 * π)) (hm : ∀ t, f t ∈ S) :
    LoopHomotopic S f f :=
  ⟨fun w => f w.2, hc.comp continuous_snd, fun _ t => hp t, fun w => hm w.2, fun _ => rfl,
    fun _ => rfl⟩

/-- Homotopic loops give freely homotopic curves. -/
theorem of_homotopicIn {γ γ' : Path x x} (hγ : γ.HomotopicIn S γ') :
    LoopHomotopic S (loopCurve γ) (loopCurve γ') := by
  obtain ⟨F, hF⟩ := hγ.exists_homotopy
  let P : ℝ → Path x x := fun u => (F.eval (projIcc 0 1 zero_le_one u))
  refine ⟨fun w => loopCurve (P w.1) w.2, continuous_loopCurve_family P ?_,
    fun u => periodic_loopCurve (P u), fun w => loopCurve_mem (fun t => hF _) w.2,
    fun t => ?_, fun t => ?_⟩
  · show Continuous fun w : ℝ × I => F (projIcc 0 1 zero_le_one w.1, w.2)
    fun_prop
  · show loopCurve (P 0) t = _
    rw [show P 0 = γ by simp [P]]
  · show loopCurve (P 1) t = _
    rw [show P 1 = γ' by simp [P]]

/-- A shift of the parameter is a free homotopy. -/
theorem shift (hc : Continuous f) (hp : Function.Periodic f (2 * π)) (hm : ∀ t, f t ∈ S) (a : ℝ) :
    LoopHomotopic S f fun t => f (t + a) :=
  ⟨fun w => f (w.2 + w.1 * a), hc.comp (by fun_prop),
    fun u t => by dsimp only; rw [add_right_comm, hp], fun w => hm _, fun t => by simp,
      fun t => by simp⟩

/-- The loops made of two paths in the two orders give freely homotopic curves. -/
theorem trans_comm {A : Path x y} {B : Path y x} (hA : ∀ t, A t ∈ S) (hB : ∀ t, B t ∈ S) :
    LoopHomotopic S (loopCurve (A.trans B)) (loopCurve (B.trans A)) := by
  convert shift (continuous_loopCurve _) (periodic_loopCurve _)
    (loopCurve_mem (Path.trans_mem hA hB)) π using 2 with θ
  simp only [loopCurve]
  rw [add_div, show π / (2 * π) = 1 / 2 by field_simp]
  set s := Int.fract (θ / (2 * π)) with hs
  have h0 : 0 ≤ s := Int.fract_nonneg _
  have h1 : s < 1 := Int.fract_lt_one _
  have e : θ / (2 * π) = s + ⌊θ / (2 * π)⌋ := (Int.fract_add_floor _).symm
  rcases lt_or_ge s (1 / 2) with h | h
  · rw [show Int.fract (θ / (2 * π) + 1 / 2) = s + 1 / 2 from
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊θ / (2 * π)⌋, by linarith⟩,
      Path.extend_trans_of_half_le A B (by linarith), Path.extend_trans_of_le_half B A h.le]
    congr 1
    ring
  · rw [show Int.fract (θ / (2 * π) + 1 / 2) = s - 1 / 2 from
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊θ / (2 * π)⌋ + 1, by push_cast; linarith⟩,
      Path.extend_trans_of_le_half A B (by linarith), Path.extend_trans_of_half_le B A h]
    congr 1
    ring

/-- A loop conjugated by a path gives a curve freely homotopic to the curve of the loop. -/
theorem conj {e : Path x y} {γ : Path y y} (he : ∀ t, e t ∈ S) (hγ : ∀ t, γ t ∈ S) :
    LoopHomotopic S (loopCurve ((e.trans γ).trans e.symm)) (loopCurve γ) := by
  have he' := Path.symm_mem he
  refine (trans_comm (Path.trans_mem he hγ) he').trans (of_homotopicIn ?_)
  exact (Path.HomotopicIn.assoc he' he hγ).symm.trans
    (((Path.HomotopicIn.symm_trans he).hcomp (.refl hγ)).trans (.refl_trans hγ))

/-- Curves moved each in a set of its own, the sets being disjoint, are link-homotopic. -/
theorem linkHomotopic {m : ℕ} {c c' : Fin m → ℝ → X} (A : Fin m → Set X)
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hc : ∀ i, LoopHomotopic (A i) (c i) (c' i)) :
    Knot.LinkHomotopic c c' := by
  choose F hF hp hm h0 h1 using hc
  exact ⟨F, hF, hp, h0, h1,
    fun u _ i j hij s t e => (hA i j hij).ne_of_mem (hm i (u, s)) (hm j (u, t)) e⟩

end LoopHomotopic

end LinkHomotopy

end
