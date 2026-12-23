/-
Link homotopy of closed curves is an equivalence and is carried along by injective maps.
-/
import Canon.Knot.LinkHomotopy
import Mathlib.Topology.Order.ProjIcc

/-!
# Basic rules for link homotopy of closed curves

Link homotopy is symmetric and transitive, a constant homotopy of periodic continuous disjoint
curves is one, and an injective continuous map carries link homotopies to link homotopies.
-/

open Set Real

namespace Knot.LinkHomotopic

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {m : ℕ}
  {γ γ' γ'' : Fin m → ℝ → M}

/-- Continuous periodic curves with disjoint images are link-homotopic to themselves. -/
theorem refl (hc : ∀ i, Continuous (γ i)) (hp : ∀ i, Function.Periodic (γ i) (2 * π))
    (hd : ∀ i j, i ≠ j → ∀ s t, γ i s ≠ γ j t) : LinkHomotopic γ γ :=
  ⟨fun i w => γ i w.2, fun i => (hc i).comp continuous_snd, fun i _ t => hp i t, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => hd⟩

/-- Link homotopy is symmetric. -/
theorem symm (h : LinkHomotopic γ γ') : LinkHomotopic γ' γ := by
  obtain ⟨F, hc, hp, h0, h1, hd⟩ := h
  refine ⟨fun i w => F i (1 - w.1, w.2), fun i => (hc i).comp (by fun_prop),
    fun i u t => hp i _ t, fun i t => ?_, fun i t => ?_, fun u hu i j hij s t => hd (1 - u) ?_ i j hij s t⟩
  · simp [h1]
  · simp [h0]
  · exact ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- Link homotopy is transitive. -/
theorem trans (h : LinkHomotopic γ γ') (h' : LinkHomotopic γ' γ'') : LinkHomotopic γ γ'' := by
  obtain ⟨F, hc, hp, h0, h1, hd⟩ := h
  obtain ⟨G, hc', hp', h0', h1', hd'⟩ := h'
  refine ⟨fun i w => if w.1 ≤ 1 / 2 then F i (2 * w.1, w.2) else G i (2 * w.1 - 1, w.2),
    fun i => Continuous.if_le ((hc i).comp (by fun_prop)) ((hc' i).comp (by fun_prop))
      continuous_fst continuous_const fun w hw => ?_,
    fun i u t => ?_, fun i t => ?_, fun i t => ?_, fun u hu i j hij s t => ?_⟩
  · norm_num [hw, h1, h0']
  · dsimp only; split_ifs <;> simp [hp, hp']
  · norm_num [h0]
  · norm_num [h1']
  · dsimp only
    split_ifs with hu'
    · exact hd _ ⟨by linarith [hu.1], by linarith⟩ i j hij s t
    · exact hd' _ ⟨by linarith [not_le.1 hu'], by linarith [hu.2]⟩ i j hij s t

/-- A continuous map that is injective carries link homotopies along. -/
theorem map (h : LinkHomotopic γ γ') {f : M → M'} (hf : Continuous f) (hinj : Function.Injective f) :
    LinkHomotopic (fun i t => f (γ i t)) fun i t => f (γ' i t) := by
  obtain ⟨F, hc, hp, h0, h1, hd⟩ := h
  exact ⟨fun i w => f (F i w), fun i => hf.comp (hc i), fun i u t => by simp [hp],
    fun i t => by simp [h0], fun i t => by simp [h1],
    fun u hu i j hij s t e => hd u hu i j hij s t (hinj e)⟩

/-- The curves at the ends of a link homotopy are continuous, periodic and disjoint. -/
theorem left_props (h : LinkHomotopic γ γ') :
    (∀ i, Continuous (γ i)) ∧ (∀ i, Function.Periodic (γ i) (2 * π)) ∧
      ∀ i j, i ≠ j → ∀ s t, γ i s ≠ γ j t := by
  obtain ⟨F, hc, hp, h0, -, hd⟩ := h
  refine ⟨fun i => ?_, fun i t => by simp [← h0, hp], fun i j hij s t => ?_⟩
  · simpa [Function.comp_def, h0] using (hc i).comp (Continuous.prodMk_right (0 : ℝ))
  · simpa [h0] using hd 0 (left_mem_Icc.2 zero_le_one) i j hij s t

end Knot.LinkHomotopic
