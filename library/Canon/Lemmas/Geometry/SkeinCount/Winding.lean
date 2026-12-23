/-
The total angle turned by the centre lines of a framed link is an isotopy invariant.
-/
import Canon.Homfly.FramedSkein
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Winding of framed links with respect to a map to the circle

For a continuous map `π` from the manifold to the circle, the sum over the components of a framed
oriented link of the angle by which `π` turns along the centre line is invariant under isotopy.

* `Skein.turn_eq_of_lifts`: two angle functions of one loop turn by the same amount.
* `Skein.OrientedFramedLink.Isotopic.sum_turn_eq`: the invariance.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- Two continuous angle functions of one path in the circle turn by the same amount between two
parameters. -/
theorem turn_eq_of_lifts {g g' : ℝ → ℝ} (hg : Continuous g) (hg' : Continuous g')
    (h : ∀ s, Circle.exp (g s) = Circle.exp (g' s)) (x y : ℝ) :
    g y - g x = g' y - g' x := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h x)
  have hlift : g = fun s => g' s + m * (2 * Real.pi) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq hg (hg'.add continuous_const)
      (funext fun s => (h s).trans (Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩)) x hm
  rw [hlift]
  ring

/-- A continuous path in the circle has a continuous angle function. -/
theorem exists_lift (f : ℝ → Circle) (hf : Continuous f) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ s, Circle.exp (g s) = f s := by
  obtain ⟨c, hc⟩ := Circle.exp_surjective (f 0)
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩ 0 c hc
  exact ⟨G, G.continuous, congrFun hG⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Along an isotopy of bands each component keeps the angle that it turns. -/
theorem OrientedFramedLink.BandIsotopic.sum_turn_eq {π : M → Circle} (hπ : Continuous π)
    {L L' : OrientedFramedLink I M} (h : L.BandIsotopic L') {g : Fin L.1 → ℝ → ℝ}
    {g' : Fin L'.1 → ℝ → ℝ}
    (hg : ∀ i, Continuous (g i) ∧ ∀ s, Circle.exp (g i s) = π (L.2.1 i (s, 0)))
    (hg' : ∀ i, Continuous (g' i) ∧ ∀ s, Circle.exp (g' i s) = π (L'.2.1 i (s, 0))) :
    ∑ i, (g i 1 - g i 0) = ∑ i, (g' i 1 - g' i 0) := by
  obtain ⟨F, σ, e, hF, hband, -, h0, h1⟩ := h
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  have hf : Continuous fun p : ℝ × ℝ => π (F p.1 i (p.2, 0)) :=
    hπ.comp ((hF i).continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  obtain ⟨c, hc⟩ := Circle.exp_surjective (π (F 0 i (0, 0)))
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨_, hf⟩ ((0, 0) : ℝ × ℝ) c hc
  have hG' : ∀ u s : ℝ, Circle.exp (G (u, s)) = π (F u i (s, 0)) := fun u s => congrFun hG (u, s)
  have hper : ∀ u : Icc (0 : ℝ) 1, Circle.exp (G ((u : ℝ), 1) - G ((u : ℝ), 0)) = 1 := by
    intro u
    have hs := (hband u u.2).2.1 i 0 0
    rw [zero_add] at hs
    rw [Circle.exp_sub, hG', hG', hs, div_self']
  have hcst : (fun u : Icc (0 : ℝ) 1 => G ((u : ℝ), 1) - G ((u : ℝ), 0)) =
      fun _ => G ((0 : ℝ), 1) - G ((0 : ℝ), 0) := by
    have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    refine Circle.isCoveringMap_exp.eq_of_comp_eq ?_ continuous_const
      (funext fun u => (hper u).trans (hper ⟨0, left_mem_Icc.2 zero_le_one⟩).symm)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ rfl
    exact (G.continuous.comp (continuous_subtype_val.prodMk continuous_const)).sub
      (G.continuous.comp (continuous_subtype_val.prodMk continuous_const))
  have hu := congrFun hcst ⟨1, right_mem_Icc.2 zero_le_one⟩
  have ha : G ((0 : ℝ), 1) - G ((0 : ℝ), 0) = g i 1 - g i 0 := by
    refine turn_eq_of_lifts (g := fun s => G ((0 : ℝ), s))
      (G.continuous.comp (continuous_const.prodMk continuous_id)) (hg i).1 (fun s => ?_) 0 1
    rw [hG', h0, (hg i).2]
  have hb : G ((1 : ℝ), 1) - G ((1 : ℝ), 0) = g' (σ i) 1 - g' (σ i) 0 := by
    refine turn_eq_of_lifts (g := fun s => G ((1 : ℝ), s))
      (G.continuous.comp (continuous_const.prodMk continuous_id)) (hg' (σ i)).1 (fun s => ?_) 0 1
    rw [hG', h1, (hg' (σ i)).2, mul_zero]
  exact ha.symm.trans (hu.symm.trans hb)

/-- Isotopic framed oriented links turn by the same total angle. -/
theorem OrientedFramedLink.Isotopic.sum_turn_eq {π : M → Circle} (hπ : Continuous π)
    {L L' : OrientedFramedLink I M} (h : L.Isotopic L') :
    ∀ {g : Fin L.1 → ℝ → ℝ} {g' : Fin L'.1 → ℝ → ℝ},
      (∀ i, Continuous (g i) ∧ ∀ s, Circle.exp (g i s) = π (L.2.1 i (s, 0))) →
      (∀ i, Continuous (g' i) ∧ ∀ s, Circle.exp (g' i s) = π (L'.2.1 i (s, 0))) →
      ∑ i, (g i 1 - g i 0) = ∑ i, (g' i 1 - g' i 0) := by
  induction h with
  | rel x y hxy => exact fun hg hg' => hxy.sum_turn_eq hπ hg hg'
  | refl x =>
    exact fun hg hg' => Finset.sum_congr rfl fun i _ =>
      turn_eq_of_lifts (hg i).1 (hg' i).1 (fun s => (hg i).2 s |>.trans ((hg' i).2 s).symm) 0 1
  | symm x y _ ih => exact fun hg hg' => (ih hg' hg).symm
  | trans x y z _ _ ih₁ ih₂ =>
    intro g g' hg hg'
    have hy : ∀ i : Fin y.1, Continuous fun s => π (y.2.1 i (s, 0)) := fun i =>
      hπ.comp ((y.2.2.1 i).continuous.comp (continuous_id.prodMk continuous_const))
    choose k hk using fun i => exists_lift _ (hy i)
    exact (ih₁ hg hk).trans (ih₂ hk hg')

end Skein
