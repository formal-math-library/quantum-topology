import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Unframed
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Vectors

/-!
# Local sections of families of manifolds with walls

## Main results

* `HigherFusion.WalledFamily.IsManifold.exists_section`: through every point there is a section.
* `HigherFusion.WalledFamily.IsManifold.exists_tendsto_pos`: every point over a face of the cube is
  near points over its interior.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)

variable {Q : ParameterSpace}

/-- A family of manifolds lies over its parameters. -/
theorem WalledFamily.IsManifold.mem_base {W : WalledFamily Q} {B : Set Q.Point}
    (hW : W.IsManifold B) {w : Q.Points W.dim} (hw : w ∈ W.space) : w.2 ∈ B :=
  have ⟨_, _, _, h⟩ := hW.exists_isChartAt w hw
  (h.mem_space.self_of_nhds.1 hw).1

/-- **Local sections.**  Through every point of a family of manifolds with walls there is a
continuous local section. -/
theorem WalledFamily.IsManifold.exists_section {W : WalledFamily Q} {B : Set Q.Point}
    (hW : W.IsManifold B) {w : Q.Points W.dim} (hw : w ∈ W.space) :
    ∃ s : Q.Point → Fin W.dim → ℝ, ContinuousAt s w.2 ∧ s w.2 = w.1 ∧
      ∀ᶠ b in 𝓝 w.2, b ∈ B → (s b, b) ∈ W.space := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
  have hw' := h.mem_space.self_of_nhds.1 hw
  let s : Q.Point → Fin W.dim → ℝ := fun b => κ (φ (Q.toVec w), Q.vec b)
  have hv : Continuous fun b : Q.Point => (φ (Q.toVec w), Q.vec b) :=
    continuous_const.prodMk Q.continuous_vec
  have hs : ContinuousAt s w.2 :=
    ContinuousAt.comp (f := fun b : Q.Point => (φ (Q.toVec w), Q.vec b))
      (h.contDiffAt_symm.self_of_nhds.continuousAt) hv.continuousAt
  have hsw : s w.2 = w.1 := hw'.2.2
  have hz : Tendsto (fun b => (s b, b)) (𝓝 w.2) (𝓝 w) := by
    have := hs.prodMk continuousAt_id
    rwa [ContinuousAt, hsw] at this
  refine ⟨s, hs, hsw, ?_⟩
  filter_upwards [hz.eventually h.mem_space, hv.continuousAt.eventually h.left_inv] with b hb hb' hB
  have e : φ (Q.toVec (s b, b)) = φ (Q.toVec w) := hb'
  refine hb.2 ⟨hB, ?_, ?_⟩
  · rw [e]
    exact hw'.2.1
  · rw [e]

/-- Every point of a family of manifolds over the cube is near points whose coordinates before `i`
are positive and whose other coordinates are the same. -/
theorem WalledFamily.IsManifold.exists_tendsto_pos {P : ParameterSpace} {k : ℕ}
    {W : WalledFamily (P.prod (cube k))} (hW : W.IsManifold (overCube P k))
    {w : (P.prod (cube k)).Points W.dim} (hw : w ∈ W.space) (i : ℕ) :
    ∃ y : ℝ → (P.prod (cube k)).Points W.dim, Tendsto y (𝓝[>] 0) (𝓝 w) ∧
      ∀ᶠ ε in 𝓝[>] 0, y ε ∈ W.space ∧ ∀ l : Fin k,
        ((l : ℕ) < i → 0 < (y ε).2.2 l) ∧ (i ≤ l → (y ε).2.2 l = w.2.2 l) := by
  obtain ⟨s, hs, hsw, hsW⟩ := hW.exists_section hw
  have hu : ∀ l, w.2.2 l ∈ Icc 0 1 := hW.mem_base hw
  let b : ℝ → (P.prod (cube k)).Point := fun ε =>
    (w.2.1, fun l => if (l : ℕ) < i then max (w.2.2 l) ε else w.2.2 l)
  have hb : Continuous b := by
    refine continuous_const.prodMk (continuous_pi fun l => ?_)
    split_ifs
    exacts [continuous_const.max continuous_id, continuous_const]
  have h0 : Tendsto b (𝓝[>] 0) (𝓝 w.2) := by
    refine (hb.tendsto' 0 w.2 (Prod.ext rfl (funext fun l => ?_))).mono_left nhdsWithin_le_nhds
    simp only [b, max_eq_left (hu l).1, ite_self]
  have h1 : Tendsto (fun ε => (s (b ε), b ε)) (𝓝[>] 0) (𝓝 w) := by
    have h := (hs.tendsto.comp h0).prodMk_nhds h0
    rwa [hsw] at h
  have hy1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  refine ⟨_, h1, ?_⟩
  filter_upwards [h0.eventually hsW, hy1] with ε h h'
  refine ⟨h fun l => ?_, fun l => ⟨fun hl => ?_, fun hl => if_neg (not_lt.2 hl)⟩⟩
  · simp only [b]
    split_ifs
    exacts [⟨h'.1.le.trans (le_max_right _ _), max_le (hu l).2 h'.2⟩, hu l]
  · exact (h'.1.trans_le (le_max_right _ _)).trans_eq (if_pos hl).symm

end HigherFusion

end
