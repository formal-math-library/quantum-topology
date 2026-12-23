/-
Frames that a spin structure carries along the edges of strips.
-/
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Frames
import Canon.Lemmas.Supplements.Monopole.PathClasses.LinePath
import Mathlib.Topology.Subpath

/-!
# Frames along edges

The frames that a spin structure carries along a curve stay such when the curve is moved in time,
and when two curves are put together that stand still where they meet.

## Main results

* `SpinFloer.SpinSubmanifold.isSpinEdge_refl`
* `SpinFloer.SpinSubmanifold.IsSpinEdge.translate`
* `SpinFloer.SpinSubmanifold.IsSpinEdge.glue`
-/

open Set Function Module
open Manifold (OrientedFrameBundle RigidSpinStructure)
open Supplements (linePath linePath_sigmoid eq_or_eq_or_exists_sigmoid)
open unitInterval Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.RigidSpinStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I₀ : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I₀ 1 M]
  {o : Manifold.Orientation I₀ M} (q : RigidSpinStructure o) {f g h f' g' : OrientedFrameBundle o}

/-- The transport depends on the frames of the path alone. -/
theorem toFun_congr {γ : Path f g} {γ' : Path f' g'} (h : ∀ s, γ s = γ' s) :
    q.toFun γ = q.toFun γ' := by
  obtain rfl : f = f' := by rw [← γ.source, h, γ'.source]
  obtain rfl : g = g' := by rw [← γ.target, h, γ'.target]
  rw [Path.ext (funext h)]

/-- The transport along a constant path. -/
theorem toFun_eq_one {γ : Path f g} (h : ∀ s, γ s = f) : q.toFun γ = 1 :=
  (q.toFun_congr (γ' := Path.refl f) h).trans (q.map_refl f)

/-- The transports along the parts of a path are multiplied. -/
theorem toFun_subpath_mul (γ : Path f g) (c : I) :
    q.toFun (γ.subpath 0 c) * q.toFun (γ.subpath c 1) = q.toFun γ := by
  rw [← q.map_trans, q.map_homotopic ⟨Path.Homotopy.subpathTransSubpath γ 0 c 1⟩]
  exact q.toFun_congr fun s => by rw [Path.subpath_zero_one]; rfl

/-- Two paths that stand still where they meet are put together at the time `c`. -/
theorem exists_glue (γ : Path f g) (γ' : Path g h) {c : I} (hc : ∀ s ≥ c, γ s = g)
    (hc' : ∀ s ≤ c, γ' s = g) : ∃ δ : Path f h, (∀ s ≤ c, δ s = γ s) ∧ (∀ s ≥ c, δ s = γ' s) ∧
      q.toFun δ = q.toFun γ * q.toFun γ' := by
  have h0 (s) (hs : s ≥ c) (hs' : s ≤ c) : γ s = γ' s := (hc s hs).trans (hc' s hs').symm
  let δ : Path f h :=
    { toFun s := if s ≤ c then γ s else γ' s
      continuous_toFun := γ.continuous.if_le γ'.continuous continuous_id continuous_const
        fun s hs => h0 s hs.ge hs.le
      source' := (if_pos bot_le).trans γ.source
      target' := by
        split_ifs with h1
        · exact (h0 1 le_top h1).trans γ'.target
        · exact γ'.target }
  have h1 (s) (hs : s ≤ c) : δ s = γ s := if_pos hs
  have h2 (s) (hs : s ≥ c) : δ s = γ' s := by
    by_cases hs' : s ≤ c
    · exact (h1 s hs').trans (h0 s hs hs')
    · exact if_neg hs'
  have hl (s : I) : Icc.convexComb 0 c s ≤ c := by
    have := Path.range_subpathAux 0 c ▸ mem_range_self (f := Icc.convexComb 0 c) s
    rw [uIcc_of_le (show 0 ≤ c from bot_le)] at this
    exact this.2
  have hr (s : I) : c ≤ Icc.convexComb c 1 s := by
    have := Path.range_subpathAux c 1 ▸ mem_range_self (f := Icc.convexComb c 1) s
    rw [uIcc_of_le (show c ≤ 1 from le_top)] at this
    exact this.1
  refine ⟨δ, h1, h2, ?_⟩
  rw [← q.toFun_subpath_mul δ c, ← q.toFun_subpath_mul γ c, ← q.toFun_subpath_mul γ' c,
    q.toFun_eq_one (γ := γ.subpath c 1) fun s => (hc _ (hr s)).trans (hc c le_rfl).symm,
    q.toFun_eq_one (γ := γ'.subpath 0 c) fun s => (hc' _ (hl s)).trans (hc' 0 bot_le).symm,
    mul_one, one_mul]
  exact congrArg₂ _ (q.toFun_congr fun s => h1 _ (hl s)) (q.toFun_congr fun s => h2 _ (hr s))

end Manifold.RigidSpinStructure

namespace SpinFloer.SpinSubmanifold

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {T : Set M}
  {A : SpinSubmanifold d T} {f g h : A.Frame} {m m' : ℝ → M} {F F' : ℝ → (Fin d → ℂ) → Fin d → ℂ}

/-- A frame is carried to itself along the constant curve. -/
theorem isSpinEdge_refl (f : A.Frame) :
    A.IsSpinEdge f f (fun _ => A.incl f.1.1) fun _ v => A.complexFrame f v :=
  ⟨Path.refl f, A.spin.map_refl f, fun _ => ⟨rfl, fun _ => rfl⟩⟩

/-- A frame is determined by its complex linear extension. -/
theorem frame_ext [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] (h : A.incl f.1.1 = A.incl g.1.1)
    (h' : ∀ v, A.complexFrame f v = A.complexFrame g v) : f = g := by
  have hs : f.1.1 = g.1.1 := A.isSmoothEmbedding.isEmbedding.injective h
  refine OrientedFrameBundle.eq_of_forall_vec_eq _ _ hs fun i => ?_
  rw [A.vec_eq_basis, A.vec_eq_basis]
  refine A.injective_deriv g.1.1 ?_
  have h1 := h' (Pi.single (finCongr (by simp) i) 1)
  rw [complexFrame_apply, complexFrame_apply, hs] at h1
  simpa [Pi.single_apply] using h1

/-- Frames that are carried along a curve are so when it is moved in time. -/
theorem IsSpinEdge.translate (h : A.IsSpinEdge f g m F) (c : ℝ) :
    A.IsSpinEdge f g (fun t => m (t + c)) fun t => F (t + c) := by
  obtain ⟨γ, hγ, hm⟩ := h
  let φ : Path (0 : I) 1 := linePath (f := fun t => sigmoid (t + c)) (by fun_prop)
    (tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ c tendsto_id))
    (tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ c tendsto_id))
  refine ⟨γ.reparam φ φ.continuous φ.source φ.target, ?_, fun t => ?_⟩
  · exact hγ ▸ (A.spin.map_homotopic
      ⟨Path.Homotopy.reparam γ φ φ.continuous φ.source φ.target⟩).symm
  · rw [Path.coe_reparam, comp_apply, linePath_sigmoid]
    exact hm (t + c)

/-- **Frames are carried along two curves** one after the other that stand still where they
meet. -/
theorem IsSpinEdge.glue [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] (h₁ : A.IsSpinEdge f g m F)
    (h₂ : A.IsSpinEdge g h m' F') {T : ℝ}
    (hT : ∀ t ≥ T, m t = A.incl g.1.1 ∧ ∀ v, F t v = A.complexFrame g v)
    (hT' : ∀ t ≤ -T, m' t = A.incl g.1.1 ∧ ∀ v, F' t v = A.complexFrame g v) :
    A.IsSpinEdge f h (fun t => if t ≤ 0 then m (t + T) else m' (t - T)) fun t =>
      if t ≤ 0 then F (t + T) else F' (t - T) := by
  obtain ⟨γ, hγ, hm⟩ := h₁.translate T
  obtain ⟨γ', hγ', hm'⟩ := h₂.translate (-T)
  have h0 (s) (hs : s ≥ sigmoid 0) : γ s = g := by
    obtain rfl | rfl | ⟨t, rfl⟩ := eq_or_eq_or_exists_sigmoid s
    · exact absurd (sigmoid_pos 0) hs.not_gt
    · exact γ.target
    · obtain ⟨e, e'⟩ := hT (t + T) (by linarith [sigmoid_le_iff.1 hs])
      exact frame_ext ((hm t).1.trans e) fun v => ((hm t).2 v).symm.trans (e' v)
  have h0' (s) (hs : s ≤ sigmoid 0) : γ' s = g := by
    obtain rfl | rfl | ⟨t, rfl⟩ := eq_or_eq_or_exists_sigmoid s
    · exact γ'.source
    · exact absurd (sigmoid_lt_one 0) hs.not_gt
    · obtain ⟨e, e'⟩ := hT' (t + -T) (by linarith [sigmoid_le_iff.1 hs])
      exact frame_ext ((hm' t).1.trans e) fun v => ((hm' t).2 v).symm.trans (e' v)
  obtain ⟨δ, h1, h2, h3⟩ := A.spin.exists_glue γ γ' h0 h0'
  refine ⟨δ, by rw [h3, hγ, hγ', one_mul], fun t => ?_⟩
  dsimp only
  split_ifs with ht
  · rw [h1 _ (sigmoid_le_iff.2 ht)]
    exact hm t
  · rw [h2 _ (sigmoid_le_iff.2 (not_le.1 ht).le)]
    exact hm' t

end SpinFloer.SpinSubmanifold
