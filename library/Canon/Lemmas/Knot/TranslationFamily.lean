/-
The translation move: a family of diffeomorphisms that translates a compact set.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Knot.FlatEdge
import Canon.Lemmas.RibbonGraph.Cutoff

/-!
# The translation move

Let `K` be a compact set of Euclidean 3-space, `d` a vector and `U` an open set that contains the
segment from `x` to `x + d` for every `x ∈ K`.  Let `χ` be a compactly supported smooth function
with values in `[0, 1]`, equal to `1` on these segments and to `0` outside `U`.  The flow of the
field `χ • d` moves every point `x` along the line `x + ℝ d`, by the solution `g` of the scalar
equation `g' = χ (x + g • d)`, `g 0 = 0`.  At time one it translates `K` by `d`, moves every point
`x` to a point of the segment from `x` to `x + d`, and fixes the complement of `U`.

## Main results

* `Knot.exists_isDiffeoFamily_of_flow`: a smooth one-parameter group of maps of `ℝ³` is a smooth
  family of diffeomorphisms.
* `Knot.exists_translation_family`: the translation move.
-/

open Set Metric
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Knot

/-- A function on the line that vanishes at `0` and whose derivative takes its values in `[0, 1]`
has a value in `[0, t]` at every `t ≥ 0`. -/
theorem mem_Icc_of_hasDerivAt_mem_Icc {g g' : ℝ → ℝ} (h0 : g 0 = 0)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : ∀ s, g' s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    g t ∈ Icc 0 t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [h0]
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g g' ht
    (fun s _ => (hg s).continuousAt.continuousWithinAt) fun s _ => hg s
  rw [h0, sub_zero, sub_zero, eq_div_iff ht.ne'] at hc
  have h := hg' c
  constructor <;> nlinarith [h.1, h.2]

/-- A compactly supported smooth function with values in `[0, 1]` that is `1` on a compact set
and `0` outside an open set that contains it. -/
theorem exists_contDiff_hasCompactSupport_cutoff {K U : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K, χ x = 1) ∧ ∀ x ∉ U, χ x = 0 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 3))
  have hF : IsClosed (U ∩ ball (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ :=
      (hU.inter isOpen_ball).isClosed_compl
  have hd : Disjoint K (U ∩ ball (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ :=
    disjoint_compl_right_iff_subset.2 (subset_inter hKU hR)
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ := _root_.exists_contDiff_cutoff hK hF hd
  have h0 : ∀ x ∉ U ∩ ball (0 : EuclideanSpace ℝ (Fin 3)) R, χ x = 0 := fun x hx =>
      hχ0.self_of_nhdsSet x hx
  exact ⟨χ, hχ, HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) fun
      x hx =>
    h0 x fun h => hx (ball_subset_closedBall h.2), hχ01, fun x hx => hχ1.self_of_nhdsSet x hx,
    fun x hx => h0 x fun h => hx h.1⟩

/-- A smooth one-parameter group of maps of `ℝ³` is a smooth family of diffeomorphisms. -/
theorem exists_isDiffeoFamily_of_flow {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΘ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 p.2) (h0 : ∀ x, Θ 0 x = x)
    (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3), IsDiffeoFamily ψ ∧ ∀
        u x, ψ u x = Θ u x := by
  have hsm : ∀ u, ContDiff ℝ ∞ (Θ u) := fun u =>
    hΘ.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun u =>
    { toFun := Θ u
      invFun := Θ (-u)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := (hsm u).contMDiff
      contMDiff_invFun := (hsm (-u)).contMDiff }, ⟨hΘ, Diffeomorph.ext h0⟩, fun u x => rfl⟩

/-- The orbits of the flow of the field `χ • d` run along the lines of direction `d`: the orbit
of `x` is `x + g t • d` for the solution `g` of `g' = χ (x + g • d)` with `g 0 = 0`. -/
theorem exists_flow_eq_add_smul {χ : EuclideanSpace ℝ (Fin 3) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχsupp : HasCompactSupport χ)
    (hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (d : EuclideanSpace ℝ (Fin 3))
        {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΘ0 : ∀ x, Θ 0 x = x)
    (hΘd : ∀ t x, HasDerivAt (fun s => Θ s x) (χ (Θ t x) • d) t) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ (∀ t, HasDerivAt g (χ (x + g t • d)) t) ∧
      ∀ t, Θ t x = x + g t • d := by
  obtain ⟨Kχ, hKχ⟩ := hχ.lipschitzWith_of_hasCompactSupport hχsupp (by simp)
  have haff : LipschitzWith ‖d‖₊ fun s : ℝ => x + s • d :=
    LipschitzWith.of_dist_le_mul fun s s' => by
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.dist_eq, Real.norm_eq_abs,
        mul_comm, coe_nnnorm]
  have hbd : ∀ s : ℝ, ‖(χ ∘ fun s : ℝ => x + s • d) s‖ ≤ (1 : ℝ≥0) := fun s => by
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hχ01 _).1]
    exact (hχ01 _).2
  obtain ⟨G, hG0, hG⟩ := SmoothFlow.exists_flow (hKχ.comp haff) hbd
  refine ⟨fun t => G t 0, hG0 0, fun t => hG 0 t, fun t => ?_⟩
  have hv : ContDiff ℝ ∞ fun y => χ y • d := hχ.smul contDiff_const
  obtain ⟨Kv, -, hKv, -⟩ :=
    SmoothFlow.exists_lipschitzWith_bound (hv.of_le (by simp)) hχsupp.smul_right
  have hsol : LipschitzFlow.IsSol (fun _ y => χ y • d) fun t => x + G t 0 • d := fun t =>
    ((hG 0 t).smul_const d).const_add x
  have hsolΘ : LipschitzFlow.IsSol (fun _ y => χ y • d) fun t => Θ t x := fun t => hΘd t x
  exact congrFun (hsolΘ.eq_of_eq (fun _ => hKv) hsol (s := 0) (by simp [hΘ0, hG0])) t

/-- **The translation move.**  For a compact set `K`, a vector `d` and an open set `U` that
contains the segment from `x` to `x + d` for every `x ∈ K`, there is a smooth family of
diffeomorphisms of `ℝ³`, starting at the identity, whose time-one map fixes the complement of
`U`, translates `K` by `d` and moves every point `x` into the segment from `x` to `x + d`. -/
theorem exists_translation_family (d : EuclideanSpace ℝ (Fin 3))
    {K U : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : ∀ x ∈ K, ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • d ∈ U) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3), IsDiffeoFamily ψ ∧
        (∀ x ∉ U, ψ 1 x = x) ∧
      (∀ x ∈ K, ψ 1 x = x + d) ∧ ∀ x, ∃ τ ∈ Icc (0 : ℝ) 1, ψ 1 x = x + τ • d := by
  -- the compact set swept by `K`, and a cut-off function for it
  have hK' : IsCompact ((fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 + p.2 • d) '' K ×ˢ Icc (0 : ℝ)
      1) :=
    (hK.prod isCompact_Icc).image (by fun_prop)
  have hK'U : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 + p.2 • d) '' K ×ˢ Icc (0 : ℝ) 1 ⊆ U :=
      by
    rintro _ ⟨⟨x, τ⟩, ⟨hx, hτ⟩, rfl⟩
    exact hKU x hx τ hτ
  obtain ⟨χ, hχ, hχsupp, hχ01, hχ1, hχ0⟩ := exists_contDiff_hasCompactSupport_cutoff hK' hU hK'U
  -- the flow of the field `χ • d`
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘadd, hΘfix⟩ :=
    SmoothFlow.exists_contDiff_flow (v := fun x => χ x • d) (hχ.smul contDiff_const)
      hχsupp.smul_right
  obtain ⟨ψ, hψ, hψΘ⟩ := exists_isDiffeoFamily_of_flow hΘ hΘ0 hΘadd
  have horbit := exists_flow_eq_add_smul hχ hχsupp hχ01 d hΘ0 hΘd
  refine ⟨ψ, hψ, fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [hψΘ]
    exact hΘfix 1 x (by simp [hχ0 x hx])
  · obtain ⟨g, hg0, hg, hgΘ⟩ := horbit x
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g (fun s => χ (x + g s • d)) zero_lt_one
      (fun s _ => (hg s).continuousAt.continuousWithinAt) fun s _ => hg s
    have hgc := mem_Icc_of_hasDerivAt_mem_Icc hg0 hg (fun s => hχ01 _) hc.1.le
    have h1 : χ (x + g c • d) = 1 := hχ1 _ ⟨(x, g c), ⟨hx, hgc.1, hgc.2.trans hc.2.le⟩, rfl⟩
    rw [hg0, sub_zero, sub_zero, div_one, h1] at hceq
    rw [hψΘ, hgΘ, ← hceq, one_smul]
  · obtain ⟨g, hg0, hg, hgΘ⟩ := horbit x
    exact ⟨g 1, mem_Icc_of_hasDerivAt_mem_Icc hg0 hg (fun s => hχ01 _) zero_le_one,
      by rw [hψΘ, hgΘ]⟩

end Knot
