/-
One-forms on a manifold from functions along a family of loops.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Push

/-!
# One-forms along loops

In a box, where a family of loops is a diffeomorphism, a function of the time and the parameter of
the loop is a one-form on the manifold: its pairing with a one-form is the integral of the product
with the values on the velocities.

## Main definition

* `FurtherProofs.InstantonKnot.LoopSystem.spread`: this one-form.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.isSmoothFamily_spread`: smooth families.
* `FurtherProofs.InstantonKnot.LoopSystem.exists_enorm_spread_le`: the norm.
* `FurtherProofs.InstantonKnot.LoopSystem.integral_inner_spread`: the pairings.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {F : QuaternionBundle T} {ι : Type} (S : LoopSystem F ι) {k : ι} (b : Box T (S.loop k))
  {v w : ℝ × Plane → ℍ[ℝ]} {K : Set (ℝ × Plane)}

/-- The one-form on the manifold with the values of `w` along the loops. -/
def spread (w : ℝ × Plane → ℍ[ℝ]) : N → PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  b.push fun p => (S.gauge k).dual p (w p)

theorem spread_add (x : N) :
    S.spread b (fun p => v p + w p) x = S.spread b v x + S.spread b w x := by
  simp only [spread, Box.push, map_add, smul_add]
  split_ifs <;> simp

theorem spread_sub (x : N) :
    S.spread b (fun p => v p - w p) x = S.spread b v x - S.spread b w x := by
  simp only [spread, Box.push, map_sub, smul_sub]
  split_ifs <;> simp

theorem spread_smul (c : ℝ) (x : N) : S.spread b (fun p => c • w p) x = c • S.spread b w x := by
  simp only [spread, Box.push, map_smul, smul_comm _ c]
  split_ifs <;> simp

theorem re_spread (hw : ∀ p, (w p).re = 0) (x : N) (i : Fin n) : (S.spread b w x i).re = 0 := by
  rw [spread, Box.push]
  split_ifs
  · rw [PiLp.smul_apply, Quaternion.re_smul, (S.gauge k).re_dual (hw _), smul_zero]
  · rfl

/-- Products with sections from the left. -/
theorem mul_spread (u : N → ℍ[ℝ]) (x : N) (i : Fin n) : u x * S.spread b w x i =
    S.spread b (fun p => (S.gauge k).turn p (u (S.loop k p)) * w p) x i := by
  simp only [spread, Box.push]
  split_ifs with h
  · rw [PiLp.smul_apply, PiLp.smul_apply, mul_smul_comm, (S.gauge k).mul_dual, b.map_invFun h]
  · exact mul_zero _

/-- Products with sections from the right. -/
theorem spread_mul (u : N → ℍ[ℝ]) (x : N) (i : Fin n) : S.spread b w x i * u x =
    S.spread b (fun p => w p * (S.gauge k).turn p (u (S.loop k p))) x i := by
  simp only [spread, Box.push]
  split_ifs with h
  · rw [PiLp.smul_apply, PiLp.smul_apply, smul_mul_assoc, (S.gauge k).dual_mul, b.map_invFun h]
  · exact zero_mul _

/-- Derivatives in a parameter. -/
theorem hasDerivAt_spread {w : ℝ → ℝ × Plane → ℍ[ℝ]} {w' : ℝ × Plane → ℍ[ℝ]} {t : ℝ}
    (h : ∀ p, HasDerivAt (fun s => w s p) (w' p) t) (x : N) :
    HasDerivAt (fun s => S.spread b (w s) x) (S.spread b w' x) t := by
  simp only [spread, Box.push]
  split_ifs with hx
  · exact (((S.gauge k).dual (b.map.invFun x)).hasFDerivAt.comp_hasDerivAt t (h _)).const_smul
      (b.density (b.map.invFun x))⁻¹
  · exact hasDerivAt_const t _

/-- **Pairings with the one-form.** -/
theorem integral_inner_spread {a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h0 : ∀ p ∉ b.map.source, w p = 0) (hw : StronglyMeasurable (S.spread b w))
    (ha : StronglyMeasurable a) :
    ∫ x, ⟪S.spread b w x, a x⟫ ∂T.volume = ∫ p, ⟪w p, (S.gauge k).along a p⟫ := by
  rw [spread, b.integral_inner_push (fun p hp => by rw [h0 p hp, map_zero]) hw ha]
  exact integral_congr_ae (ae_of_all _ fun p => (S.gauge k).inner_dual p (w p) a)

variable [CompleteSpace E]

/-- **The norm of the one-form.** -/
theorem exists_enorm_spread_le (hK : IsCompact K) (hKb : K ⊆ b.map.source) : ∃ D : ℝ≥0,
    ∀ w : ℝ × Plane → ℍ[ℝ], (∀ p ∉ K, w p = 0) → ∀ x, ‖S.spread b w x‖ₑ ≤
      D * (S.loop k '' K).indicator (fun x => ‖w (b.map.invFun x)‖ₑ) x := by
  obtain ⟨C, hC⟩ := (S.gauge k).exists_norm_dual_le (S.contMDiff_loop k) hK
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (f := fun p => (b.density p)⁻¹)
    ((b.contDiffOn_density.continuousOn.mono hKb).inv₀ fun p hp =>
      (b.density_pos p (hKb hp)).ne')
  refine ⟨D.toNNReal * C, fun w h0 x => ?_⟩
  by_cases hx : x ∈ S.loop k '' K
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [indicator_of_mem (mem_image_of_mem _ hp), b.invFun_map (hKb hp), spread,
      b.push_apply (hKb hp), enorm_smul, ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' ?_ ?_
    · exact enorm_le_coe.2 (NNReal.coe_le_coe.1 ((hD p hp).trans (Real.le_coe_toNNReal D)))
    · exact (ENNReal.coe_le_coe.2 (hC p hp (w p))).trans_eq (ENNReal.coe_mul _ _)
  · rw [spread, b.push_eq_zero (K := K) (fun p hp => by rw [h0 p hp, map_zero]) hx, enorm_zero]
    exact zero_le

/-- **Smooth families of functions** give smooth families of one-forms. -/
theorem isSmoothFamily_spread [T2Space N] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hK : IsCompact K) (hKb : K ⊆ b.map.source) (hKS : K ⊆ S.domain) {w : Z → ℝ × Plane → ℍ[ℝ]}
    (hw : ContDiff ℝ ∞ fun z : Z × (ℝ × Plane) => w z.1 z.2) (h0 : ∀ z, ∀ p ∉ K, w z p = 0) :
    F.forms.IsSmoothFamily univ fun z => S.spread b (w z) :=
  b.isSmoothFamily_push (S.contMDiff_loop k).continuous hK hKb
    (fun z p hp => by rw [h0 z p hp, map_zero]) S.isOpen_domain hKS
      fun l => (S.gauge k).contDiffOn_dual (S.contMDiff_loop k) hw.contDiffOn

end FurtherProofs.InstantonKnot.LoopSystem
