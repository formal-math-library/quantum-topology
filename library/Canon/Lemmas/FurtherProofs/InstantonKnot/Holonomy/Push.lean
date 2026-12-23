/-
Functions on the source of a box as sections on the manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Box

/-!
# Functions carried by boxes

On a box a map is a diffeomorphism to its image.  A function on the source with compact support in
the box, divided by the density of the volume, is a function on the manifold; so pairings with it
are integrals over the source.

## Main definition

* `FurtherProofs.InstantonKnot.Box.push`: the function on the manifold.

## Main results

* `FurtherProofs.InstantonKnot.Box.isSmoothFamily_push`: smooth families of sections.
* `FurtherProofs.InstantonKnot.Box.integral_inner_push`: pairings.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.Box

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {n : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasureSpace P]
  {T : MetricFrame I N n} {q : P → N} (b : Box T q) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {g : P → V} {K : Set P}

theorem map_invFun {x : N} (hx : x ∈ b.map.target) : q (b.map.invFun x) = x :=
  (b.eqOn (b.map.map_target hx)).symm.trans (b.map.right_inv hx)

theorem mem_target {p : P} (hp : p ∈ b.map.source) : q p ∈ b.map.target :=
  b.eqOn hp ▸ b.map.map_source hp

theorem invFun_map {p : P} (hp : p ∈ b.map.source) : b.map.invFun (q p) = p := by
  rw [← b.eqOn hp]
  exact b.map.left_inv hp

open Classical in
/-- The function on the manifold with the values of `g`, divided by the density of the volume. -/
def push (g : P → V) (x : N) : V :=
  if x ∈ b.map.target then (b.density (b.map.invFun x))⁻¹ • g (b.map.invFun x) else 0

theorem push_apply {p : P} (hp : p ∈ b.map.source) (g : P → V) :
    b.push g (q p) = (b.density p)⁻¹ • g p := by
  rw [push, if_pos (b.mem_target hp), b.invFun_map hp]

/-- The function vanishes off the image of the support. -/
theorem push_eq_zero (h0 : ∀ p ∉ K, g p = 0) {x : N} (hx : x ∉ q '' K) : b.push g x = 0 := by
  rw [push]
  split_ifs with h
  · rw [h0 _ fun hp => hx ⟨_, hp, b.map_invFun h⟩, smul_zero]
  · rfl

/-- **Smooth families** of functions which are sections along the map give smooth families of
sections. -/
theorem isSmoothFamily_push [T2Space N] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : MetricBundle T V} {g : Z → P → V} (hq : Continuous q) (hK : IsCompact K)
    (hKb : K ⊆ b.map.source) (h0 : ∀ z, ∀ p ∉ K, g z p = 0) {O : Set P} (hO : IsOpen O)
    (hKO : K ⊆ O) (hg : ∀ k, ContDiffOn ℝ ∞ (fun z : Z × P => G.turn k (q z.2) (g z.1 z.2))
      (univ ×ˢ (O ∩ q ⁻¹' T.source k))) : G.IsSmoothFamily univ fun z => b.push (g z) := by
  rintro k ⟨z, x⟩ ⟨-, hx⟩
  have hqK : IsClosed (q '' K) := (hK.image hq).isClosed
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hxK : x ∈ q '' K
  · obtain ⟨p, hp, rfl⟩ := hxK
    have h1 : ContMDiffAt I 𝓘(ℝ, P) ∞ b.map.invFun (q p) := b.map.contMDiffOn_invFun.contMDiffAt
      (b.map.open_target.mem_nhds (b.mem_target (hKb hp)))
    have h2 : ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, Z × P) ∞
        (fun y : Z × N => (y.1, b.map.invFun y.2)) (z, q p) :=
      contMDiffAt_fst.prodMk_space (h1.comp (z, q p) contMDiffAt_snd)
    have h3 : ContDiffAt ℝ ∞ (fun y : Z × P => (b.density y.2)⁻¹ • G.turn k (q y.2) (g y.1 y.2))
        (z, b.map.invFun (q p)) := by
      rw [b.invFun_map (hKb hp)]
      refine ContDiffAt.smul (ContDiffAt.inv ((b.contDiffOn_density.contDiffAt
        (b.map.open_source.mem_nhds (hKb hp))).comp (z, p) contDiffAt_snd)
          (b.density_pos p (hKb hp)).ne') ((hg k).contDiffAt ((isOpen_univ.prod
        (hO.inter ((T.isOpen_source k).preimage hq))).mem_nhds ⟨mem_univ z, hKO hp, hx⟩))
    refine (h3.contMDiffAt.comp (z, q p) h2).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      (b.map.open_target.mem_nhds (b.mem_target (hKb hp)))] with y hy
    show G.turn k y.2 (b.push (g y.1) y.2) = (b.density (b.map.invFun y.2))⁻¹ •
      G.turn k (q (b.map.invFun y.2)) (g y.1 (b.map.invFun y.2))
    have hy' : y.2 ∈ b.map.target := hy
    rw [b.map_invFun hy', push, if_pos hy', map_smul]
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hqK.isOpen_compl.mem_nhds hxK)] with y hy
    show G.turn k y.2 (b.push (g y.1) y.2) = 0
    rw [b.push_eq_zero (h0 y.1) hy, map_zero]

/-- **Pairings** with the function on the manifold are integrals over the source. -/
theorem integral_inner_push [BorelSpace P] [SecondCountableTopology P] {a : N → V}
    (h0 : ∀ p ∉ b.map.source, g p = 0) (hg : StronglyMeasurable (b.push g))
    (ha : StronglyMeasurable a) :
    ∫ x, ⟪b.push g x, a x⟫ ∂T.volume = ∫ p, ⟪g p, a (q p)⟫ := by
  have hs : MeasurableSet b.map.source := b.map.open_source.measurableSet
  have hm : AEMeasurable b.map ((volume.restrict b.map.source).withDensity fun p =>
      ENNReal.ofReal (b.density p)) :=
    (b.map.contMDiffOn.continuousOn.aemeasurable hs).mono_ac (withDensity_absolutelyContinuous _ _)
  have hd : AEMeasurable (fun p => ENNReal.ofReal (b.density p)) (volume.restrict b.map.source) :=
    (b.contDiffOn_density.continuousOn.aemeasurable hs).ennreal_ofReal
  calc ∫ x, ⟪b.push g x, a x⟫ ∂T.volume
      = ∫ x in b.map.target, ⟪b.push g x, a x⟫ ∂T.volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [push, if_neg hx, inner_zero_left]).symm
    _ = ∫ p in b.map.source, b.density p • ⟪b.push g (b.map p), a (b.map p)⟫ := by
        rw [← b.map_withDensity, integral_map hm (hg.inner ha).aestronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul₀ hd
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine setIntegral_congr_fun hs fun p hp => ?_
        simp only [ENNReal.toReal_ofReal (b.density_pos p hp).le]
    _ = ∫ p in b.map.source, ⟪g p, a (q p)⟫ := setIntegral_congr_fun hs fun p hp => by
        rw [b.eqOn hp, b.push_apply hp, real_inner_smul_left, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (b.density_pos p hp).ne', one_mul]
    _ = ∫ p, ⟪g p, a (q p)⟫ := setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
        rw [h0 p hp, inner_zero_left]

end FurtherProofs.InstantonKnot.Box
