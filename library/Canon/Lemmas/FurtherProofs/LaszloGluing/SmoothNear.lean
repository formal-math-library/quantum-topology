/-
Functions of a parameter in a set and of a point that extend smoothly near a point.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.SmoothWithin
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.CutPole
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Functions with smooth extensions

A function of a parameter in a set `R` and of a point of the plane is considered near one parameter
`x₀`.  Its local smooth extensions are glued to one on a compact set of points.

## Main definitions

* `LaszloRoute.IsSmoothNear`

## Main results

* `LaszloRoute.exists_contDiffAt_extension`, `LaszloRoute.exists_smooth_extension`: one extension
  for a compact set.
* `LaszloRoute.isSmoothNear_average_sub`: averages over a family of groups.
-/

noncomputable section

open Set Filter Topology FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Manifold

namespace LaszloRoute

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {R : Set E} {x₀ : E}
  {f g : E → ℂ → V} {z : ℂ}

/-- For the parameters in `R` near `x₀` and the points near `z` the function is the restriction of a
function that is smooth at the points near `z` for the parameter `x₀`. -/
def IsSmoothNear (R : Set E) (x₀ : E) (f : E → ℂ → V) (z : ℂ) : Prop :=
  ∃ F : E → ℂ → V, (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (Function.uncurry F) (x₀, w)) ∧
    ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, z), f y.1 y.2 = F y.1 y.2

/-- The weaker notion of smoothness at one point. -/
theorem IsSmoothNear.isSmoothWithin (hf : IsSmoothNear R x₀ f z) :
    IsSmoothWithin (fun y : E × ℂ => f y.1 y.2) (R ×ˢ univ) (x₀, z) := by
  obtain ⟨F, hF, hfF⟩ := hf
  exact ⟨Function.uncurry F, hF.self_of_nhds, hfF⟩

/-- A smooth function. -/
theorem isSmoothNear_of_contDiffAt
    (hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (Function.uncurry f) (x₀, w)) : IsSmoothNear R x₀ f z :=
  ⟨f, hf, Eventually.of_forall fun _ => rfl⟩

/-- The smoothness depends only on the function near the point. -/
theorem IsSmoothNear.congr (hf : IsSmoothNear R x₀ f z)
    (h : ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, z), g y.1 y.2 = f y.1 y.2) : IsSmoothNear R x₀ g z := by
  obtain ⟨F, hF, hfF⟩ := hf
  exact ⟨F, hF, h.and hfF |>.mono fun y hy => hy.1.trans hy.2⟩

omit [NormedSpace ℝ E] in
/-- Events near `(x₀, z)` as events for the parameters and for the points. -/
theorem eventually_prod_univ {p : E × ℂ → Prop} (h : ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, z), p y) :
    ∃ r > 0, ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ Metric.ball z r, p (x, w) := by
  rw [nhdsWithin_prod_eq, nhdsWithin_univ] at h
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.1 h
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hb
  exact ⟨r, hr, ha.mono fun x hx w hw => hab hx (hb w hw)⟩

omit [NormedSpace ℝ E] in
/-- Events for the parameters and the points as events near `(x₀, z)`. -/
theorem eventually_of_ball {p : E × ℂ → Prop} {r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ Metric.ball z r, p (x, w)) : ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, z), p y := by
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  exact (h.prod_mk (Metric.ball_mem_nhds z hr)).mono fun y hy => hy.1 _ hy.2

/-- At the base parameter the function is its extension. -/
theorem IsSmoothNear.eventually_contDiffAt (hx : x₀ ∈ R) (hf : IsSmoothNear R x₀ f z) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (f x₀) w := by
  obtain ⟨F, hF, hfF⟩ := hf
  obtain ⟨r, hr, h⟩ := eventually_prod_univ hfF
  filter_upwards [hF, Metric.ball_mem_nhds z hr] with w hw hwr
  refine (hw.comp w (f := fun w => (x₀, w)) (by fun_prop)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hwr] with v hv using h.self_of_nhdsWithin hx v hv

/-- The composition with a smooth function. -/
theorem IsSmoothNear.comp₂ {k : E → ℂ → W} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : V × W → X} {U : Set (V × W)} (hf : IsSmoothNear R x₀ f z) (hk : IsSmoothNear R x₀ k z)
    (hx : x₀ ∈ R) (hU : IsOpen U) (hfU : (f x₀ z, k x₀ z) ∈ U) (hB : ContDiffOn ℝ ∞ B U) :
    IsSmoothNear R x₀ (fun x w => B (f x w, k x w)) z := by
  obtain ⟨F, hF, hfF⟩ := hf
  obtain ⟨K, hK, hkK⟩ := hk
  refine ⟨fun x w => B (F x w, K x w), ?_, by filter_upwards [hfF, hkK] with y h1 h2; rw [h1, h2]⟩
  have e : (f x₀ z, k x₀ z) = (F x₀ z, K x₀ z) :=
    Prod.ext (hfF.self_of_nhdsWithin ⟨hx, mem_univ _⟩) (hkK.self_of_nhdsWithin ⟨hx, mem_univ _⟩)
  have h0 : (F x₀ z, K x₀ z) ∈ U := e ▸ hfU
  have hc : ContinuousAt (fun w => (F x₀ w, K x₀ w)) z :=
    ((hF.self_of_nhds.continuousAt.comp (f := fun w => (x₀, w)) (by fun_prop)).prodMk
      (hK.self_of_nhds.continuousAt.comp (f := fun w => (x₀, w)) (by fun_prop)))
  filter_upwards [hF, hK, hc.eventually (hU.eventually_mem h0)] with w h1 h2 h3
  exact ContDiffAt.comp (x₀, w) (hB.contDiffAt (hU.mem_nhds h3)) (h1.prodMk h2)

/-- The composition with a smooth function of one function. -/
theorem IsSmoothNear.comp₁ {B : V → W} {U : Set V} (hf : IsSmoothNear R x₀ f z)
    (hx : x₀ ∈ R) (hU : IsOpen U) (hfU : f x₀ z ∈ U) (hB : ContDiffOn ℝ ∞ B U) :
    IsSmoothNear R x₀ (fun x w => B (f x w)) z :=
  hf.comp₂ hf hx (B := fun p => B p.1) (hU.preimage continuous_fst) hfU
    (hB.comp contDiffOn_fst fun _ hp => hp)

/-- The sum of two functions. -/
theorem IsSmoothNear.add (hf : IsSmoothNear R x₀ f z) (hg : IsSmoothNear R x₀ g z) :
    IsSmoothNear R x₀ (fun x w => f x w + g x w) z := by
  obtain ⟨F, hF, hfF⟩ := hf
  obtain ⟨G, hG, hgG⟩ := hg
  exact ⟨fun x w => F x w + G x w, by filter_upwards [hF, hG] with w h1 h2 using h1.add h2,
    by filter_upwards [hfF, hgG] with y h1 h2; rw [h1, h2]⟩

/-- The difference of two functions. -/
theorem IsSmoothNear.sub (hf : IsSmoothNear R x₀ f z) (hg : IsSmoothNear R x₀ g z) :
    IsSmoothNear R x₀ (fun x w => f x w - g x w) z := by
  obtain ⟨F, hF, hfF⟩ := hf
  obtain ⟨G, hG, hgG⟩ := hg
  exact ⟨fun x w => F x w - G x w, by filter_upwards [hF, hG] with w h1 h2 using h1.sub h2,
    by filter_upwards [hfF, hgG] with y h1 h2; rw [h1, h2]⟩

/-- The composition with a smooth family of maps of the plane. -/
theorem IsSmoothNear.comp_family {φ : E → ℂ → ℂ} (hf : IsSmoothNear R x₀ f (φ x₀ z))
    (hφ : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (Function.uncurry φ) (x₀, w)) :
    IsSmoothNear R x₀ (fun x w => f x (φ x w)) z := by
  obtain ⟨F, hF, hfF⟩ := hf
  have hc := hφ.self_of_nhds.continuousAt
  refine ⟨fun x w => F x (φ x w), ?_, ?_⟩
  · have h1 : ContinuousAt (φ x₀) z := hc.comp (f := fun w => (x₀, w)) (by fun_prop)
    filter_upwards [h1.eventually hF, hφ] with w h1 h2
    exact h1.comp (x₀, w) (f := fun y : E × ℂ => (y.1, φ y.1 y.2)) (contDiffAt_fst.prodMk h2)
  · have h1 : Tendsto (fun y : E × ℂ => (y.1, φ y.1 y.2)) (𝓝[R ×ˢ univ] (x₀, z))
        (𝓝[R ×ˢ univ] (x₀, φ x₀ z)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuousAt_fst.prodMk hc).tendsto.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun y hy => ⟨hy.1, mem_univ _⟩⟩
    exact h1.eventually hfF

/-- The composition with a smooth function of the point. -/
theorem IsSmoothNear.comp_right {φ : ℂ → ℂ} (hf : IsSmoothNear R x₀ f (φ z))
    (hφ : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ φ w) : IsSmoothNear R x₀ (fun x w => f x (φ w)) z :=
  hf.comp_family (φ := fun _ => φ) (hφ.mono fun w hw => hw.comp (x₀, w) contDiffAt_snd)

/-- **One extension for a compact set**: a function with extensions of class `C^n` near each point
of a compact set has an extension that is of class `C^n` at all these points. -/
theorem exists_contDiffAt_extension {n : ℕ∞} {K : Set ℂ} (hK : IsCompact K)
    (hf : ∀ z ∈ K, ∃ F : E → ℂ → V, (∀ᶠ w in 𝓝 z, ContDiffAt ℝ n (Function.uncurry F) (x₀, w)) ∧
      ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, z), f y.1 y.2 = F y.1 y.2) :
    ∃ F : E → ℂ → V, (∀ z ∈ K, ContDiffAt ℝ n (Function.uncurry F) (x₀, z)) ∧
      ∀ᶠ x in 𝓝[R] x₀, ∀ z ∈ K, f x z = F x z := by
  choose! F hF hfF using hf
  have h1 : ∀ z ∈ K, ∃ r > 0, (∀ w ∈ Metric.ball z r,
      ContDiffAt ℝ n (Function.uncurry (F z)) (x₀, w)) ∧
        ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ Metric.ball z r, f x w = F z x w := fun z hz => by
    obtain ⟨r, hr, h⟩ := eventually_prod_univ (hfF z hz)
    obtain ⟨r', hr', h'⟩ := Metric.eventually_nhds_iff_ball.1 (hF z hz)
    exact ⟨min r r', lt_min hr hr',
      fun w hw => h' w (Metric.ball_subset_ball (min_le_right _ _) hw),
      h.mono fun x hx w hw => hx w (Metric.ball_subset_ball (min_le_left _ _) hw)⟩
  choose! r hr hFr hfr using h1
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun z => Metric.ball z (r z))
    fun z hz => Metric.ball_mem_nhds z (hr z hz)
  obtain ⟨θ, hθ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) hK.isClosed
    (fun z : t => Metric.ball (z : ℂ) (r z)) (fun _ => Metric.isOpen_ball)
    (by simpa only [iUnion_subtype] using ht)
  refine ⟨fun x w => ∑ z : t, θ z w • F z x w, fun w _ => ContDiffAt.sum fun z _ => ?_, ?_⟩
  · by_cases hw : w ∈ Metric.ball (z : ℂ) (r z)
    · exact (((θ z).contMDiff.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt.comp (x₀, w)
        contDiffAt_snd).smul (hFr z (htK z z.2) w hw)
    · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      have h2 : ∀ᶠ v in 𝓝 w, θ z v = 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun hm => hw (hθ z hm)
      filter_upwards [continuousAt_snd.eventually h2] with y hy
      show θ z y.2 • F z y.1 y.2 = 0
      rw [hy, zero_smul]
  · filter_upwards [(eventually_all_finset t).2 fun z hz => hfr z (htK z hz)] with x hx w hw
    have h2 : ∀ z : t, θ z w • F z x w = θ z w • f x w := fun z => by
      by_cases h0 : θ z w = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [hx z z.2 w (hθ z (subset_tsupport _ h0))]
    rw [Finset.sum_congr rfl fun z _ => h2 z, ← Finset.sum_smul, ← finsum_eq_sum_of_fintype,
      θ.sum_eq_one hw, one_smul]

/-- A function that extends smoothly near each point of a compact set has an extension that is
smooth at all these points. -/
theorem exists_smooth_extension {K : Set ℂ} (hK : IsCompact K)
    (hf : ∀ z ∈ K, IsSmoothNear R x₀ f z) :
    ∃ F : E → ℂ → V, (∀ z ∈ K, ContDiffAt ℝ ∞ (Function.uncurry F) (x₀, z)) ∧
      ∀ᶠ x in 𝓝[R] x₀, ∀ z ∈ K, f x z = F x z :=
  exists_contDiffAt_extension (n := ⊤) hK hf

section Average

variable {Γ : Type*} [Group Γ] {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A] {R : Set E} {x₀ : E} {ι : E → Γ →* SL(2, ℝ)}
  {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A} {z : ℂ}

/-- The product of two functions. -/
theorem IsSmoothNear.mul {f g : E → ℂ → A} (hf : IsSmoothNear R x₀ f z)
    (hg : IsSmoothNear R x₀ g z) : IsSmoothNear R x₀ (fun x w => f x w * g x w) z := by
  obtain ⟨F, hF, hfF⟩ := hf
  obtain ⟨G, hG, hgG⟩ := hg
  exact ⟨fun x w => F x w * G x w, by filter_upwards [hF, hG] with w h1 h2 using h1.mul h2,
    by filter_upwards [hfF, hgG] with y h1 h2; rw [h1, h2]⟩

/-- The product with a scalar function. -/
theorem IsSmoothNear.smul {c : E → ℂ → ℂ} {f : E → ℂ → A} (hc : IsSmoothNear R x₀ c z)
    (hf : IsSmoothNear R x₀ f z) : IsSmoothNear R x₀ (fun x w => c x w • f x w) z := by
  obtain ⟨C, hC, hcC⟩ := hc
  obtain ⟨F, hF, hfF⟩ := hf
  exact ⟨fun x w => C x w • F x w, by filter_upwards [hC, hF] with w h1 h2 using h1.smul h2,
    by filter_upwards [hcC, hfF] with y h1 h2; rw [h1, h2]⟩

/-- The derivative `∂̄` in the point. -/
theorem IsSmoothNear.dzbar {f : E → ℂ → A} (hf : IsSmoothNear R x₀ f z) :
    IsSmoothNear R x₀ (fun x w => dzbar (f x) w) z := by
  obtain ⟨F, hF, hfF⟩ := hf
  refine ⟨fun x w => LowDimensionalTopology.TwistedHodge.dzbar (F x) w, hF.mono fun w hw =>
    (contDiffAt_dz_param (f := F) hw).2, ?_⟩
  obtain ⟨r, hr, h⟩ := eventually_prod_univ hfF
  exact eventually_of_ball hr (h.mono fun x hx w hw => (dz_congr (eventually_of_mem
    (Metric.isOpen_ball.mem_nhds hw) fun v hv => hx v hv)).2)

/-- **Averages are smooth in the family**, also after a function is subtracted that makes the term
of the unit element smooth. -/
theorem isSmoothNear_average_sub (h : IsFactorFamily R x₀ ι m j) {g P : E → ℂ → A} {L : Set ℂ}
    (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet)
    (hgL : ∀ᶠ x in 𝓝[R] x₀, Function.support (g x) ⊆ L) (hz : z ∈ upperHalfPlaneSet)
    (hg : ∀ γ ≠ 1, ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (Function.uncurry g) (x₀, moebius (ι x₀ γ) w))
    (h1 : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (fun p : E × ℂ => g p.1 p.2 - P p.1 p.2) (x₀, w)) :
    IsSmoothNear R x₀ (fun x w => average (ι x) (fun γ => j γ x) (g x) w - P x w) z := by
  classical
  obtain ⟨K, hK, hKn, hKU⟩ := exists_compact_between (isCompact_singleton (x := z))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hz)
  obtain ⟨S, hS⟩ := h.exists_finset hK hKU hL hLU
  refine ⟨fun x w => ∑ γ ∈ S.erase 1, j γ x w * g x (m γ x w) + (g x w - P x w), ?_, ?_⟩
  · filter_upwards [h1, (eventually_all_finset (S.erase 1)).2 fun γ hγ =>
      hg γ (Finset.ne_of_mem_erase hγ), isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw1 hw hwU
    refine (ContDiffAt.sum fun γ hγ => (h.contDiffAt_factor γ w hwU).mul ?_).add hw1
    refine ContDiffAt.comp (g := Function.uncurry g) (x₀, w)
      (f := fun p : E × ℂ => (p.1, m γ p.1 p.2)) ?_
      (contDiffAt_fst.prodMk (h.contDiffAt_moebius γ w hwU))
    rw [h.eq_moebius x₀ h.mem γ w hwU]
    exact hw γ hγ
  · have h2 : ∀ᶠ p : E × ℂ in 𝓝[R ×ˢ univ] (x₀, z), (p.1 ∈ R ∧ Function.support (g p.1) ⊆ L ∧
        ∀ z ∈ K, ∀ γ, moebius (ι p.1 γ) z ∈ L → γ ∈ S) ∧ p.2 ∈ K := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact (eventually_mem_nhdsWithin.and (hgL.and hS)).prod_mk
        (mem_interior_iff_mem_nhds.1 (hKn rfl))
    filter_upwards [h2] with p hp
    obtain ⟨⟨hR, hgL, hS⟩, hK⟩ := hp
    have hU := hKU hK
    have e1 : j 1 p.1 p.2 * g p.1 (moebius (ι p.1 1) p.2) = g p.1 p.2 := by
      rw [(h.isFactor _ hR).one_eq _ hU, one_mul, map_one, moebius_one hU]
    rw [average_eq_sum (S := insert 1 (S.erase 1)) (fun γ hγ => ?_) hgL,
      Finset.sum_insert (Finset.notMem_erase 1 S), e1, add_comm, add_sub_assoc]
    · refine congrArg (· + _) (Finset.sum_congr rfl fun γ _ => ?_)
      rw [h.eq_moebius _ hR γ _ hU]
    · rw [Finset.mem_insert, Finset.mem_erase]
      exact (em (γ = 1)).imp_right fun h1 => ⟨h1, hS _ hK γ hγ⟩

end Average

end LaszloRoute

end
