/-
Parallel frames of the adjoint bundles of connections in coordinates.
-/
import Canon.Lemmas.GaugeAnalysis.HopfFlat.Developing
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Frame
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Parallel frames of adjoint bundles

A connection on an open part of a vector space, such as the cone over the sphere of unit
quaternions, acts on functions with values in the quaternions by commutators.  Where it is flat
there are parallel frames, `q ↦ W q W*` for a parallel frame `W` of the connection.  They are
functions with values in the group of automorphisms of the quaternions and are unique up to
constants.  A manifold over the vector space can have parallel frames which do not come from it.

## Main definitions

* `FurtherProofs.InstantonKnot.automorphisms`: the automorphisms of the quaternions.
* `FurtherProofs.InstantonKnot.IsAdjointFrame`: the parallel frames over a manifold over the
  vector space.
* `FurtherProofs.InstantonKnot.IsAdjointFrameNear`: those which are given on a dense open set.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter SingularInstanton GaugeAnalysis.HopfFlat
open FurtherProofs.PropertyP (IsFrameAlong IsConnectionOn)
open FurtherProofs.PropertyP.Local (formCurvature)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The isometries of the quaternions which respect products. -/
def automorphisms : Subgroup (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  carrier := {g | ∀ p q, g (p * q) = g p * g q}
  mul_mem' ha hb p q := (congrArg _ (hb p q)).trans (ha _ _)
  one_mem' _ _ := rfl
  inv_mem' {g} hg p q := g.injective (by
    have h (r : ℍ[ℝ]) : g (g⁻¹ r) = r := g.apply_symm_apply r
    rw [hg, h, h, h])

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Near `x` the function `r` is a parallel frame of the adjoint bundle of the connection `d + α`,
for a map `p` to the vector space of `α`: it is `q ↦ W q W*` for a parallel frame `W`, up to a
constant. -/
def IsAdjointFrame (α : F → F →L[ℝ] ℍ[ℝ]) (p : M → F) (r : M → automorphisms) (x : M) : Prop :=
  ∃ (O : Set F) (W : F → ℍ[ℝ]) (g : automorphisms), IsOpen O ∧ p x ∈ O ∧
    IsFrameAlong (.id ℝ F) α O W ∧ ∀ᶠ z in 𝓝 x, ∀ q, (r z).1 q = W (p z) * g.1 q * star (W (p z))

variable {α : F → F →L[ℝ] ℍ[ℝ]} {p : M → F} {r s : M → automorphisms} {x : M}

theorem IsAdjointFrame.congr (h : IsAdjointFrame α p r x) (hs : s =ᶠ[𝓝 x] r) :
    IsAdjointFrame α p s x :=
  let ⟨O, W, g, hO, hx, hW, hr⟩ := h
  ⟨O, W, g, hO, hx, hW, by filter_upwards [hr, hs] with z h1 h2 q; rw [h2, h1]⟩

theorem IsAdjointFrame.eventually (h : IsAdjointFrame α p r x) (hp : Continuous p) :
    ∀ᶠ z in 𝓝 x, IsAdjointFrame α p r z := by
  obtain ⟨O, W, g, hO, hx, hW, hr⟩ := h
  filter_upwards [hr.eventually_nhds, hp.continuousAt.preimage_mem_nhds (hO.mem_nhds hx)]
    with z h1 h2 using ⟨O, W, g, hO, h2, hW, h1⟩

/-- A frame times a constant is a frame. -/
theorem IsAdjointFrame.mul_const (h : IsAdjointFrame α p r x) (k : automorphisms) :
    IsAdjointFrame α p (fun z => r z * k) x :=
  let ⟨O, W, g, hO, hx, hW, hr⟩ := h
  ⟨O, W, g * k, hO, hx, hW, hr.mono fun _ h q => h (k.1 q)⟩

theorem IsAdjointFrame.comp {f : N → M} {y : N} (h : IsAdjointFrame α p r (f y))
    (hf : ContinuousAt f y) : IsAdjointFrame α (fun z => p (f z)) (fun z => r (f z)) y :=
  let ⟨O, W, g, hO, hx, hW, hr⟩ := h
  ⟨O, W, g, hO, hx, hW, hf.eventually hr⟩

variable {O O' : Set F} {W W' : F → ℍ[ℝ]}

private theorem mul_star_of_mem (h : IsFrameAlong (.id ℝ F) α O W) {y : F} (hy : y ∈ O) :
    W y * star (W y) = 1 := mul_star_of_norm_eq_one (h.norm_eq_one y hy)

private theorem hasFDerivAt_star (h : IsFrameAlong (.id ℝ F) α O W) (hO : IsOpen O) {y : F}
    (hy : y ∈ O) : HasFDerivAt (fun z => star (W z))
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ]) (star (W y))).comp (α y)) y := by
  have hd := ((h.contDiffOn.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by ext <;> simp⟩
  have h1 := mul_star_of_mem h hy
  have hW (v : F) : fderiv ℝ W y v = -(α y v * W y) := h.fderiv_eq y v hy
  have hre (v : F) : star (α y v) = -α y v := by
    have h2 := (hd.mul' hd.star).unique ((hasFDerivAt_const (1 : ℍ[ℝ]) y).congr_of_eventuallyEq
      (mem_of_superset (hO.mem_nhds hy) fun z hz => mul_star_of_mem h hz))
    have h3 := DFunLike.congr_fun h2 v
    simp [hW, mul_assoc, h1, ← mul_assoc (W y)] at h3
    exact eq_neg_of_add_eq_zero_left (neg_eq_zero.1 (by rw [neg_add, h3]))
  refine hd.star.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [hW, hre v]

/-- Two frames of the connection differ by a constant near a point. -/
private theorem exists_eventually_eq (h : IsFrameAlong (.id ℝ F) α O W)
    (h' : IsFrameAlong (.id ℝ F) α O' W') (hO : IsOpen O) (hO' : IsOpen O') {y : F} (hy : y ∈ O)
    (hy' : y ∈ O') : ∀ᶠ z in 𝓝 y, star (W z) * W' z = star (W y) * W' y := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.inter hO') y ⟨hy, hy'⟩
  have hd (z) (hz : z ∈ Metric.ball y ε) :
      HasFDerivAt (fun z => star (W z) * W' z) (0 : F →L[ℝ] ℍ[ℝ]) z := by
    have h2 := ((h'.contDiffOn.contDiffAt (hO'.mem_nhds (hb hz).2)).differentiableAt
      (by simp)).hasFDerivAt
    have h3 (v : F) : fderiv ℝ W' z v = -(α z v * W' z) := h'.fderiv_eq z v (hb hz).2
    refine ((hasFDerivAt_star h hO (hb hz).1).mul' h2).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp [h3, mul_assoc]
  filter_upwards [Metric.ball_mem_nhds y hε] with z hz
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball y ε).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).fderiv)
    hz (Metric.mem_ball_self hε)

private theorem conj_mul_mul {w : ℍ[ℝ]} (hw : ‖w‖ = 1) (a : ℍ[ℝ]) :
    star w * (w * a * star w) * w = a := by
  have h := star_mul_of_norm_eq_one hw
  calc
    star w * (w * a * star w) * w = star w * w * a * (star w * w) := by simp only [mul_assoc]
    _ = a := by rw [h, one_mul, mul_one]

/-- **Two frames** differ by a constant near a point. -/
theorem IsAdjointFrame.exists_eventually_eq_mul (hr : IsAdjointFrame α p r x)
    (hs : IsAdjointFrame α p s x) (hp : ContinuousAt p x) : ∃ k, ∀ᶠ z in 𝓝 x, s z = r z * k := by
  obtain ⟨O, W, g, hO, hx, hW, hr⟩ := hr
  obtain ⟨O', W', g', hO', hx', hW', hs⟩ := hs
  refine ⟨(r x)⁻¹ * s x, ?_⟩
  filter_upwards [hr, hs, hp.eventually (exists_eventually_eq hW hW' hO hO' hx hx'),
    hp.preimage_mem_nhds (hO.mem_nhds hx)] with z h1 h2 h3 h4
  refine Subtype.ext (LinearIsometryEquiv.ext fun q => ?_)
  set y := ((r x)⁻¹ * s x).1 q
  have h5 : (r x).1 y = (s x).1 q := (r x).1.apply_symm_apply _
  rw [hr.self_of_nhds, hs.self_of_nhds] at h5
  have h6 : g.1 y = star (W (p x)) * W' (p x) * g'.1 q * star (star (W (p x)) * W' (p x)) := by
    rw [← conj_mul_mul (hW.norm_eq_one _ hx) (g.1 y), h5]
    simp only [star_mul, star_star, mul_assoc]
  have h7 := mul_star_of_mem hW h4
  rw [h2]
  refine Eq.trans ?_ (h1 y).symm
  calc
    W' (p z) * g'.1 q * star (W' (p z)) = W (p z) * star (W (p z)) * W' (p z) * g'.1 q *
        (star (W' (p z)) * (W (p z) * star (W (p z)))) := by rw [h7, one_mul, mul_one]
    _ = W (p z) * g.1 y * star (W (p z)) := by
      rw [h6, ← h3]
      simp only [star_mul, star_star, mul_assoc]

/-- Near `x` the function `r` is a parallel frame at the points of `D`. -/
def IsAdjointFrameNear (α : F → F →L[ℝ] ℍ[ℝ]) (p : M → F) (D : Set M) (r : M → automorphisms)
    (x : M) : Prop :=
  ∀ᶠ z in 𝓝 x, z ∈ D → IsAdjointFrame α p r z

/-- Two frames on `D` differ by a constant near a point at which `D` is locally connected. -/
theorem IsAdjointFrameNear.exists_eventually_eq_mul {D : Set M} (hr : IsAdjointFrameNear α p D r x)
    (hs : IsAdjointFrameNear α p D s x) (hp : Continuous p)
    (hD : ∀ U ∈ 𝓝 x, ∃ O ∈ 𝓝 x, O ⊆ U ∧ IsPreconnected (O ∩ D)) :
    ∃ k, ∀ᶠ z in 𝓝[D] x, s z = r z * k := by
  obtain ⟨O, hO, hOU, hc⟩ := hD _ (hr.and hs)
  rcases (O ∩ D).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · refine ⟨1, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with z h1 h2
    exact (h0 ▸ (⟨h1, h2⟩ : z ∈ O ∩ D) : z ∈ (∅ : Set M)).elim
  set k := (r x₀)⁻¹ * s x₀
  have h1 (z) (hz : z ∈ O ∩ D) : ∀ᶠ w in 𝓝 z, (r w)⁻¹ * s w = (r z)⁻¹ * s z := by
    obtain ⟨k, hk⟩ := ((hOU hz.1).1 hz.2).exists_eventually_eq_mul ((hOU hz.1).2 hz.2)
      hp.continuousAt
    filter_upwards [hk] with w hw
    rw [hw, hk.self_of_nhds, inv_mul_cancel_left, inv_mul_cancel_left]
  have h2 := hc.subset_left_of_subset_union (u := {z | ∀ᶠ w in 𝓝 z, (r w)⁻¹ * s w = k})
    (v := {z | ∀ᶠ w in 𝓝 z, (r w)⁻¹ * s w ≠ k}) isOpen_setOfPred_eventually_nhds
    isOpen_setOfPred_eventually_nhds
    (disjoint_left.2 fun z hz hz' => hz'.self_of_nhds hz.self_of_nhds) (fun z hz => ?_)
    ⟨x₀, hx₀, h1 x₀ hx₀⟩
  · refine ⟨k, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with z hz hz'
    exact eq_mul_of_inv_mul_eq (h2 ⟨hz, hz'⟩).self_of_nhds
  · by_cases h : (r z)⁻¹ * s z = k
    · exact Or.inl (h ▸ h1 z hz :)
    · exact Or.inr ((h1 z hz).mono fun w hw => hw ▸ h)

/-- The automorphism `q ↦ w q w*` for a unit quaternion `w`. -/
private def inner (w : ℍ[ℝ]) (hw : ‖w‖ = 1) : automorphisms :=
  ⟨LinearIsometry.toLinearIsometryEquiv
    ⟨(LinearMap.mulLeft ℝ w).comp (LinearMap.mulRight ℝ (star w)), fun q => by simp [hw]⟩ rfl,
    fun p q => by
      show w * (p * q * star w) = w * (p * star w) * (w * (q * star w))
      rw [mul_assoc w (p * star w), ← mul_assoc (p * star w), mul_assoc p (star w),
        star_mul_of_norm_eq_one hw, mul_one, mul_assoc p]⟩

/-- **Frames exist** where the connection is flat. -/
theorem exists_isAdjointFrame [FiniteDimensional ℝ F] (hα : IsConnectionOn α O) (hO : IsOpen O)
    (hflat : ∀ y ∈ O, ∀ v w, formCurvature α y v w = 0) (hp : ContinuousAt p x) (hx : p x ∈ O) :
    ∃ r, IsAdjointFrame α p r x := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO (p x) hx
  have hstar : ∀ y ∈ Metric.ball (p x) ε, ∀ τ ∈ Icc (0 : ℝ) 1,
      y - (1 - τ) • ContinuousLinearMap.id ℝ F (y - p x) ∈ Metric.ball (p x) ε := by
    intro y hy τ hτ
    have h1 : y - (1 - τ) • (y - p x) = p x + τ • (y - p x) := by module
    rw [ContinuousLinearMap.id_apply, h1]
    exact (convex_ball _ _).add_smul_sub_mem (Metric.mem_ball_self hε) hy hτ
  obtain ⟨W, hW, -⟩ := PropertyP.exists_isFrameAlong (j := .id ℝ F) (σ := fun y => y - p x)
    (h := fun _ => 1) ⟨hα.contDiffOn.mono hb, fun y v hy => hα.re y v (hb hy)⟩ Metric.isOpen_ball
    (fun y hy => hflat y (hb hy)) (fun y s => add_sub_right_comm y s (p x))
    (contDiff_id.sub contDiff_const) hstar contDiffOn_const fun _ _ => norm_one
  refine ⟨fun z => if h : ‖W (p z)‖ = 1 then inner _ h else 1, _, W, 1, Metric.isOpen_ball,
    Metric.mem_ball_self hε, hW, ?_⟩
  filter_upwards [hp.preimage_mem_nhds (Metric.ball_mem_nhds (p x) hε)] with z hz q
  rw [dif_pos (hW.norm_eq_one _ hz)]
  exact (mul_assoc _ _ _).symm

/-- Frames exist where a connection on the sphere is flat. -/
theorem exists_isAdjointFrame_radialForm {A : Form} {p : M → ℍ[ℝ]} {V : Set ℍ[ℝ]}
    (hV : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ V})
    (hA : ∀ a, SmoothOn (A a) V) (hre : ∀ a, ∀ y ∈ V, (A a y).re = 0)
    (hflat : ∀ a, ∀ y ∈ V, curvatureForm A a y = 0) (hp : ContinuousAt p x) (h0 : p x ≠ 0)
    (hx : ‖p x‖⁻¹ • p x ∈ V) : ∃ r, IsAdjointFrame (radialForm A) p r x := by
  have hO : IsOpen {y : ℍ[ℝ] | y ≠ 0 ∧ ‖y‖⁻¹ • y ∈ V} := isOpen_ne.inter hV
  refine exists_isAdjointFrame ⟨fun y hy => ?_, fun y v hy => re_radialForm hre hy.2 v⟩ hO
    (fun y hy v w => ?_) hp ⟨h0, hx⟩
  · exact (contDiffAt_radialForm hA hO (fun z hz => hz) hy).contDiffWithinAt
  · rw [formCurvature, radialForm_flat hA hflat hO (fun z hz => hz) hy, Ring.lie_def]
    abel

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

theorem IsAdjointFrame.contMDiffAt (h : IsAdjointFrame α p r x)
    (hp : ContMDiffAt I 𝓘(ℝ, F) ∞ p x) (q : ℍ[ℝ]) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => (r z).1 q) x := by
  obtain ⟨O, W, g, hO, hx, hW, hr⟩ := h
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by ext <;> simp⟩
  have h1 := hW.contDiffOn.contDiffAt (hO.mem_nhds hx)
  exact (((h1.mul contDiffAt_const).mul ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.contDiffAt.comp _
    h1)).contMDiffAt.comp x hp).congr_of_eventuallyEq (hr.mono fun z hz => hz q)

/-- **Frames are parallel.** -/
theorem IsAdjointFrame.mfderiv_apply (h : IsAdjointFrame α p r x)
    (hp : MDifferentiableAt I 𝓘(ℝ, F) p x) (q : ℍ[ℝ]) (X : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun z => (r z).1 q) x X =
      -⁅α (p x) (mfderiv I 𝓘(ℝ, F) p x X), (r x).1 q⁆ := by
  obtain ⟨O, W, g, hO, hx, hW, hr⟩ := h
  have h1 := ((hW.contDiffOn.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 := (h1.mul_const' (g.1 q)).mul' (hasFDerivAt_star hW hO hx)
  have h3 := ((h2.hasMFDerivAt.comp x hp.hasMFDerivAt).congr_of_eventuallyEq
    (hr.mono fun z hz => hz q)).mfderiv
  refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L X) h3).trans ?_
  rw [hr.self_of_nhds q, Ring.lie_def]
  set v : F := mfderiv I 𝓘(ℝ, F) p x X
  change W (p x) * g.1 q * (star (W (p x)) * α (p x) v) +
    fderiv ℝ W (p x) v * g.1 q * star (W (p x)) = _
  rw [show fderiv ℝ W (p x) v = _ from hW.fderiv_eq _ v hx]
  simp only [ContinuousLinearMap.id_apply, neg_mul, mul_assoc]
  abel

end Manifold

end FurtherProofs.InstantonKnot
