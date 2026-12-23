/-
Solid tori that fill collars of tori.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.Port.Manifold.Cylinder
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Collars of tori that are filled by solid tori

The end of an open collar of tori may be filled by a solid torus, in which the logarithm of the
radius is the height in the collar up to the sign.  Then the part of the collar over a given height
is a solid torus as well.

## Main definition and results

* `FurtherProofs.TightWeb.IsFilled c C`: the solid torus `C` fills the collar `c`.
* `FurtherProofs.TightWeb.IsFilled.exists_tube`: the solid torus over a given height.
* `FurtherProofs.TightWeb.exists_eq_of_mem_frontier`: the frontier of the outside of solid tori
  under a map.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

/-- A space is squeezed into a ball, with a smaller ball fixed. -/
theorem exists_isLocalDiffeomorph_squeeze {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b c : ℝ} (hc : 0 ≤ c) (hcb : c < b) :
    ∃ ψ : E → E, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ ∧ Injective ψ ∧ (∀ w, ‖ψ w‖ < b) ∧
      (∀ w, ‖w‖ ≤ c → ψ w = w) ∧ ∀ w, ∃ r : ℝ, 0 < r ∧ ψ w = r • w := by
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, hψσ, hψc, hψr⟩ := Manifold.exists_radialSqueeze (E := E) hc hcb
  exact ⟨ψ, fun z => ⟨⟨⟨ψ, σ, univ, ball 0 b, fun z _ => mem_ball_zero_iff.2 (hψb z),
    fun z _ => mem_univ _, fun z _ => hσψ z, fun z hz => hψσ z (mem_ball_zero_iff.1 hz)⟩,
      isOpen_univ, isOpen_ball, hψ.contMDiff.contMDiffOn, hσ.contMDiffOn⟩, mem_univ _,
        fun _ _ => rfl⟩, LeftInverse.injective hσψ, hψb, hψc, hψr⟩

theorem isCompact_solidTorus : IsCompact {p : Circle × ℂ | ‖p.2‖ ≤ 1} := by
  have h : IsCompact ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1) :=
    isCompact_univ.prod (isCompact_closedBall 0 1)
  convert h
  ext p
  simp

/-- The outside of solid tori of radius one is mapped to a manifold.  The frontier of the image
consists of values on the boundaries of the solid tori. -/
theorem exists_eq_of_mem_frontier {N K μ : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace K] [T2Space K]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K] [Finite μ] {V : μ → Circle × ℂ → N}
    (hV : ∀ k, IsOpenEmbedding (V k)) {g : N → K} (hg : ∀ y ∉ ⋃ k, V k '' {p | ‖p.2‖ < 1},
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g y) {x : K}
    (hx : x ∈ frontier (g '' (⋃ k, V k '' {p | ‖p.2‖ ≤ 1})ᶜ)) :
    ∃ (k : μ) (a b : Circle), g (V k (a, b)) = x := by
  have hG : IsOpen (⋃ k, V k '' {p | ‖p.2‖ < 1}) := isOpen_iUnion fun k =>
    (hV k).isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const)
  have hD : IsClosed (⋃ k, V k '' {p | ‖p.2‖ ≤ 1}) := isClosed_iUnion_of_finite fun k =>
    (isCompact_solidTorus.image (hV k).continuous).isClosed
  have hc : IsClosed (g '' (⋃ k, V k '' {p | ‖p.2‖ < 1})ᶜ) :=
    (hG.isClosed_compl.isCompact.image_of_continuousOn fun y hy =>
      (hg y hy).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hs : ⋃ k, V k '' {p | ‖p.2‖ < 1} ⊆ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1} :=
    iUnion_mono fun k => image_mono fun p hp => show ‖p.2‖ ≤ 1 from le_of_lt hp
  obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono (compl_subset_compl.2 hs)) hc hx.1
  have hy' : y ∈ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1} := by
    by_contra h
    refine hx.2 (mem_interior_iff_mem_nhds.2 ?_)
    rw [← (hg y hy).map_nhds_eq']
    exact Filter.image_mem_map (hD.isOpen_compl.mem_nhds h)
  obtain ⟨k, ⟨a, z⟩, hp : ‖z‖ ≤ 1, rfl⟩ := mem_iUnion.1 hy'
  have hz : ‖z‖ = 1 := le_antisymm hp (not_lt.1 fun h => hy (mem_iUnion.2 ⟨k, (a, z), h, rfl⟩))
  exact ⟨k, a, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {c : (Circle × Circle) × ℝ → X} {C : Circle × ℂ → X}

/-- The solid torus `C` fills the end of the collar `c` at which the height tends to infinity.  The
second circle of a torus in the collar bounds a disc. -/
structure IsFilled (c : (Circle × Circle) × ℝ → X) (C : Circle × ℂ → X) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ C
  injective : Injective C
  apply_exp : ∀ (a b : Circle) (s : ℝ), C (a, Real.exp (-s) * b) = c ((a, b), s)

namespace IsFilled

/-- A point of the solid torus off the core lies in the collar. -/
theorem apply_eq (h : IsFilled c C) (a : Circle) {z : ℂ} (hz : z ≠ 0) :
    C (a, z) = c ((a, Circle.exp (Complex.arg z)), -Real.log ‖z‖) := by
  rw [← h.apply_exp, neg_neg, Real.exp_log (norm_pos_iff.2 hz), Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

/-- **The solid torus over a given height.** -/
theorem exists_tube (h : IsFilled c C) (l : ℝ) : ∃ V : Circle × ℂ → X,
    IsOpenEmbedding V ∧ IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ V ∧
      (∀ a, V (a, 0) = C (a, 0)) ∧
      (∀ (a b : Circle) (r : ℝ), 0 < r → r ≤ 2 → V (a, r * b) = c ((a, b), l - Real.log r)) ∧
      ∀ q, q.2 ≠ 0 → ∃ s, l - 1 < s ∧ V q = c ((q.1, Circle.exp (Complex.arg q.2)), s) := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  obtain ⟨ψ, hψd, hψi, hψb, hψ2, hψr⟩ :=
    exists_isLocalDiffeomorph_squeeze (E := ℂ) zero_le_two he
  let D : ℂ ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp (-l)) (Real.exp_pos _).ne')
  have hD : ∀ z, D z = Real.exp (-l) * z := fun z => Complex.real_smul
  have hd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (C ∘ Prod.map id (D ∘ ψ)) :=
    h.isLocalDiffeomorph.comp' ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap'
      (D.toDiffeomorph.isLocalDiffeomorph.comp' hψd))
  have hi : Injective (C ∘ Prod.map id (D ∘ ψ)) :=
    h.injective.comp (injective_id.prodMap (D.injective.comp hψi))
  refine ⟨C ∘ Prod.map id (D ∘ ψ), hd.isOpenEmbedding' hi, hd, fun a => ?_, fun a b r hr hr2 => ?_,
    fun q hq => ?_⟩
  · simp [hψ2 0 (by simp)]
  · have h1 : ψ (r * b) = r * b := hψ2 _ (by
      rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.le])
    rw [← h.apply_exp, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hr, comp_apply,
      Prod.map_apply, comp_apply, h1, hD]
    push_cast
    congr 2
    ring
  · obtain ⟨ρ, hρ, hψq⟩ := hψr q.2
    have h0 : ψ q.2 ≠ 0 := hψq ▸ smul_ne_zero hρ.ne' hq
    have harg : Complex.arg (D (ψ q.2)) = Complex.arg q.2 := by
      rw [hD, Complex.arg_real_mul _ (Real.exp_pos _), hψq, Complex.real_smul,
        Complex.arg_real_mul _ hρ]
    refine ⟨_, ?_, harg ▸ h.apply_eq q.1 (z := D (ψ q.2)) ((map_ne_zero_iff D D.injective).2 h0)⟩
    rw [hD, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.log_mul (Real.exp_pos _).ne'
      (norm_ne_zero_iff.2 h0), Real.log_exp]
    have := (Real.log_lt_log (norm_pos_iff.2 h0) (hψb q.2)).trans_eq (Real.log_exp 1)
    linarith

end IsFilled

end FurtherProofs.TightWeb

end
