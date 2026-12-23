/-
Spaces cut along the boundaries of tubes.
-/
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Polar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Necks

/-!
# Tubes

A tube in a space is an open part which is the product of the plane and some space `S`.  In polar
coordinates a ring about its middle is a neck, the slice of which is the product of `S` and the
circle.  So the space is cut into the tube and the rest.

## Main definition

* `FurtherProofs.InstantonKnot.Join.tubeNeck`: the neck about a tube.

## Main results

* `FurtherProofs.InstantonKnot.Join.exists_homeomorph_prod_circle`: coordinates on the boundary of
  a tube.
* `FurtherProofs.InstantonKnot.Join.isCut_tubeNeck`: a space is cut along the boundaries of tubes.
-/

open scoped Manifold ContDiff
open Set Function Real Topology

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

/-- Coordinates on the product of a surface and the circle. -/
theorem exists_homeomorph_prod_circle {S Z : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {o : Manifold.Orientation (𝓡 2) S} {oZ : Manifold.Orientation (𝓡 3) Z} {q : S × ℝ → Z}
    (hq : Manifold3.IsMappingTorusMap o (Diffeomorph.refl (𝓡 2) S ∞) oZ q) :
    ∃ e : Z ≃ₜ S × Circle, ∀ s t, e (q (s, t)) = (s, Circle.exp (-(2 * π * t))) := by
  let e := hq.isPresentation.homeomorph (MappingTorusB.isPresentation_prod_circle S)
  refine ⟨e.trans ((Homeomorph.refl S).prodCongr (Homeomorph.inv Circle)), fun s t => ?_⟩
  have h := hq.isPresentation.homeomorph_apply (MappingTorusB.isPresentation_prod_circle S) (s, t)
  show ((e (q (s, t))).1, (e (q (s, t))).2⁻¹) = _
  rw [h, Circle.exp_neg]

section Tube

variable {M S Z : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Z]

private theorem norm_real_mul_circle {r : ℝ} (hr : 0 < r) (a : Circle) : ‖(r * a : ℂ)‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg hr.le]

/-- Polar coordinates in a ring. -/
def ringPolar : OpenPartialHomeomorph (ℝ × Circle) ℂ where
  toFun p := (exp (2 * π * p.1) : ℝ) * p.2
  invFun z := (log ‖z‖ / (2 * π), direction z)
  source := Ioo (-1) 1 ×ˢ univ
  target := {z | ‖z‖ ∈ Ioo (exp (-(2 * π))) (exp (2 * π))}
  map_source' p hp := by
    have h1 := two_pi_pos
    rw [mem_ofPred_eq, norm_real_mul_circle (exp_pos _)]
    constructor <;> refine exp_lt_exp.2 ?_ <;> nlinarith [hp.1.1, hp.1.2]
  map_target' z hz := by
    have h1 := two_pi_pos
    have h0 : 0 < ‖z‖ := (exp_pos _).trans hz.1
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · rw [lt_div_iff₀ h1, lt_log_iff_exp_lt h0, neg_one_mul]
      exact hz.1
    · rw [div_lt_iff₀ h1, log_lt_iff_lt_exp h0, one_mul]
      exact hz.2
  left_inv' p hp := by
    refine Prod.ext ?_ (direction_real_mul (exp_pos _) _)
    rw [norm_real_mul_circle (exp_pos _), log_exp, mul_div_cancel_left₀ _ two_pi_pos.ne']
  right_inv' z hz := by
    rw [mul_div_cancel₀ _ two_pi_pos.ne', exp_log ((exp_pos _).trans hz.1), norm_mul_direction]
  open_source := isOpen_Ioo.prod isOpen_univ
  open_target := isOpen_Ioo.preimage continuous_norm
  continuousOn_toFun := by
    have h : Continuous fun a : Circle => (a : ℂ) := continuous_subtype_val
    exact (by fun_prop : Continuous fun p : ℝ × Circle =>
      ((exp (2 * π * p.1) : ℝ) * p.2 : ℂ)).continuousOn
  continuousOn_invFun := fun z hz => by
    have h0 : z ≠ 0 := norm_pos_iff.1 ((exp_pos _).trans hz.1)
    exact (((continuousAt_log (norm_ne_zero_iff.2 h0)).comp continuous_norm.continuousAt).div_const
      _ |>.prodMk (contMDiffAt_direction h0).continuousAt).continuousWithinAt

/-- The neck about a tube `Φ`, whose slice is the product of `S` and the circle. -/
def tubeNeck {Φ : S × ℂ → M} (hΦ : IsOpenEmbedding Φ) [Nonempty S] (e : Z ≃ₜ S × Circle) :
    OpenPartialHomeomorph (ℝ × Z) M :=
  let h : (ℝ × Z) ≃ₜ S × (ℝ × Circle) :=
    { toFun := fun p => ((e p.2).1, p.1, (e p.2).2)
      invFun := fun q => (q.2.1, e.symm (q.1, q.2.2))
      left_inv := fun p => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  (h.toOpenPartialHomeomorph.trans ((OpenPartialHomeomorph.refl S).prod ringPolar)).trans
    (hΦ.toOpenPartialHomeomorph Φ)

variable {Φ : S × ℂ → M} (hΦ : IsOpenEmbedding Φ) [Nonempty S] (e : Z ≃ₜ S × Circle)

theorem tubeNeck_apply (p : ℝ × Z) :
    tubeNeck hΦ e p = Φ ((e p.2).1, (exp (2 * π * p.1) : ℝ) * (e p.2).2) := rfl

theorem source_tubeNeck : (tubeNeck hΦ e).source = Ioo (-1) 1 ×ˢ univ := by
  ext p
  simp [tubeNeck, ringPolar]

theorem target_tubeNeck_subset :
    (tubeNeck hΦ e).target ⊆ Φ '' {q | ‖q.2‖ ∈ Ioo (exp (-(2 * π))) (exp (2 * π))} := by
  rw [← (tubeNeck hΦ e).image_source_eq_target, source_tubeNeck]
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, ringPolar.map_source (x := (p.1, (e p.2).2)) ⟨hp.1, mem_univ _⟩, rfl⟩

end Tube

section Cut

variable {M η η' : Type*} [TopologicalSpace M] {S Z : η → Type*} {Z' : η' → Type*}
  [∀ k, TopologicalSpace (S k)] [∀ k, TopologicalSpace (Z k)] [∀ k, TopologicalSpace (Z' k)]
  {Φ : ∀ k, S k × ℂ → M} (hΦ : ∀ k, IsOpenEmbedding (Φ k)) [∀ k, Nonempty (S k)]
  (e : ∀ k, Z k ≃ₜ S k × Circle)

omit [∀ k, Nonempty (S k)] in
include hΦ in
/-- The points of disjoint tubes with a given distance from the middle. -/
theorem mem_iUnion_image_iff (hd : Pairwise (onFun Disjoint fun k => range (Φ k))) {k : η}
    {p : S k × ℂ} {s : Set ℝ} : Φ k p ∈ ⋃ l, Φ l '' {q | ‖q.2‖ ∈ s} ↔ ‖p.2‖ ∈ s := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨k, p, h, rfl⟩⟩
  obtain ⟨l, q, hq, h⟩ := mem_iUnion.1 h
  obtain rfl : l = k := by
    by_contra hkl
    exact disjoint_left.1 (hd hkl) ⟨q, rfl⟩ ⟨p, h.symm⟩
  exact (hΦ l).injective h ▸ hq

/-- A space is cut along the boundaries of disjoint tubes. -/
theorem isCut_tubeNeck [IsEmpty η'] [Finite η] [T2Space M] [∀ k, CompactSpace (S k)]
    (hd : Pairwise (onFun Disjoint fun k => range (Φ k)))
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × Z' k) M) :
    IsCut (fun k => tubeNeck (hΦ k) (e k)) c' (⋃ k, Φ k '' {q | ‖q.2‖ ∈ Iio 1})
      (⋃ k, Φ k '' {q | ‖q.2‖ ∈ Iic 1})ᶜ where
  isOpen_left := isOpen_iUnion fun k =>
    (hΦ k).isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const)
  isOpen_right := by
    refine (isClosed_iUnion_of_finite fun k => IsCompact.isClosed ?_).isOpen_compl
    have h : {q : S k × ℂ | ‖q.2‖ ∈ Iic 1} = univ ×ˢ Metric.closedBall 0 1 := by
      ext q
      simp
    rw [h]
    exact (isCompact_univ.prod (isCompact_closedBall 0 1)).image (hΦ k).continuous
  disjoint := disjoint_compl_right_iff_subset.2 <| iUnion_mono fun k =>
    image_mono fun q (hq : ‖q.2‖ < 1) => hq.le
  compl_eq := by
    rw [iUnion_of_empty fun k => range fun y => c' k (0, y), union_empty]
    ext x
    rw [mem_compl_iff, mem_union, mem_compl_iff, not_or, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 h2
      rw [mem_iUnion_image_iff hΦ hd] at h1
      have h2 : ‖q.2‖ = 1 := le_antisymm hq (not_lt.1 h1)
      have h3 := norm_mul_direction q.2
      refine mem_iUnion.2 ⟨k, (e k).symm (q.1, direction q.2), (tubeNeck_apply _ _ _).trans ?_⟩
      rw [(e k).apply_symm_apply, mul_zero, exp_zero, ← h2, h3]
    · intro h
      obtain ⟨k, y, rfl⟩ := mem_iUnion.1 h
      beta_reduce
      rw [tubeNeck_apply, mem_iUnion_image_iff hΦ hd, mem_iUnion_image_iff hΦ hd,
        norm_real_mul_circle (exp_pos _), mul_zero, exp_zero]
      exact ⟨self_notMem_Iio, self_mem_Iic⟩
  source_eq k := source_tubeNeck _ _
  source_eq' k := isEmptyElim k
  mem_left k t y _ ht := by
    rw [tubeNeck_apply, mem_iUnion_image_iff hΦ hd, norm_real_mul_circle (exp_pos _), mem_Iio,
      exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg two_pi_pos ht
  mem_right k t y ht _ := by
    rw [mem_compl_iff, tubeNeck_apply, mem_iUnion_image_iff hΦ hd,
      norm_real_mul_circle (exp_pos _), mem_Iic, exp_le_one_iff, not_le]
    exact mul_pos two_pi_pos ht
  mem_right' k := isEmptyElim k
  mem_left' k := isEmptyElim k

end Cut

end FurtherProofs.InstantonKnot.Join
