/-
The neck that leads into a tube.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TubeNeck

/-!
# The neck that leads into a tube

A collar of a surface in a three-manifold gives a tube in the cylinder.  The neck about the boundary
of the tube that goes from the outside to the inside is smooth and keeps orientations, and the
cylinder is cut along it.

## Main result

* `FurtherProofs.InstantonKnot.Join.exists_innerNeck`: the neck and the cut.
-/

open scoped Manifold ContDiff
open Set Manifold Topology Real
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {S Y K : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [Nonempty S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y]
  [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K] [IsManifold (𝓡 3) ∞ K]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {oK : Manifold.Orientation (𝓡 3) K}

/-- The neck that leads into a tube. -/
theorem exists_innerNeck {u : S × ℝ → Y} (hu : IsOpenEmbedding u)
    (hus : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) (huo : (oS.prod realLine).Preserves o u)
    {q : S × ℝ → K} (hq : Manifold3.IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) oK q)
    {e : K ≃ₜ S × Circle} (he : ∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * π * x))))
    {η : Type} [IsEmpty η] {K' : η → Type} [∀ k, TopologicalSpace (K' k)]
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × K' k) (ℝ × Y)) :
    ∃ c : OpenPartialHomeomorph (ℝ × K) (ℝ × Y), c.source = Ioo (-1) 1 ×ˢ univ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c c.source ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c.symm c.target ∧
      (∀ p ∈ c.source, (realLine.prod oK).PreservesAt (realLine.prod o) c p) ∧
      (∀ p ∈ c.source, |(c p).1| ≤ far) ∧
      (∀ p, c p = collarTube u ((e p.2).1, -((exp (2 * π * p.1) : ℝ) * (e p.2).2 : ℂ)⁻¹)) ∧
      IsCut (fun _ : Unit => c) c' (collarTube u '' {x | ‖x.2‖ ≤ 1})ᶜ
        (collarTube u '' {x | ‖x.2‖ < 1}) := by
  obtain ⟨o', ho'⟩ := exists_orientation_prod_plane oS
  have hi := (isOpenEmbedding_collar hu).injective
  have hnorm (x : ℝ) (a : Circle) : ‖((exp (2 * π * x) : ℝ) * a : ℂ)‖ = exp (2 * π * x) := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg (exp_pos _).le]
  have hne (x : ℝ) (a : Circle) : ((exp (2 * π * x) : ℝ) * a : ℂ) ≠ 0 :=
    norm_pos_iff.1 ((exp_pos _).trans_eq (hnorm x a).symm)
  have hnorm' (x : ℝ) (a : Circle) : ‖-((exp (2 * π * x) : ℝ) * a : ℂ)⁻¹‖ = exp (-(2 * π * x)) := by
    rw [norm_neg, norm_inv, hnorm, exp_neg]
  let g (w : ℂ) : ℂ := -w⁻¹
  have hg {w : ℂ} (hw : w ≠ 0) : AnalyticAt ℂ g w := (analyticAt_inv hw).neg
  have hg' {w : ℂ} (hw : w ≠ 0) : deriv g w ≠ 0 := by
    have h : HasDerivAt g _ w := (hasDerivAt_inv hw).neg
    rw [h.deriv, neg_neg]
    exact inv_ne_zero (pow_ne_zero 2 hw)
  let N (p : ℝ × K) : ℝ × Y :=
    collarTube u ((e p.2).1, -((exp (2 * π * p.1) : ℝ) * (e p.2).2 : ℂ)⁻¹)
  have hd {x : S × ℂ} (hx : x.2 ≠ 0) : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℂ))
      ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞ (Prod.map id g : S × ℂ → S × ℂ) x :=
    ((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph x.1).prodMap
      (Manifold.isLocalDiffeomorphAt_of_analyticAt (hg hx) (hg' hx))
  have hN (p : ℝ × K) := isLocalDiffeomorphAt_polar (p := p) ho' hq he (N := N)
    (Φ := collarTube u ∘ Prod.map id g) (fun _ => rfl)
    ((hd (hne _ _)).comp _ _ (isLocalDiffeomorph_collar hus _))
    ((preserves_collar ho' hus huo _).comp (preservesAt_prodMap_of_analyticAt o' (hg (hne _ _))
      (hg' (hne _ _))) ((isLocalDiffeomorph_collar hus _).mdifferentiableAt (by simp))
      ((hd (hne _ _)).mdifferentiableAt (by simp)))
  have hinj : InjOn N (Ioo (-1) 1 ×ˢ univ) := fun p _ p' _ hp => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hi hp)
    have h2 := inv_injective (neg_injective h2)
    have h3 := congrArg norm h2
    have h4 := congrArg direction h2
    rw [hnorm, hnorm, exp_eq_exp, mul_right_inj' two_pi_pos.ne'] at h3
    rw [direction_real_mul (exp_pos _), direction_real_mul (exp_pos _)] at h4
    exact Prod.ext h3 (e.injective (Prod.ext h1 h4))
  have : Nonempty K := ⟨e.symm (Classical.arbitrary S, 1)⟩
  obtain ⟨c, hs, -, hc, h1, h2⟩ := exists_openPartialHomeomorph_of_injOn
    (isOpen_Ioo.prod isOpen_univ) hinj fun p _ => (hN p).1
  have hc' (p : ℝ × K) : c p = N p := congrFun hc p
  refine ⟨c, hs, h1, h2, fun p _ => hc ▸ (hN p).2, fun p hp => ?_, hc', ?_⟩
  · rw [hs] at hp
    rw [hc']
    refine (Complex.abs_im_le_norm _).trans ((hnorm' _ _).trans_le (exp_le_exp.2 ?_))
    nlinarith [hp.1.1, pi_pos]
  have hmem {x : S × ℂ} {s : Set (S × ℂ)} : collarTube u x ∈ collarTube u '' s ↔ x ∈ s :=
    hi.mem_set_image
  refine ⟨IsClosed.isOpen_compl (self := IsCompact.isClosed ?_),
    (isOpenEmbedding_collar hu).isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const),
    disjoint_compl_left_iff_subset.2 (image_mono fun x (hx : ‖x.2‖ < 1) => hx.le), ?_, fun _ => hs,
    fun k => isEmptyElim k, fun _ x y _ hx => ?_, fun _ x y hx _ => ?_, fun k => isEmptyElim k,
    fun k => isEmptyElim k⟩
  · have h : {x : S × ℂ | ‖x.2‖ ≤ 1} = univ ×ˢ Metric.closedBall 0 1 := by
      ext x
      simp
    rw [h]
    exact (isCompact_univ.prod (isCompact_closedBall 0 1)).image
      (isOpenEmbedding_collar hu).continuous
  · rw [iUnion_of_empty (ι := η), union_empty, iUnion_const]
    ext z
    rw [mem_compl_iff, mem_union, mem_compl_iff, not_or, not_not]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      rw [hmem] at h
      have h2 : ‖x.2‖ = 1 := le_antisymm hx (not_lt.1 h)
      have h1 : ‖-x.2⁻¹‖ = 1 := by rw [norm_neg, norm_inv, h2, inv_one]
      exact ⟨e.symm (x.1, ⟨_, mem_sphere_zero_iff_norm.2 h1⟩), by simp [hc', N]⟩
    · rintro ⟨y, rfl⟩
      beta_reduce
      rw [hc', hmem, hmem, mem_ofPred_eq, mem_ofPred_eq, hnorm']
      simp
  · rw [hc', mem_compl_iff, hmem, mem_ofPred_eq, hnorm', exp_le_one_iff, not_le]
    nlinarith [pi_pos]
  · rw [hc', hmem, mem_ofPred_eq, hnorm', exp_lt_one_iff]
    nlinarith [pi_pos]

end FurtherProofs.InstantonKnot.Join
