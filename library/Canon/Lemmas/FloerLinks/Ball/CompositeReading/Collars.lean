/-
Collars from product coordinates.
-/
import Canon.FoamCategories.Ball.Coordinates
import Canon.Lemmas.FloerLinks.Ball.CompositeReading.Frames
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Collars from product coordinates

Product coordinates with the height changed affinely are smooth with bijective differentials.
Those of a morphism, read from the top downwards or from the bottom upwards, are collars of the
surface at the outer and at the inner sphere, with positive bases as in the morphism's own collars.

## Main results

* `FloerLinks.Ball.hasMFDerivWithinAt_rescale`: coordinates with the height changed affinely.
* `FloerLinks.Ball.exists_top_collar`, `FloerLinks.Ball.exists_bottom_collar`: the collars.
-/

open FoamCat Knot Set Filter Metric Module Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 4) Z]
  {Θ : sphere (0 : E4) 1 × ℝ → Z} {A B : Set ℝ} {a b : ℝ}

/-- The change of height is smooth. -/
theorem contMDiff_heightChange (a b : ℝ) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      fun q : sphere (0 : E4) 1 × ℝ => (q.1, a * q.2 + b) :=
  contMDiff_fst.prodMk (((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.comp
    contMDiff_snd)

/-- Coordinates with the height changed affinely have the differential of the coordinates after
the linear part of the change. -/
theorem hasMFDerivWithinAt_rescale
    (hΘ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ (univ ×ˢ A))
    (hB : MapsTo (fun t => a * t + b) B A) {q : sphere (0 : E4) 1 × ℝ} (hq : q.2 ∈ B) :
    HasMFDerivWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4)
      (fun q : sphere (0 : E4) 1 × ℝ => Θ (q.1, a * q.2 + b)) (univ ×ˢ B) q
      ((mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Θ (univ ×ˢ A) (q.1, a * q.2 + b)).comp
        (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prodMap
          (a • ContinuousLinearMap.id ℝ ℝ)) :
          TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) q →L[ℝ]
            TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) (q.1, a * q.2 + b))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a * t + b) q.2
      (a • ContinuousLinearMap.id ℝ ℝ) :=
    (((hasFDerivAt_id q.2).const_mul a).add_const b).hasMFDerivAt
  have h2 := (hasMFDerivAt_id (I := 𝓡 3) q.1).prodMap h1
  rw [mfderiv_id, h1.mfderiv] at h2
  exact ((hΘ (q.1, a * q.2 + b) ⟨mem_univ _, hB hq⟩).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt.comp q (h2.hasMFDerivWithinAt (s := univ ×ˢ B))
      fun z hz => ⟨mem_univ _, hB hz.2⟩

/-- The differential of coordinates with the height changed affinely. -/
theorem mfderivWithin_rescale
    (hΘ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ (univ ×ˢ A))
    (hB : MapsTo (fun t => a * t + b) B A) (hBu : UniqueDiffOn ℝ B)
    {q : sphere (0 : E4) 1 × ℝ} (hq : q.2 ∈ B) (w : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4)
      (fun q : sphere (0 : E4) 1 × ℝ => Θ (q.1, a * q.2 + b)) (univ ×ˢ B) q (w, s) : E4) =
      (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Θ (univ ×ˢ A) (q.1, a * q.2 + b) (w, a * s) :
        E4) := by
  rw [(hasMFDerivWithinAt_rescale hΘ hB hq).mfderivWithin
    ((uniqueMDiffWithinAt_univ _).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hBu _ hq)))]
  rfl

/-- Coordinates with the height changed affinely have bijective differentials. -/
theorem bijective_mfderivWithin_rescale
    (hΘ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ (univ ×ˢ A))
    (hd : ∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ A,
      Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Θ (univ ×ˢ A) q))
    (ha : a ≠ 0) (hB : MapsTo (fun t => a * t + b) B A) (hBu : UniqueDiffOn ℝ B)
    {q : sphere (0 : E4) 1 × ℝ} (hq : q.2 ∈ B) :
    Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4)
      (fun q : sphere (0 : E4) 1 × ℝ => Θ (q.1, a * q.2 + b)) (univ ×ˢ B) q) := by
  rw [(hasMFDerivWithinAt_rescale hΘ hB hq).mfderivWithin
    ((uniqueMDiffWithinAt_univ _).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hBu _ hq)))]
  exact (hd _ ⟨mem_univ _, hB hq⟩).comp (bijective_id.prodMap
    (⟨fun x y e => mul_left_cancel₀ ha e, fun y => ⟨a⁻¹ * y, mul_inv_cancel_left₀ ha y⟩⟩ :
      Bijective fun x : ℝ => a * x))

variable {X Y : BallLink} {f : BallCobordism X Y} {Φ : sphere (0 : E4) 1 × ℝ → Y.space}

/-- Product coordinates read from the top are a collar of the surface at the outer sphere. -/
theorem exists_top_collar (hΦ : f.IsAnnulusChart Φ) :
    ∃ ε > 0, ε ≤ 1 ∧
      let c : sphere (0 : E4) 1 × ℝ → Y.space := fun q => Φ (q.1, -1 * q.2 + 1)
      let D : Set (sphere (0 : E4) 1 × ℝ) := univ ×ˢ Ico 0 ε
      ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ c D ∧ InjOn c D ∧
      (∀ q ∈ D, Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c D q)) ∧
      c '' (univ ×ˢ {0}) = (𝓡∂ 4).boundary Y.space ∧
      f.surface.carrier ∩ c '' D = c '' {q | q ∈ D ∧ ∃ i t, c (q.1, 0) = Y.link i t} ∧
      ∀ p i t, c (p, 0) = Y.link i t →
        ((⟨Y.link i t, (-1 : ℝ) • mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c D (p, 0)
            (0, (1 : ℝ))⟩,
          ⟨Y.link i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (Y.link i) t (1 : ℝ)⟩) :
            TangentBundle (𝓡∂ 4) Y.space × TangentBundle (𝓡∂ 4) Y.space) ∈ f.surface.frames := by
  obtain ⟨hsmooth, hinj, hd, -, htop, -, ε₀, hε₀, hprod⟩ := hΦ
  set ε : ℝ := min ε₀ 1 with hε
  have hεpos : 0 < ε := lt_min hε₀ one_pos
  have hε0 : ε ≤ ε₀ := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  set c : sphere (0 : E4) 1 × ℝ → Y.space := fun q => Φ (q.1, -1 * q.2 + 1) with hc
  have hmaps : MapsTo (fun t => -1 * t + 1) (Ico (0 : ℝ) ε) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hc0 : ∀ p, c (p, 0) = Φ (p, 1) := fun p => by
    simp only [hc, mul_zero, zero_add]
  have hcs : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ c (univ ×ˢ Ico 0 ε) :=
    hsmooth.comp (contMDiff_heightChange _ _).contMDiffOn fun q hq => ⟨mem_univ _, hmaps hq.2⟩
  have hci : InjOn c (univ ×ˢ Ico 0 ε) := fun q hq q' hq' e => by
    have h := hinj (x₁ := (q.1, -1 * q.2 + 1)) ⟨mem_univ _, hmaps hq.2⟩
      (x₂ := (q'.1, -1 * q'.2 + 1)) ⟨mem_univ _, hmaps hq'.2⟩ e
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by linarith [h.2])
  have hbd : c '' (univ ×ˢ {0}) = (𝓡∂ 4).boundary Y.space := by
    rw [← htop.2.2.1]
    ext y
    constructor
    · rintro ⟨⟨p, τ⟩, ⟨-, hτ⟩, rfl⟩
      obtain rfl : τ = 0 := hτ
      exact ⟨p, (hc0 p).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, hc0 p⟩
  have hlink : ∀ p, ∀ τ ∈ Ico 0 ε,
      (c (p, τ) ∈ f.surface.carrier ↔ ∃ i t, c (p, 0) = Y.link i t) := fun p τ hτ => by
    rw [(hprod p _ (hmaps hτ)).2 (by linarith [hτ.2]), hc0]
    exact ⟨fun h => by
      obtain ⟨i, t, h⟩ := mem_iUnion.1 h
      exact ⟨i, t, h.symm⟩, fun ⟨i, t, h⟩ => mem_iUnion.2 ⟨i, t, h.symm⟩⟩
  have hcd : ∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 ε,
      Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c (univ ×ˢ Ico 0 ε) q) := fun q hq =>
    bijective_mfderivWithin_rescale hsmooth hd (by norm_num) hmaps (uniqueDiffOn_Ico 0 ε) hq.2
  refine ⟨ε, hεpos, hε1, hcs, hci, hcd, hbd, ?_, fun p i t h => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hS, q, hq, rfl⟩
      exact ⟨q, ⟨hq, (hlink q.1 q.2 hq.2).1 hS⟩, rfl⟩
    · rintro _ ⟨q, ⟨hq, h⟩, rfl⟩
      exact ⟨(hlink q.1 q.2 hq.2).2 h, q, hq, rfl⟩
  · exact mem_frames_of_product f.collar_outer' Y.link.contMDiff
      (fun i t => by rw [f.boundary_eq']; exact Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩))
      (fun i t => Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩)) hεpos hcs hci hcd hbd.ge h
      fun τ hτ => (hlink p τ hτ).2 ⟨i, t, h⟩

/-- Product coordinates read from the bottom are a collar of the surface at the inner sphere. -/
theorem exists_bottom_collar (hΦ : f.IsAnnulusChart Φ) :
    ∃ ε > 0, ε ≤ 1 ∧
      let D : Set (sphere (0 : E4) 1 × ℝ) := univ ×ˢ Ico 0 ε
      ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Φ D ∧ InjOn Φ D ∧
      (∀ q ∈ D, Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Φ D q)) ∧
      Φ '' (univ ×ˢ {0}) = f.embedding '' (𝓡∂ 4).boundary X.space ∧
      Φ '' D ⊆ (f.embedding '' (𝓡∂ 4).interior X.space)ᶜ ∧
      f.surface.carrier ∩ Φ '' D =
        Φ '' {q | q ∈ D ∧ ∃ i t, Φ (q.1, 0) = f.embedding (X.link i t)} ∧
      ∀ p i t, Φ (p, 0) = f.embedding (X.link i t) →
        ((⟨f.embedding (X.link i t), (1 : ℝ) • mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Φ D (p, 0)
            (0, (1 : ℝ))⟩,
          ⟨f.embedding (X.link i t),
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun u => f.embedding (X.link i u)) t (1 : ℝ)⟩) :
            TangentBundle (𝓡∂ 4) Y.space × TangentBundle (𝓡∂ 4) Y.space) ∈ f.surface.frames := by
  obtain ⟨hsmooth, hinj, hd, himg, -, hbot, ε₀, hε₀, hprod⟩ := hΦ
  set ε : ℝ := min ε₀ 1 with hε
  have hεpos : 0 < ε := lt_min hε₀ one_pos
  have hsub : (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 ε ⊆ univ ×ˢ Icc 0 1 :=
    prod_mono subset_rfl fun t ht => ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩
  have hlink : ∀ p, ∀ τ ∈ Ico 0 ε,
      (Φ (p, τ) ∈ f.surface.carrier ↔ ∃ i t, Φ (p, 0) = f.embedding (X.link i t)) := fun p τ hτ => by
    rw [(hprod p τ (hsub (mk_mem_prod (mem_univ p) hτ)).2).1 (hτ.2.trans_le (min_le_left _ _))]
    constructor
    · rintro ⟨x, hx, hxe⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨i, t, hxe.symm⟩
    · rintro ⟨i, t, h⟩
      exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, h.symm⟩
  have hcd : ∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 ε,
      Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Φ (univ ×ˢ Ico 0 ε) q) := fun q hq => by
    rw [mfderivWithin_subset hsub ((uniqueMDiffWithinAt_univ _).prod
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Ico 0 ε _ hq.2)))
      ((hsmooth q (hsub hq)).mdifferentiableWithinAt (by simp))]
    exact hd q (hsub hq)
  refine ⟨ε, hεpos, min_le_right _ _, hsmooth.mono hsub, hinj.mono hsub, hcd, hbot,
    (image_mono hsub).trans himg.subset, ?_, fun p i t h => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hS, q, hq, rfl⟩
      exact ⟨q, ⟨hq, (hlink q.1 q.2 hq.2).1 hS⟩, rfl⟩
    · rintro _ ⟨q, ⟨hq, h⟩, rfl⟩
      exact ⟨(hlink q.1 q.2 hq.2).2 h, q, hq, rfl⟩
  · refine mem_frames_of_product f.collar_inner'
      (fun i => f.contMDiff_embedding'.comp (X.link.contMDiff i))
      (fun i t => by
        rw [f.boundary_eq']; exact Or.inr (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩)))
      (fun i t => mem_image_of_mem _ (X.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩))) hεpos
      (hsmooth.mono hsub) (hinj.mono hsub) hcd hbot.ge h fun τ hτ => (hlink p τ hτ).2 ⟨i, t, h⟩

end FloerLinks.Ball

end
