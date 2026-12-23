/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Bicollar
import Canon.Lemmas.HQFT.OrientationPreserving
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.GluingExists
import Canon.Manifold.HalfLine

/-!
# Two-sided collars of the seam of glued X-cobordisms

The seam of a gluing of X-cobordisms is a closed hypersurface in the interior of the composite,
and it has a smooth two-sided collar whose halves are collars of the bases of the two pieces.

## Main definitions

* `ShortProofs.SurgeryHQFT.relabelEnds`: a cobordism with its bases read through diffeomorphisms.

## Main results

* `ShortProofs.SurgeryHQFT.exists_seamBicollar`: the two-sided collar of a seam.
-/

open Set Topology Function Manifold HQFT Bordism.HQFTBridge BordismConstruction
open scoped Manifold ContDiff

universe u v

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {n : ℕ}

/-- The sign of an end read through a diffeomorphism that preserves the orientations. -/
theorem sign_mul_boundaryOrientationDet_comp {W : HQFT.Cobordism.{u} n}
    {M : HQFT.PointedClosedManifold.{u} n} {B : HQFT.PointedClosedManifold.{u} n} {i : M.M → W.W}
    (hi : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ i) (hb : ∀ m, i m ∈ (𝓡∂ (n + 1)).boundary W.W)
    (f : B.M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M.M) (hf : B.orientation.IsPreserving M.orientation f) (m : B.M) :
    ∃ a : ℝ, 0 < a ∧
      (((W.orientation.sign (i (f m)) * B.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
          boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (i ∘ f) m) =
        a * ((((W.orientation.sign (i (f m)) * M.orientation.sign (f m) : ℤˣ) : ℤ) : ℝ) *
          boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) i (f m))) := by
  have hd : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) i (f m) := (hi _).mdifferentiableAt (by simp)
  have h0 := fun v => mfderiv_apply_zero_of_mem_boundary hd (hb (f m)) v
  have hm : (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (i ∘ f) m :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) i (f m)).comp
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) f m) :=
    mfderiv_comp m hd (f.mdifferentiable (by simp) m)
  refine ⟨_, hf m, ?_⟩
  rw [show boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (i ∘ f) m) = _ from
    (congrArg boundaryOrientationDet hm).trans (boundaryOrientationDet_comp_right h0 _)]
  have h := ManifoldOrientation.coe_sign_mul_self (M.orientation.sign (f m))
  push_cast at h ⊢
  linear_combination
    -((((W.orientation.sign (i (f m)) : ℤˣ) : ℤ) : ℝ) *
      (((B.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) i (f m)) *
      LinearMap.det (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv (𝓡 n) (𝓡 n) f m).toLinearMap) * h

/-- A cobordism with its bases read through orientation preserving diffeomorphisms. -/
def relabelEnds (W : HQFT.Cobordism.{u} n) {B₀ B₁ : HQFT.PointedClosedManifold.{u} n}
    (f₀ : B₀.M ≃ₘ⟮𝓡 n, 𝓡 n⟯ W.base₀.M)
    (h₀ : B₀.orientation.IsPreserving W.base₀.orientation f₀)
    (f₁ : B₁.M ≃ₘ⟮𝓡 n, 𝓡 n⟯ W.base₁.M)
    (h₁ : B₁.orientation.IsPreserving W.base₁.orientation f₁) : HQFT.Cobordism.{u} n :=
  { W with
    base₀ := B₀
    base₁ := B₁
    incl₀ := W.incl₀ ∘ f₀
    incl₁ := W.incl₁ ∘ f₁
    isClosedEmbedding₀ := W.isClosedEmbedding₀.comp f₀.toHomeomorph.isClosedEmbedding
    isClosedEmbedding₁ := W.isClosedEmbedding₁.comp f₁.toHomeomorph.isClosedEmbedding
    contMDiff₀ := W.contMDiff₀.comp f₀.contMDiff
    contMDiff₁ := W.contMDiff₁.comp f₁.contMDiff
    disjoint_range := W.disjoint_range.mono (range_comp_subset_range _ _)
      (range_comp_subset_range _ _)
    range_union := by
      rw [range_comp, range_comp, (show Surjective f₀ from f₀.surjective).range_eq,
        (show Surjective f₁ from f₁.surjective).range_eq, image_univ, image_univ]
      exact W.range_union
    orientation₀ := fun m => by
      obtain ⟨a, ha, e⟩ := sign_mul_boundaryOrientationDet_comp W.contMDiff₀
        (fun m => W.range_union ▸ Or.inl ⟨m, rfl⟩) f₀ h₀ m
      exact e.trans_lt (mul_neg_of_pos_of_neg ha (W.orientation₀ (f₀ m)))
    orientation₁ := fun m => by
      obtain ⟨a, ha, e⟩ := sign_mul_boundaryOrientationDet_comp W.contMDiff₁
        (fun m => W.range_union ▸ Or.inr ⟨m, rfl⟩) f₁ h₁ m
      exact (mul_pos ha (W.orientation₁ (f₁ m))).trans_le e.ge }

/-- A map that preserves chart signs has injective differentials. -/
theorem injective_mfderiv_of_isPreserving {V W : HQFT.Cobordism.{u} n} {j : V.W → W.W}
    (hj : V.orientation.IsPreserving W.orientation j) (w : V.W) :
    Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j w) := by
  let D : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j w
  have h : LinearMap.det D.toLinearMap ≠ 0 := right_ne_zero_of_mul (hj w).ne'
  exact (LinearMap.equivOfDetNeZero D.toLinearMap h).injective

/-- A preserving map of cobordisms, read in re-charted manifolds. -/
theorem rechart_preserving {V W : HQFT.Cobordism.{u} n} {j : V.W → W.W}
    (hj : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ j)
    (hp : V.orientation.IsPreserving W.orientation j) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
        (toRecharted n W.W ∘ j ∘ fromRecharted n V.W) ∧
      (∀ w, Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1))
        (toRecharted n W.W ∘ j ∘ fromRecharted n V.W) w)) ∧
      (toRechartedTangentOrientation V.orientation).IsPreservedBy
        (toRechartedTangentOrientation W.orientation)
        (toRecharted n W.W ∘ j ∘ fromRecharted n V.W) := by
  have hc : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (toRecharted n W.W ∘ j ∘ fromRecharted n V.W) :=
    (contMDiff_toRecharted ∞).comp (hj.comp (contMDiff_fromRecharted ∞))
  have hd : ∀ m : V.W, (show (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) from
      mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1))
        (toRecharted n W.W ∘ j ∘ fromRecharted n V.W) (toRecharted n V.W m)).comp
        (rechartCLE n : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) =
      (rechartCLE n : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)).comp
        (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j m) := fun m => by
    have h₁ := mfderiv_comp m (g := toRecharted n W.W ∘ j ∘ fromRecharted n V.W)
      (f := toRecharted n V.W) ((hc _).mdifferentiableAt (by simp))
      ((contMDiff_toRecharted 1 m).mdifferentiableAt one_ne_zero)
    have h₂ := mfderiv_comp m (g := toRecharted n W.W) (f := j)
      ((contMDiff_toRecharted 1 _).mdifferentiableAt one_ne_zero)
      ((hj m).mdifferentiableAt (by simp))
    rw [mfderiv_toRecharted] at h₁ h₂
    exact h₁.symm.trans h₂
  have hfactor : ∀ m : V.W, (show (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) from
      mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1))
        (toRecharted n W.W ∘ j ∘ fromRecharted n V.W) (toRecharted n V.W m)) =
      ((rechartCLE n : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)).comp
        (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j m)).comp
        ((rechartCLE n).symm : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1))) := fun m => ContinuousLinearMap.ext fun v => by
    obtain ⟨u, rfl⟩ := (rechartCLE n).surjective v
    exact (DFunLike.congr_fun (hd m) u).trans
      (congrArg (fun u => rechartCLE n ((show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) from mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j m) u))
        ((rechartCLE n).symm_apply_apply u).symm)
  refine ⟨hc, fun w => ?_, isPreservedBy_of_isPreserving (rechartStdBasis n) fun w => ?_⟩
  · have h := hfactor (fromRecharted n V.W w)
    intro a a' e
    exact (rechartCLE n).symm.injective (injective_mfderiv_of_isPreserving hp _
      ((rechartCLE n).injective ((DFunLike.congr_fun h a).symm.trans
        (e.trans (DFunLike.congr_fun h a')))))
  · have h := hfactor (fromRecharted n V.W w)
    have e : LinearMap.det (show (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) from
          mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1))
            (toRecharted n W.W ∘ j ∘ fromRecharted n V.W) w).toLinearMap =
        LinearMap.det (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) from
            mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j w).toLinearMap :=
      (congrArg (fun L => LinearMap.det (ContinuousLinearMap.toLinearMap L)) h).trans
        (LinearMap.det_conj _ (rechartCLE n).toLinearEquiv)
    change 0 < _ * LinearMap.det _
    rw [e]
    exact hp w

variable {X : Type v} [TopologicalSpace X] {x : X} {W₀ W₁ W : XCobordism.{u} X x n}
  {f : W₀.xBase₁.XHomeomorph W₁.xBase₀}

/-- The glued cobordisms of a gluing, as oriented cobordisms of closed manifolds. -/
theorem exists_glued (g : XCobordism.Gluing W₀ W₁ W f) :
    ∃ (Z : ClosedOrientedManifold.Cobordism (forgetEnd W₀.base₁) (forgetEnd W₁.base₁))
      (Z' : ClosedOrientedManifold.Cobordism (forgetEnd W₀.base₀) (forgetEnd W₁.base₁))
      (e : Z.W ≃ₘ⟮(𝓡 n).prod (𝓡∂ 1), 𝓡∂ (n + 1)⟯ W₁.W)
      (e' : Z'.W ≃ₘ⟮(𝓡 n).prod (𝓡∂ 1), 𝓡∂ (n + 1)⟯ W.W)
      (j₀ : (forgetAll W₀.toCobordism).2.2.W → Z'.W) (j₁ : Z.W → Z'.W),
      (∀ y, e (Z.inclIn y) = W₁.incl₀ (f.toDiffeomorph y)) ∧
      (∀ w, e' (j₀ w) = g.j₀ (fromRecharted n W₀.W w)) ∧ (∀ w, e' (j₁ w) = g.j₁ (e w)) ∧
      Glued n (forgetAll W₀.toCobordism).2.2 Z Z' j₀ j₁ := by
  let V : HQFT.Cobordism.{u} n := relabelEnds W₁.toCobordism f.toDiffeomorph f.isPreserving
    (Diffeomorph.refl (𝓡 n) W₁.base₁.M ∞) W₁.base₁.orientation.isPreserving_id
  let U : HQFT.Cobordism.{u} n := relabelEnds W.toCobordism g.base₀.toDiffeomorph
    g.base₀.isPreserving g.base₁.toDiffeomorph g.base₁.isPreserving
  obtain ⟨hc₀, hi₀, hp₀⟩ :=
    rechart_preserving (V := W₀.toCobordism) (W := U) g.contMDiff₀ g.isPreserving₀
  obtain ⟨hc₁, hi₁, hp₁⟩ := rechart_preserving (V := V) (W := U) g.contMDiff₁ g.isPreserving₁
  exact ⟨(forgetAll V).2.2, (forgetAll U).2.2, (rechartedDiffeomorph n W₁.W ∞).symm,
    (rechartedDiffeomorph n W.W ∞).symm, _, _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    hc₀, g.isClosedEmbedding₀, hi₀, hc₁, g.isClosedEmbedding₁, hi₁, hp₀, hp₁, g.range_union,
    g.range_inter, funext g.glue, funext g.incl₀_comp, funext g.incl₁_comp⟩

/-- A collar over the re-charted manifold, with the half line first. -/
theorem collar_swap {Y : ClosedOrientedManifold.{u} n} {Z : Type u} [TopologicalSpace Z]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) Z]
    {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace (n + 1)) A] {ι : Y → Z}
    {c : PartialDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1))
      (Y × EuclideanHalfSpace 1) Z ∞} (hc : IsCollar n ι c)
    (e : Z ≃ₘ⟮(𝓡 n).prod (𝓡∂ 1), 𝓡∂ (n + 1)⟯ A) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞
        (fun p : EuclideanHalfSpace 1 × Y => e (c (p.2, p.1))) ∧
      Injective (fun p : EuclideanHalfSpace 1 × Y => e (c (p.2, p.1))) := by
  have hs : ∀ p, p ∈ c.source := fun p => hc.1 ▸ mem_univ p
  refine ⟨fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (n + 1)) A (IsLocalDiffeomorphAt.comp
    ((𝓡 n).prod (𝓡∂ 1)) Z ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 n) (EuclideanHalfSpace 1) Y
      ∞).isLocalDiffeomorph p) (c.isLocalDiffeomorphAt _ _ _ (hs _)))
    (e.isLocalDiffeomorph _), fun p q h => ?_⟩
  exact (Equiv.prodComm _ _).injective (c.toPartialEquiv.injOn (hs _) (hs _) (e.injective h))

/-- **The two-sided collar of a seam**: a local diffeomorphism of the product of the line and the
middle base whose halves are the images of collars of the two middle bases. -/
theorem exists_seamBicollar [Nonempty W₀.base₁.M] (g : XCobordism.Gluing W₀ W₁ W f) :
    ∃ (b : ℝ × W₀.base₁.M → W.W) (c₀ : EuclideanHalfSpace 1 × W₀.base₁.M → W₀.W)
      (c₁ : EuclideanHalfSpace 1 × W₀.base₁.M → W₁.W),
      IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ b ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c₀ ∧ Injective c₀ ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c₁ ∧ Injective c₁ ∧
      (∀ y, c₀ (halfLineMk 0, y) = W₀.incl₁ y) ∧
      (∀ y, c₁ (halfLineMk 0, y) = W₁.incl₀ (f.toDiffeomorph y)) ∧
      ∀ y t, (t ≤ 0 → b (t, y) = g.j₀ (c₀ (halfLineMk (-t), y))) ∧
        (0 ≤ t → b (t, y) = g.j₁ (c₁ (halfLineMk t, y))) := by
  obtain ⟨Z, Z', e, e', j₀, j₁, he, he₀, he₁, hG⟩ := exists_glued g
  obtain ⟨b, c₀, c₁, hb, hc₀, hc₁, hbc⟩ := SeamCollar.bicollarNE (n := n) (localDiffeo n)
    (retract n) _ _ _ _ _ _ j₀ j₁ ‹_› hG
  have h0 : (0 : EuclideanHalfSpace 1) = halfLineMk 0 :=
    Subtype.ext ((show (0 : EuclideanSpace ℝ (Fin 1)) = _ by
      simp only [halfLineMk, max_self]
      exact (PiLp.single_eq_zero_iff (p := 2) (β := fun _ : Fin 1 => ℝ) (0 : Fin 1)).2 rfl |>.symm))
  have hn : ∀ t : ℝ, t ≤ 0 → hp t = halfLineMk (-t) := fun t ht =>
    Subtype.ext (by simp [hp, halfLineMk, abs_of_nonpos ht, ht])
  have hp' : ∀ t : ℝ, 0 ≤ t → hp t = halfLineMk t := fun t ht =>
    Subtype.ext (by simp [hp, halfLineMk, abs_of_nonneg ht, ht])
  have hs₀ := collar_swap hc₀ (rechartedDiffeomorph n W₀.W ∞).symm
  have hs₁ := collar_swap hc₁ e
  refine ⟨fun p => e' (b (p.2, p.1)), _, _, fun p => ?_, hs₀.1, hs₀.2, hs₁.1, hs₁.2, fun y => ?_,
    fun y => ?_, fun y t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡∂ (n + 1)) W.W (IsLocalDiffeomorphAt.comp
      ((𝓡 n).prod (𝓡∂ 1)) Z'.W ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 n) ℝ W₀.base₁.M
        ∞).isLocalDiffeomorph p) (b.isLocalDiffeomorphAt _ _ _ (hb ▸ mem_univ _)))
      (e'.isLocalDiffeomorph _)
  · exact congrArg (fromRecharted n W₀.W) (h0 ▸ hc₀.2 y)
  · exact (congrArg e (h0 ▸ hc₁.2 y)).trans (he y)
  · exact (congrArg e' ((hbc y t).1 ht)).trans ((he₀ _).trans (by rw [hn t ht]; rfl))
  · exact (congrArg e' ((hbc y t).2 ht)).trans ((he₁ _).trans (by rw [hp' t ht]))

end ShortProofs.SurgeryHQFT

end
