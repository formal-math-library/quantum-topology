/-
Products of a surface and a circle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend

/-!
# Products of a surface and a circle

The product of a surface and a line covers that of the surface and a circle.  A stable frame of the
surface is a frame of the product with the circle.

## Main definitions

* `FurtherProofs.PropertyP.IsCircleProduct J`: the map `J` is this covering.

## Main results

* `FurtherProofs.PropertyP.exists_isCircleProduct`: there is one for every surface.
* `FurtherProofs.PropertyP.IsCircleProduct.exists_comp_eq`: periodic maps are maps of the product.
* `FurtherProofs.PropertyP.IsCircleProduct.isCollar`: collars of the surface in the product.
* `FurtherProofs.PropertyP.IsCircleProduct.exists_frame`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {J : S × ℝ → N}

/-- The map `J` is the covering of the product of a surface and a circle by that of the surface and
a line. -/
structure IsCircleProduct (J : S × ℝ → N) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ J
  surjective : Function.Surjective J
  eq_iff {p q : S × ℝ} : J p = J q ↔ p.1 = q.1 ∧ ∃ k : ℤ, q.2 = p.2 + k * (2 * Real.pi)

/-- **The product of a surface and a circle** as a manifold. -/
theorem exists_isCircleProduct (S : Type) [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : CompactSpace N) (_ : ConnectedSpace N)
      (J : S × ℝ → N), IsCircleProduct J := by
  obtain ⟨N, _, _, _, ⟨Ψ⟩⟩ := exists_diffeomorph_euclideanSpace ((𝓡 2).prod (𝓡 1)) (n := 3)
    (by simp) ∞ (S × Circle)
  have hexp : Function.Surjective Circle.exp := fun z => ⟨_, Circle.exp_arg z⟩
  have : ConnectedSpace Circle := hexp.connectedSpace Circle.exp.continuous
  refine ⟨N, _, _, ‹_›, Ψ.symm.toHomeomorph.isEmbedding.t2Space, Ψ.toHomeomorph.compactSpace,
    Ψ.surjective.connectedSpace Ψ.continuous, Ψ ∘ Prod.map id Circle.exp, ?_,
    Ψ.surjective.comp (Function.surjective_id.prodMap hexp), fun {p q} => ?_⟩
  · exact fun p => ((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph.prodMap
      isLocalDiffeomorph_circleExp p).comp _ _ (Ψ.isLocalDiffeomorph _)
  · exact (Ψ.toEquiv.apply_eq_iff_eq.trans Prod.ext_iff).trans
      (and_congr Iff.rfl (eq_comm.trans Circle.exp_eq_exp))

namespace IsCircleProduct

variable (hJ : IsCircleProduct J)
include hJ

/-- Maps of the covering which are periodic are maps of the product. -/
theorem exists_comp_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Q : Type} [TopologicalSpace Q]
    [ChartedSpace H Q] {F : S × ℝ → Q} (hF : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) I ∞ F)
    (h : ∀ s t, F (s, t + 2 * Real.pi) = F (s, t)) :
    ∃ f : N → Q, ContMDiff (𝓡 3) I ∞ f ∧ ∀ q, f (J q) = F q := by
  have h1 : ∀ q, F (Function.surjInv hJ.surjective (J q)) = F q := fun q => by
    obtain ⟨h2, k, h3⟩ := hJ.eq_iff.1 (Function.surjInv_eq hJ.surjective (J q))
    have h4 : Function.Periodic (fun t => F (q.1, t)) (2 * Real.pi) := h q.1
    refine Eq.trans ?_ ((h4.int_mul k _).symm.trans (congrArg (fun t => F (q.1, t)) h3.symm))
    rw [← h2]
  exact ⟨F ∘ Function.surjInv hJ.surjective,
    (hJ.isLocalDiffeomorph.contMDiff_comp_iff hJ.surjective).1 (hF.congr h1), h1⟩

/-- **Collars of the surface** in the product. -/
theorem isCollar {z : N → ℂ} (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ Real.pi) : IsCollar z J r where
  pos := hr
  contMDiff := hJ.isLocalDiffeomorph.contMDiff
  injOn p hp q hq h := by
    obtain ⟨h1, k, h2⟩ := hJ.eq_iff.1 h
    have hk : k = 0 := by
      have h3 : |(k : ℝ)| < 1 := by
        rw [← mul_lt_mul_iff_left₀ Real.two_pi_pos, ← abs_of_pos Real.two_pi_pos, ← abs_mul,
          abs_of_pos Real.two_pi_pos, abs_lt]
        constructor <;> linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    exact Prod.ext h1 (by simpa [hk] using h2.symm)
  isLocalDiffeomorphAt s t _ := hJ.isLocalDiffeomorph (s, t)
  apply_eq s t _ := hz (s, t)
  exists_eq x _ := by
    obtain ⟨q, rfl⟩ := hJ.surjective x
    have h1 := Complex.norm_mul_exp_arg_mul_I (z (J q))
    rw [hz, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul,
      Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨q.1, hJ.eq_iff.2 ⟨rfl, -k, ?_⟩⟩
    have h2 := congrArg Complex.im hk
    simp at h2
    rw [hz]
    push_cast
    linarith

/-- A stable frame of the surface is a frame of the product. -/
theorem exists_frame [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ N] {n : Fin 3 → S → ℝ}
    {u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s} (h : IsStableFrame (𝓡 2) n u) :
    ∃ f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ ∧
      ∀ i q, mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q
        ((u i q.1, n i q.1) : EuclideanSpace ℝ (Fin 2) × ℝ) = f i (J q) := by
  have h1 : ∀ {p q : S × ℝ} (v : EuclideanSpace ℝ (Fin 2) × ℝ), J p = J q →
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J p v : EuclideanSpace ℝ (Fin 3)) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q v := fun {p q} v hpq => by
    obtain ⟨h2, k, h3⟩ := hJ.eq_iff.1 hpq
    obtain rfl : q = (p.1, p.2 + k * (2 * Real.pi)) := Prod.ext h2.symm h3
    have h4 := (hJ.isLocalDiffeomorph.contMDiff.mdifferentiableAt (x := (p.1, p.2 + k *
      (2 * Real.pi))) (by simp)).hasMFDerivAt.comp p ((hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))
        p).prodMk (((hasFDerivAt_id p.2).add_const (k * (2 * Real.pi))).hasMFDerivAt.comp p
          (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) p)))
    exact DFunLike.congr_fun (h4.congr_of_eventuallyEq (.of_forall fun p =>
      (hJ.eq_iff (p := p) (q := (p.1, p.2 + k * (2 * Real.pi)))).2 ⟨rfl, k, rfl⟩)).mfderiv v
  choose f hf hfs using fun i => exists_descend_field (isOpen_univ (X := S × ℝ))
    (fun p _ => hJ.isLocalDiffeomorph p)
    (contMDiff_prodField (h.contMDiff_normal i) (h.contMDiff_tangent i)) fun p _ q _ hpq => by
      rw [(hJ.eq_iff.1 hpq).1]
      exact h1 _ hpq
  have h2 : ∀ y, LinearIndependent ℝ fun i => f i y := fun y => by
    obtain ⟨q, rfl⟩ := hJ.surjective y
    let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q
    have hD : Function.Injective D :=
      ((hJ.isLocalDiffeomorph q).mfderivToContinuousLinearEquiv (by simp)).injective
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h3 : ∑ i, c i • ((u i q.1, n i q.1) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0 :=
      hD ((map_sum D _ _).trans ((Finset.sum_congr rfl fun i _ => (map_smul D _ _).trans
        (congrArg (c i • ·) (hf i q trivial).symm)).trans (hc.trans (map_zero D).symm)))
    exact congrFun (h.eq_zero q.1 c (by simpa [Prod.snd_sum] using congrArg Prod.snd h3)
      ((Prod.fst_sum ..).symm.trans (congrArg Prod.fst h3)))
  refine ⟨f, ⟨fun {y} _ => h2 y, fun {y} _ => ?_, fun i => contMDiffOn_univ.2 fun y => ?_⟩,
    fun i q => (hf i q trivial).symm⟩
  · have : FiniteDimensional ℝ (TangentSpace (𝓡 3) y) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    exact ((h2 y).span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_fin]; exact (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).ge
  · obtain ⟨q, rfl⟩ := hJ.surjective y
    exact hfs i q trivial

end IsCircleProduct

end FurtherProofs.PropertyP
