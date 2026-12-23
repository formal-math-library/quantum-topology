/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.FHT.ZeroSection

/-!
# Push-forwards along isotopic tubes

The push-forward along the zero section of a tubular neighbourhood does not change when the
neighbourhood and the identification of the twistings along it vary continuously.

## Main results

* `KTheory.CompactOperatorBundle.tubularPushforward_eq_of_isotopy`: invariance under isotopies.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
  MulAction.toSemigroupAction SemigroupAction.toSMul

variable {G X Y Z V H P Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [T2Space V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G Y H Q} {q : V → ℝ}
  {b : EquivariantMap G Z X} {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
  [PreconnectedSpace T]

/-- **Isotopic tubular neighbourhoods give the same push-forward.** -/
theorem tubularPushforward_eq_of_isotopy {j : T → EquivariantMap G (Y × V) Z}
    (hj : ∀ t, IsOpenEmbedding (j t).1)
    (hJ : IsOpenEmbedding fun y : (Y × V) × T => ((j y.2).1 y.1, y.2))
    (κ : ∀ t, Pairing σ (trivialTwisting G V ℂ) (τ.pullback (b.compMap (j t)))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    (hκ : ∀ s t, (κ s).tensor = (κ t).tensor)
    (hκc : Continuous fun p : (Q × (trivialProjectiveRep G ℂ).Frames V) × T =>
      ((κ p.2).frame p.1.1 p.1.2).1.2)
    (S : SpinorModule G V q) (x : σ.twistedK) (s t : T) :
    τ.tubularPushforward b (j s) (hj s) (κ s) S x =
      τ.tubularPushforward b (j t) (hj t) (κ t) S x := by
  obtain ⟨w, hw, -⟩ := (σ.prodPairing V).existsUnique_isProduct IsHomeomorph.id x.2
    S.augmentation_thomClass_eq_zero
  have hz := fun t => ((κ t).existsUnique_isProduct IsHomeomorph.id x.2
    S.augmentation_thomClass_eq_zero).exists
  choose z hz using hz
  have hE := fun t => exists_push_eq_pushOpen τ σ S (hj t) (κ t) hw (hz t)
  choose E W hE hW hfr hEz using hE
  have hWt : ∀ t, W t = W s := fun t => Subtype.ext (ContinuousLinearMap.ext fun v => by
    rw [← hW, ← hW, hκ t s])
  have hEv : ∀ t p, (E t p).1 = ((j t).1 (σ.proj p.1, p.2),
      τ.act ((κ t).frame p.1 (p.2, Frame.one)).1.2 (W s)) := fun t p => by
    refine Prod.ext ((hE t).proj_map p) ?_
    have hu : star (W t) * W s = 1 := by
      rw [hWt]
      exact Subtype.ext (Unitary.star_mul_self_of_mem (W s).2)
    rw [hfr t p.1 (p.2, Frame.one), τ.act_mul, hu, τ.act_one]
  have hc : Continuous fun p : (Q × V) × T => E p.2 p.1 := by
    refine continuous_induced_rng.2 (Continuous.congr (Continuous.prodMk ?_ ?_)
      fun p => (hEv p.2 p.1).symm)
    · exact (continuous_fst.comp hJ.continuous).comp
        (((σ.continuous_proj.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    · exact τ.continuous_act.comp ((hκc.comp (((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_const)).prodMk
          continuous_snd)).prodMk continuous_const)
  have h := IsBundleMap.push_eq_of_isotopy hE hj hc hJ hw.augmentation_product s t
  have e : ∀ t, (τ.tubularPushforward b (j t) (hj t) (κ t) S x).1 = (hE t).push (hj t) w :=
    fun t => (tubularPushforward_eq (hj t) (κ t) S x (hz t)).trans (hEz t).symm
  exact Subtype.ext ((e s).trans (h.trans (e t).symm))

end KTheory.CompactOperatorBundle
