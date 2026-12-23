/-
Isotopies of the collar of a lens.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensBoundary

/-!
# Isotopies of the collar

The collar of a lens is a product of the surface and an interval. A motion of the product which
rests near the ends is a motion of the manifold.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.Lens.contMDiffAt_foot`: the foot is smooth;
* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_isotopy`: isotopies of the collar.
-/

noncomputable section

open CategoryTheory Set Filter Function Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality.SideReading.Lens

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {R : SideReading S T} {V : BasedSide X} (L : R.Lens V)

/-- The foot is smooth inside the collar. -/
theorem contMDiffAt_foot {y : X.carrier} (hy : L.time y ∈ Ioo (-16 : ℝ) 16) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ L.foot y := by
  let U : TopologicalSpace.Opens X.carrier :=
    ⟨{y | L.time y ∈ Ioo (-16 : ℝ) 16}, isOpen_Ioo.preimage L.contMDiff_time.continuous⟩
  have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : U => L.flow (-L.time y) y :=
    L.isCollared.isFlowOf.contMDiff.comp
      ((L.contMDiff_time.comp contMDiff_subtype_val).neg.prodMk contMDiff_subtype_val)
  have h2 : ∀ y : U, R.incl V (L.foot y) = L.flow (-L.time y) y := fun y =>
    L.incl_foot (Ioo_subset_Icc_self y.2)
  obtain ⟨b, hb, hbi⟩ := R.exists_contMDiff_lift V h1 fun y => by
    rw [← R.range_incl, ← h2]
    exact mem_range_self _
  obtain rfl : b = fun y : U => L.foot y := funext fun y =>
    (R.isSmoothEmbedding V).isEmbedding.injective ((hbi y).trans (h2 y).symm)
  exact (contMDiffAt_subtype_iff (U := U) (f := L.foot) (x := ⟨y, hy⟩)).1 (hb _)

/-- **Isotopies of the collar.** Motions of the product of the surface and the line which rest away
from the surface are motions of the manifold. -/
theorem exists_isotopy {G G' : ℝ → R.surface V × ℝ → R.surface V × ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (uncurry G))
    (hG' : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (uncurry G'))
    (hGG : ∀ s p, G' s (G s p) = p) (hGG' : ∀ s p, G s (G' s p) = p)
    (hfix : ∀ s p, 8 ≤ |p.2| → G s p = p) :
    ∃ Ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × X.carrier => Ψ p.1 p.2) ∧
      (∀ s y, L.time y ∉ Icc (-16 : ℝ) 16 → Ψ s y = y) ∧
      ∀ s x, ∀ t ∈ Icc (-16 : ℝ) 16, Ψ s (L.flow t (R.incl V x)) =
        L.flow (G s (x, t)).2 (R.incl V (G s (x, t)).1) := by
  classical
  have ht := L.contMDiff_time
  let c (p : R.surface V × ℝ) : X.carrier := L.flow p.2 (R.incl V p.1)
  have hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c :=
    L.isCollared.isFlowOf.contMDiff.comp
      (contMDiff_snd.prodMk ((R.isSmoothEmbedding V).contMDiff.comp contMDiff_fst))
  have hfix' : ∀ s p, 8 ≤ |p.2| → G' s p = p := fun s p hp => by
    conv_lhs => rw [← hfix s p hp]
    exact hGG s p
  let A (G : ℝ → R.surface V × ℝ → R.surface V × ℝ) (s : ℝ) (y : X.carrier) : X.carrier :=
    if L.time y ∈ Icc (-16 : ℝ) 16 then c (G s (L.foot y, L.time y)) else y
  have hA : ∀ (G : ℝ → R.surface V × ℝ → R.surface V × ℝ) s p, p.2 ∈ Icc (-16 : ℝ) 16 →
      A G s (c p) = c (G s p) := fun G s p hp => by
    simp only [A, c, L.time_flow hp, if_pos hp, L.foot_flow hp]
  have hinv : ∀ {G G' : ℝ → R.surface V × ℝ → R.surface V × ℝ}, (∀ s p, G' s (G s p) = p) →
      (∀ s p, 8 ≤ |p.2| → G' s p = p) → ∀ s y, A G' s (A G s y) = y := fun {G G'} h h' s y => by
    by_cases hy : L.time y ∈ Icc (-16 : ℝ) 16
    · -- the collar is kept
      set p := (L.foot y, L.time y)
      have hp : (G s p).2 ∈ Icc (-16 : ℝ) 16 := by
        rcases le_or_gt 8 |(G s p).2| with h1 | h1
        · rwa [← h' s _ h1, h]
        · exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
      have hyp : c p = y := L.flow_foot hy
      rw [← hyp, hA G s p hy, hA G' s _ hp, h]
    · simp only [A, if_neg hy]
  have hsm : ∀ {G : ℝ → R.surface V × ℝ → R.surface V × ℝ},
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (uncurry G) →
      (∀ s p, 8 ≤ |p.2| → G s p = p) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × X.carrier => A G p.1 p.2 := by
    rintro G h h' ⟨s, y⟩
    by_cases hy : L.time y ∈ Ioo (-16 : ℝ) 16
    · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ∞
          (fun p : ℝ × X.carrier => (p.1, L.foot p.2, L.time p.2)) (s, y) :=
        contMDiffAt_fst.prodMk (((L.contMDiffAt_foot hy).comp (s, y) contMDiffAt_snd).prodMk
          (ht.contMDiffAt.comp (s, y) contMDiffAt_snd))
      refine ((hc.comp h).contMDiffAt.comp (s, y) h1).congr_of_eventuallyEq ?_
      filter_upwards [(ht.continuous.comp continuous_snd).continuousAt.eventually
        (isOpen_Ioo.mem_nhds hy)] with p hp
      exact if_pos (Ioo_subset_Icc_self hp)
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      have hy' : 8 < |L.time y| := by
        by_contra! h3
        exact hy ⟨by linarith [(abs_le.1 h3).1], by linarith [(abs_le.1 h3).2]⟩
      filter_upwards [(ht.continuous.comp continuous_snd).abs.continuousAt.eventually
        (lt_mem_nhds hy')] with p hp
      by_cases hp' : L.time p.2 ∈ Icc (-16 : ℝ) 16
      · show A G p.1 p.2 = p.2
        rw [show A G p.1 p.2 = _ from if_pos hp', h' _ _ hp.le]
        exact L.flow_foot hp'
      · exact if_neg hp'
  exact ⟨fun s =>
    { toFun := A G s
      invFun := A G' s
      left_inv := hinv hGG hfix' s
      right_inv := hinv hGG' hfix s
      contMDiff_toFun := (hsm hG hfix).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hsm hG' hfix').comp (contMDiff_const.prodMk contMDiff_id) },
    hsm hG hfix, fun s y hy => if_neg hy, fun s x t ht => hA G s (x, t) ht⟩

end FurtherProofs.FloerNaturality.SideReading.Lens

end
