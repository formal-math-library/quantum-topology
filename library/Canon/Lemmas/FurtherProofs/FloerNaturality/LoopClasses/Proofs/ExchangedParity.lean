/-
The parity of the circle that an exchange brings in.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.LoopParity
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.LoopPoints
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.ExchangeWindings

/-!
# The parity of the circle that an exchange brings in

In a complete system of a handlebody one circle is exchanged for a dual one.  Read on the surface of
a diagram, the intersection with the new circle has modulo two the parity of the turns along the old
one, for every system in which only one circle is exchanged.

## Main definitions

* `FurtherProofs.FloerNaturality.curveParity`: the parity of the intersection with a curve.

## Main results

* `FurtherProofs.FloerNaturality.IsCircleExchange.hasParity`: the curve of an exchange.
-/

open Set Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FloerAnalysis.Isotopy (IsDiagramFamily)
open FloerAnalysis.BDC (curveMap)
open FloerTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {E : PointedDiagram} (hk : E.k = 1) {F : BasedSurface}
  {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {X X' : Body F} {γ : SimpleClosedCurve (𝓡 2) F}
  {a a' b : Fin E.d → Circle → E.Surface}

/-- **The parity** of the intersection with a closed curve of the based surface. -/
def curveParity (d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) :
    (H1 F →ₗ[ℤ] ℤ) →+ (H1 E.Surface →ₗ[ℤ] ℤ) →+ ZMod 2 :=
  (loopParity hk).comp
    (LinearMap.lcomp ℤ ℤ (pullback (d.symm.toHomeomorph : C(F, E.Surface)))).toAddMonoidHom

/-- **The circle that an exchange brings in.** The circles `a` belong to the handlebody `X` and `a'`
to `X'`, where `a' k` crosses `a k` once and no other circle of `a`.  Two points that weigh periodic
domains by their turns along `a k` weigh them by the parity of the new circle. -/
theorem IsCircleExchange.hasParity (h : IsCircleExchange X X' γ) (ha : IsDiagramFamily E a)
    (ha' : IsDiagramFamily E a') (hx : CurveFamily.Crosses a a') (hX : X.IsReadBy d a)
    (hX' : X'.IsReadBy d a') {k : Fin E.d} (hdis : ∀ l ≠ k, Disjoint (range (a l)) (range (a' k)))
    (hmeet : ∃ x, range (a k) ∩ range (a' k) = {x}) {q : Fin 2 → E.Surface}
    (hq : ∀ {g : E.Surface → ℤ} {n : Fin E.d → ℤ}, Manifold3.IsPeriodicDomain univ
      (Manifold3.circleSet a) (Manifold3.circleSet b) ∅ g → HasTurns a b g n →
        g (q 0) - g (q 1) = n k) :
    HasParity (curveParity hk d (degree (curveMap γ))) a b q := by
  have := E.isOfType.compactSpace
  intro hac g p p' hg hp _
  obtain ⟨β, A, htr, hβγ, -, hXw, hXw'⟩ := h.exists_windings
  obtain ⟨c, hc, hr⟩ := hX
  obtain ⟨c', hc', hr'⟩ := hX'
  -- the intersection form on the based surface
  let φ : (H1 F →ₗ[ℤ] ℤ) →ₗ[ℤ] H1 E.Surface →ₗ[ℤ] ℤ :=
    LinearMap.lcomp ℤ ℤ (pullback (d.symm.toHomeomorph : C(F, E.Surface)))
  let Q := (circlePairing hk).compl₁₂ φ φ
  have hQ : ∀ L, Q L L = 0 := fun L => circlePairing_self hk _
  have hQ' := pairing_curveMap d (Q := circlePairing hk) fun _ _ hγ hδ =>
    circlePairing_degree hk hγ hδ
  have hiso : ∀ {L L'}, L ∈ X'.windings → L' ∈ X'.windings → Q L L' = 0 :=
    hc'.isOfSystem.pairing_eq_zero hQ fun α β => (hQ' α β).1
  have hmem : ∀ {L}, L ∈ Submodule.span ℤ ((fun α => degree (curveMap α)) '' A) →
      L ∈ X'.windings := fun hL => hXw' ▸ Submodule.span_mono (subset_insert _ _) hL
  have hγ : degree (curveMap γ) ∈ X'.windings := hXw' ▸ Submodule.subset_span (mem_insert _ _)
  -- circles of the diagram are multiples of curves
  have hcirc : ∀ {e : C(Circle, E.Surface)} {α : SimpleClosedCurve (𝓡 2) F},
      Topology.IsEmbedding e → α.range = d '' range e →
        ∃ ε : ℤ, degree e = ε • φ (degree (curveMap α)) := by
    intro e α he hα
    have h1 : φ (degree (curveMap α)) =
        degree ((d.symm.toHomeomorph : C(F, E.Surface)).comp (curveMap α)) :=
      LinearMap.ext fun u => degree_pullback _ _ u
    rw [h1]
    refine exists_degree_eq_smul he
      (d.symm.toHomeomorph.isEmbedding.comp (isEmbedding_curveMap α)) (Eq.symm ?_)
    refine (range_comp d.symm (curveMap α)).trans ?_
    rw [range_curveMap, hα, ← image_comp]
    simp
  choose ε hε using fun l => hcirc (e := ⟨a l, hac l⟩) (ha.isSmoothEmbedding l).isEmbedding (hr l)
  obtain ⟨ε', hε'⟩ := hcirc (e := ⟨a' k, (ha'.isSmoothEmbedding k).isEmbedding.continuous⟩)
    (ha'.isSmoothEmbedding k).isEmbedding (hr' k)
  choose m u hu hcm using fun l => Submodule.mem_span_insert.1
    (hXw ▸ (hc.isOfSystem.2.2.2.2.1 l).degree_mem)
  have h1 : ∀ l, Q (degree (curveMap γ)) (degree (curveMap (c l))) =
      m l * Q (degree (curveMap γ)) (degree (curveMap β)) := fun l => by
    rw [hcm, map_add, map_smul, hiso hγ (hmem (hu l)), add_zero, smul_eq_mul]
  have h2 : ∀ l, Q (degree (curveMap (c l))) (degree (curveMap (c' k))) =
      m l * Q (degree (curveMap β)) (degree (curveMap (c' k))) := fun l => by
    rw [hcm, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hiso (hmem (hu l)) (hc'.isOfSystem.2.2.2.2.1 k).degree_mem, add_zero, smul_eq_mul]
  have hsign : ∀ l s t, a l s = a' k t → crossingSign (a l) (a' k) s t ≠ 0 := fun l s t hst => by
    obtain h' | h' := lt_or_gt_of_ne (hx l k s t hst)
    · rw [crossingSign, sign_neg h']
      decide
    · rw [crossingSign, sign_pos h']
      decide
  have h3 : ∀ l, algebraicIntersection (a l) (a' k) =
      ε l * (ε' * (m l * Q (degree (curveMap β)) (degree (curveMap (c' k))))) := fun l => by
    rw [← circlePairing_degree hk (ha.isSmoothEmbedding l) (ha'.isSmoothEmbedding k) (hsign l),
      ← h2]
    refine (congrArg₂ (fun L L' => circlePairing hk L L') (hε l) hε').trans ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_left_comm _ _ _
  -- only the circle that is exchanged counts
  obtain ⟨x, hxk⟩ := hmeet
  have hu1 := AbsoluteGrading.algebraicIntersection_mul_self_of_meet_once
    (ha.isSmoothEmbedding k).isEmbedding.injective (ha'.isSmoothEmbedding k).isEmbedding.injective
    hxk (hsign k)
  have hu2 := h3 k ▸ IsUnit.of_mul_eq_one _ hu1
  obtain ⟨hεk, hu3⟩ := IsUnit.mul_iff.1 hu2
  obtain ⟨hε'', hu4⟩ := IsUnit.mul_iff.1 hu3
  obtain ⟨hmk, ht⟩ := IsUnit.mul_iff.1 hu4
  have h4 : ∀ l ≠ k, ε l * m l = 0 := fun l hl => by
    have h5 := h3 l
    rw [AbsoluteGrading.algebraicIntersection_eq_zero_of_disjoint (hdis l hl)] at h5
    rcases mul_eq_zero.1 h5.symm with h6 | h6
    · rw [h6, zero_mul]
    · rw [(mul_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left hε''.ne_zero)).resolve_right ht.ne_zero,
        mul_zero]
  have hs : IsUnit (Q (degree (curveMap γ)) (degree (curveMap β))) :=
    (hQ' γ β).2 htr.symm (hβγ.imp fun x hx => (inter_comm _ _).trans hx)
  have h5 : circlePairing hk (φ (degree (curveMap γ))) (AbsoluteGrading.circleSum a hac p) =
      p k * (ε k * (m k * Q (degree (curveMap γ)) (degree (curveMap β)))) := by
    have h6 : ∀ l, circlePairing hk (φ (degree (curveMap γ))) (degree ⟨a l, hac l⟩) =
        ε l * (m l * Q (degree (curveMap γ)) (degree (curveMap β))) := fun l => by
      rw [hε, map_smul, smul_eq_mul, ← h1]
      rfl
    rw [AbsoluteGrading.circleSum, map_sum, Finset.sum_eq_single k]
    · rw [map_smul, smul_eq_mul, h6]
    · intro l _ hl
      rw [map_smul, h6, ← mul_assoc, h4 l hl, zero_mul, smul_zero]
    · simp
  have hodd : ∀ {n : ℤ}, IsUnit n → (n : ZMod 2) = 1 := fun hn => by
    obtain rfl | rfl := Int.isUnit_iff.1 hn <;> rfl
  show _ = ((circlePairing hk (φ (degree (curveMap γ))) (AbsoluteGrading.circleSum a hac p) : ℤ) :
    ZMod 2)
  rw [h5, ← hq hg hp]
  push_cast
  rw [hodd hεk, hodd hmk, hodd hs, mul_one, mul_one, mul_one, Fin.sum_univ_two, CharTwo.sub_eq_add]

end FurtherProofs.FloerNaturality

end
