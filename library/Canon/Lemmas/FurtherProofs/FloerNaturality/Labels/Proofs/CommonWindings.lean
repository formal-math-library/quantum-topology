/-
Integral functions on the common windings of two families, and the label of a common point.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.CutClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.TriangleLabels

/-!
# Common windings

On a closed surface the windings that two systems of circles have in common are a direct summand of
all windings.  So an integral function on them is the value of a class of the surface.  A class is
the label of a common point for at most one such function, as every common winding is that of a
class of discs from the point to itself.

## Main results

* `FurtherProofs.FloerNaturality.HasLabel.eqOn`: labels of one point.
* `FurtherProofs.FloerNaturality.exists_forall_circleSum_eq`: functions on the common windings.
* `FurtherProofs.FloerNaturality.mem_windingSpan_of_dual`: windings of circles that bound.
-/

open Set Filter Function Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open Bruschlinsky FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement Module
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b : Fin d → Circle → S} {z : S}

omit [CompactSpace S] in
/-- **Two labels of one point agree on the common windings.** -/
theorem HasLabel.eqOn [Nonempty S] {κ κ' : H1 S} {x : SymmetricProductSpace S d}
    (hS : _root_.Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    (hab : Crosses a b) (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (h : HasLabel κ a b z x)
    (h' : HasLabel κ' a b z x) {L : H1 S →ₗ[ℤ] ℤ}
    (hL : L ∈ windingSpan (range (range ∘ a)) ⊓ windingSpan (range (range ∘ b))) : L κ = L κ' := by
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  obtain ⟨p, rfl⟩ := exists_circleSum_eq (fun k => (ha.1 k).isEmbedding) hL.1
  obtain ⟨q, hq⟩ := exists_circleSum_eq (fun k => (hb.1 k).isEmbedding) (neg_mem hL.2)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [circleSum]
  obtain ⟨φ, hφ⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination hS (by omega) ha' hb' hx
    (p := p) (q := q) fun u => by
      simpa [circleSum_cls] using
        LinearMap.congr_fun ((add_comm _ _).trans (eq_neg_iff_add_eq_zero.1 hq)) (cls u)
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha' hb' hab φ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  exact (h φ μ f p ha'.continuous hμ hf (hφ f hf).1).symm.trans
    (h' φ μ f p ha'.continuous hμ hf (hφ f hf).1)

/-- A winding some multiple of which lies in the span of a system of circles lies in the span. -/
theorem mem_windingSpan_of_smul (hS : _root_.Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z)
    {n : ℤ} (hn : n ≠ 0) {L : H1 S →ₗ[ℤ] ℤ} (hL : n • L ∈ windingSpan (range (range ∘ a))) :
    L ∈ windingSpan (range (range ∘ a)) := by
  obtain ⟨δ, hδ, hd⟩ := GradingAgreement.exists_dual_system hS ha
  obtain ⟨v, hv, -⟩ := hd.exists_dual_classes ha hδ
  obtain ⟨q, hq⟩ := exists_circleSum_eq (fun k => (ha.1 k).isEmbedding) hL
  have hqv : ∀ k, q k = n * L (v k) := fun k => by
    have := LinearMap.congr_fun hq (v k)
    simpa [circleSum, LinearMap.sum_apply, hv] using this
  have e : circleSum a ha.isCurveFamily.continuous (fun k => L (v k)) = L := by
    refine LinearMap.ext fun u => mul_left_cancel₀ hn ?_
    have := LinearMap.congr_fun hq u
    simp only [circleSum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hqv] at this ⊢
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  exact e ▸ circleSum_mem_windingSpan (fun k => (ha.1 k).isEmbedding) _

/-- **An integral function on the common windings** of two systems is the value of a class. -/
theorem exists_forall_circleSum_eq (hS : _root_.Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) {c : (Fin d → ℤ) → ℤ}
    (hc : ∀ p q, circleSum a ha.isCurveFamily.continuous p ∈ windingSpan (range (range ∘ b)) →
      circleSum a ha.isCurveFamily.continuous q ∈ windingSpan (range (range ∘ b)) →
        c (p + q) = c p + c q) :
    ∃ κ : H1 S, ∀ p, circleSum a ha.isCurveFamily.continuous p ∈ windingSpan (range (range ∘ b)) →
      circleSum a ha.isCurveFamily.continuous p κ = c p := by
  obtain ⟨δ, hδ, hd⟩ := GradingAgreement.exists_dual_system hS ha
  obtain ⟨v, hv, -⟩ := hd.exists_dual_classes ha hδ
  let C : (Fin d → ℤ) →ₗ[ℤ] H1 S →ₗ[ℤ] ℤ :=
    Fintype.linearCombination ℤ fun k => degree ⟨a k, ha.isCurveFamily.continuous k⟩
  let P : Submodule ℤ (Fin d → ℤ) := (windingSpan (range (range ∘ b))).comap C
  let c' : P →+ ℤ := AddMonoidHom.mk' (fun p => c p) fun p q => hc p q p.2 q.2
  have : Module.IsTorsionFree ℤ ((Fin d → ℤ) ⧸ P) := .of_smul_eq_zero fun n x hx => by
    obtain ⟨x, rfl⟩ := P.mkQ_surjective x
    refine or_iff_not_imp_left.2 fun hn => (Submodule.Quotient.mk_eq_zero P).2 ?_
    rw [← map_smul] at hx
    have := (Submodule.Quotient.mk_eq_zero P).1 hx
    exact mem_windingSpan_of_smul hS hb hn (map_smul C n x ▸ this)
  have : Module.Free ℤ ((Fin d → ℤ) ⧸ P) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property P.mkQ LinearMap.id P.mkQ_surjective
  have hmem : ∀ x, x - s (P.mkQ x) ∈ P := fun x => by
    refine (Submodule.Quotient.mk_eq_zero P).1 ((map_sub P.mkQ _ _).trans (sub_eq_zero.2 ?_))
    exact (LinearMap.congr_fun hs (P.mkQ x)).symm
  let E : (Fin d → ℤ) →+ ℤ := c'.comp (AddMonoidHom.mk' (fun x => ⟨_, hmem x⟩) fun x y =>
    Subtype.ext (by simp; abel))
  refine ⟨∑ k, E (fun j => if k = j then 1 else 0) • v k, fun p hp => ?_⟩
  have h0 : P.mkQ p = 0 := (Submodule.Quotient.mk_eq_zero P).2 hp
  have hE : E p = c p := congrArg c (by
    show p - s (P.mkQ p) = p
    rw [h0, map_zero, sub_zero])
  rw [← hE]
  refine Eq.trans ?_ (E.toIntLinearMap.pi_apply_eq_sum_univ p).symm
  simp [circleSum, LinearMap.sum_apply, hv, mul_comm]

/-- **Windings on which circles bound.**  A winding lies in the span of a system of circles when the
class dual to it vanishes along the circles. -/
theorem mem_windingSpan_of_dual (hS : _root_.Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z)
    {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)} (hQ : IsIntersectionForm ℚ Q) (hn : Q.Nondegenerate)
    [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)] (hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d)
    {L : H1 S →ₗ[ℤ] ℤ} {y : H1 S} (h : evalClass y = Q ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ L))
    (h0 : ∀ k, degree (circleMap (ha.1 k)) y = 0) : L ∈ windingSpan (range (range ∘ a)) := by
  have : Nonempty S := ⟨z⟩
  obtain ⟨δ, hδ, hd⟩ := GradingAgreement.exists_dual_system hS ha
  have hε : ∀ k, algebraicIntersection (a k) (δ k) * algebraicIntersection (a k) (δ k) = 1 :=
    fun k => algebraicIntersection_mul_self_of_meet_once (ha.1 k).isEmbedding.injective
      (hδ.1 k).isEmbedding.injective (hd.meet_once k).choose_spec (hd.transverse k k)
  set q : Fin d → ℤ := fun k => algebraicIntersection (a k) (δ k) * degree (circleMap (hδ.1 k)) y
    with hq
  have key : Q (∑ k, (q k : ℚ) • circleClass ℚ (circleMap (ha.1 k))) = evalClass y := by
    refine linearMap_ext_of_isDualPair hdim hd ha hδ fun e he hm => ?_
    rw [map_sum, LinearMap.sum_apply, evalClass_apply, circleClass_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rcases hm with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [h0 l, Int.cast_zero]
      exact Finset.sum_eq_zero fun i _ => by rw [hQ.apply_family ha, mul_zero]
    · rw [Finset.sum_eq_single l (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ l) h,
        hQ.apply_eq_algebraicIntersection (ha.1 l) he (hd.transverse l l)]
      · rw [← Int.cast_mul, hq]
        exact congrArg _ (by linear_combination degree (circleMap (hδ.1 l)) y * hε l)
      · rw [hQ.apply_eq_algebraicIntersection (ha.1 i) he (hd.transverse i l),
          algebraicIntersection_eq_zero_of_disjoint (hd.disjoint i l hi), Int.cast_zero, mul_zero]
  have e : circleSum a ha.isCurveFamily.continuous q = L := LinearMap.ext fun u => by
    have := LinearMap.congr_fun ((Q.toDual hn).injective (key.trans h)) u
    refine Int.cast_injective (α := ℚ) (Eq.trans ?_ this)
    simp [circleSum, LinearMap.sum_apply]
  exact e ▸ circleSum_mem_windingSpan (fun k => (ha.1 k).isEmbedding) _

end FurtherProofs.FloerNaturality
