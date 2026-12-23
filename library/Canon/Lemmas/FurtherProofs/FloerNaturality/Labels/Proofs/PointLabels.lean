/-
Every common point of two systems of circles has a label.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.Admissible
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.CommonWindings
import Canon.Lemmas.FurtherProofs.GradingAgreement.Proofs.SystemChain

/-!
# Labels of common points

The index of a class of discs from a common point of two tori to itself, less twice its multiplicity
at the basepoint, depends on its turns round the circles only, and it is additive.  So on a closed
surface it is the value of a class of the surface, a label of the point.

## Main results

* `FurtherProofs.FloerNaturality.index_sub_eq_of_turns`: the index depends on the turns.
* `FurtherProofs.FloerNaturality.exists_hasLabel`: each common point has a label.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Bruschlinsky
open FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement
open FloerTheory (mem_offCurves_of_notMem)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S} {z : S} (hS : _root_.Surface.IsOfType S d 0 0)
  (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hab : Crosses a b)
  {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
include hS ha hb hab hx

/-- **The index of a loop less twice its multiplicity** depends on the turns round the first family
only. -/
theorem index_sub_eq_of_turns {φ φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x}
    {μ μ' : ℤ} {f f' : S → ℤ} {p : Fin d → ℤ} (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ)
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) (hp : HasTurns a b f p)
    (hμ' : IsMaslovIndex (range ∘ a) (range ∘ b) φ' μ')
    (hf' : IsDomain (range ∘ a) (range ∘ b) φ' f') (hp' : HasTurns a b f' p) :
    μ - 2 * f z = μ' - 2 * f' z := by
  have : ConnectedSpace S := hS.connectedSpace
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  obtain ⟨ψ, hψ, hg⟩ := FloerTheory.exists_class_disc_sub_target ha' hb' hab hx hx hx hμ hf hμ' hf'
  have hev := fun w hw => hg.eventually_eq ha' hb' (p := w) hw
  have h0 := hp.sub hp'
  rw [sub_self] at h0
  obtain ⟨-, q, -, hq⟩ := exists_hasTurns ha' hb' hg
  have hsum := h0.circleSum_add_eq_zero ha' hb' hab hev hq
  obtain ⟨δ, hδ, hd⟩ := FurtherProofs.GradingAgreement.exists_dual_system hS hb
  obtain ⟨v, hv, -⟩ := hd.exists_dual_classes hb hδ
  obtain rfl : q = 0 := funext fun k => by
    have := LinearMap.congr_fun hsum (v k)
    simpa [circleSum, LinearMap.sum_apply, hv] using this
  have key := FloerTheory.TriangleEdges.index_eq_two_mul_of_const (b := b) (m := (f - f') z) hS rfl
    ha' hb' hab (fun i => (ha.1 i).contMDiff.comp contMDiff_circleExp)
    (fun i => (hb.1 i).contMDiff.comp contMDiff_circleExp) hb' hx hψ fun w h₁ h₂ _ =>
      (hg w (mem_offCurves_of_notMem h₁ h₂) _).2 (eq_of_forall_hasJump_zero ha' hb' hab hev h0 hq
        (mem_offCurves_of_notMem (fun k h => ha.2.2.2 (mem_iUnion.2 ⟨k, h⟩)) fun k h =>
          hb.2.2.2 (mem_iUnion.2 ⟨k, h⟩)) (mem_offCurves_of_notMem h₁ h₂))
  rw [Pi.sub_apply] at key
  linarith

/-- **Each common point has a label.** -/
theorem exists_hasLabel : ∃ κ : H1 S, HasLabel κ a b z x := by
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  have key : ∀ p, circleSum a ha'.continuous p ∈ windingSpan (range (range ∘ b)) →
      ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ : ℤ) (f : S → ℤ),
        IsMaslovIndex (range ∘ a) (range ∘ b) φ μ ∧ IsDomain (range ∘ a) (range ∘ b) φ f ∧
          HasTurns a b f p := fun p hp => by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨φ, hφ, -⟩ := FloerTheory.TriangleEdges.exists_trivial_loop ha' hb' hab hx
      obtain ⟨f, hf⟩ := exists_isDomain φ
      exact ⟨φ, 0, f, hφ, hf, fun k => k.elim0⟩
    obtain ⟨q, hq⟩ := exists_circleSum_eq (fun k => (hb.1 k).isEmbedding) (neg_mem hp)
    obtain ⟨φ, hφ⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination hS (by omega) ha' hb' hx
      (p := p) (q := q) fun u => by
        simpa [circleSum_cls] using
          LinearMap.congr_fun ((add_comm _ _).trans (eq_neg_iff_add_eq_zero.1 hq)) (cls u)
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha' hb' hab φ
    obtain ⟨f, hf⟩ := exists_isDomain φ
    exact ⟨φ, μ, f, hμ, hf, (hφ f hf).1⟩
  choose! φ μ f hμ hf hp using key
  obtain ⟨κ, hκ⟩ := exists_forall_circleSum_eq hS ha hb (c := fun p => μ p - 2 * f p z)
    fun p q hp' hq' => by
      have e : circleSum a ha'.continuous (p + q) =
          circleSum a ha'.continuous p + circleSum a ha'.continuous q :=
        map_add (Fintype.linearCombination ℤ fun k => degree ⟨a k, ha'.continuous k⟩) p q
      have hpq := e ▸ add_mem hp' hq'
      have := index_sub_eq_of_turns hS ha hb hab hx (hμ _ hpq) (hf _ hpq) (hp _ hpq)
        ((isMaslovIndex_juxtapose ha' hb' hab hx hx hx (hμ _ hp') (hμ _ hq') _).2 rfl)
        (isDomain_juxtapose hx hx hx (hf _ hp') (hf _ hq')) ((hp _ hp').add (hp _ hq'))
      rw [Pi.add_apply] at this
      linarith
  refine ⟨κ, fun φ' ν e p hac hν he hp' => ?_⟩
  obtain ⟨-, r, -, hr⟩ := exists_hasTurns ha' hb' he
  have hsum := hp'.circleSum_add_eq_zero ha' hb' hab (fun w hw => he.eventually_eq ha' hb' hw) hr
  have hmem : circleSum a ha'.continuous p ∈ windingSpan (range (range ∘ b)) :=
    eq_neg_of_add_eq_zero_left hsum ▸
      neg_mem (circleSum_mem_windingSpan (fun k => (hb.1 k).isEmbedding) r)
  exact (index_sub_eq_of_turns hS ha hb hab hx hν he hp' (hμ _ hmem) (hf _ hmem) (hp _ hmem)).trans
    (hκ p hmem).symm

end FurtherProofs.FloerNaturality
