/-
Lemmas only: periodic domains of the last two families of a thin triple.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.LoopIndex
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.TriangleMatching

/-!
# The middle pair of a thin triple

A thin triple has loops of index zero for all jumps along its middle family, whose domains vanish on
a set of points.  So all periodic domains of the last two families vanish there, and none of them
but zero has no negative coefficient.

## Main results

* `FurtherProofs.ContactClass.IsThinTriple.eq_zero_of_isPeriodicDomain`: the points.
* `FurtherProofs.ContactClass.IsThinTriple.isAdmissibleDiagram`: admissibility.
-/

open Set Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {m : Fin D.k}
  {θ : D.Generator 1 2} {S : Set (D.Generator 0 1)} {S' : Set (D.Generator 0 2)} {E : Type*}
  {e : S ⊕ (E ⊕ E) ≃ S'} {Q : Set D.Surface} {f : D.Surface → ℤ}

/-- Periodic domains of the middle pair are domains of loops of index zero that vanish on `Q`. -/
private theorem IsThinTriple.exists_loop (h : IsThinTriple Δ m θ e Q) (hk : D.k = 1)
    (hf : IsPeriodicDomain univ (circleSet (D.curve 1)) (circleSet (D.curve 2)) (range D.w) f) :
    ∃ (π : WhitneyClass (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2)) θ.1 θ.1)
      (g : D.Surface → ℤ), IsDomain (range ∘ D.curve 1) (range ∘ D.curve 2) π g ∧
        IsMaslovIndex (range ∘ D.curve 1) (range ∘ D.curve 2) π 0 ∧ (∀ p ∈ Q, g p = 0) ∧
        ∀ p ∈ offCurves (range ∘ D.curve 1) (range ∘ D.curve 2), f p = g p := by
  let P := D.pair 1 2 (by decide)
  have : Subsingleton (Fin P.k) := by
    show Subsingleton (Fin D.k)
    rw [hk]
    infer_instance
  have ha := P.isCurveFamily_lower
  obtain ⟨ρ, c, hρ⟩ : ∃ (ρ : WhitneyClass (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2))
      θ.1 θ.1) (c : ℤ), IsDomain (range ∘ D.curve 1) (range ∘ D.curve 2) ρ fun p => f p + c := by
    rcases Nat.lt_or_ge D.d 2 with hd | hd
    · exact P.exists_isDomain_add_of_isPeriodicDomain
        (show D.d = 1 by have := D.d_pos; omega) θ.2 hf
    · obtain ⟨ρ, hρ⟩ := P.exists_isDomain_of_isPeriodicDomain hd θ hf
      exact ⟨ρ, 0, by simpa using hρ⟩
  obtain ⟨s, t, -, -, hs, ht, -, -, hjump, -⟩ :=
    exists_boundary_jumps ha P.isCurveFamily_upper hρ
  have he : ∀ k, Circle.exp (t k) = Circle.exp (s k) :=
    congrFun ((isClosedEmbedding_mk_curves ha).injective (ht.trans hs.symm))
  choose N hN using fun k => Circle.exp_eq_exp.1 (he k)
  obtain ⟨π, g, hg, hπ, hgQ, hgjump⟩ := h.loops N
  refine ⟨π, g, hg, hπ, hgQ, fun p hp => ?_⟩
  have hconst := P.eq_of_forall_hasJump_zero_lower (f := fun x => f x + c - g x)
    (fun p hp => by
      filter_upwards [hρ.eventually_eq ha P.isCurveFamily_upper hp,
        hg.eventually_eq ha P.isCurveFamily_upper hp] with z h₁ h₂
      rw [h₁, h₂])
    (fun k φ hoff => by
      have h := (hjump k φ hoff).sub (hgjump k φ hoff)
      rw [hN k, DomainDetermines.crossCount_add_int_mul, sub_self] at h
      exact h) hp (P.w_notMem m)
  have hfw : f (D.w m) = 0 := hf.2.1 _ ⟨m, rfl⟩
  have hgw := hgQ _ h.basepoint_mem
  have : f p + c - g p = f (D.w m) + c - g (D.w m) := hconst
  omega

/-- **Periodic domains of the middle pair vanish** at the points of the triple. -/
theorem IsThinTriple.eq_zero_of_isPeriodicDomain (h : IsThinTriple Δ m θ e Q) (hk : D.k = 1)
    (hf : IsPeriodicDomain univ (circleSet (D.curve 1)) (circleSet (D.curve 2)) (range D.w) f)
    {p : D.Surface} (hp : p ∈ Q) : f p = 0 := by
  obtain ⟨-, g, -, -, hg, he⟩ := h.exists_loop hk hf
  refine (he p ?_).trans (hg p hp)
  rintro (hp' | hp') <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hp'
  exacts [h.notMem p hp 1 i hi, h.notMem p hp 2 i hi]

/-- **The middle pair is admissible.** -/
theorem IsThinTriple.isAdmissibleDiagram (h : IsThinTriple Δ m θ e Q) (hk : D.k = 1) :
    IsAdmissibleDiagram univ (D.curve 1) (D.curve 2) (range D.w) := by
  intro f hf h0 p hp
  obtain ⟨π, g, hg, hπ, hgQ, he⟩ := h.exists_loop hk hf
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨χ, -, -, hχ, hχ0⟩ := exists_inverse_class (D.isCurveFamily_curve 1)
    (D.isCurveFamily_curve 2) (D.transverse 1 2 (by decide)) θ.2 θ.2 π
  have hw : ∀ i, g (D.w i) = 0 := fun i => Subsingleton.elim m i ▸ hgQ _ h.basepoint_mem
  have hp' : p ∈ offCurves (range ∘ D.curve 1) (range ∘ D.curve 2) := hp.2
  have := h.antichain_middle θ trivial θ trivial χ π (-g) g 0 (by simpa using hχ0 0 hπ) hπ (hχ g hg)
    hg (fun i => by simp [hw]) (fun q hq => by
      have := h0 q ⟨trivial, hq⟩
      rw [he q hq] at this
      simpa using this) p hp'
  rw [Pi.neg_apply] at this
  rw [he p hp']
  omega

end FurtherProofs.ContactClass

end
