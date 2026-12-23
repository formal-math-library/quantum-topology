import Canon.Lemmas.DerivedGeometry.Postnikov.SchemeLocality.Proofs.SchemePostnikovLocal
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.SpanGluing

/-!
# Finitary points on a Zariski cover

A point of a Zariski open is finitary in the whole when it is so in the open, because along a
filtered colimit points enter the open at a stage. For a finite cover of a derived stack by Zariski
opens, all points are finitary once those of the members are.

## Main results

* `FurtherNotions.LocallyFiniteScheme.isFinitaryAt_of_part`
* `FurtherNotions.LocallyFiniteScheme.isFinitaryAt_of_cover`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.Eventual

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

open DerivedGeometry DerivedGeometry.animatedAlgebras

section

variable {k : Type u} [CommRing k] {Y : Prestack k} {n : ℕ} {P : Set (Y.points _⦋0⦌)}

/-- **A point of a Zariski open is finitary when it is so in the open.** -/
theorem isFinitaryAt_of_part (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
    (z : (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}) _⦋0⦌)
    (hz : IsFinitaryAt n ((InfinityCat.fullSubcomplex Y.points P).ι ≫ Y.proj) z) :
    IsFinitaryAt n Y.proj z.1 := by
  intro J _ _ h hn hh
  refine eventuallyTrivial_of_part Y.property (fun _ _ d => hP.mem_of_edge d) z hh.1
    (fun c g E hE => ?_) (hz J h hn hh)
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective c
  have hs : Y.proj.app _ g = (ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm a) :=
    (E.map Y.proj).src_eq.symm.trans
      ((congrArg ((animatedAlgebras k).δ 1) hE).trans (InfinityCat.homotopyEdge h _).src_eq)
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  obtain ⟨b, f, hbf⟩ := LanglandsSpectral.exists_stage_forall_mem hP hh.1
    (adj.isColimitCocone_comp hh) E ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 z.2) hE hs
  exact ⟨_, nerve.edgeMk f, hbf⟩

end

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {n : ℕ}

/-- **Finitary points are detected on a cover by Zariski opens.** -/
theorem isFinitaryAt_of_cover (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hY : IsDerivedStack Y.obj) {N : ℕ} {P : Fin (N + 1) → Set (Y.points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj (P i))
    (hcov : ∀ z, IsField (pointRing (animatedAlgebras.piZero k) Y.proj z) → ∃ i, z ∈ P i)
    (h : ∀ i, ∀ z ∈ P i, IsFinitaryAt n Y.proj z) (y : Y.points _⦋0⦌) :
    IsFinitaryAt n Y.proj y := by
  obtain ⟨M, f, σ, hf, hfσ⟩ := exists_span_eq_top_refining
    (fun i => openAt (W := Y.obj) (hP i) y)
    fun q => exists_mem_openAt (W := Y.obj) Y.property hP hcov y q
  rcases isEmpty_or_nonempty (Fin M) with hM | hM
  · refine h 0 y ((mem_iff_openAt_eq_univ (W := Y.obj) (hP 0)).2 fun q => ?_)
    rw [Set.range_eq_empty, Ideal.span_empty] at hf
    exact (q.isPrime.ne_top (top_le_iff.1 (hf ▸ bot_le))).elim
  · refine isFinitaryAt_of_span hT hY (Set.range_nonempty f) hf ?_
    rintro _ ⟨l, rfl⟩ y' d hd
    refine h (σ l) y' ((mem_iff_range_subset_openAt (W := Y.obj) (hP (σ l)) d).2 ?_)
    rintro _ ⟨q, rfl⟩
    exact hfσ l fun hq => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq hd)

end FurtherNotions.LocallyFiniteScheme
