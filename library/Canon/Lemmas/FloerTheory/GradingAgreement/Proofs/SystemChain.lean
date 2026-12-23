/-
Chains of dual systems of attaching circles.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.DualSystem
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.VertexChain

/-!
# Chains of dual systems

On a closed surface of genus `g` any two systems of `g` attaching circles are the ends of a chain
of systems in which neighbours are dual after a renumbering.  It is read from the graph of cut
systems of a smooth model of the surface.

## Main results

* `FloerTheory.GradingAgreement.exists_dualChain`: chains of dual systems.
-/

noncomputable section

open Set Function Canon HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery
open scoped Manifold ContDiff ComplexConjugate Real

namespace FloerTheory.GradingAgreement

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ}

/-- **Chains of dual systems.**  Any two systems of `g` attaching circles on a surface of genus `g`
are the ends of a chain of systems in which each is dual to the next after a renumbering. -/
theorem exists_dualChain (hS : Surface.IsOfType S g 0 0) {b b' : Fin g → Circle → S} {z : S}
    (hb : IsAttachingFamily b z) (hb' : IsAttachingFamily b' z) :
    Relation.ReflTransGen (fun x y => ∃ σ : Equiv.Perm (Fin g),
      IsDualPair x (fun i => y (σ i)) ∧ ∃ w, IsAttachingFamily y w) b b' := by
  have : Nonempty S := ⟨z⟩
  let C : FloerAnalysis.MinusParity.Target := { Surface := S }
  obtain ⟨F, _, _, _, o, e, -⟩ := FloerAnalysis.MinusParity.exists_positive_model C
  have : T2Space F := e.toHomeomorph.symm.t2Space
  have : CompactSpace F := e.toHomeomorph.symm.compactSpace
  have : ConnectedSpace F := (hS.of_homeomorph e.toHomeomorph.symm).connectedSpace
  obtain ⟨x, hx⟩ := exists_vertex e o hS (C := C) hb
  obtain ⟨x', hx'⟩ := exists_vertex e o hS (C := C) hb'
  obtain ⟨w₀, hw₀⟩ := exists_dual_vertex o x
  suffices key : ∀ y, Relation.ReflTransGen IsDualVertex w₀ y →
      ∀ (c : Fin g → Circle → S) (w : S), IsAttachingFamily c w →
        (∀ i, range (c i) = e '' (y.curve i).range) →
        Relation.ReflTransGen (fun x y => ∃ σ : Equiv.Perm (Fin g),
          IsDualPair x (fun i => y (σ i)) ∧ ∃ w, IsAttachingFamily y w) b c from
    key x' (reflTransGen_isDualVertex o w₀ x') b' z hb' hx'
  intro y hy
  induction hy with
  | refl =>
    exact fun c w hc hcr => .single
      ⟨1, isDualPair_of_isDualCurves e hb.1 hc.1 hx hcr hw₀, w, hc⟩
  | @tail u v _ huv ih =>
    intro c w hc hcr
    obtain ⟨σ, hσ⟩ := huv
    obtain ⟨cu, wu, hcu, hcur⟩ := exists_family e u.isCutSystem
    exact (ih cu wu hcu hcur).tail ⟨σ, isDualPair_of_isDualCurves e hcu.1
      (fun i => hc.1 (σ i)) hcur (fun i => hcr (σ i)) hσ, w, hc⟩

end FloerTheory.GradingAgreement

end
