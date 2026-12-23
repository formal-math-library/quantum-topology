/-
Slides between two pseudo-gradients on a manifold with standard ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.FieldNodes
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Flow
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Switch

/-!
# Slides on a manifold with standard ends

The members of the segment between two standard pseudo-gradients of one tame Morse function are
again standard, so their flows are jointly smooth and their orbits end at zeros or at the ends.
So the sweep carried out for closed manifolds joins the nodes of the two fields.

## Main results

* `HandleCalculus.Ends.IsGradient.hasOrbitLimits`: the alternatives for the values of a function;
* `HandleCalculus.Ends.exists_segment_flow`: the flows of the segment of two standard fields;
* `HandleCalculus.Ends.eqvGen_isKeptMove_of_orderedPair`, `eqvGen_isMove_of_orderedPair`: the
  nodes of an ordered pair are joined.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.Cerf HandleCalculus.Rechart
  HandleCalculus.GeneralPosition
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {E : Ends 4 M}
  {f : M → ℝ} {X Y : M → EuclideanSpace ℝ (Fin 4)} {φ ψ : ℝ → M → M} {N N' : Node M}

/-- The orbits of a standard pseudo-gradient of a tame Morse function leave every strip or end at
critical points. -/
theorem IsGradient.hasOrbitLimits (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hφ : IsFlowOf φ X) : HasOrbitLimits f φ where
  backward x := (hX.backward_limit hf hφ x).imp
    (fun ⟨a, ha, hta⟩ => ⟨a, hX.pseudo.eq_zero_iff.1 ha, hta⟩) hf.isTame.tendsto_bot.comp
  forward x := (hX.forward_limit hf hφ x).imp
    (fun ⟨b, hb, htb⟩ => ⟨b, hX.pseudo.eq_zero_iff.1 hb, htb⟩) hf.isTame.tendsto_top.comp

variable [SigmaCompactSpace M]

/-- The segment between two standard fields has jointly smooth flows. -/
theorem exists_segment_flow (hXs : E.IsStdField X) (hYs : E.IsStdField Y)
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M)) :
    ∃ Φ : ℝ → ℝ → M → M, (∀ u, IsFlowOf (Φ u) (segmentField X Y u)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 4))) (𝓡 4) ∞
        fun q : ℝ × ℝ × M => Φ q.1 q.2.1 q.2.2 := by
  have hW := isSmoothFieldFamily_segmentField hX hY
  choose Φ hΦ using fun u => (hXs.convexComb hYs (Real.smoothTransition u)).exists_isFlowOf
    (hW.contMDiff_field u)
  obtain ⟨K, hK, hKe⟩ := mem_cocompact.1 (hXs.and hYs)
  refine ⟨Φ, hΦ, contMDiff_familyFlow (E := E) hW (fun _ => ⟨K, hK,
    Eventually.of_forall fun u x hx => ?_⟩) hΦ⟩
  obtain ⟨h₁, h₂⟩ := hKe hx
  rw [segmentField_of_eq (h₁.trans h₂.symm), h₁]

/-- **Slides suffice for one ordered function on a manifold with standard ends**: nodes of an
ordered pair of standard fields of a tame function, cut below the values of index two, are joined
by moves which are no births. -/
theorem eqvGen_isKeptMove_of_orderedPair {a b : ℝ} (H : IsOrderedPair f a b X Y)
    (hf : E.IsTame f) (hXs : E.IsStdField X) (hYs : E.IsStdField Y) (hN : IsFieldNode X φ N)
    (hN' : IsFieldNode Y ψ N') (hcut : N.cut = fun x => f x - a)
    (hcut' : N'.cut = fun x => f x - a) : Relation.EqvGen Node.IsKeptMove N N' :=
  H.eqvGen_isKeptMove_of_limits (IsMorse.finite_setOf_isCriticalPoint ⟨H.isMorse, hf⟩)
    (exists_segment_flow hXs hYs H.left.contMDiff_field H.right.contMDiff_field)
    (fun u _ hχ => IsGradient.hasOrbitLimits ⟨isPseudoGradient_segmentField H.left H.right u,
      hXs.convexComb hYs _⟩ ⟨H.isMorse, hf⟩ hχ)
    hN hN' hcut hcut'

/-- The nodes of an ordered pair of standard fields of a tame function are joined by moves. -/
theorem eqvGen_isMove_of_orderedPair {a b : ℝ} (H : IsOrderedPair f a b X Y)
    (hf : E.IsTame f) (hXs : E.IsStdField X) (hYs : E.IsStdField Y) (hN : IsFieldNode X φ N)
    (hN' : IsFieldNode Y ψ N') (hcut : N.cut = fun x => f x - a)
    (hcut' : N'.cut = fun x => f x - a) : Relation.EqvGen E.IsMove N N' :=
  eqvGen_isMove_of_isKeptMove (eqvGen_isKeptMove_of_orderedPair H hf hXs hYs hN hN' hcut hcut')

end Ends

end HandleCalculus

end
