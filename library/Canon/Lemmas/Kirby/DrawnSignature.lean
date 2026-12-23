/-
The signature of a closed Kirby diagram is that of the linking matrix of the link that it draws.
-/
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Kirby.PlatDiagram
import Canon.Lemmas.Kirby.SignatureBoundary
import Canon.Lemmas.QuantumInvariant.FramedClosureTangle
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnErased
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnUndotted

/-!
# The signature of a closed Kirby diagram

A Kirby diagram without ends draws a framed link in the 3-sphere, whose dotted unknots are taken
with framing `0`.  The signature of the diagram is that of the linking matrix of the whole link.

## Main results

* `StatementNotions.Draws.signature_eq`: the signature of a diagram and the link that it draws.
-/

open scoped Manifold

noncomputable section

namespace FramedTangleB

open GaussLinking

/-- Reversing components keeps the self-linking numbers. -/
theorem selfLinking_reverse {a c : ℕ} (T : FramedTangleB a c) (s : Fin a → Bool) (r : Fin c → Bool)
    (j : Fin c) : (T.reverse s r).selfLinking j = T.selfLinking j := by
  refine congrArg (Filter.limUnder _) (funext fun ε => congrArg (· / (4 * Real.pi)) ?_)
  change gaussLinking 1 (fun t => T.circle j (TangleB.negParam (r j) t))
    (fun t => T.circle j (TangleB.negParam (r j) t) +
      ε • T.circleFrame j (TangleB.negParam (r j) t)) = _
  cases r j
  · rfl
  · exact (gaussLinking_comp_neg_left _ (T.circle_periodic j)).trans
      ((congrArg Neg.neg (gaussLinking_comp_neg_right (c₂ := fun t => T.circle j t +
        ε • T.circleFrame j t) _ fun t => by
          simp only [T.circle_periodic j t, T.circleFrame_periodic j t])).trans (neg_neg _))

end FramedTangleB

namespace Kontsevich

/-- The link of the closed components of a tangle, some of them reversed. -/
theorem circleLink3_reverse {a c : ℕ} (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) :
    circleLink3 (T.reverse s r) = (circleLink3 T).reorient r := by
  refine Knot.Link.ext fun j t => congrArg ofBoxSpace (congrArg (T.circle j) ?_)
  cases h : r j
  · simp [TangleB.negParam, Knot.Link.flip]
  · simp [TangleB.negParam, Knot.Link.flip, neg_div]

end Kontsevich

namespace Kirby.KirbyDiagram

open StatementNotions

/-- Inside any diagram, undotted circles in the places of the dotted unknots keep the signature. -/
theorem signature_fill_eraseDots {a b : ℕ} (D : KirbyDiagram a b) :
    ∀ {A B : ℕ} (T : Context a b A B),
      (T.fill (KirbyReading.eraseDots D)).signature = (T.fill D).signature := by
  induction D with
  | comp f g hf hg =>
    intro A B T
    have h₁ := hf (T.trans (.compAbove .hole (KirbyReading.eraseDots g)))
    have h₂ := hg (T.trans (.compBelow f .hole))
    simp only [Context.fill_trans, Context.fill] at h₁ h₂
    exact h₁.trans h₂
  | tensor f g hf hg =>
    intro A B T
    have h₁ := hf (T.trans (.tensorRight .hole (KirbyReading.eraseDots g)))
    have h₂ := hg (T.trans (.tensorLeft f .hole))
    simp only [Context.fill_trans, Context.fill] at h₁ h₂
    exact h₁.trans h₂
  | ring n => exact fun T => signature_fill_trade T
  | _ => exact fun T => rfl

end Kirby.KirbyDiagram

namespace StatementNotions

open Kirby Kontsevich Kontsevich.Plat TangleB

/-- The signature of a diagram without ends that draws the class of a framed tangle is that of the
linking matrix of the link of this tangle. -/
theorem DrawsClass.signature_eq {D : KirbyDiagram 0 0} {F : FT.of [] ⟶ FT.of []}
    (hD : DrawsClass D F) {m : ℕ} {S : FramedTangleB 0 m} (hS : FT.IsMember F S)
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hL : L.toLink.IsotopicB (circleLink3 S.toTangleB).toSphere)
    (hfr : ∀ j, S.selfLinking j = L.framing j) :
    D.signature =
      (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia : ℤ) -
        (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia : ℤ) := by
  let L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m :=
    ⟨(circleLink3 S.toTangleB).toSphere, L.framing⟩
  have hiso : L.IsotopicB L' := ⟨Equiv.refl _, fun _ => false, hL, fun _ => rfl⟩
  -- a closed braid with this link, and the diagram of its plat
  obtain ⟨n, u, e, hu⟩ := L'.exists_isFramedClosure
  have hp := isPath_platSlabs (isPlatWord_platWord u.reverse)
  have hF := (QuantumInvariant.isClassOf_wordClass_of_isFramedClosure hu (.refl _) hfr hp).eq hS
  obtain ⟨D', hD', hc⟩ := KirbyDiagram.exists_draws_platSlabs u
  have hDF : DrawsClass D' F :=
    (congrArg (DrawsClass D') ((FramedHom.stacking.real_ofWord _ hp).trans hF)).mp (hD' hp)
  rw [← hiso.posInertia_linkingMatrix_eq, ← hiso.negInertia_linkingMatrix_eq,
    ← hu.posInertia_linkingMatrix, ← hu.negInertia_linkingMatrix,
    ← KirbyDiagram.signature_eq_of_charges u D' fun G => hc _ G]
  exact (KirbyDiagram.signature_fill_eraseDots D .hole).symm.trans
    ((KirbyReading.twoDeformation_of_draws hD hDF).signature_eq.trans
      (KirbyDiagram.signature_fill_eraseDots D' .hole))

/-- **The signature of a closed Kirby diagram** is that of the linking matrix of the link that it
draws, with its blackboard framings and with undotted unknots of framing `0` in the places of the
dotted ones. -/
theorem Draws.signature_eq {D : KirbyDiagram 0 0} {c m : ℕ} {K : KirbyTangle 0 c m}
    (h : Draws D K)
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (c + m)}
    (hL : L.toLink.IsotopicB (circleLink3 K.eraseDots.toTangleB).toSphere)
    (hfr : ∀ j, K.eraseDots.selfLinking j = L.framing j) :
    D.signature =
      (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia : ℤ) -
        (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia : ℤ) := by
  obtain ⟨v, w, F, F', hD, hs, hK⟩ := h.exists_drawsClass
  obtain ⟨-, -, hv, hw, -⟩ := KirbyReading.exists_reading_eraseDots hD
  obtain rfl := List.eq_nil_of_length_eq_zero hv
  obtain rfl := List.eq_nil_of_length_eq_zero hw
  obtain ⟨r, hr⟩ := hs.symm.exists_isClassOf_reverse_circles hK
  -- the link of the diagram, with the directions of its strands
  let L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (c + m) :=
    ⟨(circleLink3 (K.eraseDots.reverse (fun _ => false) r).toTangleB).toSphere, L.framing⟩
  have hiso : L.IsotopicB L' := by
    refine ⟨Equiv.refl _, r, ?_, fun _ => rfl⟩
    have e := hL.reorient r
    rw [← Knot.Link.toSphere_reorient, ← circleLink3_reverse _ fun _ => false] at e
    exact e
  rw [← hiso.posInertia_linkingMatrix_eq, ← hiso.negInertia_linkingMatrix_eq]
  exact hD.signature_eq hr (.refl _) fun j => (K.eraseDots.selfLinking_reverse _ _ j).trans (hfr j)

end StatementNotions

end
