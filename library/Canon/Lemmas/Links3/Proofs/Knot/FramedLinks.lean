import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Published3.Knot.BlackboardField
import Canon.Published3.Knot.FramedReversal

/-!
# Framed links of period one and of period `2π`

Some proofs use framed links `Canon.SpatialFramedLink` of `ℝ³` whose components and framings have
period one. The official framed links `Knot.FramedLink` have period `2π`, and the number of their
components is part of their type. The change of parameter `t ↦ 2πt`
(`Knot.FramedLink.toPeriodOneFramed`) identifies the two kinds. Under it the reversal of components
and the isotopies of framed links, with or without numbers or directions of the components,
correspond.

## Main results

* `Published3.Links.FramedLinks.framedLink_agreement`: framed links.
* `Published3.Links.FramedLinks.isIsotopicVia_agreement`: isotopy with numbered components.
* `Published3.Links.FramedLinks.isIsotopic_agreement`: isotopy of oriented framed links.
* `Published3.Links.FramedLinks.reverseComponents_agreement`: reversal of components.
* `Published3.Links.FramedLinks.isIsotopicUnoriented_agreement`: isotopy without directions.
-/

noncomputable section

open Real Knot

namespace Published3.Links.FramedLinks

variable {n : ℕ}

/-- Framed links of period one with the same components and the same framings are equal. -/
theorem spatialFramedLink_ext {F G : Canon.SpatialFramedLink}
    (h : F.numComponents = G.numComponents) (hc : ∀ i t, F.curve i t = G.curve (Fin.cast h i) t)
    (hf : ∀ i t, F.framing i t = G.framing (Fin.cast h i) t) : F = G := by
  obtain ⟨⟨m, c, h1, h2, h3, h4⟩, f, h5⟩ := F
  obtain ⟨⟨m', c', h1', h2', h3', h4'⟩, f', h5'⟩ := G
  obtain rfl : m = m' := h
  obtain rfl : c = c' := funext fun i => funext fun t => hc i t
  obtain rfl : f = f' := funext fun i => funext fun t => hf i t
  rfl

/-- **Framed links.** The official framed links of `ℝ³`, with any number of components, are the same
as the framed links of period one: the change of parameter `t ↦ 2πt` is a bijection between them
that keeps the number of components, their curves and their framings. -/
theorem framedLink_agreement :
    (Function.Bijective fun K : Σ n, FramedLink (EuclideanSpace ℝ (Fin 3)) n =>
      K.2.toPeriodOneFramed) ∧
    ∀ (n : ℕ) (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n),
      K.toPeriodOneFramed.numComponents = n ∧ ∀ (i : Fin n) (t : ℝ),
        K.toPeriodOneFramed.curve i t = K.toFun i (2 * π * t) ∧
          K.toPeriodOneFramed.framing i t = K.framing i (2 * π * t) := by
  refine ⟨Function.bijective_iff_has_inverse.2 ⟨fun F => ⟨F.numComponents,
    FramedLink.ofPeriodOneFramed F (Equiv.refl _)⟩, fun K => ?_, fun F => ?_⟩,
    fun n K => ⟨rfl, fun i t => ⟨rfl, rfl⟩⟩⟩
  · exact Sigma.ext rfl (heq_of_eq (FramedLink.ofPeriodOneFramed_toPeriodOneFramed K.2))
  · refine spatialFramedLink_ext rfl (fun i t => congrArg (F.curve i) ?_)
      fun i t => congrArg (F.framing i) ?_ <;> exact inv_mul_cancel_left₀ (by positivity) t

/-- **Framed knots.** A framed link of period one is a framed knot exactly when the official framed
link has one component. -/
theorem isKnot_agreement (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    K.toPeriodOneFramed.IsKnot ↔ n = 1 := Iff.rfl

/-- **Isotopy with numbered components.** A framed link of period one is isotopic to another by an
isotopy that carries the component `i` to the component `σ i` exactly when the official framed links
are isotopic once the components of the second are renumbered by `σ`. -/
theorem isIsotopicVia_agreement (K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) :
    K.toPeriodOneFramed.IsIsotopicVia K'.toPeriodOneFramed σ ↔ K.IsotopicB (K'.reindex σ) := by
  constructor
  · intro h
    have h' := FramedLink.isotopicB_ofPeriodOneFramed h (Equiv.refl (Fin n))
    rw [show FramedLink.ofPeriodOneFramed K.toPeriodOneFramed (Equiv.refl (Fin n)) = K from
      FramedLink.ofPeriodOneFramed_toPeriodOneFramed K] at h'
    refine h'.trans (.of_eq (FramedLink.ext' (fun i t => congrArg (K'.toFun (σ i)) ?_)
      fun i t => congrArg (K'.framing (σ i)) ?_)) <;> exact mul_inv_cancel_left₀ (by positivity) t
  · exact fun h => h.isIsotopicVia_toPeriodOneFramed

/-- **Isotopy of oriented framed links.** -/
theorem isIsotopic_agreement (K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    K.toPeriodOneFramed.IsIsotopic K'.toPeriodOneFramed ↔ K.Equivalent K' :=
  FramedLink.equivalent_iff_isIsotopic_toPeriodOneFramed.symm

/-- **Reversal of components.** Reversing the components picked out by `ε`, with every point keeping
its vector, commutes with the change of parameter. -/
theorem reverseComponents_agreement (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (ε : Fin n → Bool) :
    K.toPeriodOneFramed.reverseComponents ε =
      (FramedLink.reorient K ε).toPeriodOneFramed := by
  have h (b : Bool) (g : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
      (if b then g (2 * π * -t) else g (2 * π * t)) = g (Link.flip b (2 * π * t)) := by
    cases b
    · rfl
    · exact congrArg g (mul_neg _ _)
  exact spatialFramedLink_ext rfl (fun i t => h (ε i) (K.toFun i) t)
    fun i t => h (ε i) (K.framing i) t

/-- **Isotopy of framed links without directions.** -/
theorem isIsotopicUnoriented_agreement (K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    K.toPeriodOneFramed.IsIsotopicUnoriented K'.toPeriodOneFramed ↔
      FramedLink.UnorientedEquivalent K K' :=
  exists_congr fun ε : Fin n → Bool =>
    (iff_of_eq (congrArg (fun F : Canon.SpatialFramedLink => F.IsIsotopic K'.toPeriodOneFramed)
      (reverseComponents_agreement K ε))).trans (isIsotopic_agreement _ _)

/-- **The field of the blackboard framing** along a curve is the same vector field. -/
theorem blackboardField_agreement : Canon.blackboardField = Published3.blackboardField := rfl

end Published3.Links.FramedLinks

end
