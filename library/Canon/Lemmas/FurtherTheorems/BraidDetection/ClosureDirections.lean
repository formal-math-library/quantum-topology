/-
The closures of a balanced tangle are its oriented closures for all directions of its components.
-/
import Canon.Lemmas.FurtherTheorems.BraidDetection.OrientedClosure

/-!
# Closures with and without directions

A link is a closure of a balanced tangle exactly if it is the oriented closure of an isotopic
tangle, whose components may run in other directions
(`Knot.BalancedTangle.isClosure_iff_exists_isOrientedClosure`).  The same holds for the diagrams
of the closure (`Knot.BalancedTangle.isClosureDiagram_iff_exists_oriented`).
-/

open Set FurtherTheorems.BraidDetection FurtherTheory.TangleClosure
open scoped Manifold ContDiff

noncomputable section

namespace Knot.BalancedTangle

variable {n c m : ℕ} {T T' T'' : BalancedTangle n c}

/-- Isotopies relative to the boundary can be composed. -/
theorem IsotopicRelBoundary.trans (h : T.IsotopicRelBoundary T')
    (h' : T'.IsotopicRelBoundary T'') : T.IsotopicRelBoundary T'' := by
  obtain ⟨H, hH, hd, h0, hf, hT⟩ := h
  obtain ⟨K, hK, kd, k0, kf, kT⟩ := h'
  refine ⟨fun q => K (H q, q.2), hK.comp (hH.prodMk contDiff_snd.contDiffOn) fun q hq =>
    ⟨(hd q.2 hq.2).2.1 hq.1, hq.2⟩, fun u hu => ?_, fun x hx => (congrArg (fun y => K (y, 0))
      (h0 x hx)).trans (k0 x hx), fun u hu x hx => (congrArg (fun y => K (y, u))
      (hf u hu x hx)).trans (kf u hu x hx), by rw [← kT, ← hT, image_image]⟩
  obtain ⟨ha, hb, f, hc, he, hi⟩ := hd u hu
  obtain ⟨ka, kb, g, kc, ke, ki⟩ := kd u hu
  exact ⟨ka.comp ha hb, kb.comp hb, f ∘ g, hc.comp kc ke, he.comp ke, hi.comp ki hb ke⟩

/-- The closures of a tangle are the oriented closures of the isotopic tangles, whose components
may run in other directions. -/
theorem isClosure_iff_exists_isOrientedClosure
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} :
    T.IsClosure L ↔ ∃ S : BalancedTangle n c, T.IsotopicRelBoundary S ∧ S.IsOrientedClosure L := by
  refine ⟨fun ⟨T', h, hL⟩ => ?_, fun ⟨S, h, T', hS, hL, _⟩ =>
    ⟨T', h.trans (isotopicRelBoundary_of_isCarriedRelBoundary hS), hL⟩⟩
  obtain ⟨S, hS, hSL⟩ := exists_isOrientedClosure hL
  refine ⟨S, ?_, hSL⟩
  rwa [IsotopicRelBoundary, hS]

/-- The diagrams of the closure of a tangle are those of the oriented closures of the isotopic
tangles, whose components may run in other directions. -/
theorem isClosureDiagram_iff_exists_oriented {A : Diagram.AnnularPD} :
    T.IsClosureDiagram A ↔ ∃ (S : BalancedTangle n c) (o : A.toPD.Orientation),
      T.IsotopicRelBoundary S ∧ S.IsOrientedClosureDiagram A o := by
  constructor
  · rintro ⟨m, L, o, h, hA⟩
    obtain ⟨S, hS, hSL⟩ := isClosure_iff_exists_isOrientedClosure.1 h
    exact ⟨S, o, hS, m, L, hSL, hA⟩
  · rintro ⟨S, o, hS, m, L, hSL, hA⟩
    exact ⟨m, L, o, isClosure_iff_exists_isOrientedClosure.2 ⟨S, hS, hSL⟩, hA⟩

end Knot.BalancedTangle

end
