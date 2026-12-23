/-
Changes of frame and gluing in a crossed section.
-/
import Canon.Lemmas.FloerApplications.Sutured.RepPushforwardOperations
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedRep

/-!
# Operations in a crossed section

The passage between two frames of a strip in a crossed section is a block map in the manifold, and
gluing commutes with the passage to the manifold.

## Main results

* `SeidelSmith.IsCrossedSection.operator_reframe_crossedRep`: operators in two frames.
* `SeidelSmith.IsCrossedSection.liftBorder_transport_reframe`: borders in two frames.
* `SeidelSmith.crossedRep_glue`: gluing.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X] {c : Fin n → ℝ}
  {j : C(Z, X)} {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)}

/-- A static representative stays static. -/
theorem isStaticBeyond_crossedRep {r : StripRep d Z} {R : ℝ} (h : r.IsStaticBeyond R) :
    (crossedRep e c j N r).IsStaticBeyond R := fun s t t' htt ht ht' => by
  obtain ⟨h1, h2, h3⟩ := h s t t' htt ht ht'
  refine ⟨congrArg j h1, ?_, congrArg (fun A => blockMap e A (diagI c)) h3⟩
  show (crossedFrame e j N (r.map (s, t))).comp (blockMap e (r.frame (s, t)) _) = _
  rw [h1, h2]
  rfl

/-- **Gluing commutes with the passage to the manifold.** -/
theorem crossedRep_glue (r r' : StripRep d Z) (T : ℝ) :
    crossedRep e c j N (r.glue r' T) = (crossedRep e c j N r).glue (crossedRep e c j N r') T := by
  refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_)
    (Prod.ext (funext fun p => ?_) (funext fun p => ?_))) <;>
  · by_cases hp : p.2 ≤ 0 <;>
      simp only [crossedRep, StripRep.glue, StripRep.map, StripRep.frame, StripRep.coframe,
        StripRep.potential, if_pos, if_neg, hp, not_false_eq_true]

namespace IsCrossedSection

variable [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ) {r r' : StripRep d Z} {t : ℝ}
include h

/-- The passage between two frames, in the manifold. -/
theorem reframe_crossedRep {p : ℝ × ℝ} (hm : r'.map p = r.map (p.1, p.2 - t))
    (ξ : ℝ × ℝ → Fin m → ℂ) :
    (crossedRep e c j N r).reframe (crossedRep e c j N r') t ξ p =
      blockMap e (frameChange r r' t p) 1 (ξ (p.1, p.2 - t)) :=
  DFunLike.congr_fun (h.coframe_mul_frame_crossedRep (p := p) (q := (p.1, p.2 - t)) rfl hm) _

/-- The passage between two frames of sections of the first block. -/
theorem reframe_inclSection (hm : ∀ p ∈ strip, r'.map p = r.map (p.1, p.2 - t))
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ∀ p ∉ strip, ξ p = 0) :
    (crossedRep e c j N r).reframe (crossedRep e c j N r') t (inclSection e ξ) =
      inclSection e (r.reframe r' t ξ) := by
  have hξ' : ∀ p ∉ strip, inclSection e ξ p = 0 := fun p hp => by
    show e.inl (ξ p) = 0
    rw [hξ p hp, map_zero]
  funext p
  by_cases hp : p ∈ strip
  · rw [h.reframe_crossedRep (hm p hp)]
    exact blockMap_inl e _ _ _
  · rw [FarFloer.Sutured.reframe_eq_zero_of_notMem _ _ _ hξ' hp]
    show 0 = e.inl _
    rw [FarFloer.Sutured.reframe_eq_zero_of_notMem _ _ _ hξ hp, map_zero]

/-- The first component of the passage between two frames. -/
theorem projSection_reframe (hm : ∀ p ∈ strip, r'.map p = r.map (p.1, p.2 - t))
    (ξ : ℝ × ℝ → Fin m → ℂ) {p : ℝ × ℝ} (hp : p ∈ strip) :
    projSection e ((crossedRep e c j N r).reframe (crossedRep e c j N r') t ξ) p =
      r.reframe r' t (projSection e ξ) p := by
  show e.fst ((crossedRep e c j N r).reframe (crossedRep e c j N r') t ξ p) = _
  rw [h.reframe_crossedRep (hm p hp), fst_blockMap]
  rfl

/-- **Borders in two frames.** -/
theorem liftBorder_transport_reframe (hm : ∀ p ∈ strip, r'.map p = r.map (p.1, p.2 - t))
    {b : StripBorder d} {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (hb : b.IsFraming D (stripSections d) (stripTargets d) (stripForms d)) :
    liftBorder e (b.transport (r.reframe r' t) (r'.reframe r (-t))) =
      (liftBorder e b).transport ((crossedRep e c j N r).reframe (crossedRep e c j N r') t)
        ((crossedRep e c j N r').reframe (crossedRep e c j N r) (-t)) := by
  obtain ⟨k, l, ψ, Q, M⟩ := b
  have hψ : (fun i => inclSection e (r.reframe r' t (ψ i))) = fun i =>
      (crossedRep e c j N r).reframe (crossedRep e c j N r') t (inclSection e (ψ i)) :=
    funext fun i => (h.reframe_inclSection hm (hb.1 i).1).symm
  have hQ : (fun u => Q (r'.reframe r (-t) (projSection e u))) = fun u =>
      Q (projSection e ((crossedRep e c j N r').reframe (crossedRep e c j N r) (-t) u)) := by
    refine funext fun u => funext fun i => ?_
    obtain ⟨p, ℓ, hp, heq⟩ := hb.2.1 i
    have h1 : ∀ w, Q w i = ℓ (w p) := congrFun heq
    rw [h1, h1, h.projSection_reframe (fun q hq => ?_) u hp]
    rw [hm (q.1, q.2 - -t) ⟨hq.1, mem_univ _⟩]
    simp
  show (⟨k, l, fun i => inclSection e (r.reframe r' t (ψ i)),
      fun u => Q (r'.reframe r (-t) (projSection e u)), M⟩ : StripBorder m) = ⟨k, l, _, _, M⟩
  rw [hψ, hQ]
  rfl

/-- **Operators in two frames.** If the operators in the section are carried to each other by the
passage between two frames, so are those in the manifold. -/
theorem operator_reframe_crossedRep [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] {x y : Z}
    {φ : WhitneyClass Aα Aβ x y} (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hm : ∀ p ∈ strip, r'.map p = r.map (p.1, p.2 - t))
    (hop : ∀ ξ ∈ stripSections d, ∀ p ∈ strip,
      r'.operator J' (r.reframe r' t ξ) p = r.reframe r' t (r.operator J' ξ) p)
    {ξ : ℝ × ℝ → Fin m → ℂ} (hξ : ξ ∈ stripSections m) {p : ℝ × ℝ} (hp : p ∈ strip) :
    (crossedRep e c j N r').operator J
        ((crossedRep e c j N r).reframe (crossedRep e c j N r') t ξ) p =
      (crossedRep e c j N r).reframe (crossedRep e c j N r') t
        ((crossedRep e c j N r).operator J ξ) p := by
  set η := (crossedRep e c j N r).reframe (crossedRep e c j N r') t ξ with hη
  have hηs : η ∈ stripTargets m := reframe_mem_stripTargets
    (isSmoothlyOver_of_isOver (h.isOver_crossedRep hr))
    (isSmoothlyOver_of_isOver (h.isOver_crossedRep hr')) (fun q hq => congrArg j (hm q hq)) hξ.1
  have h1 : (fun q => e.fst (η q)) = r.reframe r' t fun q => e.fst (ξ q) := by
    funext q
    by_cases hq : q ∈ strip
    · exact h.projSection_reframe hm ξ hq
    · rw [hηs.1 q hq, map_zero, FarFloer.Sutured.reframe_eq_zero_of_notMem _ _ _
        (fun q hq => by rw [hξ.1.1 q hq, map_zero]) hq]
  have h2 : (fun q => e.snd (η q)) = stripShift t fun q => e.snd (ξ q) := by
    funext q
    by_cases hq : q ∈ strip
    · rw [hη, h.reframe_crossedRep (hm q hq), snd_blockMap]
      rfl
    · show _ = e.snd (ξ (q.1, q.2 - t))
      rw [hηs.1 q hq, hξ.1.1 (q.1, q.2 - t) fun h => hq ⟨h.1, mem_univ _⟩]
  have hs := h.reframe_crossedRep (hm p hp) ((crossedRep e c j N r).operator J ξ)
  have h3 : e.fst ((crossedRep e c j N r').operator J η p) =
      e.fst (blockMap e (frameChange r r' t p) 1
        ((crossedRep e c j N r).operator J ξ (p.1, p.2 - t))) := by
    rw [congrFun (h.fst_operator_crossedRep r' hηs.2.1) p, h1, hop _ (comp_mem_stripSections e.fst
      (fun _ hv => (e.fst_snd_mem_realVectors hv).1) hξ) p hp, fst_blockMap,
      congrFun (h.fst_operator_crossedRep r hξ.1.2.1) (p.1, p.2 - t)]
    rfl
  have h4 : e.snd ((crossedRep e c j N r').operator J η p) =
      e.snd (blockMap e (frameChange r r' t p) 1
        ((crossedRep e c j N r).operator J ξ (p.1, p.2 - t))) := by
    rw [congrFun (h.snd_operator_crossedRep r' hηs.2.1) p, h2, snd_blockMap,
      congrFun (h.snd_operator_crossedRep r hξ.1.2.1) (p.1, p.2 - t)]
    exact congrFun (fieldOperator_stripShift (fun _ => Gauge.mulI n) (fun _ => diagI c) t _) p
  rw [hs, ← e.inl_add_inr ((crossedRep e c j N r').operator J η p), h3, h4, e.inl_add_inr]

end IsCrossedSection

end SeidelSmith
