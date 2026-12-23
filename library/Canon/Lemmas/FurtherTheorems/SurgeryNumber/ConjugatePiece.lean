import Canon.Lemmas.FurtherTheorems.SurgeryNumber.BackTwist
import Canon.Lemmas.FurtherTheorems.SurgeryNumber.DoubleOpposite

/-!
# The conjugate of a structure of a piece

Let a field on the exterior or the solid torus of a tube have the Chern class of a knot.  Its
opposite has the Chern class of the knot run backwards.

## Main results

* `FurtherTheorems.SurgeryNumber.exists_hasChernClassOn_reverse`
-/

open Manifold3.IsChargeStructure Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheorems.SurgeryNumber

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {C : Set (ℝ × ℝ × ℝ → M)} {R : Set M} {u : ∀ x : M, TangentSpace (𝓡 3) x}

/-- A field is homologous to its positive multiples. -/
theorem homologousOn_smul (hu : IsRelativeOn C R u) {c : ℝ} (hc : 0 < c) :
    HomologousOn C R u fun x => c • u x := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t + t * c := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · have := mul_pos h hc
      linarith [ht.2]
  have h := homologousOn_of_homotopy (C := C) (R := R) (F := fun t x => (1 - t + t * c) • u x)
    (Manifold.continuousOn_tangent_smul (p := fun p : ℝ × M => p.2)
      (hu.1.comp continuousOn_snd fun p hp => hp.2) (by fun_prop)) fun t ht => by
    refine ⟨fun x hx => smul_ne_zero (hpos t ht).ne' (hu.2.1 x hx), fun d hd p hp hx => ?_⟩
    obtain ⟨v, hv, hv0⟩ := hu.2.2 d hd p hp hx
    exact ⟨(1 - t + t * c) • v,
      (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => (1 - t + t * c) • z) hv).trans
        ((mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) d p).map_smul (1 - t + t * c) v).symm,
      mul_neg_of_pos_of_neg (hpos t ht) hv0⟩
  simpa using h

/-- **The conjugate of a structure of a piece.**  The opposite of a field with the Chern class of a
knot is homologous to a field in normal form with the Chern class of the knot run backwards. -/
theorem exists_hasChernClassOn_reverse [T2Space M] {L : Knot.Link (𝓡 3) M 1} (T : Knot.Tube L)
    {β : ℝ} (hβ : β = 1 ∨ β = -1) (hR : ∀ p : ℝ × ℂ, T 0 p ∈ R ↔ 0 ≤ depth β p)
    (hR' : ∀ q : ℝ × ℝ × ℝ, q.2.2 = 0 → collar T 0 β q ∉ interior R)
    {l : Knot.Link (𝓡 3) M 1} {W : Knot.Tube l} (h : HasChernClassOn {collar T 0 β} R W u) :
    ∃ (u' ū v v' : ∀ x : M, TangentSpace (𝓡 3) x) (W' : Knot.Tube l.reverse),
      HomologousOn {collar T 0 β} R u u' ∧ IsOppositeOn {collar T 0 β} R u' ū ∧
        HomologousOn {collar T 0 β} R ū v ∧ IsOppositeOn {collar T 0 β} R v v' ∧
          HasChernClassOn {collar T 0 β} R W' v := by
  obtain ⟨ū, ⟨u', hu, hop⟩, p, q, hūp, htw, hqu⟩ := h
  obtain ⟨v, v', hv, hop', hv'⟩ := exists_isOppositeOn_isOppositeOn T hβ hR hu.2.1 hūp.1 hop
  obtain ⟨p', q', W', hp', hq', htw'⟩ := exists_isTwistOn_reverse
    (fun c hc x hx => by rw [hc]; exact hR' x hx) hūp.2.1 hqu.1 htw
  exact ⟨u', ū, v, v', W', hu, hop, hv, hop', v', ⟨v, hv.symm.trans hv, hop'⟩, p', q',
    ((hv'.symm.trans hu.symm).trans hqu.symm).trans hp', htw', (hq'.symm.trans hūp.symm).trans hv⟩

end FurtherTheorems.SurgeryNumber
