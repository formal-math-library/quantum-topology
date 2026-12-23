/-
The signs of isomorphisms along families of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# Turns along families

Isomorphisms carry each operator of a continuous family to the operator of another family.  If the
isomorphisms of the values depend continuously on the parameter at each value, then they turn
orientations by the same sign at all parameters.

## Main result

* `FurtherProofs.InstantonKnot.Orientation.IsTurned.of_preconnectedSpace`: the signs are the same.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open ContinuousLinearMap (IsFredholm)

variable {E F E' F' U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F} {D' : Z → E' →L[ℝ] F'}
  {a : E ≃L[ℝ] E'} {b : Z → F ≃L[ℝ] F'}

/-- Operators with finitely many further unknowns and fixed further equations are carried over
continuously. -/
private theorem continuous_carried [FiniteDimensional ℝ U] (hD' : Continuous D')
    (hb : ∀ f, Continuous fun z => b z f) (h : ∀ z x, D' z (a x) = b z (D z x))
    (S : E × U →L[ℝ] F × W) : Continuous fun z => carried a (b z) (withCorner S (D z)) := by
  have h1 : Continuous fun z => (b z : F →L[ℝ] F') ∘L .fst ℝ F W ∘L S ∘L .inr ℝ E U :=
    continuous_clm_apply.2 fun u => hb _
  have h2 (z : Z) : carried a (b z) (withCorner S (D z)) =
      .inl ℝ F' W ∘L (D' z ∘L .fst ℝ E' U +
        ((b z : F →L[ℝ] F') ∘L .fst ℝ F W ∘L S ∘L .inr ℝ E U) ∘L .snd ℝ E' U) +
          .inr ℝ F' W ∘L .snd ℝ F W ∘L S ∘L (a.symm : E' →L[ℝ] E).prodMap (.id ℝ U) := by
    ext x <;> simp [carried, withCorner, corner, ← h, Prod.mk_zero_zero]
  simp only [h2]
  fun_prop

namespace Orientation

variable [CompleteSpace E] [CompleteSpace F] {o : Orientation D} {o' : Orientation D'} {s : ℤ}

/-- **The sign of a turn** is the same along a connected family. -/
theorem IsTurned.of_preconnectedSpace [PreconnectedSpace Z] (hD : Continuous D)
    (hD' : Continuous D') (hf : ∀ z, IsFredholm (D z)) (hb : ∀ f, Continuous fun z => b z f)
    (h : ∀ z x, D' z (a x) = b z (D z x)) {z : Z} (ht : o.IsTurned o' z z a (b z) s) (z' : Z) :
    o.IsTurned o' z' z' a (b z') s := by
  have h1 {t : ℤ} {z : Z} (ht : o.IsTurned o' z z a (b z) t) :
      ∀ᶠ w in 𝓝 z, o.IsTurned o' w w a (b w) t := by
    obtain ⟨p, q, S, hS, hSi⟩ := exists_corner_eq (hf z)
    have h2 : withCorner S (D z) = S := hS ▸ withCorner_corner S
    have h3 : Continuous fun w => withCorner S (D w) := (continuous_withCorner S).comp hD
    have h4 := (continuous_id'.prodMk h3).continuousAt (x := z)
    have h5 := (continuous_id'.prodMk (continuous_carried hD' hb h S)).continuousAt (x := z)
    have h6 := h3.continuousAt (x := z)
    simp only [ContinuousAt, h2] at h4 h5 h6
    filter_upwards [h4.eventually (o.eventually_sign_eq hS hSi),
      h5.eventually (o'.eventually_sign_eq (corner_carried_eq (h z) hS) (isInvertible_carried hSi)),
      h6.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hSi)] with w e1 e2 e3
    have h7 : corner (withCorner S (D w)) = D w := corner_withCorner S (D w)
    refine isTurned_of_sign_eq (h w) h7 e3 ?_
    rw [e1 h7, e2 (corner_carried_eq (h w) h7), ht.sign_carried hS hSi]
  have h2 {t : ℤ} {z : Z} (h3 : o.IsTurned o' z z a (b z) s) (h4 : o.IsTurned o' z z a (b z) t) :
      s = t := by
    obtain ⟨p, q, S, hS, hSi⟩ := exists_corner_eq (hf z)
    have h5 := (h3.sign_carried hS hSi).symm.trans (h4.sign_carried hS hSi)
    have h6 := o.sign_mul_self hS hSi
    calc s = s * o.sign z S * o.sign z S := by rw [mul_assoc, h6, mul_one]
      _ = t := by rw [h5, mul_assoc, h6, mul_one]
  have h3 : IsClopen {z | o.IsTurned o' z z a (b z) s} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun z hz => ?_⟩, isOpen_iff_mem_nhds.2 fun z hz => h1 hz⟩
    obtain ⟨t, -, ht⟩ := exists_isTurned o o' (h z) (hf z)
    filter_upwards [h1 ht] with w hw hw'
    exact hz (h2 hw' hw ▸ ht)
  exact Set.eq_univ_iff_forall.1
    ((isClopen_iff.1 h3).resolve_left (Set.Nonempty.ne_empty ⟨z, ht⟩)) z'

end Orientation

end FurtherProofs.InstantonKnot
