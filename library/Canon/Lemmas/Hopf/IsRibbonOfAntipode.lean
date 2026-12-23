import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.RMatrix
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic

/-!
# Two conditions on a ribbon element that follow from the others

`HopfAlgebra.IsRibbon` lists, next to centrality, the coproduct and `S(v) = v`, the conditions
`v ^ 2 = u S(u)` and `ε(v) = 1`. The latter two follow from the former for an invertible `v`.
-/

open TensorProduct

namespace HopfAlgebra

universe u v

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- An invertible central `v` with `Δ(v) R₂₁ R = v ⊗ v` and `S(v) = v` is a ribbon element. -/
theorem IsRibbon.of_antipode_eq {R : H ⊗[k] H} {v : H} (hR : IsQuasitriangular R)
    (hv : IsUnit v) (hc : ∀ x : H, Commute v x)
    (hΔ : Coalgebra.comul v * (TensorProduct.comm k H H R * R) = v ⊗ₜ[k] v)
    (hS : antipode k v = v) : IsRibbon R v := by
  have hR' : Hopf.IsUniversalRMatrix k R := by
    refine ⟨hR.isUnit, fun x => (hR.comul_op x).symm, ?_, ?_⟩
    · rw [← Hopf.comulFst_apply]
      exact hR.comul_left
    · rw [← Hopf.comulSnd_apply]
      exact hR.comul_right
  have h := hR'.isRibbonElement_of_antipode_eq hv (fun x => (hc x).eq) hΔ hS
  have hu : ∀ T : H ⊗[k] H, drinfeldElement T = Hopf.drinfeldElement k T := fun T => by
    induction T using TensorProduct.induction_on with
    | zero => simp [drinfeldElement, Hopf.drinfeldElement]
    | tmul e f => simp [drinfeldElement, Hopf.drinfeldElement]
    | add x y hx hy =>
      simp only [drinfeldElement, Hopf.drinfeldElement, map_add] at hx hy ⊢
      rw [hx, hy]
  exact ⟨hR, hv, hc, hΔ, hS, by rw [hu]; exact h.sq, h.counit_eq⟩

end HopfAlgebra
