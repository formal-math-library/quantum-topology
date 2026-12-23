/-
Closed oriented manifolds of dimension one, two and three are ends of open manifolds.
-/
import Canon.Bridge.Proofs.CassonGordon.ThreeManifoldBounds
import Canon.Lemmas.BordismPresentation.Signature.OneBound
import Canon.Lemmas.FurtherTheory.SurfaceBounds
import Canon.Lemmas.FurtherTheorems.StableTheory.Bordism.NullEnd

/-!
# Fillings in low dimensions

Closed oriented manifolds of dimension one, two and three bound, so they are ends of open
manifolds.

## Main results

* `FurtherTheorems.StableTheory.isEndExtendable_punit`.
-/

open BordismB ClosedOrientedManifold

noncomputable section

namespace FurtherTheorems.StableTheory

/-- Closed oriented manifolds of dimension one, two and three bound. -/
theorem nonempty_bordism_empty {q : ℕ} (h₁ : 1 ≤ q) (h₂ : q ≤ 3) (F : ClosedOrientedManifold q) :
    Nonempty (BordismB (empty q) F) := by
  obtain rfl | rfl | rfl : q = 1 ∨ q = 2 ∨ q = 3 := by omega
  · obtain ⟨A, rfl⟩ := CSig.Obj.exists_manifold_eq F
    exact ⟨A.bounding⟩
  · exact FurtherTheory.SurfaceBounds.nonempty_bordism F
  · have h := SingularBordismGroup.mk_const_punit_eq_zero.{0} F
    exact (SingularBordismGroup.mk_eq_mk_iff.1
      (h.trans SingularBordismGroup.mk_emptyMap.symm)).symm.nonempty_bordism

/-- **Closed oriented manifolds of dimension one, two and three are ends of open manifolds.** -/
theorem isEndExtendable_punit {q : ℕ} (h₁ : 1 ≤ q) (h₂ : q ≤ 3) (F : ClosedOrientedManifold q)
    (u : C(F.carrier, PUnit.{1})) : IsEndExtendable u :=
  isEndExtendable_of_isBordantMap
    (IsBordantMap.of_subsingleton (nonempty_bordism_empty h₁ h₂ F).some)

end FurtherTheorems.StableTheory
