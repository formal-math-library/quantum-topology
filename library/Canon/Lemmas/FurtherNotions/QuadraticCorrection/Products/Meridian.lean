/-
The values of lifts of a boundary class in a 2-handlebody, and the discriminant function.
-/
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.ConnectingLift
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.SurgeryProducts
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.FurtherNotions.QuadraticCorrection

/-!
# Lifts of boundary classes in a 2-handlebody

The boundary of the 2-handlebody of a framed link is the result of surgery on the link.  A relative
class that lifts the coboundary of a class of the boundary takes on the discs across the tubes
values that lift those of the class on the meridians, and its products are those of the linking
matrix.

## Main results

* `FurtherNotions.QuadraticCorrection.evalLoop_meridian`: the values on the meridians.
* `FurtherNotions.QuadraticCorrection.discriminantFunction_eq`: the products and the linking matrix.
-/

open Metric AlgebraicTopology CGP.IsQuadraticLinkingValue Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

/-- Homotopic closed curves have the same value. -/
theorem evalLoop_eq_of_homotopic {X G : Type} [TopologicalSpace X] [AddCommGroup G]
    {γ γ' : C(Circle, X)} (h : γ.Homotopic γ') (c : singularCohomologyB ℤ X G 1) :
    singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop γ) c =
      singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop γ') c := by
  have key : ∀ γ : C(Circle, X), singularCohomologyB.evalLoop ℤ G
      (FundamentalGroup.circleLoop (.id Circle)) (singularCohomologyB.map ℤ G 1 γ c) =
        singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop γ) c := fun γ =>
    singularCohomologyB.evalLoop_map γ _ c
  rw [← key, singularCohomologyB.map_eq_of_homotopic ℤ G 1 h, key]

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- **The values on the meridians.**  A lift of the coboundary of a class of the boundary takes on
the disc across a tube, modulo `a`, the value of the class on the meridian. -/
theorem evalLoop_meridian {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {j : C(M, W)}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o g)
    (hgj : ∀ x, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 3 / 2 → T i p ≠ x) → j (g x) = b x) {a : ℂ}
    {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    {x : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2} (hx : IsConnectingLift j u x) (i : Fin m)
    {μ : C(Circle, M)} (hμ : ∀ z : Circle, μ z = g (T i (0, (z : ℂ)))) :
    singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples a)
      (FundamentalGroup.circleLoop μ) u =
        ((crossValue φ x.1 i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) := by
  obtain ⟨-, -, h, r, s, hemb, -⟩ := hg
  obtain ⟨k, v, hv, rfl, hk⟩ := hx
  have hne : ∀ (t : unitInterval) (z : Circle), ((1 + (t : ℝ) : ℝ) : ℂ) * (z : ℂ) ≠ 0 := fun t z =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith [t.2.1])) z.coe_ne_zero
  let H : C(unitInterval × Circle, M) :=
    ⟨fun p => g (⟨T i (0, ((1 + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)),
      T.mem_complement i 0 (hne p.1 p.2)⟩ : L.complement),
      hemb.continuous.comp (((T.contMDiff i).continuous.comp (by fun_prop)).subtype_mk _)⟩
  let μ' : C(Circle, M) := H.comp ⟨fun z => (1, z), by fun_prop⟩
  have hh : μ.Homotopic μ' := ⟨⟨H, fun z => by simp [H, hμ], fun z => rfl⟩⟩
  refine (evalLoop_eq_of_homotopic hh _).trans (coe_discValue_eq_evalLoop hv hk fun z => ?_).symm
  have e : μ' z = g (T i (0, ((2 : ℝ) : ℂ) * (z : ℂ))) := by
    show g (T i (0, ((1 + ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * (z : ℂ))) = _
    norm_num
  refine (ballMap_apply hW _).trans ((congrArg j e).trans (hgj _ fun k p hp hpe => ?_)).symm
  rw [(T.injective hpe).2.1, norm_mul, Circle.norm_coe] at hp
  norm_num at hp

/-- **The products** are those of the linking matrix, on the values across the tubes and the values
on the closed cores. -/
theorem discriminantFunction_eq (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {z : singularChain W (2 + 2)}
    (hz : Manifold.IsFundamentalCycle oW z)
    (x : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2) {c : singularCochain W ℤ 2}
    (hc : singularCoboundary ℤ W ℤ 2 c = 0) :
    discriminantFunction (framedLinkingMatrix T) (capValue φ c) (crossValue φ x.1) =
      -(1 / 2) * (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 x.1) z -
        Finsupp.linearCombination ℤ
          (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 fun s => ((c s : ℤ) : ℂ)) z) := by
  rw [linearCombination_cochainCup_self hT hW hz,
    linearCombination_cochainCup_intCast hT hW hz x hc, discriminantFunction]

end FurtherNotions.QuadraticCorrection

end
