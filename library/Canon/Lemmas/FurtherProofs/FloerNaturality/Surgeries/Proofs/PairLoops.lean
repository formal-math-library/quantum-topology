/-
The action of closed curves on the complexes of a pair of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.ReturnedSurgeries

/-!
# Closed curves act on pairs of handlebodies

The closed curves of a based surface act on the complexes of each pair of handlebodies through their
windings.  The curves that bound in a handlebody act by zero, and the maps of surgeries commute with
the actions.

## Main definitions

* `FurtherProofs.FloerNaturality.pairLoop`: the action.

## Main results

* `FurtherProofs.FloerNaturality.pairLoop_eq_zero`: curves that bound in a handlebody.
* `FurtherProofs.FloerNaturality.pairLoop_comp_upperSurgeryHom`: surgeries.
* `FurtherProofs.FloerNaturality.upperSurgeryHom_comp_eq_pairLoop`: surgeries there and back.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky
open FloerAnalysis.BDC (curveMap)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} (hk : E.k = 1)

/-- Two windings of a handlebody have no parity. -/
theorem curveParity_eq_zero {V : Body F} {a : CircleFamily E} (h : V.IsReadBy d a)
    {L : H1 F →ₗ[ℤ] ℤ} (hL : L ∈ V.windings) {M : H1 E.Surface →ₗ[ℤ] ℤ}
    (hM : M ∈ windingSpan (range (range ∘ a))) : curveParity hk d L M = 0 := by
  have := E.isOfType.compactSpace
  let φ : (H1 F →ₗ[ℤ] ℤ) →ₗ[ℤ] H1 E.Surface →ₗ[ℤ] ℤ :=
    LinearMap.lcomp ℤ ℤ (pullback (d.symm.toHomeomorph : C(F, E.Surface)))
  have e : φ (M.comp (pullback (d.toHomeomorph : C(E.Surface, F)))) = M :=
    LinearMap.ext fun u => congrArg M ((pullbackEquiv d.toHomeomorph).apply_symm_apply u)
  obtain ⟨x, hx, -⟩ := id h
  have key := hx.isOfSystem.pairing_eq_zero (Q := (circlePairing hk).compl₁₂ φ φ)
    (fun L => circlePairing_self hk _) (fun α β => (pairing_curveMap d (Q := circlePairing hk)
      (fun _ _ hγ hδ => circlePairing_degree hk hγ hδ) α β).1) hL (h.mem_windingSpan_iff.1 hM)
  rw [LinearMap.compl₁₂_apply, e] at key
  show ((circlePairing hk (φ L) M : ℤ) : ZMod 2) = 0
  rw [key, Int.cast_zero]

variable (hd : F.IsReadOn (E.w m) d) {P Q : BodyPair F} {f : Flavour}

/-- **The action of closed curves** on the complex of a pair. -/
def pairLoop (v : PairVertex d m f P) : (H1 F →ₗ[ℤ] ℤ) →+ End v.complex :=
  AddMonoidHom.mk' (fun L => v.loop (curveParity hk d L) (isSidedClass_isPairSetting hk hd))
    fun L M => by
      rw [map_add]
      exact v.loop_add _

/-- **Curves that bound in a handlebody** act by zero. -/
theorem pairLoop_eq_zero (v : PairVertex d m f P) {L : H1 F →ₗ[ℤ] ℤ}
    (h : L ∈ P.lower.windings ∨ L ∈ P.upper.windings) : pairLoop hk hd v L = 0 :=
  v.loop_eq_zero (hQ := isSidedClass_isPairSetting hk hd) fun _ hM => h.elim
    (fun hL => curveParity_eq_zero hk
      (Body.isReadBy_of_bodyCircles hk hd P.exists_lower v.isLower v.related_lower) hL hM.1)
    (fun hL => curveParity_eq_zero hk
      (Body.isReadBy_of_bodyCircles hk hd P.exists_upper v.isUpper v.related_upper) hL hM.2)

/-- **The square** of the action is zero. -/
theorem pairLoop_mul_self (v : PairVertex d m f P) (L : H1 F →ₗ[ℤ] ℤ) :
    pairLoop hk hd v L * pairLoop hk hd v L = 0 :=
  v.loop_comp_self (hQ := isSidedClass_isPairSetting hk hd)

/-- The actions correspond to each other under the identifications of the complexes. -/
theorem pairLoop_comp_vertexIso (v v' : PairVertex d m f P) (L : H1 F →ₗ[ℤ] ℤ) :
    pairLoop hk hd v L ≫ (vertexIso (isSidedClass_isPairSetting hk hd)
      (hasReferences_isPairSetting hk hd) v v').hom = (vertexIso (isSidedClass_isPairSetting hk hd)
        (hasReferences_isPairSetting hk hd) v v').hom ≫ pairLoop hk hd v' L :=
  loop_comp_vertexIso _ _ _ v v'

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The morphisms of surgeries** commute with the actions. -/
theorem pairLoop_comp_upperSurgeryHom (h : P.IsUpperSurgery Q) (v : PairVertex d m f P)
    (w : PairVertex d m f Q) (L : H1 F →ₗ[ℤ] ℤ) :
    pairLoop hk hd v L ≫ upperSurgeryHom hk hd h v w =
      upperSurgeryHom hk hd h v w ≫ pairLoop hk hd w L :=
  loop_comp_exchangeHom _ (isExchangeClass_isSurgeryFamily hk hd h) v _

/-- **A surgery there and back** is the action of the new circle. -/
theorem upperSurgeryHom_comp_eq_pairLoop (h : P.IsUpperSurgery Q) (h' : Q.IsUpperSurgery P)
    {γ : SimpleClosedCurve (𝓡 2) F} (hγ : IsCircleExchange P.upper Q.upper γ)
    (hle : P.lower.windings ⊓ Q.upper.windings ≤ P.upper.windings) {g : ℕ}
    (hF : Surface.IsOfType F g 0 0) (hg : 1 < g) (v : PairVertex d m f P)
    (w : PairVertex d m f Q) : upperSurgeryHom hk hd h v w ≫ upperSurgeryHom hk hd h' w v =
      pairLoop hk hd v (degree (curveMap γ)) := by
  rw [upperSurgeryHom_comp_return hk hd h h' hγ hle hF hg, vertexIso_self]
  exact Category.id_comp _

end FurtherProofs.FloerNaturality
