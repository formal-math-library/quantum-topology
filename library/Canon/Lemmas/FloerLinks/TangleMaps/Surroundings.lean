/-
A piece is realised over webs that are the same in its disc.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.CentralDots
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Sandwich
import Canon.Lemmas.FloerLinks.TangleMaps.Surroundings.Walls

/-!
# A piece in other surroundings

A realised piece put between two product foams has collars of fixed heights.  With standard walls
over the segments of two other webs that have the same segments in the disc it is a foam between
them: so whether the piece is realised does not depend on what lies outside.

## Main results

* `FloerLinks.TangleMaps.exists_isRealizedBy_outside`: the piece between product foams is
  realised by a foam between the other webs.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- **A piece is realised whatever lies outside.** -/
theorem exists_isRealizedBy_outside (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (harcs : ∀ A ∈ [Γ, Γ', Δ, Δ'], IsArcEnd U A)
    (hclear : ∀ A ∈ [Γ, Γ', Δ, Δ'], IsClearOutside U A)
    (hin : innerSegments U Γ = innerSegments U Δ) (hin' : innerSegments U Γ' = innerSegments U Δ')
    (hout : outerSegments U Γ = outerSegments U Γ') (hout' : outerSegments U Δ = outerSegments U Δ')
    (hthick : ∀ (e : Fin Δ.numEdges) (e' : Fin Δ'.numEdges), (Δ.tail e ∉ U ∨ Δ.head e ∉ U) →
      Δ'.tail e' = Δ.tail e → Δ'.head e' = Δ.head e → Δ'.thickness e' = Δ.thickness e)
    (hmeet : ∀ p ∈ U, p ∈ webSupport Δ → p ∈ webSupport Γ)
    {T : LocalTerm N} (hdots : HasCentralDots T) {W : FoamBetween Γ Γ'} (hT : T.IsRealizedBy U W) :
    ∃ V : FoamBetween Δ Δ', (sandwichTerm U Γ Γ' T).IsRealizedBy U V := by
  obtain ⟨mΓ, mΓ', mΔ, mΔ'⟩ : Γ ∈ [Γ, Γ', Δ, Δ'] ∧ Γ' ∈ [Γ, Γ', Δ, Δ'] ∧ Δ ∈ [Γ, Γ', Δ, Δ'] ∧
      Δ' ∈ [Γ, Γ', Δ, Δ'] := by simp
  have hS := isRealizedBy_sandwich hU.convex (hclear Γ mΓ) (hclear Γ' mΓ') hout hT
    (hdots.hasInnerDots hU hT)
  have hG := isRealizedBy_sandwich hU.convex (hclear Δ mΔ) (hclear Δ mΔ) rfl
    (isRealizedBy_productTerm (N := N) hU.convex (hclear Δ mΔ))
    fun d hd => by simp [productTerm, LocalTerm.dots] at hd
  have h : Surroundings.IsSurrounding U (sandwichFoam W) (sandwichFoam (productFoam Δ)) Δ'
      (1 / 12) (1 / 24) :=
    { frame := wallFrame_sandwich hU hUc (harcs Γ mΓ) (harcs Γ' mΓ') hout hS
      model := wallFrame_sandwich hU hUc (harcs Δ mΔ) (harcs Δ mΔ) rfl hG
      middle := fun e he z hz t ha hb => sandwich_middle W hout he hz ha hb
      modelMiddle := fun e he z hz t ha hb => sandwich_middle _ rfl he hz ha hb
      rimTop := harcs Δ' mΔ'
      inner := hin
      innerTop := hin'
      outer := hout'
      thickTop := hthick
      meet := hmeet }
  have hprod : ∀ A, HasCentralDots (productTerm N U A) := fun A => .of_nil rfl
  have hd : HasCentralDots (sandwichTerm U Γ Γ' T) :=
    (hprod Γ).stackTerm (hdots.stackTerm (hprod Γ'))
  have hp : (sandwichTerm U Γ Γ' T).pieces = localPieces U (sandwichFoam W) := hS.1
  exact hd.exists_isRealizedBy hU (W := h.between) (hp ▸ h.isRealizedBy_between)

end FloerLinks.TangleMaps

end
