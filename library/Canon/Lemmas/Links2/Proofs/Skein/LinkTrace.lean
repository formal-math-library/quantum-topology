/-
The product of negated traces over the components of a framed link, and the Bullock map.
-/
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Lemmas.Links2.Proofs.Topology.LoopRepresents
import Canon.Lemmas.Skein.Cores
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.TwoArcLink
import Canon.Skein.BullockMap

/-!
# Traces of a representation along a framed link

A representation of the fundamental group of a manifold in `SL₂` has a trace along a framed link,
the product over the components of the negated traces round them.  For a framed link given by
curves with a vector field this is `Canon.Skein.linkTrace`; for one given by bands and the complex
numbers it is the value of the Bullock map at the character of the representation.

## Main results

* `Published2.Links.Skein.linkTrace_eq_prod`: the formula in terms of bands that thicken the link,
  over any commutative ring.
* `Published2.Links.Skein.bullockMap_mk_characterMap`: the value of the Bullock map.
-/

open Function Set
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Published2.Links.Skein

open _root_.Skein _root_.Skein.OtherBridge CharacterVariety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A framed link in the interior, given by curves with a vector field, thickens to a framed link
whose core curves are the given curves. -/
theorem exists_hasCores_linkClass {L : Canon.FramedLink I M} (hL : IsInterior L) :
    ∃ (U : FramedLink I M) (c : Fin L.numComponents → C(Circle, M)),
      linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) U ∧ U.HasCores c ∧
        ∀ i (s : ℝ), c i (Circle.exp (2 * Real.pi * s)) = L.curve i s := by
  obtain ⟨b, hb⟩ := exists_isGermOf hL
  obtain ⟨w, hw, h⟩ := exists_pos_forall_isBandFamily hb.1
  have hband := h w hw le_rfl
  refine ⟨⟨_, _, _, hband, rfl⟩, fun i => hband.coreLoop i, ?_,
    FramedLink.hasCores_coreLoop hband rfl, fun i s => ?_⟩
  · rw [linkClass_eq_germClass hb]
    exact germClass_eq hb.1 hw hband _ rfl
  · rw [hband.coreLoop_exp, thinBand_apply, mul_zero]
    exact hb.core i s

variable [PathConnectedSpace M] {x : M}

/-- **The formula for the trace of a representation along a framed link.**  It is the product over
the components of the negated traces of the elements of the fundamental group represented by the
core curves of the bands that thicken the link, whatever the bands, their core curves and the
elements. -/
theorem linkTrace_eq_prod {R : Type*} [CommRing R] (ρ : FundamentalGroup M x →* SL(2, R))
    {L : Canon.FramedLink I M} (hL : IsInterior L) {U : FramedLink I M}
    (hU : linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) U) {k : ℕ}
    {c : Fin k → C(Circle, M)} (hc : U.HasCores c) {γ : Fin k → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) :
    Canon.Skein.linkTrace ρ L = ∏ i, -Matrix.trace (ρ (γ i) : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨U₀, c₀, hU₀, hc₀, hcurve⟩ := exists_hasCores_linkClass hL
  choose γ₀ hγ₀ using fun i => FundamentalGroup.exists_representsLoop x (c₀ i)
  have hiso : U₀.IsotopicB U := Quotient.exact (hU₀.symm.trans hU)
  refine Eq.trans (Finset.prod_congr rfl fun i _ => congrArg Neg.neg ?_)
    (hc₀.prod_eq_of_isotopic hiso (fun g => -Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) R))
      (fun a g => ?_) (fun g => ?_) hc hγ₀ hγ).2
  · exact (Canon.Skein.trace_eq_loopTrace (c := Canon.Skein.curveMap L i)
      ((Topology.loopRepresents_iff_representsLoop (hcurve i)).2 (hγ₀ i))).symm
  · have h := Canon.Skein.slTrace_mul_comm (ρ (a * g)) (ρ a⁻¹)
    rw [← map_mul, ← map_mul, inv_mul_cancel_left] at h
    exact congrArg Neg.neg h
  · rw [map_inv]
    exact congrArg Neg.neg (Canon.Skein.slTrace_inv (ρ g))

/-- **The trace of a representation along a framed link is the value of the Bullock map**, of the
class of the bands that thicken the link, at the character of the representation. -/
theorem bullockMap_mk_characterMap (o : Manifold.Orientation I M)
    (ρ : FundamentalGroup M x →* SL(2, ℂ)) {L : Canon.FramedLink I M} (hL : IsInterior L)
    {U : FramedLink I M} (hU : linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) U) :
    (SkeinModule.bullockMap o x (SkeinModule.mk o ℂ (-1) U) :
      characterSet (FundamentalGroup M x) → ℂ) (characterMapB ρ) = Canon.Skein.linkTrace ρ L := by
  obtain ⟨k, c, hc⟩ := U.exists_hasCores
  choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x (c i)
  have h := Classical.choose_spec
    (SkeinModule.existsUnique_linearMap_characterCoordinateRing o x).exists k U c hc γ hγ
  rw [linkTrace_eq_prod ρ hL hU hc hγ]
  refine (congrFun h _).trans ?_
  rw [Finset.prod_apply]
  rfl

end Published2.Links.Skein
