/-
The virtual localisation formula for the open invariants of torus-knot branes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BareIntegral
import Canon.Lemmas.GromovWitten.FixedMaps.OpenIntegral

/-!
# Open invariants by virtual localisation

Let `F` be the space of the stable maps `u : (Σ, ∂Σ) → (X, L)` to the resolved conifold and the
brane of a torus knot that the circle fixes, with at least one boundary circle.  If these maps have
a closed part, `F` is the space of the closed parts.  Otherwise `F` is one point, a disc or two
discs.  In all cases the open invariants are the integrals over the virtual class of `F`, divided by
the Euler class of the virtual normal bundle.

## Main definitions

* `GromovWitten.FixedMaps.locusIntegral`: integration over `F`.
* `GromovWitten.FixedMaps.locusVirtualClass`: the virtual class of `F`.
* `GromovWitten.FixedMaps.locusNormalClass`: the Euler class of its virtual normal bundle.
* `GromovWitten.FixedMaps.locusEv`: the pullbacks along the evaluation maps.

## Main result

* `GromovWitten.FixedMaps.openInvariant_eq_locusIntegral`
-/

open Finset GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q g d h n : ℕ} {μ : Fin h → ℕ} (ε : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q)
  (hμ : ∀ j, 0 < μ j)

/-- **Integration over the fixed maps with boundary.**  A map with `a` automorphisms counts `1 / a`.
If the maps have no closed part, there are finitely many. -/
def locusIntegral (x : ComplexCohomology (BorderedMap.fixedLocus P Q ε g n d μ)) : ℂ :=
  if hgd : 0 < d ∨ 2 < 2 * g + (h + n) then borderedIntegral ε hP hQ hPQ hμ hgd x
  else ∑ᶠ y : BorderedMap.fixedLocus P Q ε g n d μ, x.valueAt y / BorderedMap.card y.1

/-- The **virtual class** of the space of the fixed maps with boundary, as a class on it.  It is the
only class that the fixed part of the deformations of these maps gives
(`GromovWitten.FixedMaps.isFixedPartClass_iff`). -/
def locusVirtualClass : ComplexCohomology (BorderedMap.fixedLocus P Q ε g n d μ) :=
  if hgd : 0 < d ∨ 2 < 2 * g + (h + n) then borderedVirtualClass ε hP hQ hPQ hμ hgd 1 else 1

/-- The Euler class of the **virtual normal bundle** of the space of the fixed maps with boundary.
It is the only class that the moving part of the deformations of these maps gives
(`GromovWitten.FixedMaps.isMovingPartClass_iff`). -/
def locusNormalClass : ComplexCohomology (BorderedMap.fixedLocus P Q ε g n d μ) :=
  if hgd : 0 < d ∨ 2 < 2 * g + (h + n) then borderedNormalClass ε hP hQ hPQ hμ hgd 1
  else algebraMap ℂ _ (bareNormalClass P Q μ n)

/-- The **pullback along the evaluation map** at a marked point of the class on `X` that restricts
to `c 0` and `c 1` at the fixed points over `0` and `∞`
(`GromovWitten.FixedMaps.pullback_evaluation`).  The marked points of discs lie over `0`. -/
def locusEv (k : Fin n) (c : Fin 2 → ℂ) :
    ComplexCohomology (BorderedMap.fixedLocus P Q ε g n d μ) :=
  if hgd : 0 < d ∨ 2 < 2 * g + (h + n) then
    ComplexCohomology.pullback (closedPart ε hP hQ hPQ hμ hgd) (FixedSpace.ev k c)
  else algebraMap ℂ _ (c 0)

/-- **The open Gromov–Witten invariants of a torus knot** are the integrals over the virtual class
of the space of the fixed maps with boundary of the classes `γ` that are pulled back by the
evaluation maps, over the Euler class of the virtual normal bundle. -/
theorem openInvariant_eq_locusIntegral (h0 : 0 < h) (γ : Fin n → Fin 2 → ℚ) :
    (openInvariant P Q g d μ (List.ofFn γ) : ℂ) = locusIntegral ε hP hQ hPQ hμ
      (locusVirtualClass ε hP hQ hPQ hμ * Ring.inverse (locusNormalClass ε hP hQ hPQ hμ) *
        (List.ofFn fun k => locusEv ε hP hQ hPQ hμ k fun i => (γ k i : ℂ)).prod :
          ComplexCohomology (BorderedMap.fixedLocus P Q ε g n d μ)) := by
  by_cases hgd : 0 < d ∨ 2 < 2 * g + (h + n)
  · simp only [locusIntegral, locusVirtualClass, locusNormalClass, locusEv, dif_pos hgd]
    exact openInvariant_eq_borderedIntegral ε hP hQ hPQ hμ hgd γ
  · simp only [locusIntegral, locusVirtualClass, locusNormalClass, locusEv, dif_neg hgd]
    push Not at hgd
    obtain ⟨hd, hg⟩ := hgd
    obtain rfl : d = 0 := by omega
    obtain rfl : g = 0 := by omega
    have hF := fixedLocus_eq_discs (ε := ε) (hP := hP) (hQ := hQ) (hμ := hμ) hPQ h0
      (n := n) (by omega)
    have hm := hF.symm ▸ Set.mem_singleton _
    rw [finsum_eq_single _ (⟨_, hm⟩ : BorderedMap.fixedLocus P Q ε 0 n 0 μ) fun y hy => (hy
      (Subtype.ext (hF ▸ y.2 : _ ∈ ({_} : Set _)))).elim, openInvariant_eq_bareNormalClass
        (Nat.add_pos_left hP Q) hμ h0 _ (by simpa using hg), List.length_ofFn]
    have h1 (c : ℂ) : Ring.inverse (algebraMap ℂ (ComplexCohomology
        (BorderedMap.fixedLocus P Q ε 0 n 0 μ)) c) = algebraMap ℂ _ c⁻¹ := by
      obtain rfl | hc := eq_or_ne c 0
      · simp
      · exact Ring.inverse_unit (Units.map (algebraMap ℂ (ComplexCohomology
          (BorderedMap.fixedLocus P Q ε 0 n 0 μ))).toMonoidHom (Units.mk0 c hc))
    have h2 : (List.ofFn fun k => algebraMap ℂ (ComplexCohomology
        (BorderedMap.fixedLocus P Q ε 0 n 0 μ)) (γ k 0 : ℂ)).prod = algebraMap ℂ _
          ((List.ofFn γ).map fun c => (c 0 : ℂ)).prod := by
      rw [map_list_prod, List.map_map, List.map_ofFn]
      rfl
    rw [h1, h2, one_mul, ← map_mul, Algebra.algebraMap_eq_smul_one, map_smul,
      StableMappingClass.Moduli.valueAt_unit, smul_eq_mul, mul_one]
    have h3 := card_automorphisms_discs (ε := ε) (hP := hP) (hQ := hQ) (hμ := hμ) (h0 := h0)
      (n := n) (hn := by omega) hPQ
    change _ = _ / ((Nat.card (discs ε hP hQ hμ h0 _).automorphisms : ℕ) : ℂ)
    rw [h3, Nat.cast_prod, inv_mul_eq_div, div_div]

end GromovWitten.FixedMaps
