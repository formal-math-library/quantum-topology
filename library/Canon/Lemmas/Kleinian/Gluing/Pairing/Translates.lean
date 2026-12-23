/-
A map glued from translates of the map of two matched bent surfaces.
-/
import Canon.Lemmas.Hyperbolic.OrientationSign
import Canon.Lemmas.Hyperbolic.Reflection.TileBoundary
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Lemmas.Kleinian.Gluing.Pairing.CellCover
import Canon.Lemmas.Kleinian.Gluing.Pairing.Local

/-!
# Translates of the map of bent surfaces

A map of an open set which on finitely many translates of the chamber around each point is the
translated map of the bent surfaces is, by the covering of the chamber by controlled parts,
continuous and reversing quasiconformal there.  The hypothesis on faces of cells reads the same
from both surfaces, so this applies to the inverse map too.

## Main results

* `Hyperbolic.det_lorentzMap_mul_pos`: isometries of one orientation.
* `Kleinian.Gluing.Pairing.IsMatched.pairs_symm`: pairs of cells and planes, read backwards.
* `Kleinian.Gluing.Pairing.IsMatched.isReversingQuasiconformalOn_of_translates`: the glued map.
-/

open Set Filter Topology
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Hyperbolic

/-- Isometries preserving or reversing the orientation together have Lorentz transformations
with determinants of one sign. -/
theorem det_lorentzMap_mul_pos {g g₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : g ∈ orientationPreserving ↔ g₁ ∈ orientationPreserving) :
    0 < LinearMap.det (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) *
      LinearMap.det (lorentzMap g₁ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
  have hmul := det_lorentzMap_pos (mul_mem_orientationPreserving_iff.2 h)
  rwa [show (lorentzMap (g * g₁) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)).comp
        (lorentzMap g₁ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) from
    LinearMap.ext fun x => lorentzMap_mul _ _ x, LinearMap.det_comp] at hmul

end Hyperbolic

namespace Kleinian.Gluing.Pairing

variable {ι V : Type*} {P P' : RightAngledWalls ι} {A : Set ι} {S : Set (Finset V)}
  {pos pos' : V → Fin 4 → ℝ}

/-- A reversed pair read backwards. -/
theorem IsReversedPair.symm {s : Finset V} {T : Finset ι}
    (h : IsReversedPair P P' pos pos' s T) : IsReversedPair P' P pos' pos s T := by
  obtain ⟨M, hdet, hM, hMT⟩ := h
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := LinearMap.equivOfDetNeZero M hdet.ne
  refine ⟨(e.symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)), ?_, fun v hv => ?_, fun i hi => ?_⟩
  · have hcomp : LinearMap.det M *
        LinearMap.det (e.symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = 1 := by
      rw [← LinearMap.det_comp,
        show M.comp (e.symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = LinearMap.id from
          LinearMap.ext fun x => e.apply_symm_apply x, LinearMap.det_id]
    nlinarith
  · exact (LinearEquiv.symm_apply_eq e).2 (hM v hv).symm
  · exact (LinearEquiv.symm_apply_eq e).2 (hMT i hi).symm

namespace IsMatched

variable (h : IsMatched P P' A S pos pos')
include h

/-- The faces with planes through feet, read from the other surface. -/
theorem pairs_symm
    (hpairs : ∀ k ∈ coords S, point pos k ∈ feetDomain P A → ∀ N : Finset ι, ↑N ⊆ A →
      (∀ i ∈ N, lorentz (P.wall i).normalVector (point pos k) = 0) →
      (N.Nonempty → lorentz (point pos k) (point pos k) < 0) →
      ∃ s T, k.support ⊆ s ∧ N ⊆ T ∧ IsPair P S pos s T ∧ IsPair P' S pos' s T ∧
        IsReversedPair P P' pos pos' s T) :
    ∀ k ∈ coords S, point pos' k ∈ feetDomain P' A → ∀ N : Finset ι, ↑N ⊆ A →
      (∀ i ∈ N, lorentz (P'.wall i).normalVector (point pos' k) = 0) →
      (N.Nonempty → lorentz (point pos' k) (point pos' k) < 0) →
      ∃ s T, k.support ⊆ s ∧ N ⊆ T ∧ IsPair P' S pos' s T ∧ IsPair P S pos s T ∧
        IsReversedPair P' P pos' pos s T := by
  intro k hk hfeet N hN hzero htime
  have hfeet' := h.transfers'.mem k hk hfeet
  obtain ⟨s, T, hks, hNT, hp, hp', hr⟩ := hpairs k hk hfeet' N hN
    (fun i hi => h.transfers'.zero k hk hfeet i (hzero i hi)) fun hne =>
      (hfeet'.2.2.elim (fun h => h.1.le) fun h => h.1.le).lt_of_ne fun e =>
        (htime hne).ne (h.transfers.null k hk hfeet' e)
  exact ⟨s, T, hks, hNT, hp', hp, hr.symm⟩

/-- **The glued map.** A map of an open set that is, on finitely many translates of the chamber
around each point, the translated map of the bent surfaces is continuous and reversing
quasiconformal there. -/
theorem isReversingQuasiconformalOn_of_translates (hP : P.IsLocallyFinite)
    (hv : IsPosed P S pos) (hv' : IsPosed P' S pos') {L : ℝ}
    (hL : ∀ c ∈ S, Comparable L (cellForm pos) (cellForm pos') (coords {c}))
    (hpairs : ∀ k ∈ coords S, point pos k ∈ feetDomain P A → ∀ N : Finset ι, ↑N ⊆ A →
      (∀ i ∈ N, lorentz (P.wall i).normalVector (point pos k) = 0) →
      (N.Nonempty → lorentz (point pos k) (point pos k) < 0) →
      ∃ s T, k.support ⊆ s ∧ N ⊆ T ∧ IsPair P S pos s T ∧ IsPair P' S pos' s T ∧
        IsReversedPair P P' pos pos' s T)
    {F : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    {Γ : Set ((UpperHalfSpace ≃ᵢ UpperHalfSpace) × (UpperHalfSpace ≃ᵢ UpperHalfSpace))}
    (hor : ∀ p ∈ Γ, p.1 ∈ orientationPreserving ↔ p.2 ∈ orientationPreserving)
    (hdom : ∀ p ∈ Γ, ∀ w, (∀ i ∉ A, 0 ≤ (P.wall i).idealValue w) → sphereMap p.1 w ∈ U →
      w ∈ chamberDomain P A)
    (hcover : ∀ x ∈ U, ∃ 𝒢 ⊆ Γ, 𝒢.Finite ∧
      (⋃ p ∈ 𝒢, sphereMap p.1 '' chamberDomain P A) ∈ 𝓝 x)
    (hF : ∀ p ∈ Γ, ∀ w ∈ chamberDomain P A,
      F (sphereMap p.1 w) = sphereMap p.2 (pairMap P P' A S pos pos' w)) :
    ContinuousOn F U ∧ IsReversingQuasiconformalOn F U := by
  refine isReversingQuasiconformalOn_of_controlled (K := 3 * L ^ 2) hU fun x hx => ?_
  obtain ⟨𝒢, hΓ, h𝒢, hcov⟩ := hcover x hx
  have key : ∀ p ∈ 𝒢, ∃ 𝒞 : Set (Set (OnePoint ℂ)), 𝒞.Finite ∧
      (∀ C ∈ 𝒞, Controlled (3 * L ^ 2) F C) ∧
      ∀ᶠ y in 𝓝 x, y ∈ sphereMap p.1 '' chamberDomain P A → y ∈ ⋃₀ 𝒞 := by
    intro p hp
    set w₀ := sphereMap p.1⁻¹ x
    have hw₀ : sphereMap p.1 w₀ = x := sphereMap_apply_inv _ _
    by_cases hchamber : ∀ i ∉ A, 0 ≤ (P.wall i).idealValue w₀
    · obtain ⟨𝒞, hfin, h𝒞, hn⟩ := h.exists_finite_controlled hP hv hv' hL hpairs
        (det_lorentzMap_mul_pos (hor p (hΓ hp))) (hF p (hΓ hp))
        (hdom p (hΓ hp) w₀ hchamber (hw₀.symm ▸ hx))
      rw [hw₀] at hn
      exact ⟨𝒞, hfin, fun C hC => (h𝒞 C hC).1, eventually_nhdsWithin_iff.1 hn⟩
    · push Not at hchamber
      obtain ⟨i, hi, hneg⟩ := hchamber
      refine ⟨∅, finite_empty, fun C hC => absurd hC (notMem_empty C), ?_⟩
      filter_upwards [((P.wall i).isOpen_cap.preimage (continuous_sphereMap p.1⁻¹)).mem_nhds
        (show (P.wall i).idealValue w₀ < 0 from hneg)] with y hy
      rintro ⟨w, hw, rfl⟩
      rw [mem_preimage, sphereMap_inv_apply] at hy
      exact absurd (hw.2 i hi) (not_le.2 hy)
  choose! 𝒞 h𝒞 hctrl hev using key
  refine ⟨⋃ p ∈ 𝒢, 𝒞 p, h𝒢.biUnion h𝒞, fun C hC => ?_, ?_⟩
  · obtain ⟨p, hp, hC⟩ := mem_iUnion₂.1 hC
    exact hctrl p hp C hC
  · filter_upwards [hcov, h𝒢.eventually_all.2 hev] with y hy hall
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
    obtain ⟨C, hC, hyC⟩ := hall p hp hyp
    exact ⟨C, mem_iUnion₂.2 ⟨p, hp, hC⟩, hyC⟩

end IsMatched

end Kleinian.Gluing.Pairing

end
