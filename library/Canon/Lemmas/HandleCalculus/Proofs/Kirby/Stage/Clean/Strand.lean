/-
Strands and ovals in the charts of the rows.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Window

/-!
# Strands and ovals in the charts of the rows

Outside the circle of radius one half the charts of the rows with a small phase are coordinates of
the level, and different rows, phases or points of the chart give different points.

## Main definitions

* `HandleCalculus.Calculus.boxPoint`: the point of the level with a phase over a point of a chart.

## Main results

* `HandleCalculus.Calculus.IsColumnLevel.boxPoint_injective`,
  `HandleCalculus.Calculus.IsColumnLevel.bijective_mfderiv_boxPoint`.
-/

noncomputable section

open Set Metric Function Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ} {ε : ℝ}

/-- The point of the level with the phase `p.1` over the point `p.2` of the chart of the row. -/
def boxPoint (k : ℕ) (A : E4 ≃ₗᵢ[ℝ] E4) (ψ : SphereThree → Y.carrier) (ε : ℝ) (l : Fin k)
    (p : ℝ × ℂ) : Y.carrier :=
  ψ (planePoint A (p.1, ovalPoint k ε l p.2))

/-- The part of the plane of a chart outside the circle of radius one half. -/
def boxDomain : Set (ℝ × ℂ) := univ ×ˢ {u | 1 / 2 < ‖u‖}

/-- The region is open. -/
theorem isOpen_boxDomain : IsOpen boxDomain :=
  isOpen_univ.prod (isOpen_lt continuous_const continuous_norm)

/-- The drawing of the line commutes with absolute values. -/
theorem abs_squashReal (x : ℝ) : |squashReal x| = squashReal |x| := by
  rw [squashReal, squashReal, abs_div, sq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The drawing out is small exactly on the values drawn from small numbers. -/
theorem abs_unsquashReal_lt_iff {v a : ℝ} (hv : |v| < 1) :
    |unsquashReal v| < a ↔ |v| < squashReal a := by
  conv_rhs => rw [← squashReal_unsquashReal hv, abs_squashReal]
  exact strictMono_squashReal.lt_iff_lt.symm

/-- The slope of the chart does not vanish. -/
theorem injective_fderiv_ovalPoint (hε : ε ∈ Ioc (0 : ℝ) 1) (l : Fin k) (u : ℂ) :
    Injective (fderiv ℝ (ovalPoint k ε l) u) := by
  have hs : ∀ x, ∃ a : ℝ, 0 < a ∧ HasDerivAt squashReal a x := fun x => by
    have hs : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have hd := (hasDerivAt_id x).div
      (((hasDerivAt_pow 2 x).const_add 1).sqrt hs.ne') (Real.sqrt_pos.2 hs).ne'
    refine ⟨1 / (√(1 + x ^ 2) * (1 + x ^ 2)), by positivity, hd.congr_deriv ?_⟩
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hq := Real.sq_sqrt hs.le
    field_simp
    linear_combination x ^ 2 * hq
  obtain ⟨a, ha, hda⟩ := hs u.im
  obtain ⟨b, hb, hdb⟩ := hs u.re
  set L := fderiv ℝ (ovalPoint k ε l) u
  have hd : HasFDerivAt (ovalPoint k ε l) L u :=
    ((contDiff_ovalPoint ε l).differentiable (by simp) u).hasFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hre : HasFDerivAt (fun z => (ovalPoint k ε l z).re) (Complex.reCLM.comp L) u :=
    Complex.reCLM.hasFDerivAt.comp u hd
  have him : HasFDerivAt (fun z => (ovalPoint k ε l z).im) (Complex.imCLM.comp L) u :=
    Complex.imCLM.hasFDerivAt.comp u hd
  have e1 := DFunLike.congr_fun (hre.unique
    ((hda.comp_hasFDerivAt (f := fun z : ℂ => z.im) u Complex.imCLM.hasFDerivAt).const_mul
      (9 / 20))) v
  have e2 := DFunLike.congr_fun (him.unique
    (((hdb.comp_hasFDerivAt (f := fun z : ℂ => z.re) u Complex.reCLM.hasFDerivAt).const_mul
      (ε * (rowGap k / 4))).const_add (rowHeight k l))) v
  have hg := (rowGap_mem k).1
  simp [hv, ha.ne'] at e1
  simp [hv, hb.ne', hε.1.ne', hg.ne'] at e2
  exact Complex.ext e2 e1

namespace IsColumnLevel

variable (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)

include h

/-- The charts are smooth. -/
theorem contMDiffOn_boxPoint (hε : ε ∈ Ioc (0 : ℝ) 1) (l : Fin k) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (boxPoint k A ψ ε l) boxDomain :=
  h.contMDiffOn_planePoint.comp ((Cerf.contMDiff_prod_of_contDiff
    (Ψ := fun p : ℝ × ℂ => (p.1, ovalPoint k ε l p.2))
    (contDiff_fst.prodMk ((contDiff_ovalPoint ε l).comp contDiff_snd))).contMDiffOn)
    fun _ hp => ⟨mem_univ _, ovalPoint_mem_planeDomain hε l hp.2⟩

/-- The charts have bijective differentials. -/
theorem bijective_mfderiv_boxPoint (hε : ε ∈ Ioc (0 : ℝ) 1) (l : Fin k) {p : ℝ × ℂ}
    (hp : p ∈ boxDomain) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (boxPoint k A ψ ε l) p) := by
  have hΨ : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, ovalPoint k ε l p.2) :=
    contDiff_fst.prodMk ((contDiff_ovalPoint ε l).comp contDiff_snd)
  have hd := ovalPoint_mem_planeDomain hε l hp.2
  rw [show boxPoint k A ψ ε l =
      (fun p => ψ (planePoint A p)) ∘ fun p : ℝ × ℂ => (p.1, ovalPoint k ε l p.2) from rfl,
    mfderiv_comp p ((h.contMDiffOn_planePoint.contMDiffAt
      ((isOpen_univ.prod (isOpen_planeDomain k)).mem_nhds ⟨mem_univ _, hd⟩)).mdifferentiableAt
        (by simp))
      ((Cerf.contMDiff_prod_of_contDiff hΨ).mdifferentiable (by simp) _)]
  refine (h.bijective_mfderiv_planePoint hd).comp ?_
  have h' := Cerf.bijective_fderiv_normal (contDiff_ovalPoint ε l)
    (injective_fderiv_ovalPoint hε l) p
  rw [← Cerf.mfderiv_prod_eq_fderiv] at h'
  exact h'

/-- At phases less than a turn apart the charts do not overlap. -/
theorem boxPoint_injective (hε : ε ∈ Ioc (0 : ℝ) 1) {l l' : Fin k} {p p' : ℝ × ℂ}
    (hp : p ∈ boxDomain) (hp' : p' ∈ boxDomain) (hφ : |p.1| ≤ π / 2) (hφ' : |p'.1| ≤ π / 2)
    (e : boxPoint k A ψ ε l p = boxPoint k A ψ ε l' p') : l = l' ∧ p = p' := by
  obtain ⟨hw, z, hz⟩ := h.planePoint_injective (p := (p.1, ovalPoint k ε l p.2))
    (p' := (p'.1, ovalPoint k ε l' p'.2)) (ovalPoint_mem_planeDomain hε l hp.2)
    (ovalPoint_mem_planeDomain hε l' hp'.2) e
  obtain ⟨hl, hu⟩ := ovalPoint_injective hε hw
  refine ⟨hl, Prod.ext ?_ hu⟩
  obtain rfl : z = 0 := by
    simp only at hz
    have h1 := abs_le.1 hφ
    have h2 := abs_le.1 hφ'
    have hpi := Real.pi_pos
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have h3 : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      nlinarith
    · have h3 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
      nlinarith
  simpa using hz

end IsColumnLevel

end HandleCalculus.Calculus

end
