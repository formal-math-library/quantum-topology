/-
Discs in affine coordinates of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Reparametrise
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Conjugate

/-!
# Discs moved by symmetries

An affine map of the half plane and a scaling of the covectors carry a disc to a disc with the same
cylinders at its ends.

## Main results

* `KnotContact.IsDisc.comp_affine`, `KnotContact.IsDisc.scale`
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (fibreScaling fderivWithin_scaleFibre)

variable {k : ℕ} {x : Fin k → ℝ} {a b : ℝ} {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase}
  {u top : ℂ → Phase} {ends : Fin k → ℂ → Phase}

/-- **Discs in affine coordinates** of the half plane. -/
theorem IsDisc.comp_affine (hu : IsDisc L J x u top ends)
    (hJ : ∀ y : Phase, y.2 ≠ 0 → ∀ v, J y (J y v) = -v) (htop : ∃ κ, IsCylinderMap top κ)
    (hends : ∀ i, ∃ κ, IsCylinderMap (ends i) κ) (ha : 0 < a) (b : ℝ) :
    IsDisc L J (fun i => (x i - b) / a) (fun z => u (a * z + b)) top ends where
  strictMono i j hij := by
    have := hu.strictMono hij
    dsimp only
    gcongr
  contDiffOn := (isHalfPlaneMap_affine ha (eq_mul_div_add ha b x)).contDiffOn_comp hu.contDiffOn
  fibre_ne_zero z hz :=
    hu.fibre_ne_zero _ ((isHalfPlaneMap_affine ha (eq_mul_div_add ha b x)).mapsTo hz)
  holomorphic z hz := by
    have hz' := (isHalfPlaneMap_affine ha (eq_mul_div_add ha b x)).mapsTo hz
    rw [(isHalfPlaneMap_affine ha (eq_mul_div_add ha b x)).fderivWithin_comp hu.contDiffOn hz]
    exact apply_mul_add (hJ _ (hu.fibre_ne_zero _ hz')) (hu.holomorphic _ hz') _
  boundary s hs := by
    have h := hu.boundary (a * s + b) fun i hi => hs i (by rw [← hi]; field_simp; ring)
    exact_mod_cast h
  asymptotic_top := by
    obtain ⟨κ, hκ⟩ := htop
    simpa [endSign, flipStrip] using IsAsymptoticToCylinder.comp_endMap (e' := none)
      hu.asymptotic_top hκ hu.contDiffOn (isEndMap_affine ha (eq_mul_div_add ha b x) none)
  asymptotic i := by
    obtain ⟨κ, hκ⟩ := hends i
    simpa [endSign, flipStrip] using IsAsymptoticToCylinder.comp_endMap (e' := some i)
      (hu.asymptotic i) hκ hu.contDiffOn (isEndMap_affine ha (eq_mul_div_add ha b x) (some i))

/-- A scaling of the covectors keeps the cylinders at the ends. -/
theorem IsAsymptoticToCylinder.scaleFibre {U : ℂ → Phase} {y σ c : ℝ}
    (h : IsAsymptoticToCylinder u y σ U) (hc : 0 < c) :
    IsAsymptoticToCylinder (fun z => scaleFibre c (u z)) y σ U := by
  obtain ⟨r, hr, hd⟩ := h
  refine ⟨c * r, mul_pos hc hr, ?_⟩
  convert hd.equiv_comp ((ContinuousLinearEquiv.refl ℝ Space).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne'))) using 2 with w
  refine Prod.ext rfl ?_
  change ‖(U w).2‖⁻¹ • (c • (u (y + Complex.exp w)).2 - (c * r) • (U w).2) =
    c • ‖(U w).2‖⁻¹ • ((u (y + Complex.exp w)).2 - r • (U w).2)
  rw [mul_smul, ← smul_sub, smul_comm]

/-- **Scaled discs** are discs. -/
theorem IsDisc.scale (hu : IsDisc L J x u top ends) (hJ : IsCylindrical J)
    (hL : ∀ y ∈ L, ∀ c : ℝ, 0 < c → scaleFibre c y ∈ L) {c : ℝ} (hc : 0 < c) :
    IsDisc L J x (fun z => scaleFibre c (u z)) top ends where
  strictMono := hu.strictMono
  contDiffOn := hu.contDiffOn.fst.prodMk (hu.contDiffOn.snd.const_smul c)
  fibre_ne_zero z hz := smul_ne_zero hc.ne' (hu.fibre_ne_zero z hz)
  holomorphic z hz := by
    rw [fderivWithin_scaleFibre hc (uniqueDiffOn_upperHalf z hz.1)]
    have h := hJ.apply_scale (u z) c (hu.fibre_ne_zero z hz) hc
      (fderivWithin ℝ u upperHalf z Complex.I)
    refine (congrArg (_ + ·) h).trans ?_
    exact (map_add (fibreScaling c) _ _).symm.trans
      ((congrArg _ (hu.holomorphic z hz)).trans (map_zero _))
  boundary s hs := hL _ (hu.boundary s hs) c hc
  asymptotic_top := hu.asymptotic_top.scaleFibre hc
  asymptotic i := (hu.asymptotic i).scaleFibre hc

end KnotContact

end
