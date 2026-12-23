/-
The volume forms of the fibres near the poles.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Volume
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleFibre

/-!
# Volume forms near the poles

The coordinates near the poles with a given determinant have complex volume forms, too, and in these
coordinates the volume form of the fibre is such a form divided by the function `f`.

## Main definitions

* `SymplecticKhovanov.levelVolume F`: the volume forms of the levels of the map `F`.

## Main results

* `SymplecticKhovanov.isVolumeFormOn_poleSet`: the volume forms near the poles.
* `SymplecticKhovanov.fibreVolume_poleMap`: the volume forms of the fibre.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Module Polynomial
open FurtherProofs.SeidelSmith SeidelSmith
open scoped ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ} {F : Slice n → Fin (2 * n - 1) → ℂ} {z : Slice n}

open Classical in
/-- The volume forms of the levels of the map `F`: the determinant of vectors together with
preimages of the standard basis under the derivative. -/
def levelVolume (F : Slice n → Fin (2 * n - 1) → ℂ) (z : Slice n) :
    Slice n [⋀^Fin (2 * n)]→ₗ[ℂ] ℂ :=
  if h : Surjective (fderiv ℂ F z) then
    fixLast (finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n)).det
      fun k => (h (Pi.single k 1)).choose
  else 0

/-- On tangent vectors any preimages will do. -/
theorem levelVolume_apply {w : Fin (2 * n - 1) → Slice n}
    (hw : ∀ k, fderiv ℂ F z (w k) = Pi.single k 1) {v : Fin (2 * n) → Slice n}
    (hv : ∀ i, fderiv ℂ F z (v i) = 0) : levelVolume F z v =
      (finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n)).det (Fin.append v w) := by
  have h : Surjective (fderiv ℂ F z) := fun c => by
    refine ⟨∑ k, c k • w k, ?_⟩
    simp only [map_sum, map_smul, hw]
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [levelVolume, dif_pos h]
  exact det_append_eq _ (A := (fderiv ℂ F z).toLinearMap) hv
    (fun k => (h (Pi.single k 1)).choose_spec) hw

/-- **The volume forms of a regular level.** -/
theorem isVolumeFormOn_levelVolume {Y : Set (Slice n)} (h : IsRegularFibre F Y)
    (hF : ContDiff ℂ 1 F) : IsVolumeFormOn Y (levelVolume F) := by
  classical
  have hch : ∀ {y}, Surjective (fderiv ℂ F y) → ∃ w : Fin (2 * n - 1) → Slice n,
      ∀ k, fderiv ℂ F y (w k) = Pi.single k 1 := fun h =>
    ⟨fun k => (h (Pi.single k 1)).choose, fun k => (h (Pi.single k 1)).choose_spec⟩
  refine ⟨?_, fun y hy => ?_⟩
  · let w : Slice n → Fin (2 * n - 1) → Slice n := fun y =>
      if h : Surjective (fderiv ℂ F y) then (hch h).choose else 0
    have hw : ∀ y ∈ Y, ∀ k, fderiv ℂ F y (w y k) = Pi.single k 1 := fun y hy k => by
      simp only [w, h.surjective y hy, dite_true]
      exact (hch (h.surjective y hy)).choose_spec k
    refine ((continuousOn_det_append (finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n))
      (hF.continuous_fderiv (by simp)) w).mono fun z hz => ?_).congr fun z hz => ?_
    · exact ⟨hw _ hz.1, fun i => (h.mem_tangent_iff hz.1).1 (hz.2 i)⟩
    · exact levelVolume_apply (hw _ hz.1) fun i => (h.mem_tangent_iff hz.1).1 (hz.2 i)
  · obtain ⟨w, hw⟩ := hch (h.surjective y hy)
    obtain ⟨v, hv, h0⟩ := exists_det_append_ne_zero
      (finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n)) (A := (fderiv ℂ F y).toLinearMap) hw (by
        have h1 := (fderiv ℂ F y).toLinearMap.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.2 (h.surjective y hy), finrank_top, finrank_slice,
          finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
        omega)
    exact ⟨v, fun i => (h.mem_tangent_iff hy).2 (hv i), by rwa [levelVolume_apply hw hv]⟩

theorem isRegularFibre_poleSet (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hμ : Injective μ) :
    IsRegularFibre (poleEquation n (fibrePolynomial μ)) (poleSet n (fibrePolynomial μ)) :=
  have h := regularZeros_poleSet hn hμ
  ⟨(h.contDiff.restrict_scalars ℝ).of_le (by exact_mod_cast le_top),
    h.contDiff.differentiable (by simp), h.surjective_fderiv, h.mem_iff⟩

/-- **The volume forms near the poles.** -/
theorem isVolumeFormOn_poleSet (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hμ : Injective μ) :
    IsVolumeFormOn (poleSet n (fibrePolynomial μ))
      (levelVolume (poleEquation n (fibrePolynomial μ))) :=
  isVolumeFormOn_levelVolume (isRegularFibre_poleSet hn hμ)
    ((contDiff_poleEquation n _).of_le (by exact_mod_cast le_top))

/-- **The volume form of the fibre** in the coordinates near the poles. -/
theorem fibreVolume_poleMap (hn : n ≠ 0) {p : ℂ[X]} (hz : poleFunction n z ≠ 0)
    (hs : Surjective (fderiv ℂ (poleEquation n p) z)) {v : Fin (2 * n) → Slice n}
    (hv : ∀ i, fderiv ℂ (poleEquation n p) z (v i) = 0) :
    fibreVolume n (poleMap z) (fun i => fderiv ℂ poleMap z (v i)) =
      (poleFunction n z)⁻¹ * levelVolume (poleEquation n p) z v := by
  have hcomp : (fderiv ℂ (adjointQuotient n) (poleMap z)).comp (fderiv ℂ poleMap z) =
      fderiv ℂ (poleEquation n p) z := by
    have h1 : adjointQuotient n ∘ poleMap =ᶠ[𝓝 z]
        fun y => poleEquation n p y + fun k : Fin (2 * n - 1) => p.coeff k := by
      have hc : Continuous (poleFunction n) :=
        (LinearMap.toContinuousLinearMap (poleFunction n)).continuous
      filter_upwards [(isOpen_ne_fun hc continuous_const).mem_nhds hz] with y hy
      funext k
      change (sliceMatrix (poleMap y)).charpoly.coeff k = _
      rw [charpoly_sliceMatrix, blockPolynomial_poleMap hn, det_poleProduct hy]
      simp [poleEquation]
    rw [← fderiv_comp z (((contDiff_adjointQuotient n).differentiable (by simp)) _)
      ((contDiffAt_poleMap hn hz).differentiableAt (by simp)), h1.fderiv_eq, fderiv_add_const]
  have happ : ∀ v, fderiv ℂ (adjointQuotient n) (poleMap z) (fderiv ℂ poleMap z v) =
      fderiv ℂ (poleEquation n p) z v := fun v => DFunLike.congr_fun hcomp v
  choose w hw using fun k => hs (Pi.single k 1)
  have h2 : fibreVolume n = levelVolume (adjointQuotient n) := rfl
  have h3 := (finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n)).det_comp
    (fderiv ℂ poleMap z).toLinearMap (Fin.append v w)
  rw [h2, levelVolume_apply (fun k => (happ (w k)).trans (hw k)) fun i => (happ (v i)).trans (hv i),
    levelVolume_apply hw hv, ← det_fderiv_poleMap hn hz, ContinuousLinearMap.det, ← h3]
  refine congrArg _ (funext fun i => Fin.addCases (fun i => ?_) (fun k => ?_) i)
  · simp
  · simp

end SymplecticKhovanov
