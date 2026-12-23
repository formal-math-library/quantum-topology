/-
Integrals through parametrised pieces over open sets.
-/
import Canon.InstantonFloer.Admissible.Operators
import Canon.Lemmas.InstantonFloer.Admissible.OrientedPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Pieces

/-!
# Signed integrals over open sets

On an open set of `ℝᵏ` the integral of a top form through oriented pieces is the Lebesgue integral
of its density, whatever the pieces.

## Main result

* `InstantonFloer.Admissible.isSignedIntegral_iff`
-/

open Set MeasureTheory
open FurtherProofs.InstantonKnot (IsPieces)

noncomputable section

namespace InstantonFloer.Admissible

variable {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))}

/-- An open set followed by empty sets. -/
private def firstOf (U : Set (EuclideanSpace ℝ (Fin k))) (n : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {p ∈ U | n = 0}

private theorem isOpen_firstOf (hU : IsOpen U) (n : ℕ) : IsOpen (firstOf U n) := by
  by_cases hn : n = 0
  · simpa [firstOf, hn] using hU
  · simp [firstOf, hn]

private theorem isPieces_firstOf (hU : IsOpen U) : IsPieces U (firstOf U) (firstOf U) fun _ => id :=
  ⟨isOpen_firstOf hU, fun _ => le_rfl, fun n => (isOpen_firstOf hU n).measurableSet,
    fun _ => injOn_id _, fun _ _ hs => hs.1,
    fun B hB => ⟨(0, B), ⟨⟨hB, rfl⟩, rfl⟩, fun _ hp => Prod.ext hp.1.2 hp.2⟩⟩

private theorem hasSum_firstOf (f : EuclideanSpace ℝ (Fin k) → ℝ) :
    HasSum (fun n => ∫ s in firstOf U n, f s) (∫ s in U, f s) := by
  have h := hasSum_single (f := fun n => ∫ s in firstOf U n, f s) 0 fun n hn => by
    simp [firstOf, hn]
  simpa [firstOf] using h

/-- The determinant of the partial derivatives. -/
private theorem det_eq {L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {v : Fin k → EuclideanSpace ℝ (Fin k)} (hv : ∀ j, v j = L (EuclideanSpace.single j 1)) :
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det v = L.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis,
    Module.Basis.det_apply]
  congr 1
  ext i j
  simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, hv]

/-- **The integral over an open set** through oriented pieces is the Lebesgue integral. -/
theorem isSignedIntegral_iff (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin k) → ℝ} {r : ℝ} :
    IsSignedIntegral U (IsOrientedPiece U)
      (fun p v => f p * (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det v) r ↔
        IntegrableOn f U ∧ r = ∫ p in U, f p := by
  constructor
  · rintro ⟨V, K, φ, v, σ, h1, h2, h3, h4, rfl⟩
    have hp : IsPieces U V K φ :=
      ⟨fun n => (h1 n).1.1, fun n => (h1 n).2.1, fun n => (h1 n).2.2, fun n => (h1 n).1.2.1,
        fun n => (h1 n).1.2.2.1, h2⟩
    let q (i : Fin k) : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hd {m : ℕ} {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V m) (i : Fin k) :
        fderiv ℝ (fun s => q i (φ m s)) s = (q i).comp (fderiv ℝ (φ m) s) :=
      ((q i).hasFDerivAt.comp s (((h1 m).1.2.2.2.1.contDiffAt
        ((h1 m).1.1.mem_nhds hs)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have hdet {m : ℕ} {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V m) :=
      det_eq ((h1 m).1.2.2.2.2 s hs).1
    have h0 (n : ℕ) (s) (hs : s ∈ V n) (c : EuclideanSpace ℝ (Fin k))
        (hc : ∀ i, fderiv ℝ (fun s => q i (φ n s)) s c = 0) : c = 0 := by
      have h5 : fderiv ℝ (φ n) s c = 0 := PiLp.ext fun i => by
        have h6 := hc i
        rwa [hd hs i] at h6
      have h6 := ((h1 n).1.2.2.2.2 s hs).2.1
      rw [hdet hs] at h6
      exact LinearMap.ker_eq_bot.1 (by_contra fun h7 =>
        h6 (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h7)) (h5.trans (map_zero _).symm)
    have h (n m : ℕ) (s) (_ : s ∈ firstOf U n) (s') (hs' : s' ∈ K m) (e : s = φ m s')
        (L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
        (hL : ∀ i, fderiv ℝ (fun s => q i (id s)) s = (fderiv ℝ (fun s => q i (φ m s)) s').comp L) :
        f s = |L.det| * (σ m s' * (f (φ m s') *
          (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det (v m s'))) := by
      have hs := (h1 m).2.1 hs'
      have h5 : (fderiv ℝ (φ m) s').comp L = ContinuousLinearMap.id ℝ _ :=
        ContinuousLinearMap.ext fun c => PiLp.ext fun i => by
          have h6 := congrArg (· c) (hL i)
          rw [hd hs i] at h6
          exact h6.symm.trans (congrArg (· c) (q i).fderiv)
      have h6 : |(fderiv ℝ (φ m) s').det| * |L.det| = 1 := by
        rw [← abs_mul, ← abs_one]
        refine congrArg _ ?_
        have := congrArg ContinuousLinearMap.det h5
        simpa [ContinuousLinearMap.det, LinearMap.det_comp] using this
      rw [((h1 m).1.2.2.2.2 s' hs).2.2, hdet hs, ← e]
      rw [← sign_mul_self] at h6
      push_cast
      linear_combination -f s * h6
    obtain ⟨hf, -, h⟩ := (isPieces_firstOf hU).tsum_integral_eq hp
      (e := fun (i : Fin k) p => q i p) (fun x _ y _ h => PiLp.ext h)
      (fun n i => (q i).contDiff.contDiffOn)
      (fun n i => (q i).contDiff.comp_contDiffOn (h1 n).1.2.2.2.1) h0 (g := fun _ => f) h h3 h4
    exact ⟨by simpa [firstOf] using hf 0, (h.symm.trans (hasSum_firstOf f).tsum_eq)⟩
  · rintro ⟨hf, rfl⟩
    have h (s : EuclideanSpace ℝ (Fin k)) : ((1 : ℤ) : ℝ) * (f (id s) *
        (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det fun j => EuclideanSpace.single j 1) =
          f s := by
      rw [det_single]
      simp
    refine ⟨firstOf U, firstOf U, fun _ => id, fun _ _ j => EuclideanSpace.single j 1, fun _ _ => 1,
      fun n => ⟨isOrientedPiece_id (isOpen_firstOf hU n) fun s hs => hs.1, le_rfl,
        (isOpen_firstOf hU n).measurableSet⟩, (isPieces_firstOf hU).existsUnique, fun n => ?_, ?_,
      ?_⟩
    · simp only [h]
      exact hf.mono_set fun s hs => hs.1
    · simp only [h]
      exact (hasSum_firstOf _).summable
    · simp only [h]
      exact (hasSum_firstOf _).tsum_eq.symm

end InstantonFloer.Admissible
