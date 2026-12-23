/-
Necks with any left label are closed up like those with the left label one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.DoubleNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.ClosedNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckGrowth
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusInsertion
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusTrade
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TurnedCopies

/-!
# Closed necks with any left label

If the left label of a neck is moved to the frame of the surface, then the neck is the same, but the
copies of the surface are turned in the normal plane.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.hasClosure_of_hasOddFibre`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The neck with the left label one**: the left label is moved to the frame. -/
theorem SurfaceNeck.exists_isTurned_left (K : SurfaceNeck) : ∃ (K' : SurfaceNeck) (i : K' → K),
    K'.complexity = K.complexity ∧ (∀ s, K'.left s = 1) ∧ K.IsTurned K' K.left i ∧
      (HasOddFibre K.left K.right → HasOddFibre (fun s => K.left (i s)) K'.right) := by
  refine ⟨{ K with
    tangent := turnedTangent K.normal K.tangent K.left
    isStableFrame := K.isStableFrame.turned K.contMDiff_left K.norm_left
    left := fun _ => 1
    contMDiff_left := contMDiff_const
    norm_left := fun _ => norm_one }, id, rfl, fun _ => rfl, ⟨K.contMDiff_left, K.norm_left,
      (Diffeomorph.refl (𝓡 2) K ∞).isLocalDiffeomorph, Function.bijective_id,
      ⟨fun _ => 1, continuousOn_const, by simp⟩,
      ⟨fun _ => 1, continuousOn_const, fun s _ => ⟨one_ne_zero, ?_⟩⟩, fun _ _ => rfl,
      fun j s => ?_⟩, fun h => h⟩
  · have h := Complex.mul_conj' (K.left s)
    rw [K.norm_left, Complex.ofReal_one, one_pow] at h
    simpa using h.symm
  · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      L (turnedTangent K.normal K.tangent K.left j s)) mfderiv_id).trans
        (turnedTangent_eq_sum K.isStableFrame (ψ := K.left) j s (K.norm_left s))

/-- **Necks with any left label** are closed up like those with the left label `1`. -/
theorem SurfaceNeck.hasClosure_of_hasOddFibre {K : SurfaceNeck} (h : HasOddFibre K.left K.right)
    (hK : K.complexity = 2)
    (h8 : ∀ K' : SurfaceNeck, K'.complexity = 2 → (∀ s, K'.left s = 1) → K'.HasClosure 8)
    {B : BandedSurface} {q : ℚ} (hB : B.neck.HasRate number q) (hq : q ≠ 0) : K.HasClosure 16 := by
  obtain ⟨K', i, hK', hK1, hi, h1⟩ := K.exists_isTurned_left
  obtain ⟨X, k, hk, hX, hkc, hn⟩ := h8 K' (hK'.trans hK) hK1
  obtain ⟨m, hm, hms, hmf, hmp⟩ := hi.exists_isPart
  have h2 : K.IsIn X (k ∘ m) := ⟨hk.isPart.comp hm, hk.carriesField.comp hmf hk.isPart hm⟩
  have h3 (x : K.piece) : ‖K'.plane (m x)‖ = ‖K.plane x‖ := by
    rw [(hmp x).1, norm_mul, K.norm_left, one_mul]
  have h4 : K.outside h2.isPart = K'.outside hk.isPart := by
    refine TopologicalSpace.Opens.ext (congrArg compl ?_)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨m x, (h3 x).trans hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x, rfl⟩ := hms x
      exact ⟨x, (h3 x).symm.trans hx, rfl⟩
  have h5 := SurfaceNeck.number_places_of_turn isInvariant_number vanishesOnTori_number
    (K.contMDiff_left.comp hi.isLocalDiffeomorph.contMDiff) (fun s => K.norm_left _) (h1 h) hm hms
    (fun x => (hmp x).1.trans (congrArg (fun s => K.left s * K.plane x) (hmp x).2.symm)) hX
    hk.isPart (l := []) .nil (by simp) 8
  have h6 := hasTrades_number.apply_places_add_nine isInvariant_number vanishesOnTori_number hB hq
    hK h2.isPart K.isStableFrame.contMDiff_normalField K.isStableFrame.normal_mul_self
    h2.carriesField hX (l := []) .nil (by simp) 7
  rw [List.append_nil, List.append_nil] at h5 h6
  refine ⟨X, k ∘ m, h2, hX, ?_, ?_⟩
  · have h7 : K.cut h2.isPart = K'.cut hk.isPart := by simp only [SurfaceNeck.cut, h4]
    exact h7 ▸ hkc
  · have h7 := h6.trans_ne (mul_ne_zero (pow_ne_zero 2 (Rat.cast_ne_zero.2 hq))
      (Int.cast_ne_zero.2 (h5.trans_ne hn)))
    exact_mod_cast h7

end FurtherProofs.PropertyP
