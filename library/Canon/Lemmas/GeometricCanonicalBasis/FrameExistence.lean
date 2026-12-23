import Canon.Lemmas.GeometricCanonicalBasis.AcyclicExistence
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.FrameReverse
import Canon.Lemmas.GeometricCanonicalBasis.FrameZero
import Canon.Lemmas.GeometricCanonicalBasis.LusztigInduction
import Canon.Lemmas.GeometricCanonicalBasis.Orientation
import Canon.Lemmas.GeometricCanonicalBasis.Sink.FrameStout

/-!
# Frames for all quivers

For every quiver without loops and every dimension vector there is a frame, and the members of all
frames are stout perverse sheaves. Both are known for some orientation of the quiver, and the
Fourier transformation takes frames to frames.

## Main results

* `exists_isFrame`: there are frames.
* `IsFrame.isStout`: their members are stout.
* `inductionLaws`: the laws of Lusztig's induction.
-/

universe u

open CategoryTheory QuantumGroup

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] [Finite Ω] {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ}
  [Fact ℓ.Prime] {C : CartanDatum I} {out inn : Ω → I} (hℓ : (ℓ : k) ≠ 0)
  (hloop : ∀ h, out h ≠ inn h)

include hℓ hloop

open Classical in
/-- **Frames exist.** -/
theorem exists_isFrame (hC : C = graphCartanDatum out inn hloop) (d : I → ℕ) :
    ∃ M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d), IsFrame C M := by
  let _ : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
  let S : Set Ω := {h | inn h < out h}
  obtain ⟨M, hM⟩ := exists_isFrame_of_lt (k := k) (C := C) hℓ (piecewise_ne S hloop)
    (hC.trans (graphCartanDatum_piecewise S hloop).symm) (fun h => by
      by_cases hS : h ∈ S
      · rwa [Set.piecewise_eq_of_mem _ _ _ hS, Set.piecewise_eq_of_mem _ _ _ hS]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hS, Set.piecewise_eq_of_notMem _ _ _ hS]
        exact lt_of_le_of_ne (not_lt.1 hS) (hloop h)) d
  obtain ⟨M', hM', -⟩ := exists_isFrame_piecewise hℓ (piecewise_ne S hloop) S hM
  have : ∃ M : CanonicalMember C d → AdicComplex ℓ (repSpace
      (S.piecewise (S.piecewise out inn) (S.piecewise inn out))
      (S.piecewise (S.piecewise inn out) (S.piecewise out inn)) k d), IsFrame C M := ⟨M', hM'⟩
  rwa [piecewise_piecewise_self, piecewise_piecewise_self] at this

open Classical in
/-- **The members of frames are stout perverse sheaves.** -/
theorem IsFrame.isStout (hC : C = graphCartanDatum out inn hloop) {d : I → ℕ}
    {M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)} (hM : IsFrame C M)
    (b : CanonicalMember C d) : (M b).IsStout := by
  induction d using WellFoundedLT.induction generalizing out inn with
  | ind d ih =>
    rcases eq_or_ne d 0 with rfl | hd
    · exact hM.isStout_of_zero b
    obtain ⟨i, hi⟩ := FurtherTheorems.CanonicalBasis.exists_theta_dvd (b := ⟨b.1, b.2.1⟩)
      (fun h => hd (funext fun i => DFunLike.congr_fun h i)) b.2.2
    -- turn all arrows round that leave `i`
    let S : Set Ω := {h | out h = i}
    obtain ⟨M', hM', h⟩ := exists_isFrame_piecewise hℓ hloop S hM
    have hC' := hC.trans (graphCartanDatum_piecewise S hloop).symm
    have hi' (h : Ω) : S.piecewise inn out h ≠ i := by
      by_cases hS : h ∈ S
      · rw [Set.piecewise_eq_of_mem _ _ _ hS]
        exact fun h' => hloop h (Eq.trans hS h'.symm)
      · rwa [Set.piecewise_eq_of_notMem _ _ _ hS]
    refine (h b).2 (hM'.isStout_of_sink hℓ hi' (fun d' hd' => ?_) hi)
    obtain ⟨M'', hM''⟩ := exists_isFrame (k := k) hℓ (piecewise_ne S hloop) hC' d'
    exact ⟨M'', hM'', ih d' hd' (piecewise_ne S hloop) hC' hM''⟩

/-- **The laws of Lusztig's induction.** -/
theorem inductionLaws : InductionLaws out inn k ℓ := by
  refine inductionLaws_of_isStout (out := out) (inn := inn) hℓ ?_ fun ν hν => ?_
  · intro S f _ _ L J _ hL
    first
      | exact hL.pullback_affineSpace hℓ f J
      | exact isStout_pullback_affineSpace hℓ f J hL
      | assumption
  have h (h : Ω ⊕ Ω) : Sum.map out out h ≠ Sum.map inn inn h := by
    cases h <;> simp [hloop]
  obtain ⟨M, hM⟩ := exists_isFrame (k := k) hℓ h rfl _
  obtain ⟨n, b, s, e, -⟩ := hM.exists_iso ν hν
  exact ⟨n, _, s, fun r => hM.isStout hℓ h rfl (b r), e⟩

end ComparisonTheorems.GeometricCanonicalBasis
