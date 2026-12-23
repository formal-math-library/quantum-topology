/-
Gauge transformations up to a sign on the union of two halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SignedField

/-!
# Signed fields on a union

Gauge transformations up to a sign on two halves which agree in the middle of the neck, up to a
sign, are a gauge transformation up to a sign on the union.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isSignedField`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}

/-- Signed fields which agree on the neck, off its ends of the length `r`, up to a sign, are
glued. -/
theorem TwistedHalf.IsUnion.exists_isSignedField (h : L.IsUnion R X i k T) {r : ℝ} (hr : 0 ≤ r)
    (hrT : r < T) {w : L.toPiece → ℍ[ℝ]} (hw : IsSignedField (𝓡 4) pairTwist univ w)
    {w' : R.toPiece → ℍ[ℝ]} (hw' : IsSignedField (𝓡 4) pairTwist univ w')
    (heq : ∀ t y, r < t → t < 2 * T - r → w (L.neck (t, y)) = w' (R.neck (2 * T - t, y)) ∨
      w (L.neck (t, y)) = -w' (R.neck (2 * T - t, y))) :
    ∃ W : X → ℍ[ℝ], IsSignedField (𝓡 4) pairTwist univ W ∧
      (∀ x, L.neckTime x < 2 * T - r → W (i x) = w x ∨ W (i x) = -w x) ∧
      ∀ y, R.neckTime y < 2 * T - r → W (k y) = w' y ∨ W (k y) = -w' y := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  classical
  let W : X → ℍ[ℝ] := fun y => if σ y < T - r then w (i.symm y) else w' (k.symm y)
  have hW {y} (hy : σ y < T - r) : W y = w (i.symm y) := if_pos hy
  have hi {y} (hy : σ y < T - r) : y ∈ i.target :=
    hσ.left.target_eq.superset (hy.trans_le (by linarith) : σ y < T)
  have hk {y} (hy : -σ y < T - r) : y ∈ k.target :=
    hσ.right.target_eq.superset (hy.trans_le (by linarith) : -σ y < T)
  have hW' {y} (hy : -σ y < T - r) : W y = w' (k.symm y) ∨ W y = -w' (k.symm y) := by
    by_cases h0 : σ y < T - r
    · have h1 := hi h0
      have h2 : L.neckTime (i.symm y) < 2 * T := hσ.left.source_eq.subset (i.map_target h1)
      have h3 := hσ.left.apply_eq _ h2
      rw [i.right_inv h1] at h3
      have h4 : 0 < L.neckTime (i.symm y) := by linarith
      have h5 : L.neck (L.neckTime (i.symm y), (L.neck.symm (i.symm y)).2) = i.symm y := by
        rw [← L.isProductEnd.isProductPart.symm_fst h4]
        exact L.neck.right_inv (L.isProductEnd.target_eq.superset h4)
      have h6 : k (R.neck (2 * T - L.neckTime (i.symm y), (L.neck.symm (i.symm y)).2)) = y := by
        rw [← h.apply_neck _ _ h4 h2, h5, i.right_inv h1]
      have h7 : k.symm y = R.neck (2 * T - L.neckTime (i.symm y), (L.neck.symm (i.symm y)).2) := by
        conv_lhs => rw [← h6]
        refine k.left_inv (hσ.right.source_eq.superset ?_)
        show R.neckTime _ < 2 * T
        rw [R.isProductEnd.height (_, _) (by linarith : 0 < 2 * T - L.neckTime (i.symm y))]
        linarith
      have h8 := heq (L.neckTime (i.symm y)) (L.neck.symm (i.symm y)).2 (by linarith) (by linarith)
      rwa [h5, ← h7, ← hW h0] at h8
    · exact Or.inl (if_neg h0)
  have h1 (y) (hy : ¬σ y < T - r) : -σ y < T - r := by linarith
  have hL {x} (hx : L.neckTime x < 2 * T - r) : x ∈ i.source ∧ σ (i x) < T - r := by
    have h2 : L.neckTime x < 2 * T := by linarith
    exact ⟨hσ.left.source_eq.superset h2, by rw [hσ.left.apply_eq _ h2]; linarith⟩
  have hR {x} (hx : R.neckTime x < 2 * T - r) : x ∈ k.source ∧ -σ (k x) < T - r := by
    have h2 : R.neckTime x < 2 * T := by linarith
    exact ⟨hσ.right.source_eq.superset h2, by rw [hσ.right.apply_eq _ h2]; linarith⟩
  refine ⟨W, ⟨fun y => ?_, fun g y => ?_, fun y _ => ?_⟩, fun x hx => Or.inl ?_, fun y hy => ?_⟩
  · by_cases hy : σ y < T - r
    · rw [hW hy, hw.norm_eq_one]
    · rcases hW' (h1 y hy) with h2 | h2 <;> simp [h2, hw'.norm_eq_one]
  · have h2 : σ (g • y) = σ y := hσ.time.smul g y
    by_cases hy : σ y < T - r
    · rw [hW hy, hW (h2.trans_lt hy), hσ.left.symm_smul hσ.time_left g (by linarith)]
      exact hw.smul g _
    · rw [show W y = _ from if_neg hy, show W (g • y) = _ from if_neg (h2 ▸ hy),
        hσ.right.symm_smul hσ.time_right g (by linarith)]
      exact hw'.smul g _
  · have hc := hσ.time.contMDiff.continuous
    by_cases hy : σ y < T - r
    · obtain ⟨u, hu, hu'⟩ := hw.exists_contMDiffAt (i.symm y) trivial
      refine ⟨u ∘ i.symm, hu.comp y (hσ.left.identification.contMDiffOn_symm.contMDiffAt
        (i.open_target.mem_nhds (hi hy))), ?_⟩
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hy,
        (i.continuousAt_symm (hi hy)).eventually hu'] with z hz hz'
      rwa [hW hz]
    · obtain ⟨u, hu, hu'⟩ := hw'.exists_contMDiffAt (k.symm y) trivial
      refine ⟨u ∘ k.symm, hu.comp y (hσ.right.identification.contMDiffOn_symm.contMDiffAt
        (k.open_target.mem_nhds (hk (h1 y hy)))), ?_⟩
      filter_upwards [hc.neg.continuousAt.eventually_lt continuousAt_const (h1 y hy),
        (k.continuousAt_symm (hk (h1 y hy))).eventually hu'] with z hz hz'
      rcases hW' hz with h3 | h3 <;> rcases hz' with h4 | h4 <;> simp [h3, h4]
  · rw [hW (hL hx).2, i.left_inv (hL hx).1]
  · simpa only [k.left_inv (hR hy).1] using hW' (hR hy).2

end FurtherProofs.PropertyP
