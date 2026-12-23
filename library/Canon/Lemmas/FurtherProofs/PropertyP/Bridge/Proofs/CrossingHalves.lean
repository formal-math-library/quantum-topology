/-
Crossings are resolved by halves of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LowRing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ReplacedSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingShell
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.ReplacedParts

/-!
# Crossings and halves of genus two

The covering of the ring without the smooth holes contains a half of genus two.  With two other
halves in its place one gets the ring in which the holes cross and that in which they are joined in
the other way.  The numbers of the unions of the halves show that smooth holes can be replaced by
crossing ones if the holes which are joined in the other way make all numbers zero.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.isReplaceable`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

open InstantonFloer.Closed (OrientedFrame)
open HoledCylinder

/-- A half in the low part of a piece is a part of the piece with its complex structure. -/
theorem Piece.IsLowPart.carriesField_comp {P₀ P Z : Piece (Fin 2 → ℤˣ) pairTwist} {h : P₀ → ℝ}
    {s : P → ℍ[ℝ]} {k : P₀ → P} (hk : Piece.IsLowPart h s k) {τ : Z → P₀} {t : Z → ℍ[ℝ]}
    (hτ : Piece.IsPart τ) (hτt : Piece.CarriesField τ t fun _ => unitI) (h7 : ∀ x, h (τ x) < 7) :
    Piece.CarriesField (k ∘ τ) t s := by
  obtain ⟨T, hT, hTt⟩ := hτt
  refine ⟨T, fun i x => ?_, fun x => (hk.field_eq (h7 x)).trans (hTt x)⟩
  rw [mfderiv_comp_apply x ((hk.isPart.contMDiff _).mdifferentiableAt (by simp))
    ((hτ.contMDiff x).mdifferentiableAt (by simp)), hT, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
    (congrArg (T.matrix x i j • ·) (hk.mfderiv_frame j (h7 x)))

/-- Holes can be replaced if the coverings can. -/
theorem HoledCylinder.isReplaceable_of_replaces {n : Counting} {C : HoledCylinder} {F : ℝ × C → ℂ}
    {K : Set (ℝ × C)} (h : ∀ (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region)
      {v : C → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v → (∀ y, v y * v y = -1) →
      Piece.Replaces n C.base (C.withHole F hF).base (fun x => v (C.base x).2)
        (fun x => v ((C.withHole F hF).base x).2) K) : C.IsReplaceable n F K := by
  intro hF v hv hv1 X j hj hX
  obtain ⟨X', j', Z, ι, c, hj', hjs', hX', hι, hc, hn⟩ :=
    h hF hv hv1 hj.isPart hj.carriesField hX
  exact ⟨X', j', Z, ι, c, ⟨hj', hjs'⟩, hX', ⟨hι.isCompact, hι.subset_image, hι.isPartOn,
    hι.apply_eq, hι.notMem_range⟩, hc, hn⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **Smooth holes are replaced by crossing ones.**  The half `R` lies in the covering of the ring
without the smooth holes, and the halves `R'` and `R''` give the two other rings. -/
theorem IsFramedNeck.isReplaceable (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    {M M' : TwistedHalf f.toFun A c}
    {R R' R'' : TwistedHalf (fun i y => -f.toFun i y) (fun y => -A y) c} (hM : 0 < M.card)
    (h₁ : ∃ n ≠ 0, M.HasNumber R' n) (h₂ : ∃ n ≠ 0, M.HasNumber R'' n)
    (h₃ : ∃ n ≠ 0, M'.HasNumber R n) (h₄ : ∃ n ≠ 0, M'.HasNumber R' n) (h₅ : M'.HasNumber R'' 0)
    (hR' : 0 < R'.card) (hR'' : 0 < R''.card) {m : ℕ} {τ : R.toPiece → smoothRing.piece m}
    (hR : R.IsRingHalf (smoothRing.base m) τ) (hF : IsRingRefill τ R' crossingRing)
    (hW : IsRingRefill τ R'' foldRing) {C : HoledCylinder} {κ : ℂ × ℂ → ℝ × C} {F G W : ℝ × C → ℂ}
    {sF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region}
    {sG : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ G C.region}
    {sW : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ W C.region}
    (hCF : (C.withHole F sF).IsRing κ crossingRing) (hCG : (C.withHole G sG).IsRing κ smoothRing)
    (hCW : (C.withHole W sW).IsRing κ foldRing)
    (hFG : (C.withHole F sF).IsEqualOff G (κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 2}))
    (hFW : (C.withHole F sF).IsEqualOff W (κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 2}))
    {r : ℂ × ℂ → ℂ} (hr : ContinuousOn r (ring 3 ∩ {q | smoothRing q ≠ 0}))
    (hrm : ∀ q ∈ ring 3, smoothRing q ≠ 0 →
      C.left (κ q).2 * G (κ q) = r q ^ 2 * (q.1 ^ m * smoothRing q))
    {K : Set (ℝ × C)} (hK : κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 4} ⊆ K)
    (hi : (C.withHole W sW).IsInvisible number K) : (C.withHole G sG).IsReplaceable number F K := by
  refine isReplaceable_of_replaces fun sF' {v} hv hv1 => ?_
  obtain ⟨ε, E, w, hE', hEF⟩ := hCG.exists_frame hv hv1
  have hE : C.IsRingFrame κ E w := ⟨hE'.1, hE'.2, hE'.3, hE'.4, hE'.5, hE'.6⟩
  have := hN.preconnectedSpace
  have : Nonempty N := ⟨up 0⟩
  obtain ⟨k₀, hk₀, hk₀κ, hk₀t⟩ := hCG.exists_isLowPart hE' hr hrm
  obtain ⟨s, hs, hsm⟩ := hCF.exists_root (.inl rfl) (.inr (.inl rfl)) hCG hFG hr hrm
  obtain ⟨t, ht, htm⟩ := hCW.exists_root (.inr (.inr rfl)) (.inr (.inl rfl)) hCG
    (hFG.of_isEqualOff hFW) hr hrm
  have h6 := hE.isRefilled hCF hFG hs hsm (isPreconnected_ringShell (.inl rfl) (by norm_num)) hk₀
    hk₀κ hF hK
  have h7 := hE.isRefilled hCW (hFG.of_isEqualOff hFW) ht htm
    (isPreconnected_ringShell (.inr (.inr rfl)) (by norm_num)) hk₀ hk₀κ hW hK
  -- the old half
  have h8 : range (k₀ ∘ τ) ⊆ k₀ '' {x | ringHeight (smoothRing.base m x) ≤ 4} :=
    range_subset_iff.2 fun x => ⟨τ x, hR.ringHeight_le x, rfl⟩
  have h9 : Piece.Replaces number _ _ _ _ K := hN.replaces hM h₁ h₂ h₃ h₄ h₅ hR.card_eq hR'
    hR''
    hR.exists_isUnitHomotopy (hk₀.carriesField_comp hR.isPart hR.carriesField fun x =>
      (hR.ringHeight_le x).trans_lt (by norm_num))
    ((hR.isCompact_closure.image hk₀.isPart.contMDiff.continuous).closure_of_subset
      (range_comp k₀ τ ▸ image_mono subset_closure))
    ((closure_minimal h8 (hk₀.isClosed (by norm_num))).trans
      ((hk₀t 4 (by norm_num)).trans_subset (preimage_mono hK)))
    (fun x y => IsLabelling.base_eq_iff.1) h6 h7 (by
      obtain ⟨-, e, he, -, heb, hec⟩ := hEF sW
      exact Piece.Hides.of_carriesUpToSign isInvariant_number (fun {X j} hj hjs hX =>
        hi hv hv1 ⟨hj, hjs⟩ hX) he heb hec)
  obtain ⟨⟨e, he, hes, heb, hec⟩, -⟩ := hEF sG
  obtain ⟨-, e', he', -, heb', hec'⟩ := hEF sF'
  exact fun {X j} => h9.of_carriesUpToSign isInvariant_number he hes heb hec he' heb' hec'

end FurtherProofs.PropertyP
