/-
The number of solutions with insertions on a twisted space with a long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Analysis
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluedForm
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfAnalysis
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfData
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Insertions
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularToward

/-!
# The number of solutions on long necks

Regular solutions with insertions on the halves of a twisted space with a long neck, which have the
same limit on the neck, are glued to approximate solutions.  If every solution is near one of them,
and no two of them are near each other, then the number of solutions is the sum of their signs.

## Main definitions

* `FurtherProofs.PropertyP.gluedPoints i k e' e'' p p'`: points near given ones on both halves.
* `FurtherProofs.PropertyP.TwistedHalf.IsDataUnion`: the perturbation and the insertions on a
  union are those of the halves.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsCountData.exists_forall_isApproximateInsertion`: the
  approximate solutions.
* `FurtherProofs.PropertyP.TwistedHalf.IsDataUnion.exists_forall_gluedForm`: glued connections.
* `FurtherProofs.PropertyP.TwistedHalf.IsDataUnion.insertionCount_eq_sum`: the number.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The points near `p` on the left half and near `p'` on the right half. -/
def gluedPoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M L R : Type*} [TopologicalSpace M]
    [TopologicalSpace L] [ChartedSpace H L] [TopologicalSpace R] [ChartedSpace H R]
    (i : OpenPartialHomeomorph L M) (k : OpenPartialHomeomorph R M)
    (e' : Fin 4 → (x : L) → TangentSpace I x) (e'' : Fin 4 → (x : R) → TangentSpace I x)
    {ι₁ ι₂ : Type*} (p : ι₁ → L) (p' : ι₂ → R) (v : ι₁ ⊕ ι₂ → ℍ[ℝ]) : ι₁ ⊕ ι₂ → M :=
  Sum.elim (fun n => i (frameShift e' (p n) (v (.inl n)))) fun n =>
    k (frameShift e'' (p' n) (v (.inr n)))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {κ : Type}

/-- On the union `X` of the halves `L` and `R` along a neck of length `2 T`, the perturbation `P`
and the insertions `C` are those of the halves. -/
structure TwistedHalf.IsDataUnion (L : TwistedHalf f A c) (R : TwistedHalf f' A' c)
    [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
    [BorelSpace R.toPiece] {ι₁ ι₂ : Type*} (X : TwistedSpace)
    (i : OpenPartialHomeomorph L.toPiece X) (k : OpenPartialHomeomorph R.toPiece X) (σ : X → ℝ)
    (T : ℝ) (P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist)
    (P : Perturbation (I := 𝓡 4) X.frame pairTwist)
    (C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι₁ κ ℂ)
    (C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι₂ κ ℂ)
    (C : Insertions X.frame (Fin 2 → ℤˣ) (ι₁ ⊕ ι₂) κ ℂ) : Prop where
  isLongNeck : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame X.frame i k L.neckTime
    R.neckTime σ T
  apply_neck (t : ℝ) (y : N) : 0 < t → t < 2 * T → i (L.neck (t, y)) = k (R.neck (2 * T - t, y))
  isCarriedBy_left : P₁.IsCarriedBy P (fun x => max 0 (L.neckTime x)) i
  isCarriedBy_right : P₂.IsCarriedBy P (fun x => max 0 (R.neckTime x)) k
  isLocalOver : P.IsLocalOver fun y => max (-T) (min T (σ y))
  bound_eq : P.majorant.bound = P₁.majorant.bound + P₂.majorant.bound
  isImage_left : C₁.IsImage i .inl C
  isImage_right : C₂.IsImage k .inr C
  isAdmissible : C.IsAdmissible P
  hasCompactDomain : P.HasCompactDomain

variable {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ}
  {T : ℝ} {P : Perturbation (I := 𝓡 4) X.frame pairTwist}

/-- Functions which are the same on both halves far out, agree in the neck of the union. -/
theorem TwistedHalf.IsDataUnion.symm_eq_symm {ι₁ ι₂ : Type*}
    {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι₁ κ ℂ}
    {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι₂ κ ℂ}
    {C : Insertions X.frame (Fin 2 → ℤˣ) (ι₁ ⊕ ι₂) κ ℂ}
    (h : L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C) {x : L.toPiece → ℍ[ℝ]} {y : R.toPiece → ℍ[ℝ]}
    (hxy : ∀ t t' z, 1 ≤ t → 1 ≤ t' → x (L.neck (t, z)) = y (R.neck (t', z))) {z : X}
    (hz : |σ z| + 1 ≤ T) : x (i.symm z) = y (k.symm z) := by
  have h1 := h.isLongNeck
  have h2 : |σ z| < T := by linarith
  obtain ⟨h3, h4⟩ := h1.times_eq h2
  have h5 : z ∈ i.target := h1.left.target_eq.superset (abs_lt.1 h2).2
  have h6 : z ∈ k.target := h1.right.target_eq.superset (neg_lt.1 (abs_lt.1 h2).1)
  obtain ⟨-, -, -, v, hv, hv'⟩ := h1.exists_eq_of_apply_eq L.isProductEnd.isNeckEnd
    R.isProductEnd.isNeckEnd h.apply_neck (i.map_target h5) (k.map_target h6)
    ((i.right_inv h5).trans (k.right_inv h6).symm)
  rw [← hv, ← hv', h3, h4]
  exact hxy _ _ v (by linarith [neg_abs_le (σ z)]) (by linarith [le_abs_self (σ z)])

/-- Far out a connection which is a solution on a half has no self-dual curvature. -/
private theorem selfDualCurvature_eq_zero {V : Set N} {W : Set L.toPiece}
    (hW : L.IsFreeHalf V P₁ W)
    (hi : IsNeckHalf (Fin 2 → ℤˣ) L.toPiece.frame X.frame i L.neckTime σ T) {r : ℝ} (hr : 0 < r)
    (hrT : r ≤ 2 * T) {B : Fin 4 → X → ℍ[ℝ]} (hB : IsConnection (𝓡 4) pairTwist B)
    {a : Fin 4 → L.toPiece → ℍ[ℝ]} (ha : IsSolution L.toPiece.isLocalFrameOn P₁ a)
    (hBa : ∀ z, L.neckTime z ≤ r → ∀ m, B m (i z) = a m z) {t : ℝ} (ht : {x | t < L.time x} ⊆ W)
    {w : L.toPiece} (hw : max 0 t < L.time w) (m : Fin 3) :
    selfDualCurvature X.isLocalFrameOn B m (i w) = 0 := by
  have h1 : L.neckTime w < r := by
    rw [L.neckTime_eq_of_time w ((le_max_left _ _).trans_lt hw)]
    linarith
  have h2 := ha.selfDualCurvature_add m w
  rw [P₁.eq_zero m fun h3 => disjoint_left.1 hW.disjoint (ht ((le_max_right _ _).trans_lt hw)) h3,
    add_zero] at h2
  rw [← h2]
  exact (selfDualCurvature_eq_of_identification hi.identification
    (isOpen_lt L.continuous_neckTime continuous_const) (fun y (hy : L.neckTime y < r) =>
      hi.source_eq.superset (hy.trans_le hrT)) (fun l => (hB l).1)
    (fun y hy => hBa y (le_of_lt hy)) h1 m).symm

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [Fintype κ] {hf : IsLocalFrameOn J E' ∞ f univ}
  {hf' : IsLocalFrameOn J E' ∞ f' univ} {S : SliceTerm hf pairTwist} {S' : SliceTerm hf' pairTwist}
  {V V' : Set N} {n : List (Place L.toPiece)} {n' : List (Place R.toPiece)}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin n.length) κ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin n'.length) κ ℂ}
  {C : Insertions X.frame (Fin 2 → ℤˣ) (Fin n.length ⊕ Fin n'.length) κ ℂ} {α : Type*}
  {x a : α → Fin 4 → L.toPiece → ℍ[ℝ]} {p : α → Fin n.length → L.toPiece}
  {y b : α → Fin 4 → R.toPiece → ℍ[ℝ]} {p' : α → Fin n'.length → R.toPiece}

/-- **Approximate solutions on a half.** -/
theorem TwistedHalf.IsCountData.exists_isApproximateInsertion [Finite α]
    (h : L.IsCountData S V n P₁ C₁)
    (ha : ∀ j, IsRegularToward L.toPiece.isLocalFrameOn P₁ C₁ L.neckTime (x j) (a j) (p j)) :
    ∃ (K c δ : ℝ≥0) (l : α → TwistedJets (twistForm pairTwist) imaginaryForms
        L.toPiece.isLocalFrameOn →L[ℝ] Fin n.length → ℍ[ℝ] × ℂ),
      0 < δ ∧ P₁.majorant.bound ≤ K ∧ ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ r in atTop, ∀ j,
        IsApproximateInsertion L.toPiece.isLocalFrameOn P₁ C₁ (truncate L.neckTime r (x j) (a j))
          (fun v i => frameShift L.toPiece.frame (p j i) (v i)) (l j) K c ε δ := by
  obtain ⟨S, hS⟩ := L.exists_isSobolevPiece_univ
  obtain ⟨r, hr⟩ := h.exists_region_subset
  exact exists_isApproximateInsertion_of_isRegularToward L.toPiece.isTwist L.isNeckTimeFunction
    L.isExhaustion L.exists_structureFunction_le hS h.isEndTerm.isLocalOver h.isAdmissible
    (fun a k => h.runsIn a k) hr ha

/-- **Approximate solutions on unions with long necks**, from solutions on the halves with the same
limits on the neck. -/
theorem TwistedHalf.IsCountData.exists_forall_isApproximateInsertion [Finite α]
    (hL : L.IsCountData S V n P₁ C₁) (hR : R.IsCountData S' V' n' P₂ C₂)
    (ha : ∀ j, IsRegularToward L.toPiece.isLocalFrameOn P₁ C₁ L.neckTime (x j) (a j) (p j))
    (hb : ∀ j, IsRegularToward R.toPiece.isLocalFrameOn P₂ C₂ R.neckTime (y j) (b j) (p' j))
    (hxy : ∀ j m t t' z, 1 ≤ t → 1 ≤ t' → x j m (L.neck (t, z)) = y j m (R.neck (t', z))) :
    ∃ K₀ K c δ : ℝ≥0, 0 < δ ∧ ∀ ε : ℝ≥0, 0 < ε → ∃ T₀, ∀ (X : TwistedSpace) i k σ T P
      (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin n.length ⊕ Fin n'.length) κ ℂ), T₀ ≤ T →
      L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C →
        IsEmbedded X.isLocalFrameOn pairTwist K₀ ∧ P.majorant.bound ≤ K ∧
        ∃ l : α → TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn →L[ℝ]
            Fin n.length ⊕ Fin n'.length → ℍ[ℝ] × ℂ,
          ∀ j, IsApproximateInsertion X.isLocalFrameOn P C
            (gluedForm i k L.neckTime R.neckTime σ (T / 4) (x j) (a j) (y j) (b j))
            (gluedPoints i k L.toPiece.frame R.toPiece.frame (p j) (p' j)) (l j) K c ε δ := by
  obtain ⟨D, hD0, hD⟩ := exists_abs_deriv_neck_le
  obtain ⟨S₁, hS₁⟩ := L.exists_isSobolevPiece_univ
  obtain ⟨S₂, hS₂⟩ := R.exists_isSobolevPiece_univ
  obtain ⟨r₁, hr₁⟩ := hL.exists_region_subset
  obtain ⟨r₂, hr₂⟩ := hR.exists_region_subset
  obtain ⟨K₁, c₁, δ₁, l₁, hδ₁, hP₁, h₁⟩ := hL.exists_isApproximateInsertion ha
  obtain ⟨K₂, c₂, δ₂, l₂, hδ₂, hP₂, h₂⟩ := hR.exists_isApproximateInsertion hb
  set K := max K₁ K₂
  set c := max c₁ c₂
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨twoPartsConst 4 1 (max S₁ S₂) * 25 + 1, 4 * K, 8 * c, δ / 4, by positivity,
    fun ε hε => ?_⟩
  obtain ⟨r, hr⟩ := eventually_atTop.1 (((h₁ (ε / 2) (by positivity)).and
    (h₂ (ε / 2) (by positivity))).and (eventually_ge_atTop (max (max r₁ r₂) (max
      (max 1 (1 + D + 16 * D * K + 8 * (c * (‖symbolSum‖ * D))))
      (128 * (c ^ 2 * (‖symbolSum‖ * D)) / δ)))))
  refine ⟨4 * r, fun X i k σ T P C hT h => ?_⟩
  obtain ⟨⟨h4, h5⟩, h6⟩ := hr (T / 4) (by linarith)
  simp only [max_le_iff] at h6
  obtain ⟨⟨h7, h8⟩, ⟨h9, h10⟩, h11⟩ := h6
  have hT0 : 0 < T := by linarith
  have hl := h.isLongNeck
  have hK₀ := X.isExhaustion.isEmbedded X.isLocalFrameOn (IsSobolevPiece.of_neckHalves
    X.isLocalFrameOn L.toPiece.isLocalFrameOn R.toPiece.isLocalFrameOn
    (hS₁.mono subset_rfl (le_max_left _ _)) (hS₂.mono subset_rfl (le_max_right S₁ S₂))
    (by linarith) hl.time hl.left hl.right) pairTwist
  have hPK : P.majorant.bound ≤ 4 * K := by
    rw [h.bound_eq]
    calc P₁.majorant.bound + P₂.majorant.bound ≤ K + K :=
          add_le_add (hP₁.trans (le_max_left _ _)) (hP₂.trans (le_max_right _ _))
      _ = 2 * K := (two_mul K).symm
      _ ≤ 4 * K := by gcongr; norm_num
  have hs₁ : ∀ z ∈ ⋃ a, C₁.region a, L.neckTime z < T / 2 := fun z hz => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hz
    have h12 : L.neckTime z ≤ r₁ := hr₁ a ha
    linarith
  have hs₂ : ∀ z ∈ ⋃ a, C₂.region a, R.neckTime z < T / 2 := fun z hz => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hz
    have h12 : R.neckTime z ≤ r₂ := hr₂ a ha
    linarith
  rw [div_le_iff₀ (NNReal.coe_pos.2 hδ)] at h11
  have hTδ : 128 * (c ^ 2 * (‖symbolSum‖ * D)) ≤ δ * T := by
    linarith [mul_pos (NNReal.coe_pos.2 hδ) hT0]
  have key : ∀ j, ∃ l, IsApproximateInsertion X.isLocalFrameOn P C
      (gluedForm i k L.neckTime R.neckTime σ (T / 4) (x j) (a j) (y j) (b j))
      (gluedPoints i k L.toPiece.frame R.toPiece.frame (p j) (p' j)) l (4 * K) (8 * c) ε (δ / 4) :=
    fun j => by
      have hxy' := fun m z => h.symm_eq_symm (hxy j m) (z := z)
      obtain ⟨-, -, l, -, -, -, hl'⟩ := hl.exists_isApproximateInsertion hD h.isLocalOver
        hL.isEndTerm.isLocalOver hR.isEndTerm.isLocalOver h.isCarriedBy_left h.isCarriedBy_right hPK
        X.isTwist L.toPiece.isTwist R.toPiece.isTwist hK₀
        (L.isExhaustion.isEmbedded L.toPiece.isLocalFrameOn hS₁ pairTwist)
        (R.isExhaustion.isEmbedded R.toPiece.isLocalFrameOn hS₂ pairTwist) X.denseRange_smoothJet
        (denseRange_smoothJet L.toPiece.isTwist
          L.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection L.isExhaustion)
        (denseRange_smoothJet R.toPiece.isTwist
          R.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection R.isExhaustion)
        (hl.isConnection_gluedForm (by linarith) (by linarith) hxy' (ha j).hasEndLimit.isConnection
          (ha j).isSolution.isConnection (hb j).hasEndLimit.isConnection
          (hb j).isSolution.isConnection)
        h.isAdmissible hL.isAdmissible hR.isAdmissible (fun a k => hL.runsIn a k)
        (fun a k => hR.runsIn a k) h.isImage_left h.isImage_right hs₁ hs₂
        ((h4 j).mono (le_max_left K₁ K₂) (le_max_left c₁ c₂) le_rfl (min_le_left δ₁ δ₂))
        ((h5 j).mono (le_max_right K₁ K₂) (le_max_right c₁ c₂) le_rfl (min_le_right δ₁ δ₂))
        (fun z hz => hl.gluedForm_left (by linarith) (by linarith) hxy' hz)
        (fun z hz => hl.gluedForm_right (by linarith) (by linarith) hxy' hz)
        (ψ := gluedPoints i k L.toPiece.frame R.toPiece.frame (p j) (p' j)) (fun _ _ => rfl)
        (fun _ _ => rfl) (by linarith) hTδ
      exact ⟨l, add_halves ε ▸ hl'⟩
  choose l hl using key
  exact ⟨hK₀, hPK, l, hl⟩

/-- **Glued connections** are bounded and have finite energy, and far out on the torus ends they
have no self-dual curvature. -/
theorem TwistedHalf.IsDataUnion.exists_forall_gluedForm
    (h : L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C) (hL : L.IsCountData S V n P₁ C₁)
    (hR : R.IsCountData S' V' n' P₂ C₂) {r : ℝ} (hr : 0 < r) (hrT : 2 * (r + 1) ≤ T) :
    ∃ t, ∀ {x a p y b p'}, IsRegularToward L.toPiece.isLocalFrameOn P₁ C₁ L.neckTime x a p →
      IsRegularToward R.toPiece.isLocalFrameOn P₂ C₂ R.neckTime y b p' →
      (∀ m t t' z, 1 ≤ t → 1 ≤ t' → x m (L.neck (t, z)) = y m (R.neck (t', z))) →
      ∀ B, B = gluedForm i k L.neckTime R.neckTime σ r x a y b →
        IsConnection (𝓡 4) pairTwist B ∧ (∃ K, ∀ m z, ‖B m z‖ ≤ K) ∧
        Integrable (energyDensity X.isLocalFrameOn B) (frameVolume X.frame) ∧
        ∀ m z, t < X.time z → selfDualCurvature X.isLocalFrameOn B m z = 0 := by
  have hl := h.isLongNeck
  have hT : 0 < T := by linarith
  -- the part far out
  have hXc : Continuous X.time := X.isEndSystem.contMDiff.continuous
  have hfar : ∀ t₁ t₂, ∃ t, ∀ z, t < X.time z →
      (∃ w, t₁ < L.time w ∧ L.neckTime w ≤ T ∧ i w = z) ∨
        ∃ w, t₂ < R.time w ∧ R.neckTime w ≤ T ∧ k w = z := fun t₁ t₂ => by
    obtain ⟨u₁, h1⟩ := hl.left.exists_le L.continuous_neckTime hT hXc L.isCompact_le t₁
    obtain ⟨u₂, h2⟩ := hl.right.exists_le R.continuous_neckTime hT hXc R.isCompact_le t₂
    refine ⟨max u₁ u₂, fun z hz => (hl.exists_apply_eq hT z).imp ?_ ?_⟩
    · rintro ⟨w, -, hw, rfl⟩
      exact ⟨w, not_le.1 fun h3 => hz.not_ge ((h1 w h3 hw).trans (le_max_left _ _)), hw, rfl⟩
    · rintro ⟨w, -, hw, rfl⟩
      exact ⟨w, not_le.1 fun h3 => hz.not_ge ((h2 w h3 hw).trans (le_max_right _ _)), hw, rfl⟩
  obtain ⟨W₁, hW₁, -⟩ := hL.exists_isFreePart
  obtain ⟨W₂, hW₂, -⟩ := hR.exists_isFreePart
  obtain ⟨t₁, ht₁⟩ := hW₁.exists_subset
  obtain ⟨t₂, ht₂⟩ := hW₂.exists_subset
  obtain ⟨t, ht⟩ := hfar (max 0 t₁) (max 0 t₂)
  refine ⟨t, fun {x a p y b p'} ha hb hxy B hB => ?_⟩
  have hxy' := fun m z => h.symm_eq_symm (hxy m) (z := z)
  have hBL : ∀ z, L.neckTime z ≤ r → ∀ m, B m (i z) = a m z := fun z hz m => by
    rw [hB, hl.gluedForm_left hr.le hrT hxy' (by linarith), truncate_eq_left _ _ hz]
  have hBR : ∀ z, R.neckTime z ≤ r → ∀ m, B m (k z) = b m z := fun z hz m => by
    rw [hB, hl.gluedForm_right hr.le hrT hxy' (by linarith), truncate_eq_left _ _ hz]
  have hBc : IsConnection (𝓡 4) pairTwist B := hB ▸ hl.isConnection_gluedForm hr.le hrT hxy'
    ha.hasEndLimit.isConnection ha.isSolution.isConnection hb.hasEndLimit.isConnection
    hb.isSolution.isConnection
  refine ⟨hBc, ?_, ?_, fun m z hz => ?_⟩
  · obtain ⟨K₁, h1⟩ := ha.exists_norm_truncate_le hr
    obtain ⟨K₂, h2⟩ := hb.exists_norm_truncate_le hr
    rw [hB]
    exact ⟨max K₁ K₂, norm_gluedForm_le (fun m z => (h1 m z).trans (le_max_left _ _))
      fun m z => (h2 m z).trans (le_max_right _ _)⟩
  · refine hl.integrable_energyDensity (he' := L.toPiece.isLocalFrameOn)
      (he'' := R.toPiece.isLocalFrameOn) hT ?_ hBc ha.isSolution.integrable
      hb.isSolution.integrable (fun z hz => hBL z (by linarith)) fun z hz => hBR z (by linarith)
    obtain ⟨u, hu⟩ := hfar 0 0
    refine (X.isEndSystem.isCompact_le u).of_isClosed_subset
      (isClosed_le hl.time.contMDiff.continuous.abs continuous_const) fun z (hz : |σ z| ≤ T) => ?_
    by_contra h1
    rcases hu z (not_le.1 h1) with ⟨w, hw, hwT, rfl⟩ | ⟨w, hw, hwT, rfl⟩
    · have h2 := hl.left.apply_eq w (by linarith)
      rw [L.neckTime_eq_of_time w hw] at h2
      linarith [(abs_le.1 hz).1]
    · have h2 := hl.right.apply_eq w (by linarith)
      rw [R.neckTime_eq_of_time w hw] at h2
      linarith [(abs_le.1 hz).2]
  · rcases ht z hz with ⟨w, hw, hwT, rfl⟩ | ⟨w, hw, hwT, rfl⟩
    · exact selfDualCurvature_eq_zero hW₁ hl.left hr (by linarith) hBc ha.isSolution hBL ht₁ hw m
    · exact selfDualCurvature_eq_zero hW₂ hl.right hr (by linarith) hBc hb.isSolution hBR ht₂ hw m

/-- **The number of solutions on a union with a long neck** is the sum of the signs of the
approximate solutions, if every solution is near one of them and they are not near each other. -/
theorem TwistedHalf.IsDataUnion.insertionCount_eq_sum [Fintype α]
    (h : L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C) (hL : L.IsCountData S V n P₁ C₁)
    (hR : R.IsCountData S' V' n' P₂ C₂) {r : ℝ} (hr : 0 < r) (hrT : 2 * (r + 1) ≤ T)
    (ha : ∀ j, IsRegularToward L.toPiece.isLocalFrameOn P₁ C₁ L.neckTime (x j) (a j) (p j))
    (hb : ∀ j, IsRegularToward R.toPiece.isLocalFrameOn P₂ C₂ R.neckTime (y j) (b j) (p' j))
    (hxy : ∀ j m t t' z, 1 ≤ t → 1 ≤ t' → x j m (L.neck (t, z)) = y j m (R.neck (t', z)))
    {B : α → Fin 4 → X → ℍ[ℝ]}
    (hB : ∀ j, B j = gluedForm i k L.neckTime R.neckTime σ r (x j) (a j) (y j) (b j))
    {ψ : α → (Fin n.length ⊕ Fin n'.length → ℍ[ℝ]) → Fin n.length ⊕ Fin n'.length → X}
    {l : α → TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn →L[ℝ]
      Fin n.length ⊕ Fin n'.length → ℍ[ℝ] × ℂ} {K₀ K c ε δ : ℝ≥0} (hδ : 0 < δ)
    (hψ : ∀ j, IsApproximateInsertion X.isLocalFrameOn P C (B j) (ψ j) (l j) K c ε δ)
    (hK₀ : IsEmbedded X.isLocalFrameOn pairTwist K₀) (hPK : P.majorant.bound ≤ K)
    (hε : ε ≤ insertionRadius K₀ K c δ) {A₀ : Fin 4 → X → ℍ[ℝ]} (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
    (hcls : ∀ j, InClass X.frame pairTwist A₀ (B j))
    (hclose : ∀ z ∈ insertionsNear X.isLocalFrameOn P C A₀, ∃ j A v,
      IsGaugeEquivalent X.frame pairTwist z.1 A ∧ z.2 = ψ j v ∧ ‖v‖ ≤ insertionRadius K₀ K c δ ∧
      eLpNorm (toForm (A - B j)) 2 (frameVolume X.frame) ≤ insertionRadius K₀ K c δ ∧
      eLpNorm (toForm (A - B j)) 4 (frameVolume X.frame) ≤ insertionRadius K₀ K c δ)
    (hsep : ∀ j j', j ≠ j' → (∀ u ∈ gaugeGroup (𝓡 4) pairTwist, (2 * δ : ℝ≥0) <
      eLpNorm (toForm (gaugeTransform X.frame u (B j) - B j')) 2 (frameVolume X.frame)) ∨
        ∀ v v', ‖v‖ ≤ δ → ‖v'‖ ≤ δ → ψ j v ≠ ψ j' v')
    {D : α → TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)}
    (hD : ∀ j, IsLinearization X.isLocalFrameOn P (B j) (D j)) :
    insertionCount P C A₀ X.isTwist X.isComplexField = ∑ j,
      complexSign ((leftJets X.isTwist X.isComplexField).prodMap (pointLeft _))
        ((leftLp pairTwist X.isComplexField).prodMap (valueLeft _ ℂ))
        (border (D j) (l j) (C.derivPoints pairTwist (B j) (ψ j 0))) := by
  obtain ⟨t, ht⟩ := h.exists_forall_gluedForm hL hR hr hrT
  have hG := fun j => ht (ha j) (hb j) (hxy j) (B j) (hB j)
  exact X.isEndSystem.insertionCount_eq_sum (by simp) X.isTwist X.isComplexField hK₀ (R := t)
    h.hasCompactDomain hPK hA₀ h.isAdmissible hδ hψ hε (fun j => (hG j).2.1) hcls
    (fun j => (hG j).2.2.1) (fun j m z hz => (hG j).2.2.2 m z hz) hclose hsep hD

end FurtherProofs.PropertyP
