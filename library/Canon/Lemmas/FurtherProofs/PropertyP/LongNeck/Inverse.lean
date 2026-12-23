/-
The linearised equation on a manifold with a long neck is invertible if it is on both halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Operator

/-!
# The inverse of the linearised equation on a long neck

Let a connection on a manifold with a long neck agree with connections on both halves.  If the
linearised equations of these are invertible, and the neck is long enough, then so is that of the
connection, and its inverse is bounded independently of the length.

## Main results

* `FurtherProofs.PropertyP.IsLongNeck.exists_pieces`: the two pieces.
* `FurtherProofs.PropertyP.IsLongNeck.exists_equiv_sliceDeriv`: the inverse.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I L] [SigmaCompactSpace L] [T2Space L]
  {e' : Fin 4 → (x : L) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I R] [SigmaCompactSpace R] [T2Space R]
  {e'' : Fin 4 → (x : R) → TangentSpace I x} {he'' : IsLocalFrameOn I E ∞ e'' univ}
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] [MulAction G R] [Fintype G] {q : G → ℍ[ℝ]}
  {i : OpenPartialHomeomorph L M} {k : OpenPartialHomeomorph R M} {s : L → ℝ} {s' : R → ℝ}
  {σ : M → ℝ} {T : ℝ} {P : Perturbation (I := I) e q} {P₁ : Perturbation (I := I) e' q}
  {P₂ : Perturbation (I := I) e'' q} {A : Fin 4 → M → ℍ[ℝ]} {B₁ : Fin 4 → L → ℍ[ℝ]}
  {B₂ : Fin 4 → R → ℍ[ℝ]} {C C₁ C₂ : ℝ≥0}

/-- Functions which are constant near both ends of the neck only depend on the time in the neck. -/
private theorem apply_clamp {p : ℝ → ℝ} (hT : 0 < T) (h₁ : ∀ t ≤ -1 / 2, p t = p (-1))
    (h₂ : ∀ t, 1 / 2 ≤ t → p t = p 1) (u : ℝ) : p (max (-T) (min T u) / T) = p (u / T) := by
  rcases le_total u (-T) with h | h
  · rw [min_eq_right (by linarith), max_eq_left h, neg_div, div_self hT.ne',
      h₁ (u / T) (by rw [div_le_iff₀ hT]; linarith)]
  rcases le_total u T with h' | h'
  · rw [min_eq_right h', max_eq_right h]
  · rw [min_eq_left h', max_eq_right (by linarith), div_self hT.ne',
      h₂ (u / T) (by rw [le_div_iff₀ hT]; linarith)]

/-- **The cut-offs only depend on the time in the neck.** -/
theorem neck_eq_of_clamp_eq (hT : 0 < T) {u v : ℝ}
    (h : max (-T) (min T u) = max (-T) (min T v)) :
    neckLeft (u / T) = neckLeft (v / T) ∧ neckRight (u / T) = neckRight (v / T) := by
  have h1 := fun w => apply_clamp (p := neckLeft) hT (fun t ht => by
    rw [neckLeft_eq_one ht, neckLeft_eq_one (by norm_num)]) (fun t ht => by
      rw [neckLeft_eq_zero ht, neckLeft_eq_zero (by norm_num)]) w
  have h2 := fun w => apply_clamp (p := neckRight) hT (fun t ht => by
    rw [neckRight_eq_zero ht, neckRight_eq_zero (by norm_num)]) (fun t ht => by
      rw [neckRight_eq_one ht, neckRight_eq_one (by norm_num)]) w
  rw [← h1, ← h2, h, h1, h2]
  exact ⟨rfl, rfl⟩

private theorem apply_max {p : ℝ → ℝ} (hT : 0 < T) (h₁ : ∀ t ≤ -1 / 2, p t = p (-1)) (u : ℝ) :
    p (max 0 u / T - 1) = p (u / T - 1) := by
  rcases le_total u 0 with h | h
  · rw [max_eq_left h, zero_div, zero_sub, h₁ (u / T - 1)]
    have := div_nonpos_of_nonpos_of_nonneg h hT.le
    linarith
  · rw [max_eq_right h]

theorem clamp_neg (hT : 0 ≤ T) (u : ℝ) :
    max (-T) (min T (-u)) = -max (-T) (min T u) := by
  rcases le_total u (-T) with h | h
  · rw [min_eq_left (by linarith), min_eq_right (by linarith), max_eq_left h,
      max_eq_right (by linarith), neg_neg]
  rcases le_total u T with h' | h'
  · rw [min_eq_right (by linarith), min_eq_right h', max_eq_right h, max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), min_eq_left h', max_eq_left (by linarith),
      max_eq_right (by linarith)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [IsManifold I ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I L]
  [SigmaCompactSpace L] [T2Space L] [Fintype G] in
/-- The fibres of the time on a half and on the manifold agree. -/
theorem IsNeckHalf.clamp_eq (h : IsNeckHalf G e' e i s σ T) (hT : 0 < T) {x : L}
    (hx : x ∈ i.source) {y : L} (hy : max 0 (s y) = max 0 (s x)) :
    y ∈ i.source ∧ max (-T) (min T (σ (i y))) = max (-T) (min T (σ (i x))) := by
  rw [h.source_eq] at hx ⊢
  have hx' : s x < 2 * T := hx
  have hy' : s y < 2 * T :=
    (le_max_right 0 (s y)).trans_lt (hy.trans_lt (max_lt (by linarith) hx'))
  refine ⟨hy', ?_⟩
  have h1 : ∀ u < 2 * T, max (-T) (min T (u - T)) = max 0 u - T := fun u hu => by
    rw [min_eq_right (by linarith), ← max_sub_sub_right, zero_sub]
  rw [h.apply_eq x hx', h.apply_eq y hy', h1 _ hx', h1 _ hy', hy]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [IsManifold I ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I L]
  [SigmaCompactSpace L] [T2Space L] [Fintype G] in
/-- Forms which agree on a half also agree read from the manifold. -/
theorem IsNeckHalf.apply_symm (h : IsNeckHalf G e' e i s σ T) (hT : 0 < T)
    (hAB : ∀ x, s x < 3 / 2 * T → ∀ l, A l (i x) = B₁ l x) {y : M} (hy : σ y / T < 1 / 2)
    (l : Fin 4) : B₁ l (i.symm y) = A l y := by
  rw [div_lt_iff₀ hT] at hy
  have h1 : y ∈ i.target := by
    rw [h.target_eq]
    exact hy.trans (by linarith)
  have h2 := i.map_target h1
  rw [h.source_eq] at h2
  have h3 := h.apply_eq _ h2
  rw [i.right_inv h1] at h3
  rw [← hAB _ (by linarith) l, i.right_inv h1]

/-- **The linearised equation on a long neck splits into those of the halves**, up to the slope of
the cut-offs. -/
theorem IsLongNeck.exists_pieces (h : IsLongNeck G e' e'' e i k s s' σ T) (hT : 0 < T)
    {D : ℝ} (hD : ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D)
    (hP : P.IsLocalOver fun y => max (-T) (min T (σ y)))
    (hP₁ : P₁.IsLocalOver fun x => max 0 (s x)) (hP₂ : P₂.IsLocalOver fun x => max 0 (s' x))
    (h₁ : P₁.IsCarriedBy P (fun x => max 0 (s x)) i)
    (h₂ : P₂.IsCarriedBy P (fun x => max 0 (s' x)) k)
    (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (ht₁ : IsTwist e' q) (hB₁ : IsConnection I q B₁)
    (hm₁ : MemLp (deformationPotential he' B₁) ∞ (frameVolume e')) (hC₁ : IsEmbedded he' q C₁)
    (hd₁ : DenseRange (smoothJet (twistForm q) imaginaryForms he'))
    (ht₂ : IsTwist e'' q) (hB₂ : IsConnection I q B₂)
    (hm₂ : MemLp (deformationPotential he'' B₂) ∞ (frameVolume e'')) (hC₂ : IsEmbedded he'' q C₂)
    (hd₂ : DenseRange (smoothJet (twistForm q) imaginaryForms he''))
    (hAB₁ : ∀ x, s x < 3 / 2 * T → ∀ l, A l (i x) = B₁ l x)
    (hAB₂ : ∀ x, s' x < 3 / 2 * T → ∀ l, A l (k x) = B₂ l x) (hDT : D ≤ T) :
    ∃ cut₁ cutF₁ glue₁ glueF₁ cut₂ cutF₂ glue₂ glueF₂,
      (IsPiece (sliceDeriv P ht hA hm hC hd 0) (sliceDeriv P₁ ht₁ hB₁ hm₁ hC₁ hd₁ 0)
        cut₁ cutF₁ glue₁ glueF₁ (‖symbolSum‖ * (D / T)) ∧
      IsPiece (sliceDeriv P ht hA hm hC hd 0) (sliceDeriv P₂ ht₂ hB₂ hm₂ hC₂ hd₂ 0)
        cut₂ cutF₂ glue₂ glueF₂ (‖symbolSum‖ * (D / T))) ∧
      ((∀ u, glue₁ (cut₁ u) + glue₂ (cut₂ u) = u) ∧
        ∀ w, glueF₁ (cutF₁ w) + glueF₂ (cutF₂ w) = w) ∧
      (CutsJets i (fun x => neckLeft (s x / T - 1)) cut₁ ∧
        CutsJets i.symm (fun y => neckLeft (σ y / T)) glue₁) ∧
      CutsJets k (fun x => neckRight (-(s' x / T - 1))) cut₂ ∧
        CutsJets k.symm (fun y => neckRight (σ y / T)) glue₂ := by
  have hi := h.isTwistedCutoff_left hT hD
  have hk := h.isTwistedCutoff_right hT hD
  have hl₁ : ∀ t ≤ -1 / 2, neckLeft t = neckLeft (-1) := fun t ht => by
    rw [neckLeft_eq_one ht, neckLeft_eq_one (by norm_num)]
  have hiM := fun x y (hxy : max (-T) (min T (σ y)) = max (-T) (min T (σ x))) =>
    (neck_eq_of_clamp_eq hT hxy).1
  have hkM := fun x y (hxy : max (-T) (min T (σ y)) = max (-T) (min T (σ x))) =>
    (neck_eq_of_clamp_eq hT hxy).2
  have hiL : ∀ x y, max 0 (s y) = max 0 (s x) →
      neckLeft (s y / T - 1) = neckLeft (s x / T - 1) := fun x y hxy => by
    rw [← apply_max hT hl₁, hxy, apply_max hT hl₁]
  have hkR : ∀ x y, max 0 (s' y) = max 0 (s' x) →
      neckRight (-(s' y / T - 1)) = neckRight (-(s' x / T - 1)) := fun x y hxy => by
    have h3 := apply_max (T := T) (p := fun t => neckRight (-t)) hT fun t ht => by
      rw [neckRight_eq_one (by linarith), neg_neg, neckRight_eq_one (by norm_num)]
    rw [← h3, hxy, h3]
  have h3 : ∀ {u : ℝ}, 3 / 2 * T ≤ u → 3 / 2 ≤ u / T := fun h' => (le_div_iff₀ hT).2 h'
  have hb₁ := commutesUpTo_slicePotential ht hA hm hC hd ht₁ hB₁ hm₁ hC₁ hd₁ hi hP hP₁ hiM hiL h₁
    fun x hx => hAB₁ x (lt_of_not_ge fun h' => hx (neckLeft_eq_zero (by linarith [h3 h'])))
  have hb₁' := commutesUpTo_slicePotential ht₁ hB₁ hm₁ hC₁ hd₁ ht hA hm hC hd hi.symm hP₁ hP hiL hiM
    (h₁.symm fun x hx y => h.left.clamp_eq hT hx) fun y hy => h.left.apply_symm hT hAB₁
      (lt_of_not_ge fun h' => hy (neckLeft_eq_zero h'))
  have hb₂ := commutesUpTo_slicePotential ht hA hm hC hd ht₂ hB₂ hm₂ hC₂ hd₂ hk hP hP₂ hkM hkR h₂
    fun x hx => hAB₂ x (lt_of_not_ge fun h' => hx (neckRight_eq_zero (by linarith [h3 h'])))
  have hb₂' := commutesUpTo_slicePotential ht₂ hB₂ hm₂ hC₂ hd₂ ht hA hm hC hd hk.symm hP₂ hP hkR hkM
    (h₂.symm fun x hx y hy => by
      obtain ⟨h4, h5⟩ := h.right.clamp_eq hT hx hy
      rw [clamp_neg hT.le, clamp_neg hT.le] at h5
      exact ⟨h4, neg_inj.1 h5⟩) fun y hy => h.right.apply_symm hT hAB₂
      (lt_of_not_ge fun h' => hy (neckRight_eq_zero (by rw [neg_div] at h'; linarith)))
  have hδ : D / T ≤ 1 := by rwa [div_le_one hT]
  obtain ⟨cut₁, cutF₁, glue₁, glueF₁, hp₁, hc₁, hcF₁, hg₁, hgF₁⟩ := exists_isPiece
    (hasSymbol_sliceDeriv P ht hA hm hC hd) (hasSymbol_sliceDeriv P₁ ht₁ hB₁ hm₁ hC₁ hd₁) ht ht₁ hi
    hb₁ hb₁' hδ
  obtain ⟨cut₂, cutF₂, glue₂, glueF₂, hp₂, hc₂, hcF₂, hg₂, hgF₂⟩ := exists_isPiece
    (hasSymbol_sliceDeriv P ht hA hm hC hd) (hasSymbol_sliceDeriv P₂ ht₂ hB₂ hm₂ hC₂ hd₂) ht ht₂ hk
    hb₂ hb₂' hδ
  rw [add_zero] at hp₁ hp₂
  exact ⟨cut₁, cutF₁, glue₁, glueF₁, cut₂, cutF₂, glue₂, glueF₂, ⟨hp₁, hp₂⟩,
    ⟨glue_cut_add_jets hi hk (fun y => neckLeft_mul_self_add _) hc₁ hg₁ hc₂ hg₂,
      glue_cut_add_functions hi hk (fun y => neckLeft_mul_self_add _) hcF₁ hgF₁ hcF₂ hgF₂⟩,
    ⟨hc₁, hg₁⟩, hc₂, hg₂⟩

/-- **The inverse of the linearised equation on a long neck.** -/
theorem IsLongNeck.exists_equiv_sliceDeriv (h : IsLongNeck G e' e'' e i k s s' σ T) (hT : 0 < T)
    {D : ℝ} (hD : ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D)
    (hP : P.IsLocalOver fun y => max (-T) (min T (σ y)))
    (hP₁ : P₁.IsLocalOver fun x => max 0 (s x)) (hP₂ : P₂.IsLocalOver fun x => max 0 (s' x))
    (h₁ : P₁.IsCarriedBy P (fun x => max 0 (s x)) i)
    (h₂ : P₂.IsCarriedBy P (fun x => max 0 (s' x)) k)
    (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (ht₁ : IsTwist e' q) (hB₁ : IsConnection I q B₁)
    (hm₁ : MemLp (deformationPotential he' B₁) ∞ (frameVolume e')) (hC₁ : IsEmbedded he' q C₁)
    (hd₁ : DenseRange (smoothJet (twistForm q) imaginaryForms he'))
    (ht₂ : IsTwist e'' q) (hB₂ : IsConnection I q B₂)
    (hm₂ : MemLp (deformationPotential he'' B₂) ∞ (frameVolume e'')) (hC₂ : IsEmbedded he'' q C₂)
    (hd₂ : DenseRange (smoothJet (twistForm q) imaginaryForms he''))
    (hAB₁ : ∀ x, s x < 3 / 2 * T → ∀ l, A l (i x) = B₁ l x)
    (hAB₂ : ∀ x, s' x < 3 / 2 * T → ∀ l, A l (k x) = B₂ l x) {c : ℝ} (hc : 0 ≤ c)
    {T₁ : TwistedJets (twistForm q) imaginaryForms he' ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e')}
    (hT₁ : T₁.toContinuousLinearMap = sliceDeriv P₁ ht₁ hB₁ hm₁ hC₁ hd₁ 0)
    (hc₁ : ∀ w, ‖T₁.symm w‖ ≤ c * ‖w‖)
    {T₂ : TwistedJets (twistForm q) imaginaryForms he'' ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e'')}
    (hT₂ : T₂.toContinuousLinearMap = sliceDeriv P₂ ht₂ hB₂ hm₂ hC₂ hd₂ 0)
    (hc₂ : ∀ w, ‖T₂.symm w‖ ≤ c * ‖w‖) (hDT : D ≤ T) (hsmall : 8 * (c * (‖symbolSum‖ * D)) ≤ T) :
    ∃ T' : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e),
      T'.toContinuousLinearMap = sliceDeriv P ht hA hm hC hd 0 ∧
        ∀ w, ‖T'.symm w‖ ≤ 8 * c * ‖w‖ := by
  obtain ⟨cut₁, cutF₁, glue₁, glueF₁, cut₂, cutF₂, glue₂, glueF₂, ⟨hp₁, hp₂⟩, ⟨hs, hsF⟩, -⟩ :=
    h.exists_pieces hT hD hP hP₁ hP₂ h₁ h₂ ht hA hm hC hd ht₁ hB₁ hm₁ hC₁ hd₁ ht₂ hB₂ hm₂ hC₂ hd₂
      hAB₁ hAB₂ hDT
  rw [← hT₁] at hp₁
  rw [← hT₂] at hp₂
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0).1
  refine exists_equiv_of_pieces hp₁ hp₂ hs hsF (by positivity) hc hc₁ hc₂ ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
  rwa [div_le_one hT]

end FurtherProofs.PropertyP
