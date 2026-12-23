/-
The linearised equation on a manifold with a long neck at connections which differ on one half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.IndexSum
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Carry
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Inverse

/-!
# Changes on one half of a long neck

Let two connections on a manifold with a long neck agree on the right half.  Then the linearised
equations differ by an operator which is glued from the difference on the left half.

## Main results

* `FurtherProofs.PropertyP.IsLongNeck.isNear`: connections which are near each other.
* `FurtherProofs.PropertyP.IsLongNeck.exists_sliceDeriv_sub_eq`: the difference.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Near

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I L] [SigmaCompactSpace L]
  {e' : Fin 4 → (x : L) → TangentSpace I x}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {e'' : Fin 4 → (x : R) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] [MulAction G R] {q : G → ℍ[ℝ]}
  {i : OpenPartialHomeomorph L M} {k : OpenPartialHomeomorph R M} {s : L → ℝ} {s' : R → ℝ}
  {σ : M → ℝ} {T : ℝ} {A A' : Fin 4 → M → ℍ[ℝ]} {B B' : Fin 4 → L → ℍ[ℝ]}

/-- **Connections which agree on the right half** are near each other if those on the left half
are. -/
theorem IsLongNeck.isNear (h : IsLongNeck G e' e'' e i k s s' σ T) (hT : 0 < T)
    (hA : IsConnection I q A) (hA' : IsConnection I q A') (hB : IsNear e' B B')
    (hAB : ∀ x, s x < 3 / 2 * T → ∀ l, A l (i x) = B l x)
    (hAB' : ∀ x, s x < 3 / 2 * T → ∀ l, A' l (i x) = B' l x)
    (hAA : ∀ x, s' x < 3 / 2 * T → ∀ l, A l (k x) = A' l (k x)) : IsNear e A A' := by
  obtain ⟨c, hc⟩ := hB.exists_norm_le
  obtain ⟨h1, h2⟩ := h.left.map_restrict (e := e) (e' := e') h.time.contMDiff.continuous.measurable
    (K := Iio (3 / 2 * T)) measurableSet_Iio (Iio_subset_Iio (by linarith))
  set U := {y | σ y + T ∈ Iio (3 / 2 * T)}
  have hU : MeasurableSet U :=
    (h.time.contMDiff.continuous.measurable.add_const T) measurableSet_Iio
  have h3 : ∀ x, s x < 3 / 2 * T → toForm (A - A') (i x) = toForm (B - B') x := fun x hx => by
    ext l : 1
    exact congrArg₂ (· - ·) (hAB x hx l) (hAB' x hx l)
  have h4 : ∀ y ∉ U, toForm (A - A') y = 0 := fun y hy => by
    have h5 : 3 / 2 * T ≤ σ y + T := not_lt.1 hy
    have h6 : y ∈ k.target := h.right.target_eq.superset (show -σ y < T by linarith)
    have h7 := k.map_target h6
    rw [h.right.source_eq] at h7
    have h8 := h.right.apply_eq _ h7
    rw [k.right_inv h6] at h8
    ext l : 1
    have h9 := hAA (k.symm y) (by linarith) l
    rw [k.right_inv h6] at h9
    exact sub_eq_zero.2 h9
  have hc' : Continuous (toForm (A - A')) := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun l => ((hA.sub hA') l).1.continuous)
  refine ⟨?_, max c 0, fun y => ?_⟩
  · rw [← indicator_eq_self.2 (fun y hy => not_not.1 fun h' => hy (h4 y h')),
      memLp_indicator_iff_restrict hU, ← h2, memLp_map_measure_iff hc'.aestronglyMeasurable h1]
    refine (hB.memLp_two.restrict _).ae_eq ?_
    filter_upwards [ae_restrict_mem (h.time_left.contMDiff.continuous.measurable measurableSet_Iio)]
      with x hx using (h3 x hx).symm
  · by_cases hy : y ∈ U
    · have h5 : σ y + T < 3 / 2 * T := hy
      have h6 : y ∈ i.target := h.left.target_eq.superset (show σ y < T by linarith)
      have h7 := i.map_target h6
      rw [h.left.source_eq] at h7
      have h8 := h.left.apply_eq _ h7
      rw [i.right_inv h6] at h8
      rw [← i.right_inv h6, h3 _ (by linarith)]
      exact (hc _).trans (le_max_left _ _)
    · rw [h4 y hy, norm_zero]
      exact le_max_right _ _

end Near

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
  {P₂ : Perturbation (I := I) e'' q} {A A' : Fin 4 → M → ℍ[ℝ]} {B B' : Fin 4 → L → ℍ[ℝ]}
  {B₂ : Fin 4 → R → ℍ[ℝ]} {C C₁ C₂ : ℝ≥0}

/-- The cut-offs only depend on the positive part of the time on a half. -/
private theorem neck_eq_of_max_eq (hT : 0 < T) {u v : ℝ} (h : max 0 u = max 0 v) :
    neckLeft (u / T - 1) = neckLeft (v / T - 1) ∧
      neckRight (-(u / T - 1)) = neckRight (-(v / T - 1)) := by
  have h1 : ∀ {w : ℝ}, w ≤ 0 → w / T ≤ 0 := fun hw => div_nonpos_of_nonpos_of_nonneg hw hT.le
  rcases le_or_gt u 0 with hu | hu
  · have hv : v ≤ 0 := max_eq_left_iff.1 (h.symm.trans (max_eq_left hu))
    have h2 := h1 hu
    have h3 := h1 hv
    rw [neckLeft_eq_one (by linarith), neckLeft_eq_one (by linarith),
      neckRight_eq_one (by linarith), neckRight_eq_one (by linarith)]
    exact ⟨rfl, rfl⟩
  · rw [max_eq_right hu.le] at h
    rcases max_choice 0 v with h2 | h2
    · exact absurd (h.trans h2) hu.ne'
    · rw [h.trans h2]
      exact ⟨rfl, rfl⟩

/-- The difference of the linearised equations is that of the parts of order zero. -/
private theorem sliceDeriv_sub_eq (ht : IsTwist e q) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hA' : IsConnection I q A')
    (hm' : MemLp (deformationPotential he A') ∞ (frameVolume e)) :
    sliceDeriv P ht hA' hm' hC hd 0 - sliceDeriv P ht hA hm hC hd 0 =
      slicePotential P ht hA' hm' hC hd - slicePotential P ht hA hm hC hd :=
  ContinuousLinearMap.ext fun J => Subtype.ext <|
    (congrArg₂ (· - ·) (hasSymbol_sliceDeriv P ht hA' hm' hC hd J)
      (hasSymbol_sliceDeriv P ht hA hm hC hd J)).trans (add_sub_add_left_eq_sub _ _ _)

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] in
/-- The parts of order zero at two connections which agree far out also agree there. -/
private theorem ae_slicePotential_sub_eq_zero (hP : P.IsLocalOver fun x => max 0 (σ x))
    (ht : IsTwist e q) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hA' : IsConnection I q A')
    (hm' : MemLp (deformationPotential he A') ∞ (frameVolume e)) {t : ℝ} (ht0 : 0 < t)
    (hAA : ∀ x, t ≤ σ x → ∀ l, A' l x = A l x)
    {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace} (hJ : IsSmoothJet J w) :
    ∀ᵐ x ∂frameVolume e, t ≤ σ x →
      ((slicePotential P ht hA' hm' hC hd - slicePotential P ht hA hm hC hd) J).1 x = 0 := by
  filter_upwards [coeFn_slicePotential ht hA hm hC hd (P := P) hJ,
    coeFn_slicePotential ht hA' hm' hC hd (P := P) hJ,
    Lp.coeFn_sub (slicePotential P ht hA' hm' hC hd J).1 (slicePotential P ht hA hm hC hd J).1]
    with x h1 h2 h3 hx
  have h4 : ∀ y, max 0 (σ y) = max 0 (σ x) → ∀ l, A' l y = A l y := fun y hy => hAA y <| by
    rw [max_eq_right (ht0.le.trans hx)] at hy
    rcases max_choice 0 (σ y) with h4 | h4
    · linarith [h4.symm.trans hy]
    · rwa [h4.symm.trans hy]
  refine h3.trans (sub_eq_zero.2 (h2.trans (Eq.trans ?_ h1.symm)))
  have h5 : (fun l => A' l x) = fun l => A l x := funext (hAA x hx)
  rw [deformationPotential_eq he A', deformationPotential_eq he A, h5]
  congr 1
  ext l : 1
  exact Fin.cases rfl (fun l => hP.deriv_eq hA' hA hJ.isConnection hJ.isConnection h4
    (fun _ _ _ => rfl) l) l

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [T2Space L] [Fintype G] in
/-- The difference of the parts of order zero at two connections which agree far out does not change
when it is glued and cut. -/
private theorem cut_glue_slicePotential_sub {δ t : ℝ} {χ : L → ℝ} {χ' : M → ℝ}
    (hi : IsTwistedCutoff G e' e i δ χ χ')
    {cutF : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e')}
    {glueF : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e') →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hcF : CutsFunctions i χ cutF) (hgF : CutsFunctions i.symm χ' glueF) (hs : Continuous s)
    (ht : 0 < t) (hχ : ∀ x, s x < t → χ x = 1) (hP₁ : P₁.IsLocalOver fun x => max 0 (s x))
    (ht₁ : IsTwist e' q) (hC₁ : IsEmbedded he' q C₁)
    (hd₁ : DenseRange (smoothJet (twistForm q) imaginaryForms he')) (hB : IsConnection I q B)
    (hm₁ : MemLp (deformationPotential he' B) ∞ (frameVolume e')) (hB' : IsConnection I q B')
    (hm₁' : MemLp (deformationPotential he' B') ∞ (frameVolume e'))
    (hBB : ∀ x, t ≤ s x → ∀ l, B' l x = B l x)
    (J : TwistedJets (twistForm q) imaginaryForms he') :
    cutF (glueF ((slicePotential P₁ ht₁ hB' hm₁' hC₁ hd₁ -
      slicePotential P₁ ht₁ hB hm₁ hC₁ hd₁) J)) = (slicePotential P₁ ht₁ hB' hm₁' hC₁ hd₁ -
        slicePotential P₁ ht₁ hB hm₁ hC₁ hd₁) J := by
  have h8 := fun w => ae_slicePotential_sub_eq_zero hP₁ ht₁ hC₁ hd₁ hB hm₁ hB' hm₁' ht hBB
    (isSmoothJet_smoothJet w)
  generalize slicePotential P₁ ht₁ hB' hm₁' hC₁ hd₁ - slicePotential P₁ ht₁ hB hm₁ hC₁ hd₁ = Δ
    at h8 ⊢
  exact congrFun (hd₁.equalizer (cutF.continuous.comp (glueF.continuous.comp Δ.continuous))
    Δ.continuous (funext fun w => cut_glue_eq hi hcF hgF (K := {x | s x < t}) (fun x hx => by
      filter_upwards [(isOpen_lt hs continuous_const).mem_nhds hx] with y hy using hχ y hy)
        ((h8 w).mono fun x hx hxT => hx (not_lt.1 hxT)))) J

section Commutes

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
  {t : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}
  {χ : L → ℝ} {b : TwistedJets r V₀ he →L[ℝ] TwistedLp t W₀ 2 (frameVolume e)}
  {b' : TwistedJets r V₀ he' →L[ℝ] TwistedLp t W₀ 2 (frameVolume e')}
  {cut : TwistedJets r V₀ he →L[ℝ] TwistedJets r V₀ he'}
  {cutF : TwistedLp t W₀ 2 (frameVolume e) →L[ℝ] TwistedLp t W₀ 2 (frameVolume e')}

omit [SigmaCompactSpace M] [T2Space M] [SigmaCompactSpace L] [T2Space L] [Fintype G] in
/-- Operators which commute with cutting off without an error. -/
private theorem CommutesUpTo.eq (h : CommutesUpTo i χ b b' 0) (hc : CutsJets i χ cut)
    (hcF : CutsFunctions i χ cutF) (J : TwistedJets r V₀ he) : b' (cut J) = cutF (b J) :=
  sub_eq_zero.1 (norm_le_zero_iff.1 ((h J _ _ (hc J) (hcF _)).trans_eq (zero_mul _)))

end Commutes

section Cut

variable (h : IsLongNeck G e' e'' e i k s s' σ T) (hT : 0 < T) {D : ℝ}
  (hD : ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D)
  (hP : P.IsLocalOver fun y => max (-T) (min T (σ y)))
  (hP₁ : P₁.IsLocalOver fun x => max 0 (s x)) (hP₂ : P₂.IsLocalOver fun x => max 0 (s' x))
  (h₁ : P₁.IsCarriedBy P (fun x => max 0 (s x)) i)
  (h₂ : P₂.IsCarriedBy P (fun x => max 0 (s' x)) k) (ht : IsTwist e q) (ht₁ : IsTwist e' q)
  (ht₂ : IsTwist e'' q) (hC : IsEmbedded he q C) (hC₁ : IsEmbedded he' q C₁)
  (hC₂ : IsEmbedded he'' q C₂) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  (hd₁ : DenseRange (smoothJet (twistForm q) imaginaryForms he'))
  (hd₂ : DenseRange (smoothJet (twistForm q) imaginaryForms he''))

include h hT hD hP hP₁ hP₂ h₁ h₂

omit [T2Space R] [Fintype G] in
/-- The parts of order zero commute with cutting off and glueing. -/
private theorem commutesUpTo_halves (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hB : IsConnection I q B)
    (hm₁ : MemLp (deformationPotential he' B) ∞ (frameVolume e')) (hB₂ : IsConnection I q B₂)
    (hm₂ : MemLp (deformationPotential he'' B₂) ∞ (frameVolume e''))
    (hAB : ∀ x, s x < 3 / 2 * T → ∀ l, A l (i x) = B l x)
    (hAB₂ : ∀ x, s' x < 3 / 2 * T → ∀ l, A l (k x) = B₂ l x) :
    CommutesUpTo i (fun x => neckLeft (s x / T - 1)) (slicePotential P ht hA hm hC hd)
        (slicePotential P₁ ht₁ hB hm₁ hC₁ hd₁) 0 ∧
      CommutesUpTo i.symm (fun y => neckLeft (σ y / T)) (slicePotential P₁ ht₁ hB hm₁ hC₁ hd₁)
        (slicePotential P ht hA hm hC hd) 0 ∧
      CommutesUpTo k (fun x => neckRight (-(s' x / T - 1))) (slicePotential P ht hA hm hC hd)
        (slicePotential P₂ ht₂ hB₂ hm₂ hC₂ hd₂) 0 := by
  have hi := h.isTwistedCutoff_left hT hD
  have hk := h.isTwistedCutoff_right hT hD
  have hM := fun x y (hxy : max (-T) (min T (σ y)) = max (-T) (min T (σ x))) =>
    neck_eq_of_clamp_eq hT hxy
  have h3 : ∀ {u : ℝ}, 3 / 2 * T ≤ u → 3 / 2 ≤ u / T := fun h' => (le_div_iff₀ hT).2 h'
  refine ⟨?_, ?_, ?_⟩
  · exact commutesUpTo_slicePotential ht hA hm hC hd ht₁ hB hm₁ hC₁ hd₁ hi hP hP₁
      (fun x y hxy => (hM x y hxy).1) (fun x y hxy => (neck_eq_of_max_eq hT hxy).1) h₁ fun x hx =>
        hAB x (lt_of_not_ge fun h' => hx (neckLeft_eq_zero (by linarith [h3 h'])))
  · exact commutesUpTo_slicePotential ht₁ hB hm₁ hC₁ hd₁ ht hA hm hC hd hi.symm hP₁ hP
      (fun x y hxy => (neck_eq_of_max_eq hT hxy).1) (fun x y hxy => (hM x y hxy).1)
      (h₁.symm fun x hx y => h.left.clamp_eq hT hx) fun y hy => h.left.apply_symm hT hAB
        (lt_of_not_ge fun h' => hy (neckLeft_eq_zero h'))
  · exact commutesUpTo_slicePotential ht hA hm hC hd ht₂ hB₂ hm₂ hC₂ hd₂ hk hP hP₂
      (fun x y hxy => (hM x y hxy).2) (fun x y hxy => (neck_eq_of_max_eq hT hxy).2) h₂ fun x hx =>
        hAB₂ x (lt_of_not_ge fun h' => hx (neckRight_eq_zero (by linarith [h3 h'])))

omit [T2Space R] in
include ht₂ hC₂ hd₂ in
/-- **Changes on one half of a long neck.**  The connections `A` and `A'` agree with `B` and `B'` on
the left half, and both with `B₂` on the right half.  Then the linearised equations at `A` and `A'`
differ by an operator which is glued from the difference of those at `B` and `B'`. -/
theorem IsLongNeck.exists_sliceDeriv_sub_eq (hDT : D ≤ T) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hA' : IsConnection I q A')
    (hm' : MemLp (deformationPotential he A') ∞ (frameVolume e)) (hB : IsConnection I q B)
    (hm₁ : MemLp (deformationPotential he' B) ∞ (frameVolume e')) (hB' : IsConnection I q B')
    (hm₁' : MemLp (deformationPotential he' B') ∞ (frameVolume e')) (hB₂ : IsConnection I q B₂)
    (hm₂ : MemLp (deformationPotential he'' B₂) ∞ (frameVolume e''))
    (hAB : ∀ x, s x < 3 / 2 * T → ∀ l, A l (i x) = B l x)
    (hAB' : ∀ x, s x < 3 / 2 * T → ∀ l, A' l (i x) = B' l x)
    (hAB₂ : ∀ x, s' x < 3 / 2 * T → ∀ l, A l (k x) = B₂ l x)
    (hAB₂' : ∀ x, s' x < 3 / 2 * T → ∀ l, A' l (k x) = B₂ l x)
    (hBB : ∀ x, T / 2 ≤ s x → ∀ l, B' l x = B l x) :
    ∃ cut cutF glue glueF, IsPiece (sliceDeriv P ht hA hm hC hd 0)
        (sliceDeriv P₁ ht₁ hB hm₁ hC₁ hd₁ 0) cut cutF glue glueF (‖symbolSum‖ * (D / T)) ∧
      CutsJets i (fun x => neckLeft (s x / T - 1)) cut ∧
      CutsJets i.symm (fun y => neckLeft (σ y / T)) glue ∧
      sliceDeriv P ht hA' hm' hC hd 0 - sliceDeriv P ht hA hm hC hd 0 = glueF ∘L
        (sliceDeriv P₁ ht₁ hB' hm₁' hC₁ hd₁ 0 - sliceDeriv P₁ ht₁ hB hm₁ hC₁ hd₁ 0) ∘L cut ∧
      (sliceDeriv P₁ ht₁ hB' hm₁' hC₁ hd₁ 0 - sliceDeriv P₁ ht₁ hB hm₁ hC₁ hd₁ 0) ∘L cut ∘L glue =
        sliceDeriv P₁ ht₁ hB' hm₁' hC₁ hd₁ 0 - sliceDeriv P₁ ht₁ hB hm₁ hC₁ hd₁ 0 ∧
      sliceDeriv P₁ ht₁ hB' hm₁' hC₁ hd₁ 0 - sliceDeriv P₁ ht₁ hB hm₁ hC₁ hd₁ 0 = cutF ∘L
        (sliceDeriv P ht hA' hm' hC hd 0 - sliceDeriv P ht hA hm hC hd 0) ∘L glue := by
  have hi := h.isTwistedCutoff_left hT hD
  have hk := h.isTwistedCutoff_right hT hD
  obtain ⟨h1, h2, h3⟩ := commutesUpTo_halves h hT hD hP hP₁ hP₂ h₁ h₂ ht ht₁ ht₂ hC hC₁ hC₂ hd hd₁
    hd₂ hA hm hB hm₁ hB₂ hm₂ hAB hAB₂
  obtain ⟨h1', h2', h3'⟩ := commutesUpTo_halves h hT hD hP hP₁ hP₂ h₁ h₂ ht ht₁ ht₂ hC hC₁ hC₂ hd
    hd₁ hd₂ hA' hm' hB' hm₁' hB₂ hm₂ hAB' hAB₂'
  obtain ⟨cut, cutF, glue, glueF, hp, hc, hcF, hg, hgF⟩ := exists_isPiece
    (hasSymbol_sliceDeriv P ht hA hm hC hd) (hasSymbol_sliceDeriv P₁ ht₁ hB hm₁ hC₁ hd₁) ht ht₁ hi
    h1 h2 ((div_le_one hT).2 hDT)
  obtain ⟨cut₂, -, hc₂⟩ := hk.exists_cutJets (r := twistForm q) (V₀ := imaginaryForms) ht₂ he he''
  obtain ⟨cutF₂, -, hcF₂⟩ := hk.exists_cutLp (s := twistForm q) (W₀ := imaginaryForms)
  obtain ⟨glueF₂, -, hgF₂⟩ := hk.symm.exists_cutLp (s := twistForm q) (W₀ := imaginaryForms)
  rw [add_zero] at hp
  have h7 := cut_glue_slicePotential_sub hi hcF hgF h.time_left.contMDiff.continuous (half_pos hT)
    (fun x hx => by
      have h8 : s x / T < 1 / 2 := (div_lt_iff₀ hT).2 (lt_of_lt_of_eq hx (by ring))
      exact neckLeft_eq_one (by linarith)) hP₁ ht₁ hC₁ hd₁ hB hm₁ hB' hm₁' hBB
  refine ⟨cut, cutF, glue, glueF, hp, hc, hg, ?_⟩
  rw [sliceDeriv_sub_eq ht hC hd hA hm hA' hm', sliceDeriv_sub_eq ht₁ hC₁ hd₁ hB hm₁ hB' hm₁']
  generalize slicePotential P ht hA hm hC hd = b at h1 h2 h3 ⊢
  generalize slicePotential P ht hA' hm' hC hd = b' at h1' h2' h3' ⊢
  generalize slicePotential P₁ ht₁ hB hm₁ hC₁ hd₁ = b₁ at h1 h2 h7 ⊢
  generalize slicePotential P₁ ht₁ hB' hm₁' hC₁ hd₁ = b₁' at h1' h2' h7 ⊢
  generalize slicePotential P₂ ht₂ hB₂ hm₂ hC₂ hd₂ = b₂ at h3 h3'
  have h4 : ∀ J, (b₁' - b₁) (cut J) = cutF ((b' - b) J) := fun J =>
    (congrArg₂ (· - ·) (h1'.eq hc hcF J) (h1.eq hc hcF J)).trans (map_sub cutF _ _).symm
  have h5 : ∀ J, (b' - b) (glue J) = glueF ((b₁' - b₁) J) := fun J =>
    (congrArg₂ (· - ·) (h2'.eq hg hgF J) (h2.eq hg hgF J)).trans (map_sub glueF _ _).symm
  have h6 : ∀ J, cutF₂ ((b' - b) J) = 0 := fun J => (map_sub cutF₂ _ _).trans
    (sub_eq_zero.2 ((h3'.eq hc₂ hcF₂ J).symm.trans (h3.eq hc₂ hcF₂ J)))
  refine ⟨ContinuousLinearMap.ext fun J => ?_, ContinuousLinearMap.ext fun J => ?_,
    ContinuousLinearMap.ext fun J => ?_⟩
  · have h8 := glue_cut_add_functions hi hk (fun y => neckLeft_mul_self_add _) hcF hgF hcF₂ hgF₂
      ((b' - b) J)
    rw [h6, map_zero, add_zero] at h8
    exact h8.symm.trans (congrArg glueF (h4 J)).symm
  · exact (h4 _).trans ((congrArg cutF (h5 J)).trans (h7 J))
  · exact ((congrArg cutF (h5 J)).trans (h7 J)).symm

end Cut

end FurtherProofs.PropertyP
