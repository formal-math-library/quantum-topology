/-
Relative signs of approximate solutions with insertions on manifolds with a long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfChange
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Insertions
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TruncatedSign

/-!
# Relative signs on long necks

Two approximate solutions on the left half of a manifold with a long neck are joined to the same
approximate solution on the right half.  Then the relative sign of the joined solutions is that of
the solutions on the left half.

## Main results

* `FurtherProofs.PropertyP.IsLongNeck.exists_relSign_eq`: the relative signs.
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
  {P₂ : Perturbation (I := I) e'' q} {A : Bool → Fin 4 → M → ℍ[ℝ]} {B : Bool → Fin 4 → L → ℍ[ℝ]}
  {B₂ : Fin 4 → R → ℍ[ℝ]} {K₀ K₁ K₂ K c ε δ : ℝ≥0}
  {ι₁ ι₂ κ Φ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ] [NormedAddCommGroup Φ]
  [NormedSpace ℂ Φ] [FiniteDimensional ℂ Φ] {C : Insertions e G (ι₁ ⊕ ι₂) κ Φ}
  {C₁ : Insertions e' G ι₁ κ Φ} {C₂ : Insertions e'' G ι₂ κ Φ} {ψ₁ : Bool → (ι₁ → ℍ[ℝ]) → ι₁ → L}
  {ψ₂ : (ι₂ → ℍ[ℝ]) → ι₂ → R} {ψ : Bool → (ι₁ ⊕ ι₂ → ℍ[ℝ]) → ι₁ ⊕ ι₂ → M}
  {l₁ : Bool → TwistedJets (twistForm q) imaginaryForms he' →L[ℝ] ι₁ → ℍ[ℝ] × Φ}
  {l₂ : TwistedJets (twistForm q) imaginaryForms he'' →L[ℝ] ι₂ → ℍ[ℝ] × Φ}

/-- **Relative signs on a long neck.** -/
theorem IsLongNeck.exists_relSign_eq (h : IsLongNeck G e' e'' e i k s s' σ T) {D : ℝ}
    (hD : ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D)
    (hP : P.IsLocalOver fun y => max (-T) (min T (σ y)))
    (hP₁ : P₁.IsLocalOver fun x => max 0 (s x)) (hP₂ : P₂.IsLocalOver fun x => max 0 (s' x))
    (h₁ : P₁.IsCarriedBy P (fun x => max 0 (s x)) i)
    (h₂ : P₂.IsCarriedBy P (fun x => max 0 (s' x)) k) (hPK : P.majorant.bound ≤ 4 * K)
    (ht : IsTwist e q) (ht₁ : IsTwist e' q) (ht₂ : IsTwist e'' q) (hK₀ : IsEmbedded he q K₀)
    (hK₁ : IsEmbedded he' q K₁) (hK₂ : IsEmbedded he'' q K₂)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hd₁ : DenseRange (smoothJet (twistForm q) imaginaryForms he'))
    (hd₂ : DenseRange (smoothJet (twistForm q) imaginaryForms he''))
    (hA : ∀ j, IsConnection I q (A j))
    (hC : C.IsAdmissible P) (hC₁ : C₁.IsAdmissible P₁) (hC₂ : C₂.IsAdmissible P₂)
    (hrun₁ : ∀ a k, ∀ y ∈ (C₁.path a k).source, ∀ s, (C₁.path a k).point (s, y) ∈ C₁.region a)
    (hrun₂ : ∀ a k, ∀ y ∈ (C₂.path a k).source, ∀ s, (C₂.path a k).point (s, y) ∈ C₂.region a)
    (hi : C₁.IsImage i .inl C) (hk : C₂.IsImage k .inr C)
    (hs₁ : ∀ x ∈ ⋃ a, C₁.region a, s x < T / 2) (hs₂ : ∀ x ∈ ⋃ a, C₂.region a, s' x < T / 2)
    (hB : ∀ j, IsApproximateInsertion he' P₁ C₁ (B j) (ψ₁ j) (l₁ j) K c ε δ)
    (hB₂ : IsApproximateInsertion he'' P₂ C₂ B₂ ψ₂ l₂ K c ε δ)
    (hAB : ∀ j x, s x < 3 / 2 * T → ∀ l, A j l (i x) = B j l x)
    (hAB₂ : ∀ j x, s' x < 3 / 2 * T → ∀ l, A j l (k x) = B₂ l x)
    (hBB : ∀ x, T / 2 ≤ s x → ∀ l, B true l x = B false l x)
    (hψ₁ : ∀ j v a, ψ j v (.inl a) = i (ψ₁ j (fun b => v (.inl b)) a))
    (hψ₂ : ∀ j v a, ψ j v (.inr a) = k (ψ₂ (fun b => v (.inr b)) a))
    (hT : 1 + D + 16 * D * K + 8 * (c * (‖symbolSum‖ * D)) < T)
    (hTδ : 128 * (c ^ 2 * (‖symbolSum‖ * D)) ≤ δ * T) {β : ℝ} (hβ : 0 < β)
    (hTβ : 4 * β ^ 2 * (c + 1) ^ 2 * (8 * c + 1) * (‖symbolSum‖ * D) < T) :
    ∃ l : Bool → TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι₁ ⊕ ι₂ → ℍ[ℝ] × Φ,
      (∀ j, IsApproximateInsertion he P C (A j) (ψ j) (l j) (4 * K) (8 * c) (ε + ε) (δ / 4)) ∧
      ∀ S S' S₁ S₁', IsLinearization he P (A false) S → IsLinearization he P (A true) S' →
        IsLinearization he' P₁ (B false) S₁ → IsLinearization he' P₁ (B true) S₁' →
        ‖border S₁ (l₁ false) (C₁.derivPoints q (B false) (ψ₁ false 0))‖ ≤ β →
        ‖border S₁' (l₁ true) (C₁.derivPoints q (B true) (ψ₁ true 0))‖ ≤ β →
        S' - S ∈ approximable _ _ → S₁' - S₁ ∈ approximable _ _ ∧
          relSign (border S (l false) (C.derivPoints q (A false) (ψ false 0)))
              (border S' (l true) (C.derivPoints q (A true) (ψ true 0))) =
            relSign (border S₁ (l₁ false) (C₁.derivPoints q (B false) (ψ₁ false 0)))
              (border S₁' (l₁ true) (C₁.derivPoints q (B true) (ψ₁ true 0))) := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complexToReal Φ
  have := FiniteDimensional.complete ℂ Φ
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0).1
  have hT1 : 0 ≤ 16 * D * K := by positivity
  have hT2 : 0 ≤ 8 * (c * (‖symbolSum‖ * D)) := by positivity
  have hT0 : 0 < T := by linarith
  have hDT : D ≤ T := by linarith
  have key := fun j => h.exists_isApproximateInsertion hD hP hP₁ hP₂ h₁ h₂ hPK ht ht₁ ht₂ hK₀ hK₁
    hK₂ hd hd₁ hd₂ (hA j) hC hC₁ hC₂ hrun₁ hrun₂ hi hk hs₁ hs₂ (hB j) hB₂ (hAB j) (hAB₂ j) (hψ₁ j)
    (hψ₂ j) hT hTδ
  choose cut₁ cut₂ l hcut₁ hcut₂ hl hA' using key
  have hm := fun j => (hA' j).isSliceBound.memLp_deformationPotential (hA j)
  have hm₁ := fun j => (hB j).isSliceBound.memLp_deformationPotential (hB j).isConnection
  have h3 := h.exists_sliceDeriv_sub_eq hT0 hD hP hP₁ hP₂ h₁ h₂ ht ht₁ ht₂ hK₀ hK₁ hK₂ hd hd₁ hd₂
    hDT (hA false) (hm false) (hA true) (hm true) (hB false).isConnection (hm₁ false)
    (hB true).isConnection (hm₁ true) hB₂.isConnection
    (hB₂.isSliceBound.memLp_deformationPotential hB₂.isConnection) (hAB false) (hAB true)
    (hAB₂ false) (hAB₂ true) hBB
  refine ⟨l, hA', fun S S' S₁ S₁' hS hS' hS₁ hS₁' hβ₁ hβ₁' hSS => ?_⟩
  rw [← hS.eq hd (isLinearization_sliceDeriv ht (hA false) (hm false) hK₀ hd),
    ← hS'.eq hd (isLinearization_sliceDeriv ht (hA true) (hm true) hK₀ hd),
    ← hS₁.eq hd₁ (isLinearization_sliceDeriv ht₁ (hB false).isConnection (hm₁ false) hK₁ hd₁),
    ← hS₁'.eq hd₁ (isLinearization_sliceDeriv ht₁ (hB true).isConnection (hm₁ true) hK₁ hd₁)] at h3
  obtain ⟨cut, cutF, glue, glueF, hp, hcut, hglue, hDD, hDg, hDc⟩ := h3
  have hSS₁ : S₁' - S₁ ∈ approximable _ _ :=
    hDc ▸ comp_mem_approximable cutF (mem_approximable_comp hSS glue)
  have hc₁ : ∀ j, cut₁ j = cut := fun j => ContinuousLinearMap.ext fun J =>
    Subtype.ext (Subtype.ext (Lp.ext ((hcut₁ j J).trans (hcut J).symm)))
  have hc₂ : cut₂ true = cut₂ false := ContinuousLinearMap.ext fun J =>
    Subtype.ext (Subtype.ext (Lp.ext ((hcut₂ true J).trans (hcut₂ false J).symm)))
  simp only [hc₁] at hl
  have hj₁ := h.isTwistedCutoff_left hT0 hD
  have hj₂ := h.isTwistedCutoff_right hT0 hD
  have hχ₁ : ∀ x ∈ ⋃ a, C₁.region a, (fun x => neckLeft (s x / T - 1)) =ᶠ[𝓝 x] fun _ => 1 :=
    fun x hx => by
      filter_upwards [(isOpen_lt h.time_left.contMDiff.continuous continuous_const).mem_nhds
        (hs₁ x hx)] with y hy
      have h4 : s y / T < 1 / 2 := (div_lt_iff₀ hT0).2 (lt_of_lt_of_eq hy (by ring))
      exact neckLeft_eq_one (by linarith)
  have hχ₂ : ∀ x ∈ ⋃ a, C₂.region a, (fun x => neckRight (-(s' x / T - 1))) =ᶠ[𝓝 x] fun _ => 1 :=
    fun x hx => by
      filter_upwards [(isOpen_lt h.time_right.contMDiff.continuous continuous_const).mem_nhds
        (hs₂ x hx)] with y hy
      have h4 : s' y / T < 1 / 2 := (div_lt_iff₀ hT0).2 (lt_of_lt_of_eq hy (by ring))
      exact neckRight_eq_one (by linarith)
  have hside₁ := fun j => (hB j).of_image (he := he) h.left.identification hC hC₁ hrun₁ hi
    (fun x hx => h.left.source_eq.superset ((hs₁ x hx).trans (by linarith))) (hA j)
    (fun x hx => hAB j x ((hs₁ x hx).trans (by linarith))) (hψ₁ j)
  have hside₂ := fun j => hB₂.of_image (he := he) h.right.identification hC hC₂ hrun₂ hk
    (fun x hx => h.right.source_eq.superset ((hs₂ x hx).trans (by linarith))) (hA j)
    (fun x hx => hAB₂ j x ((hs₂ x hx).trans (by linarith))) (hψ₂ j)
  have hglue₁ := fun j J => sub_eq_zero.1 ((map_sub (l₁ j) _ _).symm.trans
    ((hB j).eq_zero (cut_glue_jet_eq hj₁ hcut hglue hχ₁ J)))
  have hU := (hA' false).isInvertible_border hd hS
  have hV := (hB false).isInvertible_border hd₁ hS₁
  have hV' := (hB true).isInvertible_border hd₁ hS₁'
  refine ⟨hSS₁, relSign_border_eq_of_cut hDD hDg (hcut.norm_le_two hj₁ ht₁ ((div_le_one hT0).2 hDT))
    hp.comm_glue (fun J a => (hl false J).1 a) (fun J a => (hl true J).1 a)
    (fun J a => ((hl true J).2 a).trans (by rw [(hl false J).2, hc₂])) (fun J a => ?_)
    (hglue₁ false) (hglue₁ true) (fun w a => (hside₁ false a).2.2.2 w)
    (fun w a => (hside₁ true a).2.2.2 w)
    (fun w a => ((hside₂ true a).2.2.2 w).trans ((hside₂ false a).2.2.2 w).symm)
    (fun w a hw => ?_) hU.1 ((hA' true).isInvertible_border hd hS').1 hV.1 hV'.1
    (border_sub_mem_approximable hSS₁ _ _ _ _) hβ (c := c + 1) (by positivity) (c' := 8 * c + 1)
    (by positivity) (by positivity) (fun x => ContinuousLinearMap.le_of_opNorm_le _ hβ₁ x)
    (fun x => ContinuousLinearMap.le_of_opNorm_le _ hβ₁' x) (fun x => ?_) hV.2 hV'.2 ?_⟩
  · exact ((hl false _).2 a).trans (congrFun (hB₂.eq_zero (cut_glue_jet_eq_zero hj₂
      (fun y => (add_comm _ _).trans (neckLeft_mul_self_add (σ y / T))) (hcut₂ false) hglue hχ₂
        J)) a)
  · rw [(hside₂ false a).2.2.2, show (fun b => w (.inr b)) = 0 from funext hw, map_zero]
    rfl
  · exact_mod_cast hU.2 x
  · rw [← mul_div_assoc, ← mul_div_assoc, div_lt_one hT0]
    exact hTβ

end FurtherProofs.PropertyP
