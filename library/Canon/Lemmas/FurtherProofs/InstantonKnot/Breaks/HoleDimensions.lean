/-
Equations which are switched off on a thin set have no solutions of smaller dimension.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NearSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Hole

/-!
# Dimensions for perturbations with thin holes

The perturbation of an equation is switched off on a set of small volume, and there the metric moves
a little.  On the way there are no solutions of smaller dimensions than for the equation itself.

## Main result

* `FurtherProofs.InstantonKnot.Family.IsOver.exists_forall_hasDimensionsFrom`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F}
  {P : Family F Unit} {m : ℤ} {D : Set M}

/-- **Thin holes.**  Let the perturbation of the datum `P` be multiplied with `1 - c * χ` for a
function `χ` on a small part of `D`, and let the metric `G l` move a little where `χ` is one.  If it
only moves while `c` is one, the solutions do not have smaller dimensions than those for `P`. -/
theorem IsOver.exists_forall_hasDimensionsFrom (hP : P.IsOver W Q) (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 3) (hN : ∀ k, (N k).IsMorse)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hm : P.HasDimensionsFrom W univ m) (hD : IsCompact D) : ∃ δ > 0, ∀ χ : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) → tsupport χ ⊆ D →
      T.volume (tsupport χ) ≤ ENNReal.ofReal δ → Disjoint (tsupport χ) Q.support →
      ∀ {S : Set M} {G : ℝ → T.Stretch}, IsCompact S → (∀ x ∈ S, χ =ᶠ[𝓝 x] 1) →
      MetricFrame.IsSmoothFamily G → (∀ l x, ((G l).toFun x).PosDef) →
      (∀ l, ∀ x ∉ S, (G l).toFun x = (P.metric ()).toFun x) → G 0 = P.metric () →
      ∃ δ' > 0, ∀ (R : Family F ℝ) (t c l : ℝ), R.IsOver W Q → c ∈ Icc (0 : ℝ) 1 → |l| ≤ δ' →
        l = 0 ∨ c = 1 → R.metric t = G l →
        (∀ A, F.IsConnection A → ∀ x, R.term t A x = P.term () A x - c • χ x • P.term () A x) →
        R.HasDimensionsFrom W {t} (m + 1) := by
  obtain ⟨b, hb⟩ := P.exists_norm_term_le ()
  obtain ⟨δ, hδ, h⟩ := hP.exists_hasDimensionsFrom hE hE' hN hW (l₀ := ()) (D := D)
    (fun x d z hz _ => hm z hz (mem_univ _)) ⟨hD, fun x _ => .of_forall fun _ => rfl⟩ b ℝ
  refine ⟨δ, hδ, fun χ hχ h01 hχD hχv hχQ S G hS hχS hG hGp hGP hG0 => ?_⟩
  have hχc : HasCompactSupport χ := hD.of_isClosed_subset (isClosed_tsupport χ) hχD
  -- the perturbation is switched off a little
  have h1 (R : Family F ℝ) (t c : ℝ) (hR : R.IsOver W Q) (hc : c ∈ Icc (0 : ℝ) 1)
      (hRG : R.metric t = P.metric ()) (hRt : ∀ A, F.IsConnection A → ∀ x,
        R.term t A x = P.term () A x - c • χ x • P.term () A x) :
      R.HasDimensionsFrom W {t} (m + 1) := by
    have h2 := h.self_of_nhds R t (tsupport χ) hR.toIsCylindrical hRG hχD hχv fun A hA =>
      ⟨fun y hy => by simp [hRt A hA, image_eq_zero_of_notMem_tsupport hy], fun y => ?_⟩
    · simpa [finrank_zero_of_subsingleton (M := Unit)] using h2
    · rw [hRt A hA, sub_sub_cancel_left, norm_neg, norm_smul, norm_smul, ← mul_assoc]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hb.self_of_nhds A hA y)
      rw [Real.norm_of_nonneg hc.1, Real.norm_of_nonneg (h01 y).1]
      exact mul_le_one₀ hc.2 (h01 y).1 (h01 y).2
  -- the metric moves a little
  obtain ⟨R₀, hR₀, hR₀'⟩ := hP.exists_hole hS hG hGp hGP hχ hχc hχS hχQ (c := fun _ => 1)
    contDiff_const fun _ => .inl EventuallyEq.rfl
  obtain ⟨δ₁, hδ₁, h2⟩ := hR₀.exists_hasDimensionsFrom hE hE' hN hW
    (h1 R₀ 0 1 hR₀ (by simp) ((hR₀' 0).1.trans hG0) fun A _ => (hR₀' 0).2 A)
      (R₀.isRigidOn_empty 0) 0 ℝ
  obtain ⟨δ', hδ', h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨δ' / 2, half_pos hδ', fun R t c l hR hc hl hlc hRG hRt => ?_⟩
  rcases hlc with rfl | rfl
  · exact h1 R t c hR hc (hRG.trans hG0) hRt
  · have h4 := h3 (y := l) (by rw [dist_zero_right]; exact hl.trans_lt (half_lt_self hδ')) R t ∅
      hR.toIsCylindrical (hRG.trans (hR₀' l).1.symm) subset_rfl (by simp) fun A hA =>
        have h5 (y : M) : R.term t A y = R₀.term l A y := (hRt A hA y).trans ((hR₀' l).2 A y).symm
        ⟨fun y _ => h5 y, fun y => by simp [h5]⟩
    simpa using h4

end FurtherProofs.InstantonKnot.Family
