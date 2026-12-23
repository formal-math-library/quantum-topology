/-
Problems which are regular up to a dimension.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.FurtherParameter
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations

/-!
# Regular problems

A problem is regular up to the dimension `k` if its linearised problems at solutions are onto where
their index is at most `k`.  Then it has no solutions of negative dimension.

## Main definition

* `FurtherProofs.InstantonKnot.Problem.IsRegularTo P K k`: the solutions in `K` are regular up to
  the dimension `k`.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsRegularTo.nonneg`: no dimension is negative.
* `FurtherProofs.InstantonKnot.Problem.IsRegularTo.isRegular`: solutions of dimension zero.
* `FurtherProofs.InstantonKnot.Problem.HasDimension.of_level`: a condition lowers the dimension.
* `FurtherProofs.InstantonKnot.Problem.AgreesNear.isRegularTo_iff`: problems with a parameter on
  which they do not depend.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Function

namespace FurtherProofs.InstantonKnot

/-- Without a real condition the index of an operator is larger by one. -/
private theorem isFredholm_fst_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : X →L[ℝ] Y × ℝ} (hL : L.IsFredholm) :
    (.fst ℝ Y ℝ ∘L L).IsFredholm ∧
      (.fst ℝ Y ℝ ∘L L).toLinearMap.index = L.toLinearMap.index + 1 := by
  obtain ⟨v, hv⟩ := hL.exists_isQuasiInverse
  set f := LinearMap.fst ℝ Y ℝ
  have h0 : (LinearMap.inl ℝ Y ℝ).IsQuasiInverse f := by
    refine ⟨LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_,
      LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_⟩
    · refine (congrArg LinearMap.HasFiniteRange (LinearMap.ext fun x => ?_)).mpr
        ((LinearMap.HasFiniteRange.of_finite_dom (f := -LinearMap.inr ℝ Y ℝ)).comp_right
          (LinearMap.snd ℝ Y ℝ))
      refine Prod.ext ?_ ?_ <;> simp [f]
    · exact (congrArg LinearMap.HasFiniteRange (sub_eq_zero.2 rfl)).mpr .zero
  have hF : (.fst ℝ Y ℝ ∘L L).IsFredholm :=
    .of_isQuasiInverse (v := v ∘L .inl ℝ Y ℝ) (hv.comp h0)
  refine ⟨hF, ?_⟩
  have e : f.ker ≃ₗ[ℝ] ℝ := (LinearEquiv.ofEq _ _ (LinearMap.ker_fst ℝ Y ℝ)).trans
    (LinearEquiv.ofInjective (LinearMap.inr ℝ Y ℝ) LinearMap.inr_injective).symm
  have hf : Surjective f := Prod.fst_surjective
  have h1 : FiniteDimensional ℝ f.ker := e.symm.finiteDimensional
  have h2 : FiniteDimensional ℝ (Y ⧸ f.range) := by
    rw [LinearMap.range_eq_top.2 hf]
    infer_instance
  have h3 : FiniteDimensional ℝ L.toLinearMap.ker := hL.finite_ker
  have h4 : FiniteDimensional ℝ ((Y × ℝ) ⧸ L.toLinearMap.range) := hL.finite_coker
  refine (LinearMap.index_comp (f := L.toLinearMap) f).trans ?_
  rw [LinearMap.index_of_surjective hf, e.finrank_eq, Module.finrank_self, Nat.cast_one, add_comm]

namespace Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The linearised problems at the solutions in `K` are onto where their index is at most `k`. -/
def IsRegularTo (P : Problem 𝒯 Λ Φ) (K : Set (Λ × (M → V))) (k : ℤ) : Prop :=
  ∀ z ∈ P.solutions K, ∀ L, P.IsLinearization z L → L.IsFredholm → L.toLinearMap.index ≤ k →
    Surjective L

variable {P : Problem 𝒯 Λ Φ} {K K' : Set (Λ × (M → V))} {k d : ℤ} {z : Λ × (M → V)}

namespace IsRegularTo

theorem mono (h : P.IsRegularTo K k) (hK : K' ⊆ K) : P.IsRegularTo K' k :=
  fun z hz => h z ⟨hz.1, hK hz.2⟩

/-- **No dimension is negative.** -/
theorem nonneg (h : P.IsRegularTo K k) (hz : z ∈ P.solutions K) (hd : P.HasDimension z d)
    (hk : d ≤ k) : 0 ≤ d := by
  obtain ⟨L, hL, hF, rfl⟩ := hd
  rw [LinearMap.index_of_surjective (f := L.toLinearMap) (h z hz L hL hF hk)]
  exact Nat.cast_nonneg _

/-- **Solutions of dimension zero** are regular. -/
theorem isRegular [CompleteSpace Λ] [CompleteSpace Φ] (h : P.IsRegularTo K k)
    (hz : z ∈ P.solutions K) (hd : P.HasDimension z 0) (hk : 0 ≤ k) : P.IsRegular z := by
  obtain ⟨L, hL, hF, h0⟩ := hd
  have h1 := h z hz L hL hF (h0.trans_le hk)
  have h2 : FiniteDimensional ℝ L.toLinearMap.ker := hF.finite_ker
  rw [LinearMap.index_of_surjective (f := L.toLinearMap) h1, Nat.cast_eq_zero,
    Submodule.finrank_eq_zero] at h0
  exact ⟨L, hL, .ofBijective L h0 (LinearMap.range_eq_top.2 h1), rfl⟩

end IsRegularTo

theorem IsRegular.hasDimension (h : P.IsRegular z) : P.HasDimension z 0 := by
  obtain ⟨L, hL, e, rfl⟩ := h
  exact ⟨_, hL, .of_isQuasiInverse (v := e.symm) e.isQuasiInverse,
    LinearEquiv.index_eq_zero (e := e.toLinearEquiv)⟩

/-- **A condition lowers the dimension** by one. -/
theorem HasDimension.of_level {u : Λ → (M → V) → ℝ} {a : ℝ} (h : (P.level u a).HasDimension z d) :
    P.HasDimension z (d + 1) := by
  obtain ⟨L, hL, hF, rfl⟩ := h
  let e := ContinuousLinearEquiv.prodAssoc ℝ (Lp D 2 T.volume) Φ ℝ
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_equiv_comp hF (.refl ℝ _) e.symm
  obtain ⟨h3, h4⟩ := isFredholm_fst_comp h1
  exact ⟨_, hL.of_level, h3, h4.trans (congrArg (· + 1) h2)⟩

variable {R : Problem 𝒯 (Λ × ℝ) Φ} {l : Λ} {t : ℝ} {A : M → V}

/-- **A parameter on which the problem does not depend** raises the dimension by one. -/
theorem AgreesNear.isRegularTo_iff (h : R.AgreesNear (P.comp Prod.fst) (l, t)) :
    R.IsRegularTo {((l, t), A)} (k + 1) ↔ P.IsRegularTo {(l, A)} k := by
  have h1 {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hL : P.IsLinearization (l, A) L) :
      R.IsLinearization ((l, t), A)
        (L ∘L (ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ 𝒯.bundle.jets)) := by
    obtain ⟨L', hL', h'⟩ := (h.exists_isLinearization_iff (p := fun L' =>
      L' = L ∘L (ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ 𝒯.bundle.jets))).2 ⟨L, hL, rfl⟩
    exact h' ▸ hL'
  refine ⟨fun hR z hz L hL hF hk y => ?_, fun hP z hz L hL hF hk y => ?_⟩
  · obtain ⟨hz, rfl⟩ := hz
    obtain ⟨L', hL', hF', hk'⟩ := h.hasDimension_iff.2 ⟨L, hL, hF, rfl⟩
    obtain rfl := hL'.eq (h1 hL)
    obtain ⟨x, hx⟩ := hR _ ⟨h.isSolution_iff.2 hz, rfl⟩ _ hL' hF'
      (hk'.trans_le (by gcongr)) y
    exact ⟨_, hx⟩
  · obtain ⟨hz, rfl⟩ := hz
    obtain ⟨L', hL', hF', hk'⟩ := h.hasDimension_iff.1
      ⟨L, hL, hF, (sub_add_cancel L.toLinearMap.index 1).symm⟩
    obtain rfl := hL.eq (h1 hL')
    obtain ⟨x, hx⟩ := hP _ ⟨h.isSolution_iff.1 hz, rfl⟩ _ hL' hF' (by rw [hk']; linarith) y
    exact ⟨((x.1, 0), x.2), hx⟩

end Problem

end FurtherProofs.InstantonKnot
