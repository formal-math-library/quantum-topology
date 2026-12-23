/-
Products of functions in the Sobolev norms of framed manifolds of dimension four.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SobolevSize
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Powers

/-!
# Products in dimension four

In dimension four a function with one derivative in `L²` lies in `L⁴`, so the product of two
functions with `k + 1` derivatives in `L²` has `k` derivatives in `L²`.

## Main results

* `FurtherProofs.MonopoleKnot.exists_sobolevSize_smul_le`: cut-offs.
* `FurtherProofs.MonopoleKnot.exists_eLpNorm_four_le`: from `L²_1` to `L⁴`.
* `FurtherProofs.MonopoleKnot.exists_sobolevSize_bilin_le`: products.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [T2Space M] [FiniteDimensional ℝ V] in
/-- The norm of a function with support in `K` is the norm over `K`. -/
theorem sobolevSize_univ_of_tsupport_subset {K : Set M} {f : M → V} (h : tsupport f ⊆ K) (k : ℕ) :
    sobolevSize e univ k f = sobolevSize e K k f := by
  induction k generalizing f with
  | zero =>
    rw [sobolevSize_zero, sobolevSize_zero, Measure.restrict_univ,
      eLpNorm_restrict_eq_of_support_subset (subset_closure.trans h)]
  | succ k ih =>
    refine congrArg₂ (· + ·) (ih h) (Finset.sum_congr rfl fun i _ ↦ ih ?_)
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)).trans h
    by_contra hx'
    exact hx (frameDeriv_eq_zero_of_notMem_tsupport e i hx')

/-- Multiplication by a cut-off with compact support in `K` is bounded by the norm over `K`. -/
theorem exists_sobolevSize_smul_le (he : IsLocalFrameOn I E ∞ e univ) {K : Set M}
    (hK : IsCompact K) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hs : tsupport χ ⊆ K) (k : ℕ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ C : ℝ≥0, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      sobolevSize e univ k (fun x ↦ χ x • f x) ≤ C * sobolevSize e K k f := by
  obtain ⟨C, hC⟩ := exists_sobolevSize_apply_le he hK
    (hχ.smul (contMDiff_const (c := ContinuousLinearMap.id ℝ V))) k
  exact ⟨C, fun f hf ↦ (sobolevSize_univ_of_tsupport_subset
    ((closure_mono (Function.support_smul_subset_left χ f)).trans hs) k).trans_le (hC f hf)⟩

variable [BoundarylessManifold I M] [SigmaCompactSpace M]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {K K' : Set M}

/-- From `L²_1` to `L⁴` in dimension four, for functions with values in a Euclidean space. -/
private theorem exists_eLpNorm_four_le_of_inner (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hE : finrank ℝ E = 4)
    (he : IsLocalFrameOn I E ∞ e univ) (hK : IsCompact K) (hK' : IsCompact K')
    (h : K ⊆ interior K') :
    ∃ C : ℝ≥0, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      eLpNorm f 4 ((frameVolume e).restrict K) ≤ C * sobolevSize e K' 1 f := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨χ, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed h
  have hχs : tsupport χ ⊆ K' := closure_minimal (Function.support_subset_iff'.2 hχ0) hK'.isClosed
  obtain ⟨S, hS⟩ := PropertyP.exists_isSobolevPiece_of_isCompact hE he hK'
  obtain ⟨C, hC⟩ := exists_sobolevSize_smul_le he hK' χ.contMDiff hχs 1 V
  refine ⟨(S + 1) * C, fun f hf ↦ ?_⟩
  have hsub := (closure_mono (Function.support_smul_subset_left χ f)).trans hχs
  calc eLpNorm f 4 ((frameVolume e).restrict K)
      = eLpNorm (fun x ↦ χ x • f x) 4 ((frameVolume e).restrict K) :=
        eLpNorm_congr_ae ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx ↦ by
          simp [hχ1.self_of_nhdsSet x hx]))
    _ ≤ eLpNorm (fun x ↦ χ x • f x) 4 (frameVolume e) := eLpNorm_restrict_le _ _ _ _
    _ ≤ (S + 1) * PropertyP.jetNorm e 2 fun x ↦ χ x • f x :=
        hS.eLpNorm_four_le_jetNorm he (χ.contMDiff.smul hf) (hK'.of_isClosed_subset
          (isClosed_tsupport _) hsub) hsub
    _ = (S + 1) * sobolevSize e univ 1 fun x ↦ χ x • f x := by
        simp [PropertyP.jetNorm, sobolevSize_succ, sobolevSize_zero]
    _ ≤ (S + 1) * (C * sobolevSize e K' 1 f) := by gcongr; exact hC f hf
    _ = _ := by push_cast; ring

variable (V) in
/-- **From `L²_1` to `L⁴`** in dimension four, over compact sets. -/
theorem exists_eLpNorm_four_le (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    (hK : IsCompact K) (hK' : IsCompact K') (h : K ⊆ interior K') :
    ∃ C : ℝ≥0, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      eLpNorm f 4 ((frameVolume e).restrict K) ≤ C * sobolevSize e K' 1 f := by
  set L := toEuclidean (E := V)
  obtain ⟨C, hC⟩ := exists_eLpNorm_four_le_of_inner (EuclideanSpace ℝ (Fin (finrank ℝ V)))
    hE he hK hK' h
  obtain ⟨D, hD⟩ := exists_sobolevSize_apply_le he hK'
    (contMDiff_const (c := (L : V →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V))))) 1
  refine ⟨‖(L.symm : EuclideanSpace ℝ (Fin (finrank ℝ V)) →L[ℝ] V)‖₊ * (C * D), fun f hf ↦ ?_⟩
  calc eLpNorm f 4 ((frameVolume e).restrict K)
      ≤ ‖(L.symm : EuclideanSpace ℝ (Fin (finrank ℝ V)) →L[ℝ] V)‖₊ *
          eLpNorm (fun x ↦ L (f x)) 4 ((frameVolume e).restrict K) :=
        eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x ↦ by
          simpa using (L.symm : EuclideanSpace ℝ (Fin (finrank ℝ V)) →L[ℝ] V).le_opNNNorm
            (L (f x))) 4
    _ ≤ ‖(L.symm : EuclideanSpace ℝ (Fin (finrank ℝ V)) →L[ℝ] V)‖₊ *
          (C * (D * sobolevSize e K' 1 f)) := by
        gcongr
        exact (hC _ (L.contDiff.contMDiff.comp hf)).trans (mul_le_mul' le_rfl (hD f hf))
    _ = _ := by push_cast; ring

/-- **Products lose one order** in dimension four. -/
theorem exists_sobolevSize_bilin_le (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    (B : V →L[ℝ] V' →L[ℝ] W) (hK : IsCompact K) (hK' : IsCompact K') (h : K ⊆ interior K')
    (k : ℕ) : ∃ C : ℝ≥0, ∀ f f', ContMDiff I 𝓘(ℝ, V) ∞ f → ContMDiff I 𝓘(ℝ, V') ∞ f' →
      sobolevSize e K k (fun x ↦ B (f x) (f' x)) ≤
        C * sobolevSize e K' (k + 1) f * sobolevSize e K' (k + 1) f' := by
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := exists_eLpNorm_four_le V hE he hK hK' h
    obtain ⟨C', hC'⟩ := exists_eLpNorm_four_le V' hE he hK hK' h
    refine ⟨‖B‖.toNNReal * C * C', fun f f' hf hf' ↦ ?_⟩
    refine (SobolevEmbedding.eLpNorm_bilin_coeff_le (B := fun _ ↦ B) (fun _ ↦ le_rfl)
      hf.continuous.aestronglyMeasurable hf'.continuous.aestronglyMeasurable).trans ?_
    refine (mul_le_mul' (mul_le_mul' le_rfl (hC f hf)) (hC' f' hf')).trans_eq ?_
    push_cast
    ring
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C + ∑ _i : ι, (C + C), fun f f' hf hf' ↦ ?_⟩
    have hd {u : M → V} (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) (i : ι) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu
    have hd' {u : M → V'} (hu : ContMDiff I 𝓘(ℝ, V') ∞ u) (i : ι) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu
    have h1 (i : ι) : frameDeriv e i (fun x ↦ B (f x) (f' x)) =
        fun x ↦ B (frameDeriv e i f x) (f' x) + B (f x) (frameDeriv e i f' x) := funext fun x ↦
      frameDeriv_fun_bilin e i B (hf.mdifferentiableAt (by simp)) (hf'.mdifferentiableAt (by simp))
    rw [sobolevSize_succ]
    simp only [h1]
    push_cast
    rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    refine add_le_add ((hC f f' hf hf').trans ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
    · gcongr <;> exact sobolevSize_le_succ
    · rw [add_mul, add_mul]
      refine (sobolevSize_add_le he (contMDiff_bilin B (hd hf i) hf')
        (contMDiff_bilin B hf (hd' hf' i))).trans (add_le_add ?_ ?_)
      · refine (hC _ _ (hd hf i) hf').trans ?_
        gcongr
        · exact sobolevSize_frameDeriv_le i
        · exact sobolevSize_le_succ
      · refine (hC _ _ hf (hd' hf' i)).trans ?_
        gcongr
        · exact sobolevSize_le_succ
        · exact sobolevSize_frameDeriv_le i

end FurtherProofs.MonopoleKnot
