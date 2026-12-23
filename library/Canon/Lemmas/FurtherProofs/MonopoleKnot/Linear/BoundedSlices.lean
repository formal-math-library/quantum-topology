/-
Derivatives of tame perturbations along bounded fields on a neck.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Bounded
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Centre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.PathOrders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceDerivative

/-!
# Perturbations along bounded fields

On a neck consider a field which is bounded with all derivatives.  Its slices are bounded with all
derivatives, and so they are precompact.  Hence the derivatives of a tame perturbation at the slices
are bounded by one constant for the norm of square-integrable pairs, also if the neck is long.

## Main results

* `FurtherProofs.MonopoleKnot.exists_fieldNorm_le_of_supSize_le`: sets of pairs on the slice.
* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.IsConstantFarOut.exists_fieldNorm_le`: fields
  on a neck.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold MonopoleFloer Filter MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Slice

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **The derivatives of a tame perturbation** are bounded on sets of pairs that are bounded with
all derivatives. -/
theorem exists_fieldNorm_le_of_supSize_le (hq : IsTame he u q) {Z : Set (MonopoleFloer.Field Y)}
    (hZ : ∀ z ∈ Z, IsSmoothField z)
    (h : ∀ m, ∃ D : ℝ≥0, ∀ z ∈ Z, supSize e univ m (fun y => (z.1 y, z.2 y)) ≤ D) :
    ∃ C : ℝ, ∀ z ∈ Z, ∀ x, IsSmoothField x →
      fieldNorm e 0 (fieldDerivative q ![x] z) ≤ C * fieldNorm e 0 x := by
  by_contra! hcon
  choose z hz x hx hlt using fun n : ℕ => hcon n
  have hc (n : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ fun y => fieldToPair ((z n).1 y, (z n).2 y) :=
    fieldToPair.contMDiff.comp ((hZ _ (hz n)).1.prodMk_space (hZ _ (hz n)).2)
  obtain ⟨φ, hφ, w, hw, hlim⟩ := exists_subseq_tendsToPath he (a := 0) (b := 1)
    (z := fun n _ => z n) (fun n => isSmoothFamily_const (hZ _ (hz n))) fun k => by
      obtain ⟨D, hD⟩ := h k
      obtain ⟨C, hC⟩ := exists_sobolevSize_le (isLocalFrameOn_cylinderFrame he)
        (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (0 - 1 : ℝ) (1 + 1) ×ˢ (univ : Set Y)))
        k PairSpace
      refine ⟨C * (‖fieldToPair‖₊ * D), fun n => (hC _ ((hc n).comp contMDiff_snd)).trans ?_⟩
      rw [ENNReal.coe_mul, ENNReal.coe_mul]
      exact mul_le_mul_right ((supSize_comp_snd_le he (hc n) _ k).trans
        ((supSize_clm_le he fieldToPair ((hZ _ (hz n)).1.prodMk_space (hZ _ (hz n)).2)).trans
          (mul_le_mul_right (hD _ (hz n)) _))) _
  obtain ⟨ε, hε, C, hC⟩ := exists_le_of_extendsContinuously he hq.smooth
    (hq.derivative_sobolev 2 le_rfl 0 (Nat.zero_le _) 0) (isSmoothField_slice hw 0)
  have h1 := hlim.eventually_fieldNorm_le he (fun n => isSmoothFamily_const (hZ _ (hz (φ n)))) hw
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (zero_add 1).le 2 hε
  obtain ⟨n, h2, h3⟩ := (h1.and (eventually_ge_atTop ⌈C⌉₊)).exists
  have h4 := hC _ (hZ _ (hz (φ n))) (h2 0 (left_mem_Icc.2 zero_le_one)) ![x (φ n)] fun i => by
    fin_cases i; exact hx _
  have h5 : C ≤ φ n := (Nat.le_ceil C).trans (Nat.cast_le.2 (h3.trans (hφ.le_apply)))
  have h6 := hlt (φ n)
  rw [Fin.prod_univ_one] at h4
  exact h6.not_ge (h4.trans ((congrArg (C * ·) (pathNormNat_const 0 _)).trans_le
    (mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _))))

end Slice

/-- The norm over a set is bounded by those at its points. -/
private theorem supSize_le_of_forall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ι → (x : M) → TangentSpace I x} {K : Set M} {k : ℕ} {f : M → V} {B : ℝ≥0∞}
    (h : ∀ x ∈ K, supSize e {x} k f ≤ B) : supSize e K k f ≤ (1 + Fintype.card ι) ^ k * B := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero, one_mul]
    exact iSup₂_le fun x hx => (enorm_le_supSize (mem_singleton x)).trans (h x hx)
  | succ k ih =>
    rw [supSize_succ, pow_succ', mul_assoc, add_mul, one_mul]
    refine add_le_add (ih fun x hx => supSize_le_succ.trans (h x hx))
      ((Finset.sum_le_sum fun i _ => ih fun x hx =>
        (supSize_frameDeriv_le i).trans (h x hx)).trans_eq (by simp))

namespace SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u v : M → PairSpace}

/-- The slices of a field which is bounded with its derivatives are so, too. -/
theorem Neck.exists_supSize_slice_le (N : S.Neck) (hu : S.pairs.IsSmooth u) {m : ℕ} {B : ℝ≥0}
    (hB : ∀ x, S.pairs.orderSize m u x ≤ B) : ∃ D : ℝ≥0, ∀ t ∈ N.times,
      supSize N.datum.frame univ m (fun y => ((N.slice u t).1 y, (N.slice u t).2 y)) ≤ D := by
  obtain ⟨C, hC⟩ := N.datum.exists_supSize_le_orderSize m
  let L : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] := .snd ℝ _ _
  refine ⟨‖L‖₊ * ((1 + 4) ^ m * (C * B)), fun t ht => ?_⟩
  obtain ⟨c, z, hz, hcz⟩ := exists_path hu (N.isOpen_times.mem_nhds ht)
  have h1 (p : ℝ × N.datum.Slice) (hp : p ∈ ({t} ×ˢ univ : Set (ℝ × N.datum.Slice))) :
      supSize (InstantonFloer.cylinderFrame N.datum.frame) {p} m
        (fun p => (c p.1 p.2, (z p.1).1 p.2, (z p.1).2 p.2)) ≤ C * B := by
    obtain ⟨s, y⟩ := p
    obtain rfl : s = t := hp.1
    refine (hC (c, z) hz (s, y)).trans (mul_le_mul_right ?_ _)
    have h2 : N.datum.pathEquiv (c, z) =ᶠ[𝓝 (s, y)] u ∘ N.map := by
      filter_upwards [(continuousAt_fst (p := (s, y))).eventually hcz] with q hq
      refine Eq.trans ?_ (N.toPath_time_slice u q)
      show toPath _ _ _ c z q = _
      simp only [toPath, hq.1, hq.2]
    have h3 := (N.isIdentification_plus.toIsIdentification.trivial (V := ℝ)).forms.prod
      N.isIdentification_plus
    rw [MetricBundle.orderSize_congr_of_eventuallyEq m h2]
    exact (h3.orderSize_comp m (N.source_map ▸ ⟨ht, trivial⟩) (hu.isSmoothAt _)).trans_le (hB _)
  have h2 := (supSize_clm_le N.datum.isLocalFrameOn L (K := univ) (k := m)
    (hz.comp (contMDiff_const.prodMk contMDiff_id))).trans (mul_le_mul_right
      ((supSize_slice_le N.datum.isLocalFrameOn hz t m).trans (supSize_le_of_forall h1)) _)
  rw [← hcz.self_of_nhds.2]
  exact h2.trans_eq (by simp [enorm])

/-- A weight which is constant far out is bounded. -/
theorem NeckTerm.IsConstantFarOut.exists_abs_weight_le {N : S.NeckTerm}
    (h : N.IsConstantFarOut v) : ∃ W, ∀ t ∈ N.times, |N.weight t| ≤ W := by
  obtain ⟨R, hR⟩ := h
  have h1 (p : ℝ → Prop) (hp : ∀ s ∈ N.times, ∀ t ∈ N.times, p s → p t →
      N.weight s = N.weight t) : ∃ W, ∀ t ∈ N.times, p t → |N.weight t| ≤ W := by
    by_cases h2 : ∃ s ∈ N.times, p s
    · obtain ⟨s, hs, hsp⟩ := h2
      exact ⟨|N.weight s|, fun t ht htp => (congrArg abs (hp t ht s hs htp hsp)).le⟩
    · exact ⟨0, fun t ht htp => (h2 ⟨t, ht, htp⟩).elim⟩
  obtain ⟨W₁, h2⟩ := h1 (R < ·) fun s hs t ht h h' => (hR s hs t ht (.inl ⟨h, h'⟩)).1
  obtain ⟨W₂, h3⟩ := h1 (· < -R) fun s hs t ht h h' => (hR s hs t ht (.inr ⟨h, h'⟩)).1
  obtain ⟨W₃, h4⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    N.contDiff_weight.continuous.continuousOn
  refine ⟨max W₃ (max W₁ W₂), fun t ht => ?_⟩
  rcases lt_or_ge R t with h | h
  · exact (h2 t ht h).trans ((le_max_left _ _).trans (le_max_right _ _))
  rcases lt_or_ge t (-R) with h' | h'
  · exact (h3 t ht h').trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (h4 t ⟨h', h⟩).trans (le_max_left _ _)

/-- **The derivatives of a perturbation** along a field which is bounded with all derivatives are
bounded. -/
theorem NeckTerm.IsConstantFarOut.exists_fieldNorm_le {N : S.NeckTerm}
    (h : N.IsConstantFarOut v) (hu : S.pairs.IsSmooth u)
    (hb : ∀ m, ∃ B : ℝ≥0, ∀ x, S.pairs.orderSize m u x ≤ B) :
    ∃ C : ℝ, ∀ t ∈ N.times, ∀ x, IsSmoothField x → |N.weight t| * fieldNorm N.datum.frame 0
      (fieldDerivative N.datum.perturbation ![x] (N.slice u t)) ≤
        C * fieldNorm N.datum.frame 0 x := by
  obtain ⟨W, hW⟩ := h.exists_abs_weight_le
  obtain ⟨C, hC⟩ := exists_fieldNorm_le_of_supSize_le N.datum.isTame (Z := N.slice u '' N.times)
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact Neck.isSmoothField_slice hu ht) fun m => by
    obtain ⟨B, hB⟩ := hb m
    obtain ⟨D, hD⟩ := N.exists_supSize_slice_le hu hB
    exact ⟨D, by rintro _ ⟨t, ht, rfl⟩; exact hD t ht⟩
  refine ⟨W * C, fun t ht x hx => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul (hW t ht) (hC _ (mem_image_of_mem _ ht) x hx) (Real.sqrt_nonneg _)
    ((abs_nonneg _).trans (hW t ht))

end SpincBundle

end FurtherProofs.MonopoleKnot
