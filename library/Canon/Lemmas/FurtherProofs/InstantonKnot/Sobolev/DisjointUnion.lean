/-
Sections over a manifold which is the disjoint union of finitely many others.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutJets

/-!
# Sections over a disjoint union

A manifold may be the disjoint union of finitely many others.  Then the sections of class `L²_1`
over it are the families of those over the parts, and so are the square integrable functions.  So an
operator on these sections which acts on each part alone is the sum of its parts.

## Main results

* `FurtherProofs.InstantonKnot.isSharedCutoff_indicator`: the characteristic function of a part
  cuts off.
* `FurtherProofs.InstantonKnot.isFredholm_of_parts`: such an operator is Fredholm, and invertible,
  if its parts are.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An operator between products which acts on each factor alone. -/
private theorem isFredholm_of_equiv {ι X Y : Type*} [Fintype ι] {X' Y' : ι → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [∀ i, NormedAddCommGroup (X' i)] [∀ i, NormedSpace ℝ (X' i)] [∀ i, CompleteSpace (X' i)]
    [∀ i, NormedAddCommGroup (Y' i)] [∀ i, NormedSpace ℝ (Y' i)] [∀ i, CompleteSpace (Y' i)]
    (a : X ≃L[ℝ] ∀ i, X' i) (b : Y ≃L[ℝ] ∀ i, Y' i) {L : Unit × X →L[ℝ] Y × Unit}
    {L' : ∀ i, Unit × X' i →L[ℝ] Y' i × Unit}
    (h : ∀ J i, b (L ((), J)).1 i = (L' i ((), a J i)).1) :
    ((∀ i, (L' i).IsFredholm) →
      L.IsFredholm ∧ L.toLinearMap.index = ∑ i, (L' i).toLinearMap.index) ∧
    ((∀ i, (L' i).IsInvertible) → L.IsInvertible) := by
  let a' : (Unit × X) ≃L[ℝ] ∀ i, Unit × X' i := (ContinuousLinearEquiv.uniqueProd ℝ X Unit).trans
    (a.trans (.piCongrRight fun i => (ContinuousLinearEquiv.uniqueProd ℝ (X' i) Unit).symm))
  let b' : (∀ i, Y' i × Unit) ≃L[ℝ] Y × Unit := ((ContinuousLinearEquiv.piCongrRight fun i =>
    ContinuousLinearEquiv.prodUnique ℝ (Y' i) Unit).trans b.symm).trans
      (ContinuousLinearEquiv.prodUnique ℝ Y Unit).symm
  have h1 : b'.toContinuousLinearMap ∘L .piMap L' ∘L a'.toContinuousLinearMap = L := by
    refine ContinuousLinearMap.ext fun J => Prod.ext ?_ rfl
    exact b.symm_apply_eq.2 (funext fun i => (h J.2 i).symm)
  constructor
  · intro hF
    obtain ⟨h2, h3⟩ := FloerAnalysis.isFredholm_piMap L' hF
    obtain ⟨h4, h5⟩ := FloerAnalysis.isFredholm_equiv_comp h2 a' b'
    rw [h1] at h4 h5
    exact ⟨h4, h5.trans h3⟩
  · intro hI
    choose e he using hI
    refine ⟨a'.trans ((ContinuousLinearEquiv.piCongrRight e).trans b'), ?_⟩
    rw [← h1]
    refine ContinuousLinearMap.ext fun J => ?_
    refine congrArg b' (funext fun i => ?_)
    exact congrArg (fun A : Unit × X' i →L[ℝ] Y' i × Unit => A (a' J i)) (he i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {n : ℕ} {T : MetricFrame I M n}

/-- The characteristic function of a part which is open and closed. -/
theorem isSharedCutoff_indicator {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M}
    (h : T'.IsIdentification T j) (hs : j.source = univ) (ht : IsClosed j.target) :
    T'.IsSharedCutoff T j 0 (fun _ => 1) (j.target.indicator fun _ => 1) := by
  have h1 (y : M) : ∃ c : ℝ, j.target.indicator (fun _ => (1 : ℝ)) =ᶠ[𝓝 y] fun _ => c := by
    by_cases hy : y ∈ j.target
    · refine ⟨1, ?_⟩
      filter_upwards [j.open_target.mem_nhds hy] with z hz using indicator_of_mem hz _
    · refine ⟨0, ?_⟩
      filter_upwards [ht.isOpen_compl.mem_nhds hy] with z hz using indicator_of_notMem hz _
  exact
    { toIsIdentification := h
      contMDiff := contMDiff_const
      contMDiff' := fun y => by
        obtain ⟨c, hc⟩ := h1 y
        exact contMDiffAt_const.congr_of_eventuallyEq hc
      tsupport_subset := hs ▸ subset_univ _
      tsupport_subset' := closure_minimal support_indicator_subset ht
      apply_eq := fun x hx => indicator_of_mem (j.map_source hx) _
      abs_le := fun y => by
        by_cases hy : y ∈ j.target <;> simp [hy]
      nonneg := le_rfl
      sum_sq_frameDeriv_le := fun y => by
        obtain ⟨c, hc⟩ := h1 y
        have h2 (i : Fin n) : frameDeriv T.frame i (j.target.indicator fun _ => (1 : ℝ)) y = 0 :=
          (congrArg (fun A : TangentSpace I y →L[ℝ] ℝ => A (T.frame i y)) hc.mfderiv_eq).trans
            (frameDeriv_fun_const T.frame i c y)
        simp [h2] }

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {ι : Type*} [Fintype ι]
  {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H' (N i)]
  [∀ i, IsManifold I' ∞ (N i)] [∀ i, MeasurableSpace (N i)] [∀ i, BorelSpace (N i)]
  [∀ i, BoundarylessManifold I' (N i)] [∀ i, SigmaCompactSpace (N i)] [∀ i, T2Space (N i)]
  {T' : ∀ i, MetricFrame I' (N i) n} {j : ∀ i, OpenPartialHomeomorph (N i) M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : ∀ i, MetricBundle (T' i) V}

/-- **Sections over a disjoint union** are families of sections over the parts. -/
private theorem exists_equiv_parts (h : ∀ i, (F' i).IsIdentification F (j i))
    (hs : ∀ i, (j i).source = univ) (hd : Pairwise (onFun Disjoint fun i => (j i).target))
    (hu : ⋃ i, (j i).target = univ) :
    ∃ (a : F.jets ≃L[ℝ] ∀ i, (F' i).jets)
      (b : Lp V 2 T.volume ≃L[ℝ] ∀ i, Lp V 2 (T' i).volume),
      (∀ J w, F.IsJet J.1 w → ∀ i, (F' i).IsJet (a J i).1 (w ∘ j i)) ∧
        ∀ f i, b f i =ᵐ[(T' i).volume] f ∘ j i := by
  classical
  have hc (i : ι) : IsClosed (j i).target := by
    have h1 : (j i).target = (⋃ k : {k // k ≠ i}, (j k).target)ᶜ := by
      ext y
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun hy k hk => (hd k.2).le_bot ⟨hk, hy⟩, fun hy => ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hu.symm ▸ mem_univ y)
      by_contra h1
      exact hy ⟨k, fun h2 => h1 (h2 ▸ hk)⟩ hk
    rw [h1]
    exact (isOpen_iUnion fun k : {k // k ≠ i} => (j k).open_target).isClosed_compl
  have c (i : ι) := isSharedCutoff_indicator (h i).toIsIdentification (hs i) (hc i)
  have h1 (f : Lp V 2 T.volume) : ∑ i, (c i).symm.cutLp V ((c i).cutLp V f) = f := Lp.ext <| by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i => (c i).symm.cutLp V ((c i).cutLp V f),
      ae_all_iff.2 fun i => (c i).coeFn_cutLp_symm_cutLp f] with y h1 h2
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hu.symm ▸ mem_univ y)
    rw [h1, Finset.sum_apply, Finset.sum_eq_single k, h2, indicator_of_mem hk, one_pow, one_smul]
    · intro i _ hi
      rw [h2, indicator_of_notMem fun hy => (hd hi).le_bot ⟨hy, hk⟩, zero_pow two_ne_zero,
        zero_smul]
    · exact fun h => absurd (Finset.mem_univ k) h
  have h2 (g : ∀ i, Lp V 2 (T' i).volume) (i : ι) :
      (c i).cutLp V (∑ k, (c k).symm.cutLp V (g k)) = g i := by
    have h2 (k : ι) (hk : k ≠ i) : (c i).cutLp V ((c k).symm.cutLp V (g k)) = 0 := Lp.ext <| by
      filter_upwards [(c k).symm.coeFn_cutLp_cutLp (c i) (g k), Lp.coeFn_zero V 2 (T' i).volume]
        with x h1 h2
      rw [h1, h2, indicator_of_notMem fun hx => (hd hk).le_bot
        ⟨hx, (j i).map_source ((hs i).symm ▸ mem_univ x)⟩, mul_zero, zero_smul]
      rfl
    rw [map_sum, Finset.sum_eq_single i (fun k _ hk => h2 k hk) fun h =>
      absurd (Finset.mem_univ i) h]
    refine Lp.ext ?_
    filter_upwards [(c i).symm.coeFn_cutLp_cutLp (c i) (g i)] with x h1
    have hx : x ∈ (j i).source := (hs i).symm ▸ mem_univ x
    rw [h1, indicator_of_mem ((j i).map_source hx), mul_one, one_smul, (j i).left_inv hx]
  let b : Lp V 2 T.volume ≃L[ℝ] ∀ i, Lp V 2 (T' i).volume :=
    .equivOfInverse (.pi fun i => (c i).cutLp V) (∑ i, (c i).symm.cutLp V ∘L .proj i)
      (fun f => by simpa using h1 f) fun g => funext fun i => by simpa using h2 g i
  let a : F.jets ≃L[ℝ] ∀ i, (F' i).jets :=
    .equivOfInverse (.pi fun i => (c i).cutJets (h i))
      (∑ i, (c i).symm.cutJets (h i).symm ∘L .proj i)
      (fun J => F.injective_jetValue (by
        simpa [MetricFrame.IsSharedCutoff.jetValue_cutJets] using h1 (F.jetValue J)))
      fun K => funext fun i => (F' i).injective_jetValue (by
        simpa [MetricFrame.IsSharedCutoff.jetValue_cutJets] using
          h2 (fun k => (F' k).jetValue (K k)) i)
  refine ⟨a, b, fun J w hJ i => ?_, fun f i => ((c i).coeFn_cutLp f).trans (.of_eq ?_)⟩
  · exact (congrArg ((F' i).IsJet _) (funext fun _ => one_smul ℝ _)).mp
      ((c i).isJet_cutJets (h i) hJ)
  · exact funext fun _ => one_smul ℝ _

/-- **An operator which acts on each part alone** is Fredholm, and invertible, if its parts are. -/
theorem isFredholm_of_parts (h : ∀ i, (F' i).IsIdentification F (j i))
    (hs : ∀ i, (j i).source = univ) (hd : Pairwise (onFun Disjoint fun i => (j i).target))
    (hu : ⋃ i, (j i).target = univ) {L : Unit × F.jets →L[ℝ] Lp V 2 T.volume × Unit}
    {L' : ∀ i, Unit × (F' i).jets →L[ℝ] Lp V 2 (T' i).volume × Unit}
    (hL : ∀ i J w (K : (F' i).jets), F.IsJet J.1 w → (F' i).IsJet K.1 (w ∘ j i) →
      ∀ᵐ x ∂(T' i).volume, (L ((), J)).1 (j i x) = (L' i ((), K)).1 x) :
    ((∀ i, (L' i).IsFredholm) →
      L.IsFredholm ∧ L.toLinearMap.index = ∑ i, (L' i).toLinearMap.index) ∧
    ((∀ i, (L' i).IsInvertible) → L.IsInvertible) := by
  obtain ⟨a, b, ha, hb⟩ := exists_equiv_parts h hs hd hu
  refine isFredholm_of_equiv a b fun J i => ?_
  refine MetricBundle.jets_induction (P := fun J => b (L ((), J)).1 i = (L' i ((), a J i)).1)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
  exact (hb _ i).trans (hL i J w _ hJ (ha J w hJ i))

end FurtherProofs.InstantonKnot
