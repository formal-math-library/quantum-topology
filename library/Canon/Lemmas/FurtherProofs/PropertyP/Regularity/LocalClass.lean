/-
Local Sobolev classes on framed manifolds of dimension four.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Local
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.LocalJet
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Jets

/-!
# Local Sobolev classes in dimension four

A function which is locally of class `L²_1` has weak derivatives along the frame on the whole
manifold.  In dimension four the product of two functions which are locally of class `L²_{k+1}` is
locally of class `L²_k`.

## Main results

* `FurtherProofs.PropertyP.exists_isLocalJet`: the derivatives.
* `FurtherProofs.PropertyP.memLocFrameL2Sobolev_bilin`: products.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [T2Space M] [SigmaCompactSpace M] in
/-- The classes decrease with the order. -/
theorem memLocFrameL2Sobolev_of_le {f : M → V} {k l : ℕ} (h : MemLocFrameL2Sobolev he l f)
    (hkl : k ≤ l) : MemLocFrameL2Sobolev he k f :=
  Nat.decreasingInduction' (P := fun m => MemLocFrameL2Sobolev he m f) (fun _ _ _ h => h.of_succ)
    hkl h

/-- **Weak derivatives on the whole manifold.** -/
theorem exists_isLocalJet {f : M → V} (h : MemLocFrameL2Sobolev he 1 f) :
    ∃ g : ι → M → V, IsLocalJet he f g := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  let K : CompactExhaustion M := default
  choose θ hθ hθc hθ1 using fun n => exists_testCutoff e (I := I) (K.isCompact n)
  choose g hg using fun n => (h (θ n) (hθ n) (hθc n)).2
  have hfi := h.locallyIntegrable
  have hd : ∀ n i, Continuous (frameDeriv e i (θ n)) := fun n i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hθ n) (by simp)
  -- the derivatives of the cut-offs agree where both are equal to one
  have hgg : ∀ i, ∀ᵐ x ∂frameVolume e, ∀ n m, x ∈ K n → x ∈ K m → g n i x = g m i x := fun i =>
    ae_all_iff.2 fun n => ae_all_iff.2 fun m => by
      have h1 := fun n m => (hg n i).1.smul_left (hθ m) (hd m i)
        ((h _ (hθ n) (hθc n)).memLp.locallyIntegrable one_le_two)
      have h2 := (h1 n m).ae_eq ((h1 m n).congr (ae_of_all _ fun x => smul_comm _ _ _)
        (ae_eq_refl _))
      filter_upwards [h2] with x hx hn hm
      simpa [(hθ1 n x hn).1, (hθ1 n x hn).2 i, (hθ1 m x hm).1, (hθ1 m x hm).2 i] using hx
  set g' : ι → M → V := fun i x => g (K.find x) i x
  have hg' : ∀ i, ∀ᵐ x ∂frameVolume e, ∀ m, x ∈ K m → g' i x = g m i x := fun i =>
    (hgg i).mono fun x hx m hm => hx _ m (K.mem_find x) hm
  have hsub : ∀ L : Set M, IsCompact L → ∃ m, L ⊆ K m := fun L hL =>
    K.exists_superset_of_isCompact hL
  refine ⟨g', fun L hL => ?_, fun i L hL => ?_, fun i => ?_⟩
  · obtain ⟨m, hm⟩ := hsub L hL
    refine ((h _ (hθ m) (hθc m)).memLp.restrict L).ae_eq ?_
    filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
    rw [(hθ1 m x (hm hx)).1, one_smul]
  · obtain ⟨m, hm⟩ := hsub L hL
    refine ((hg m i).2.memLp.restrict L).ae_eq ?_
    filter_upwards [ae_restrict_mem hL.measurableSet, ae_restrict_of_ae (hg' i)] with x hx hx'
    exact (hx' m (hm hx)).symm
  · refine isWeakFrameDeriv_of_forall_eqOn fun L hL => ?_
    classical
    obtain ⟨m, hm⟩ := hsub L hL
    refine ⟨fun x => θ m x • f x, (K m).piecewise (g' i) (g m i),
      (hg m i).1.congr (ae_eq_refl _) ?_, fun x hx => ?_,
      fun x hx => piecewise_eq_of_mem _ _ _ (hm hx)⟩
    · filter_upwards [hg' i] with x hx
      by_cases hxm : x ∈ K m
      · rw [piecewise_eq_of_mem _ _ _ hxm, hx m hxm]
      · rw [piecewise_eq_of_notMem _ _ _ hxm]
    · simp only [(hθ1 m x (hm hx)).1, one_smul]

/-- Finite sums. -/
theorem memLocFrameL2Sobolev_sum {k : ℕ} {κ : Type*} (s : Finset κ) {f : κ → M → V}
    (h : ∀ a ∈ s, MemLocFrameL2Sobolev he k (f a)) :
    MemLocFrameL2Sobolev he k fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memLocFrameL2Sobolev_of_contMDiff he k (contMDiff_const (c := (0 : V)))
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

omit [FiniteDimensional ℝ W] in
/-- The product of two functions which are locally square integrable is locally integrable. -/
theorem locallyIntegrable_bilin (B : V →L[ℝ] V' →L[ℝ] W) {f : M → V} {f' : M → V'}
    (h : MemLocFrameL2Sobolev he 0 f) (h' : MemLocFrameL2Sobolev he 0 f') :
    LocallyIntegrable (fun x => B (f x) (f' x)) (frameVolume e) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨θ, hθ, hθc, h1⟩ := exists_testCutoff e hK
  refine ((memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (h θ hθ hθc).memLp
    (h' θ hθ hθc).memLp)).integrableOn (s := K)).congr_fun (fun x hx => ?_) hK.measurableSet
  simp only [(h1 x hx).1, one_smul]

/-- **Products in dimension four.**  A bilinear map sends two functions which are locally of class
`L²_{k+1}` to one which is locally of class `L²_k`. -/
theorem memLocFrameL2Sobolev_bilin (hE : finrank ℝ E = 4) (B : V →L[ℝ] V' →L[ℝ] W) {k : ℕ}
    {f : M → V} {f' : M → V'} (h : MemLocFrameL2Sobolev he (k + 1) f)
    (h' : MemLocFrameL2Sobolev he (k + 1) f') :
    MemLocFrameL2Sobolev he k fun x => B (f x) (f' x) := by
  induction k generalizing f f' with
  | zero =>
    intro θ hθ hθc
    obtain ⟨θ', hθ', hθ'c, h1⟩ := exists_testCutoff e hθc.isCompact
    have h4 := memLp_four_of_memFrameL2Sobolev hE hθc.isCompact (h θ hθ hθc) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
    have h4' := memLp_four_of_memFrameL2Sobolev hE hθ'c.isCompact (h' θ' hθ' hθ'c) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
    have : ENNReal.HolderTriple 4 4 2 := SeibergWitten.holderTriple_four
    refine (B.memLp_of_bilin 2 h4 h4').ae_eq (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport θ
    · simp [(h1 x hx).1]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  | succ k ih =>
    obtain ⟨g, hg⟩ := exists_isLocalJet (memLocFrameL2Sobolev_of_le h (by omega))
    obtain ⟨g', hg'⟩ := exists_isLocalJet (memLocFrameL2Sobolev_of_le h' (by omega))
    have h0 := ih h.of_succ h'.of_succ
    exact MemLocFrameL2Sobolev.succ_of_isWeakFrameDeriv
      (memLocFrameL2Sobolev_of_le h0 (Nat.zero_le k)) h0.locallyIntegrable
      (fun i => hg.isWeakFrameDeriv_bilin B hg' i) fun i =>
        (ih (h.of_isWeakFrameDeriv (hg.isWeakFrameDeriv i)) h'.of_succ).add
          (ih h.of_succ (h'.of_isWeakFrameDeriv (hg'.isWeakFrameDeriv i)))

end FurtherProofs.PropertyP
