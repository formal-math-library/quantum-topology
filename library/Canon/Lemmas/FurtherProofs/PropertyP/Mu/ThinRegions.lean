/-
Connected regions round finitely many sets such that few of them meet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.CurveComplement
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Thin regions

The paths of finitely many insertions are to run in connected regions such that every point lies in
few of these regions.  In dimension at least three the parts of the regions far from the surfaces
can be chosen disjoint: they are neighbourhoods of trees of curves.

## Main definition

* `FurtherProofs.PropertyP.IsRegionSystem G W L D O`: connected regions `O i` round the sets `L i`
  which are disjoint off the sets `D i`.

## Main results

* `FurtherProofs.PropertyP.exists_isPreconnected_of_finite`: trees through finitely many points.
* `FurtherProofs.PropertyP.exists_isRegionSystem`: **thin regions**.
* `FurtherProofs.PropertyP.exists_isRegionSystem_of_curves`: thin regions round closed curves.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- Two points of a connected open set lie on a chain of curves. -/
private theorem exists_chain {O : Set M} (hO : IsOpen O) (hOc : IsPreconnected O) {x y : M}
    (hx : x ∈ O) (hy : y ∈ O) :
    ∃ N ⊆ O, IsCompact N ∧ IsPreconnected N ∧ IsCoveredByCurves I N ∧ x ∈ N ∧ y ∈ N := by
  refine hOc.induction₂ (fun x y => ∃ N ⊆ O, IsCompact N ∧ IsPreconnected N ∧
    IsCoveredByCurves I N ∧ x ∈ N ∧ y ∈ N) (fun x hx => ?_) ?_ ?_ hx hy
  · obtain ⟨B, hB, hxB, hBO⟩ := exists_isConvexPart (I := I) hO hx
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [(isOpen_extChartAt_preimage' x hB.isOpen).mem_nhds hxB] with y hy
    set φ := extChartAt I x
    set v : ℝ → E := fun s => φ x + Real.smoothTransition s • (φ y - φ x) with hv
    have hvB : ∀ s, v s ∈ B := fun s => hB.convex.add_smul_sub_mem hxB.2 hy.2
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
    have hvs : ContDiff ℝ ∞ v :=
      contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
    have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ (φ.symm ∘ v) := fun s =>
      ((contMDiffOn_extChartAt_symm x).contMDiffAt (mem_of_superset (hB.isOpen.mem_nhds (hvB s))
        hB.subset_target)).comp s hvs.contMDiff.contMDiffAt
    refine ⟨φ.symm ∘ v '' Icc 0 1, ?_, isCompact_Icc.image hc.continuous,
      isPreconnected_Icc.image _ hc.continuous.continuousOn,
      (IsCoveredByCurves.of_curve hc).mono (image_subset_range _ _), ⟨0, by simp, ?_⟩,
      ⟨1, by simp, ?_⟩⟩
    · rintro _ ⟨s, -, rfl⟩
      exact hBO ⟨φ.map_target (hB.subset_target (hvB s)), by
        rw [mem_preimage, Function.comp_apply, φ.right_inv (hB.subset_target (hvB s))]
        exact hvB s⟩
    · simp [v, φ.left_inv hxB.1]
    · simp [v, φ.left_inv hy.1]
  · rintro x y z - - - ⟨N, hN, hNc, hNp, hNC, hxN, hyN⟩ ⟨N', hN', hNc', hNp', hNC', hyN', hzN'⟩
    exact ⟨N ∪ N', union_subset hN hN', hNc.union hNc', hNp.union y hyN hyN' hNp',
      hNC.union hNC', .inl hxN, .inr hzN'⟩
  · rintro x y - - ⟨N, hN, hNc, hNp, hNC, hxN, hyN⟩
    exact ⟨N, hN, hNc, hNp, hNC, hyN, hxN⟩

/-- **Trees of curves** through finitely many points of a connected open set. -/
theorem exists_isPreconnected_of_finite {O : Set M} (hO : IsOpen O) (hOc : IsPreconnected O)
    {S : Set M} (hS : S.Finite) (hSO : S ⊆ O) :
    ∃ N ⊆ O, IsCompact N ∧ IsPreconnected N ∧ IsCoveredByCurves I N ∧ S ⊆ N := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, empty_subset _, isCompact_empty, isPreconnected_empty,
      ⟨∅, countable_empty, by simp, by simp⟩, subset_rfl⟩
  have := hS.to_subtype
  choose N hN hNc hNp hNC hx₀N hN' using fun x : S =>
    exists_chain (I := I) hO hOc (hSO hx₀) (hSO x.2)
  exact ⟨⋃ x, N x, iUnion_subset hN, isCompact_iUnion hNc,
    isPreconnected_iUnion ⟨x₀, mem_iInter.2 hx₀N⟩ hNp, .iUnion hNC,
      fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hN' _⟩⟩

variable (M) in
private theorem locallyConnectedSpace (I : ModelWithCorners ℝ E H) [BoundarylessManifold I M] :
    LocallyConnectedSpace M := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun x U hU => ?_
  obtain ⟨B, hB, hxB, hBU⟩ :=
    exists_isConvexPart (I := I) isOpen_interior (mem_interior_iff_mem_nhds.2 hU)
  refine ⟨chartPart I x B, hBU.trans interior_subset, isOpen_extChartAt_preimage' x hB.isOpen, hxB,
    ⟨x, hxB⟩, ?_⟩
  have h1 : chartPart I x B = (extChartAt I x).symm '' B := by
    rw [(extChartAt I x).symm_image_eq_source_inter_preimage hB.subset_target]
    rfl
  rw [h1]
  exact hB.convex.isPreconnected.image _ ((continuousOn_extChartAt_symm x).mono hB.subset_target)

/-- Finitely many times which are far apart. -/
theorem exists_pairwise_lt_abs_sub (ι : Type*) [Finite ι] (a r : ℝ) :
    ∃ t : ι → ℝ, (∀ i, a ≤ t i) ∧ Pairwise fun i j => r < |t i - t j| := by
  cases nonempty_fintype ι
  set f := Fintype.equivFin ι
  refine ⟨fun i => a + (|r| + 1) * (f i : ℕ), fun i => by simp; positivity, fun i j hij => ?_⟩
  have h1 : (f i : ℤ) - (f j : ℤ) ≠ 0 := fun h => hij (f.injective (Fin.ext (by omega)))
  have h2 : (1 : ℝ) ≤ |((f i : ℕ) : ℝ) - ((f j : ℕ) : ℝ)| := by exact_mod_cast Int.one_le_abs h1
  have h3 : a + (|r| + 1) * (f i : ℕ) - (a + (|r| + 1) * (f j : ℕ)) =
      (|r| + 1) * (((f i : ℕ) : ℝ) - ((f j : ℕ) : ℝ)) := by ring
  beta_reduce
  rw [h3, abs_mul, abs_of_pos (by positivity : 0 < |r| + 1)]
  nlinarith [le_abs_self r, abs_nonneg r]

/-- A path which a translation carries to itself goes round a closed curve below a covering. -/
theorem exists_eq_smul_fract {G X : Type*} [Group G] [MulAction G X] {c : ℝ → X} {g : G}
    (h : ∀ s, c (s + 1) = g • c s) (s : ℝ) : ∃ g' : G, c s = g' • c (Int.fract s) := by
  have h1 : ∀ n : ℤ, ∃ g' : G, c (Int.fract s + n) = g' • c (Int.fract s) := fun n => by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨g', hg'⟩ := ih
      exact ⟨g * g', by rw [mul_smul, ← hg', ← h]; push_cast; ring_nf⟩
    | pred n ih =>
      obtain ⟨g', hg'⟩ := ih
      refine ⟨g⁻¹ * g', ?_⟩
      rw [mul_smul, ← hg', eq_inv_smul_iff, ← h]
      push_cast
      ring_nf
  simpa using h1 ⌊s⌋

variable [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [Finite G] [MulAction G M] (hE : 3 ≤ finrank ℝ E)
  (hG : ∀ g : G, ContMDiff I I ∞ (g • · : M → M)) {W : Set M} (hW : IsOpen W)
  (hWc : IsConnected W) (hWG : ∀ (g : G), ∀ x ∈ W, g • x ∈ W)
include hE hG hW hWc hWG

/-- An invariant tree of curves which contains given curves, meets finitely many given sets and does
not meet other curves. -/
private theorem exists_tree {L D C Z : Set M} (hL : IsCompact L) (hLD : L ⊆ D) (hD : IsOpen D)
    (hDW : D ⊆ W) (hC : IsCompact C) (hCW : C ⊆ W) (hCG : ∀ (g : G), ∀ x ∈ C, g • x ∈ C)
    (hCI : IsCoveredByCurves I C) {F : Set M} (hF : F.Finite)
    (hCF : ∀ x ∈ C, ∃ T ⊆ C, IsPreconnected T ∧ x ∈ T ∧ (T ∩ F).Nonempty)
    (hZ : IsClosed Z) (hZI : IsCoveredByCurves I Z) (hZG : ∀ (g : G), ∀ x ∈ Z, g • x ∈ Z)
    (hZC : Disjoint C Z) :
    ∃ A ⊆ W \ Z, IsCompact A ∧ IsConnected A ∧ IsCoveredByCurves I A ∧
      (∀ (g : G), ∀ x ∈ A, g • x ∈ A) ∧ C ⊆ A ∧
      ∀ x ∈ L, (connectedComponentIn D x ∩ A).Nonempty := by
  have := locallyConnectedSpace M I
  have hOG : ∀ (g : G), ∀ x ∈ W \ Z, g • x ∈ W \ Z := fun g x hx => ⟨hWG g x hx.1, fun h =>
    hx.2 (by simpa using hZG g⁻¹ _ h)⟩
  obtain ⟨x₀, hx₀⟩ := hZI.nonempty_sdiff hE hW hWc.nonempty
  obtain ⟨t, htL, ht⟩ := hL.elim_nhds_subcover (connectedComponentIn D) fun x hx =>
    hD.connectedComponentIn.mem_nhds (mem_connectedComponentIn (hLD hx))
  have h1 : ∀ x : t, (connectedComponentIn D x \ Z).Nonempty := fun x =>
    hZI.nonempty_sdiff hE hD.connectedComponentIn ⟨x, mem_connectedComponentIn (hLD (htL x x.2))⟩
  choose b hb hbZ using h1
  obtain ⟨N, hN, hNc, hNp, hNI, hSN⟩ := exists_isPreconnected_of_finite (I := I) (hW.sdiff hZ)
    (hZI.isPreconnected_sdiff hE hW hWc.isPreconnected)
    (((finite_range fun g : G => g • x₀).union (hF.inter_of_left C)).union (finite_range b)) (by
      rintro _ ((⟨g, rfl⟩ | h) | ⟨x, rfl⟩)
      · exact hOG g x₀ hx₀
      · exact ⟨hCW h.2, hZC.notMem_of_mem_left h.2⟩
      · exact ⟨hDW (connectedComponentIn_subset D x (hb x)), hbZ x⟩)
  have h2 : ∀ g : G, g • x₀ ∈ N := fun g => hSN (.inl (.inl ⟨g, rfl⟩))
  have h3 : N ⊆ ⋃ g : G, (g • ·) '' N := fun x hx => mem_iUnion.2 ⟨1, x, hx, one_smul G x⟩
  refine ⟨(⋃ g : G, (g • ·) '' N) ∪ C, union_subset (iUnion_subset fun g => ?_) fun x hx =>
    ⟨hCW hx, hZC.notMem_of_mem_left hx⟩, (isCompact_iUnion fun g => hNc.image
      (hG g).continuous).union hC, ⟨⟨x₀, .inl (h3 ?_)⟩, isPreconnected_of_forall x₀ ?_⟩,
      (IsCoveredByCurves.iUnion fun g => hNI.image (hG g)).union hCI, ?_, subset_union_right, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hOG g x (hN hx)
  · simpa using h2 1
  · rintro y (hy | hy)
    · obtain ⟨g, hy⟩ := mem_iUnion.1 hy
      refine ⟨N ∪ (g • ·) '' N, union_subset (h3.trans subset_union_left)
        ((subset_iUnion (fun g : G => (g • ·) '' N) g).trans subset_union_left),
        .inl (by simpa using h2 1), .inr hy, hNp.union (g • x₀) (h2 g)
          ⟨x₀, by simpa using h2 1, rfl⟩ (hNp.image _ (hG g).continuous.continuousOn)⟩
    · obtain ⟨T, hTC, hT, hyT, z, hzT, hzF⟩ := hCF y hy
      exact ⟨N ∪ T, union_subset (h3.trans subset_union_left) (hTC.trans subset_union_right),
        .inl (by simpa using h2 1), .inr hyT, hNp.union z (hSN (.inl (.inr ⟨hzF, hTC hzT⟩))) hzT hT⟩
  · rintro g y (hy | hy)
    · obtain ⟨g', x, hx, rfl⟩ := mem_iUnion.1 hy
      exact .inl (mem_iUnion.2 ⟨g * g', x, hx, mul_smul g g' x⟩)
    · exact .inr (hCG g y hy)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨b ⟨y, hy⟩, connectedComponentIn_eq hxy ▸ hb ⟨y, hy⟩, .inl (h3 (hSN (.inr ⟨_, rfl⟩)))⟩

omit [IsManifold I ∞ M] [BoundarylessManifold I M] hE hW hWc hWG in
/-- Small invariant neighbourhoods of compact sets. -/
theorem exists_invariant_nhds [T2Space M] {K U : Set M} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hUG : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) :
    ∃ D, IsOpen D ∧ K ⊆ D ∧ (∀ (g : G), ∀ x ∈ D, g • x ∈ D) ∧ IsCompact (closure D) ∧
      closure D ⊆ U := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K', hK', hKK', hKU'⟩ := exists_compact_between hK hU hKU
  have h1 : IsCompact (⋃ g : G, (g • ·) '' K') :=
    isCompact_iUnion fun g => hK'.image (hG g).continuous
  have h2 : ⋃ g : G, (g • ·) ⁻¹' interior K' ⊆ ⋃ g : G, (g • ·) '' K' := iUnion_subset fun g x hx =>
    mem_iUnion.2 ⟨g⁻¹, g • x, interior_subset hx, inv_smul_smul g x⟩
  refine ⟨⋃ g : G, (g • ·) ⁻¹' interior K', isOpen_iUnion fun g =>
    isOpen_interior.preimage (hG g).continuous, fun x hx => mem_iUnion.2 ⟨1, ?_⟩, fun g x hx => ?_,
    h1.closure_of_subset h2, (closure_minimal h2 h1.isClosed).trans (iUnion_subset fun g => ?_)⟩
  · simpa using hKK' hx
  · obtain ⟨g', hx⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨g' * g⁻¹, by simpa [mul_smul] using hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hUG g x (hKU' hx)

variable (G) in
/-- Connected regions `O i` in the set `W` round the sets `L i`, disjoint off the sets `D i`. -/
structure IsRegionSystem {ι : Type*} (W : Set M) (L D O : ι → Set M) : Prop where
  isOpen (i : ι) : IsOpen (O i)
  isConnected (i : ι) : IsConnected (O i)
  smul_mem (i : ι) (g : G) {x : M} : x ∈ O i → g • x ∈ O i
  isCompact_closure (i : ι) : IsCompact (closure (O i))
  closure_subset (i : ι) : closure (O i) ⊆ W
  subset (i : ι) : L i ⊆ O i
  disjoint {i j : ι} : i ≠ j → Disjoint (O i \ D i) (O j \ D j)

/-- **Thin regions.**  Let the compact sets `C i` be disjoint and made of curves.  Then the sets
`L i` and `C i` lie in connected invariant regions which are disjoint off given neighbourhoods of
the sets `L i`. -/
theorem exists_isRegionSystem [T2Space M] {ι : Type*} [Finite ι] {L D C : ι → Set M}
    (hL : ∀ i, IsCompact (L i)) (hLD : ∀ i, L i ⊆ D i) (hD : ∀ i, IsOpen (D i))
    (hDW : ∀ i, D i ⊆ W) (hDG : ∀ i (g : G), ∀ x ∈ D i, g • x ∈ D i)
    (hC : ∀ i, IsCompact (C i)) (hCW : ∀ i, C i ⊆ W) (hCG : ∀ i (g : G), ∀ x ∈ C i, g • x ∈ C i)
    (hCI : ∀ i, IsCoveredByCurves I (C i)) {F : ι → Set M} (hF : ∀ i, (F i).Finite)
    (hCF : ∀ i, ∀ x ∈ C i, ∃ T ⊆ C i, IsPreconnected T ∧ x ∈ T ∧ (T ∩ F i).Nonempty)
    (hCd : Pairwise fun i j => Disjoint (C i) (C j)) :
    ∃ O, IsRegionSystem G W L D O ∧ ∀ i, C i ⊆ O i := by
  classical
  have := locallyConnectedSpace M I
  cases nonempty_fintype ι
  choose D' hD' hLD' hDG' hDc hDD' using fun i =>
    exists_invariant_nhds (I := I) hG (hL i) (hD i) (hLD i) (hDG i)
  have key : ∀ s : Finset ι, ∃ A : ι → Set M, (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      (∀ i, A i ⊆ W ∧ IsCompact (A i) ∧ IsCoveredByCurves I (A i) ∧
        (∀ (g : G), ∀ x ∈ A i, g • x ∈ A i) ∧ C i ⊆ A i) ∧ (∀ i ∉ s, A i = C i) ∧
      ∀ i ∈ s, IsConnected (A i) ∧ ∀ x ∈ L i, (connectedComponentIn (D' i) x ∩ A i).Nonempty := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨C, hCd, fun i => ⟨hCW i, hC i, hCI i, hCG i, subset_rfl⟩, by simp, by simp⟩
    | insert i s hi ih =>
      obtain ⟨A, hA, h1, h2, h3⟩ := ih
      obtain ⟨B, hB, hBc, hBp, hBI, hBG, hCB, hLB⟩ := exists_tree (I := I) hE hG hW hWc hWG (hL i)
        (hLD' i) (hD' i) ((subset_closure.trans (hDD' i)).trans (hDW i)) (hC i) (hCW i) (hCG i)
        (hCI i) (hF i) (hCF i) (Z := ⋃ j : {j // j ≠ i}, A j)
        (isCompact_iUnion fun j : {j // j ≠ i} => (h1 j).2.1).isClosed
        (.iUnion fun j => (h1 j).2.2.1) (fun g x hx => by
          obtain ⟨j, hx⟩ := mem_iUnion.1 hx
          exact mem_iUnion.2 ⟨j, (h1 j).2.2.2.1 g x hx⟩)
        (disjoint_iUnion_right.2 fun j => h2 i hi ▸ hA j.2.symm)
      have h4 : ∀ j, j ≠ i → Disjoint B (A j) := fun j hj => disjoint_left.2 fun x hx hxj =>
        (hB hx).2 (mem_iUnion.2 ⟨⟨j, hj⟩, hxj⟩)
      refine ⟨Function.update A i B, fun j k hjk => ?_, fun j => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rcases eq_or_ne j i with rfl | hj
        · simpa [hjk.symm] using h4 k hjk.symm
        · rcases eq_or_ne k i with rfl | hk
          · simpa [hj] using (h4 j hj).symm
          · simpa [hj, hk] using hA hjk
      · rcases eq_or_ne j i with rfl | hj
        · simpa using ⟨hB.trans sdiff_subset, hBc, hBI, hBG, hCB⟩
        · simpa [hj] using h1 j
      · rw [Finset.mem_insert, not_or] at hj
        simpa [hj.1] using h2 j hj.2
      · rcases eq_or_ne j i with rfl | hj'
        · simpa using ⟨hBp, hLB⟩
        · simpa [hj'] using h3 j ((Finset.mem_insert.1 hj).resolve_left hj')
  obtain ⟨A, hA, h1, -, h2⟩ := key Finset.univ
  obtain ⟨N, hN, hNd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun i => 𝓝ˢ (A i))
    fun i j hij => separatedNhds_iff_disjoint.1
      (SeparatedNhds.of_isCompact_isCompact (h1 i).2.1 (h1 j).2.1 (hA hij))
  choose V hV hAV hVG hVc hVN using fun i => exists_invariant_nhds (I := I) hG (h1 i).2.1
    (hW.inter (isOpen_iInter_of_finite fun g : G =>
      (isOpen_interior (s := N i)).preimage (hG g).continuous)) (fun x hx =>
        ⟨(h1 i).1 hx, mem_iInter.2 fun g => subset_interior_iff_mem_nhdsSet.2 (hN i)
          ((h1 i).2.2.2.1 g x hx)⟩) fun g x h => ⟨hWG g x h.1, mem_iInter.2 fun g' => by
            simpa [mul_smul] using mem_iInter.1 h.2 (g' * g)⟩
  choose x hx using fun i => (h2 i (Finset.mem_univ i)).1.nonempty
  have hx' : ∀ i, x i ∈ D' i ∪ V i := fun i => .inr (hAV i (hx i))
  have hAO : ∀ i, A i ⊆ connectedComponentIn (D' i ∪ V i) (x i) := fun i =>
    (h2 i (Finset.mem_univ i)).1.isPreconnected.subset_connectedComponentIn (hx i)
      ((hAV i).trans subset_union_right)
  have hcl : ∀ i, closure (connectedComponentIn (D' i ∪ V i) (x i)) ⊆
      closure (D' i) ∪ closure (V i) := fun i =>
    (closure_mono (connectedComponentIn_subset _ _)).trans closure_union.subset
  have hOV : ∀ i, connectedComponentIn (D' i ∪ V i) (x i) \ D i ⊆ N i := fun i y hy => by
    have h3 := (connectedComponentIn_subset _ _ hy.1).resolve_left fun h =>
      hy.2 (hDD' i (subset_closure h))
    exact interior_subset (by simpa using mem_iInter.1 (hVN i (subset_closure h3)).2 1)
  refine ⟨fun i => connectedComponentIn (D' i ∪ V i) (x i), ⟨fun i =>
    ((hD' i).union (hV i)).connectedComponentIn, fun i => ⟨⟨_, mem_connectedComponentIn (hx' i)⟩,
      isPreconnected_connectedComponentIn⟩, fun i g y hy => ?_, fun i =>
    ((hDc i).union (hVc i)).of_isClosed_subset isClosed_closure (hcl i), fun i => (hcl i).trans
    (union_subset ((hDD' i).trans (hDW i)) ((hVN i).trans inter_subset_left)), fun i y hy => ?_,
    fun hij => (hNd hij).mono (hOV _) (hOV _)⟩, fun i => (h1 i).2.2.2.2.trans (hAO i)⟩
  · have h3 : (g • ·) '' connectedComponentIn (D' i ∪ V i) (x i) ⊆
        connectedComponentIn (D' i ∪ V i) (g • x i) :=
      (isPreconnected_connectedComponentIn.image _ (hG g).continuous.continuousOn)
        |>.subset_connectedComponentIn ⟨x i, mem_connectedComponentIn (hx' i), rfl⟩
          (image_subset_iff.2 fun z hz => (connectedComponentIn_subset _ _ hz).imp (hDG' i g z)
            (hVG i g z))
    rw [← connectedComponentIn_eq (hAO i ((h1 i).2.2.2.1 g _ (hx i)))] at h3
    exact h3 ⟨y, hy, rfl⟩
  · obtain ⟨z, hz, hzA⟩ := (h2 i (Finset.mem_univ i)).2 y hy
    have h3 := isPreconnected_connectedComponentIn.subset_connectedComponentIn hz
      ((connectedComponentIn_subset (D' i) y).trans (subset_union_left (t := V i)))
    rw [← connectedComponentIn_eq (hAO i hzA)] at h3
    exact h3 (mem_connectedComponentIn (hLD' i hy))

/-- **Thin regions round curves.**  The sets `L i` and closed curves at different heights lie in
connected invariant regions which are disjoint off given neighbourhoods of the sets `L i`. -/
theorem exists_isRegionSystem_of_curves [T2Space M] {ι : Type*} [Finite ι] {L D : ι → Set M}
    (hL : ∀ i, IsCompact (L i)) (hLD : ∀ i, L i ⊆ D i) (hD : ∀ i, IsOpen (D i))
    (hDW : ∀ i, D i ⊆ W) (hDG : ∀ i (g : G), ∀ x ∈ D i, g • x ∈ D i) {τ : M → ℝ}
    (hτ : ∀ (g : G) x, τ (g • x) = τ x) {ν : Type*} [Finite ν] {c : ι → ν → ℝ → M}
    (hc : ∀ i l, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c i l)) (hcW : ∀ i l s, c i l s ∈ W)
    (hc1 : ∀ i l s, ∃ g : G, c i l s = g • c i l (Int.fract s))
    (hcd : ∀ i j, i ≠ j → ∀ l m s s', τ (c i l s) ≠ τ (c j m s')) :
    ∃ O, IsRegionSystem G W L D O ∧ ∀ i l s, c i l s ∈ O i := by
  set C : ι → Set M := fun i => ⋃ a : G × ν, (a.1 • ·) '' (c i a.2 '' Icc 0 1) with hC
  obtain ⟨O, hO, hCO⟩ := exists_isRegionSystem (I := I) hE hG hW hWc hWG hL hLD hD hDW hDG (C := C)
    (fun i => isCompact_iUnion fun a => (isCompact_Icc.image (hc i _).continuous).image
      (hG a.1).continuous)
    (fun i x hx => by
      obtain ⟨a, _, ⟨s, -, rfl⟩, rfl⟩ := mem_iUnion.1 hx
      exact hWG _ _ (hcW _ _ _))
    (fun i g x hx => by
      obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨(g * a.1, a.2), y, hy, mul_smul g a.1 y⟩)
    (fun i => .iUnion fun a => ((IsCoveredByCurves.of_curve (hc i _)).mono
      (image_subset_range _ _)).image (hG a.1))
    (F := fun i => range fun a : G × ν => a.1 • c i a.2 0) (fun i => finite_range _)
    (fun i x hx => by
      obtain ⟨a, hx⟩ := mem_iUnion.1 hx
      exact ⟨_, subset_iUnion _ a, (isPreconnected_Icc.image _ (hc i _).continuous.continuousOn)
        |>.image _ (hG a.1).continuous.continuousOn, hx, _, ⟨_, ⟨0, by simp, rfl⟩, rfl⟩, a, rfl⟩)
    fun i j hij => disjoint_left.2 fun x hx hx' => by
      obtain ⟨a, _, ⟨s, -, rfl⟩, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨b, _, ⟨s', -, rfl⟩, hb⟩ := mem_iUnion.1 hx'
      have h1 := congrArg τ hb
      simp only [hτ] at h1
      exact hcd i j hij _ _ _ _ h1.symm
  refine ⟨O, hO, fun i l s => hCO i ?_⟩
  obtain ⟨g, hg⟩ := hc1 i l s
  exact mem_iUnion.2 ⟨(g, l), _, ⟨_, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩, hg.symm⟩

end FurtherProofs.PropertyP
