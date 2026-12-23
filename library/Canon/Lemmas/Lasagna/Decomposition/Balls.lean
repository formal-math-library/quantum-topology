/-
Cycles in disjoint contractible sets and open enlargements of disjoint balls.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Mathlib.Analysis.Convex.Contractible

/-!
# The balls of a filling and the cycles they carry

A cycle of positive degree carried by finitely many disjoint contractible sets, all open or all
closed, bounds a chain carried by them.  The balls of a filling are compact and contractible,
and disjoint balls have disjoint open contractible neighbourhoods.

## Main results

* `AlgebraicTopology.exists_boundary_eq_of_mem_iUnion`: cycles in disjoint contractible sets.
* `Lasagna.Ball.isCompact_image`, `Lasagna.Ball.contractibleSpace_image`: the image of a ball.
* `Lasagna.exists_open_contractible_nhds`: neighbourhoods of disjoint balls.
-/

open scoped Manifold ContDiff Topology
open Metric Set Module

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {ι : Type*} [Finite ι]

/-- A cycle of positive degree carried by finitely many disjoint contractible sets, all open or
all closed, is the boundary of a chain carried by them. -/
theorem exists_boundary_eq_of_mem_iUnion {V : ι → Set X}
    (hd : Pairwise fun i j => Disjoint (V i) (V j))
    (hV : (∀ i, IsOpen (V i)) ∨ ∀ i, IsClosed (V i)) (hc : ∀ i, ContractibleSpace (V i)) {k : ℕ}
    {z : singularChain X (k + 1)} (hz : z ∈ singularChainsIn X (⋃ i, V i) (k + 1))
    (hcyc : singularChainBoundary X (k + 1) z = 0) :
    ∃ w ∈ singularChainsIn X (⋃ i, V i) (k + 2), singularChainBoundary X (k + 2) w = z := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ (s : Finset ι) (z : singularChain X (k + 1)),
      z ∈ singularChainsIn X (⋃ i ∈ s, V i) (k + 1) → singularChainBoundary X (k + 1) z = 0 →
      ∃ w ∈ singularChainsIn X (⋃ i ∈ s, V i) (k + 2),
        singularChainBoundary X (k + 2) w = z by
    simpa using H Finset.univ z (by simpa using hz) hcyc
  intro s
  induction s using Finset.induction with
  | empty =>
    intro z hz _
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    exact (eq_zero_of_mem_singularChainsIn_of_disjoint (S := ⋃ i ∈ (∅ : Finset ι), V i)
      (T := ⋃ i ∈ (∅ : Finset ι), V i) (by simp) hz hz).symm
  | insert a s ha ih =>
    intro z hz hcyc
    rw [Finset.set_biUnion_insert] at hz ⊢
    have hdis : Disjoint (V a) (⋃ i ∈ s, V i) := by
      simp only [disjoint_iUnion_right]
      exact fun i hi => hd fun h => ha (h ▸ hi)
    obtain ⟨zA, hzA, zB, hzB, rfl⟩ : ∃ zA ∈ singularChainsIn X (V a) (k + 1),
        ∃ zB ∈ singularChainsIn X (⋃ i ∈ s, V i) (k + 1), z = zA + zB := by
      rcases hV with h | h
      · exact exists_add_of_mem_singularChainsIn_union_of_disjoint (h a)
          (isOpen_biUnion fun i _ => h i) hdis hz
      · exact exists_add_of_mem_singularChainsIn_union_of_isClosed (h a)
          (s.finite_toSet.isClosed_biUnion fun i _ => h i) hdis hz
    rw [map_add] at hcyc
    have hA : singularChainBoundary X (k + 1) zA = 0 := by
      refine eq_zero_of_mem_singularChainsIn_of_disjoint hdis
        (singularChainBoundary_mem_singularChainsIn hzA) ?_
      rw [eq_neg_of_add_eq_zero_left hcyc]
      exact Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn hzB)
    rw [hA, zero_add] at hcyc
    have := hc a
    obtain ⟨wA, hwA, hwA'⟩ := exists_boundary_eq_of_contractibleSpace hzA hA
    obtain ⟨wB, hwB, hwB'⟩ := ih zB hzB hcyc
    exact ⟨wA + wB, Submodule.add_mem _ (singularChainsIn_mono subset_union_left _ hwA)
      (singularChainsIn_mono subset_union_right _ hwB), by rw [map_add, hwA', hwB']⟩

end AlgebraicTopology

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

omit [CompleteSpace E] [T2Space W] in
/-- The image of a ball is compact. -/
theorem Ball.isCompact_image (φ : Ball o) : IsCompact φ.image := by
  obtain ⟨U, -, hU, hs, -⟩ := φ.exists_open'
  exact (isCompact_closedBall _ _).image_of_continuousOn (hs.continuousOn.mono hU)

omit [CompleteSpace E] in
/-- The image of a ball is contractible. -/
theorem Ball.contractibleSpace_image (φ : Ball o) : ContractibleSpace φ.image := by
  obtain ⟨U, -, hU, hs, hi, -⟩ := φ.exists_open'
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  let e : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → W := fun p => φ.toFun p
  have he : Continuous e :=
    (hs.continuousOn.mono hU).comp_continuous continuous_subtype_val fun p => p.2
  have hinj : Function.Injective e := fun p q h => Subtype.ext (hi (hU p.2) (hU q.2) h)
  let h := (he.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  have hr : range e = φ.image := by
    ext x
    simp [e, Ball.image]
  exact (h.trans (Homeomorph.setCongr hr)).symm.contractibleSpace

/-- Disjoint balls have disjoint open contractible neighbourhoods. -/
theorem exists_open_contractible_nhds {ι : Type*} [Finite ι] (b : ι → Ball o)
    (hb : Pairwise fun i j => Disjoint (b i).image (b j).image) :
    ∃ V : ι → Set W, (∀ i, IsOpen (V i) ∧ (b i).image ⊆ V i ∧ ContractibleSpace (V i)) ∧
      Pairwise fun i j => Disjoint (V i) (V j) := by
  classical
  have hsep : ∀ i j : ι, ∃ P : Set W × Set W, IsOpen P.1 ∧ IsOpen P.2 ∧
      (i ≠ j → (b i).image ⊆ P.1 ∧ (b j).image ⊆ P.2 ∧ Disjoint P.1 P.2) := fun i j => by
    by_cases h : i = j
    · exact ⟨(univ, univ), isOpen_univ, isOpen_univ, fun h' => (h' h).elim⟩
    · obtain ⟨A, B, hA, hB, h1, h2, h3⟩ := SeparatedNhds.of_isCompact_isCompact
        (b i).isCompact_image (b j).isCompact_image (hb h)
      exact ⟨(A, B), hA, hB, fun _ => ⟨h1, h2, h3⟩⟩
  choose P hP1 hP2 hP using hsep
  let O : ι → Set W := fun i => ⋂ j, if i = j then univ else (P i j).1 ∩ (P j i).2
  have hO : ∀ i, IsOpen (O i) := fun i => isOpen_iInter_of_finite fun j => by
    split_ifs
    · exact isOpen_univ
    · exact (hP1 i j).inter (hP2 j i)
  have hOb : ∀ i, (b i).image ⊆ O i := fun i x hx => mem_iInter.2 fun j => by
    split_ifs with h
    · trivial
    · exact ⟨(hP i j h).1 hx, (hP j i (Ne.symm h)).2.1 hx⟩
  have hOd : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j h => by
    refine disjoint_left.2 fun x hi hj => ?_
    have h1 := mem_iInter.1 hi j
    have h2 := mem_iInter.1 hj i
    rw [if_neg h] at h1
    rw [if_neg (Ne.symm h)] at h2
    exact disjoint_left.1 (hP i j h).2.2 h1.1 h2.2
  have key : ∀ i, ∃ V, IsOpen V ∧ (b i).image ⊆ V ∧ V ⊆ O i ∧ ContractibleSpace V := fun i => by
    obtain ⟨U, hUo, hU, hs, hi, hp, -⟩ := (b i).exists_open'
    have hG : IsOpen (U ∩ (b i).toFun ⁻¹' O i) := hs.continuousOn.isOpen_inter_preimage hUo (hO i)
    have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊆ U ∩ (b i).toFun ⁻¹' O i :=
      fun p hpb => ⟨hU hpb, hOb i ⟨p, hpb, rfl⟩⟩
    obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      |>.exists_thickening_subset_open hG hsub
    rw [thickening_closedBall hδ zero_le_one] at hδU
    have : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin 4)) (δ + 1)) :=
      (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self (by linarith)⟩
    let e : ball (0 : EuclideanSpace ℝ (Fin 4)) (δ + 1) → W := fun p => (b i).toFun p
    have he : Continuous e :=
      (hs.continuousOn.mono fun p hp => (hδU hp).1).comp_continuous continuous_subtype_val
        fun p => p.2
    have hinj : Function.Injective e := fun p q h =>
      Subtype.ext (hi (hδU p.2).1 (hδU q.2).1 h)
    have hopen : IsOpenMap e := by
      refine isOpenMap_iff_nhds_le.2 fun p => ?_
      have hpU := (hδU p.2).1
      obtain ⟨A, hA, -⟩ := hp _ hpU
      have hmap := Manifold.map_nhds_eq_of_surjective_mfderiv (f := (b i).toFun) (x := (p : _))
        ((hs.contMDiffAt (hUo.mem_nhds hpU)).of_le (by simp))
        (fun v => ⟨A.symm v, (hA _).symm.trans (A.apply_symm_apply v)⟩)
        BoundarylessManifold.isInteriorPoint
      show 𝓝 (e p) ≤ Filter.map ((b i).toFun ∘ Subtype.val) (𝓝 p)
      rw [← Filter.map_map, isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq, hmap]
    have hemb := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap he hinj hopen
    refine ⟨range e, hemb.isOpen_range, ?_, ?_,
      hemb.isEmbedding.toHomeomorph.symm.contractibleSpace⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨⟨p, mem_ball.2 ((mem_closedBall.1 hp).trans_lt (by linarith))⟩, rfl⟩
    · rintro _ ⟨p, rfl⟩
      exact (hδU p.2).2
  choose V hVo hVb hVO hVc using key
  exact ⟨V, fun i => ⟨hVo i, hVb i, hVc i⟩, fun i j h => (hOd i j h).mono (hVO i) (hVO j)⟩

end Lasagna

end
