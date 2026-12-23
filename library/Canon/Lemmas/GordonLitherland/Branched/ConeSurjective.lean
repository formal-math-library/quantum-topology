/-
Every 2-cycle of the branched cover of a push-in is homologous to a pair of cones.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.GordonLitherland.Branched.TubeSlide
import Canon.Lemmas.SingularHomology.SubdivisionCarried

/-!
# The cone classes exhaust the second homology

The two open sheets and the part of the cover over a tube below the pushed surface cover a
branched double cover of a push-in.  A 2-cycle may be taken small for this cover.  The slide of
the tube moves its part over the tube into the pushed surface and keeps each sheet, so the cycle
becomes a sum of chains of the two sheets with boundary in the pushed surface; the cone domain
being acyclic, this is the difference of the lifts of one chain of the cone domain.

## Main results

* `AlgebraicTopology.mem_singularChainsIn_of_add_mem`: a summand of a chain carried by a set is
  carried by the set if the other summand lies apart from it.
* `AlgebraicTopology.exists_add_add_boundary_eq_sub`: a cycle is homologous to a sum of chains
  carried by the members of a cover by three open sets.
* `Knot.GordonLitherland.BranchFrame.exists_isConeClass_cycleClass`: the class of every 2-cycle
  is the cone class of a cycle of the surface.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- A summand of a chain carried by `T` is carried by `T` if the other summand lies apart from
it. -/
theorem mem_singularChainsIn_of_add_mem {S S' T : Set X} {n : ℕ} {a b : singularChain X n}
    (h : Disjoint S S') (ha : a ∈ singularChainsIn X S n) (hb : b ∈ singularChainsIn X S' n)
    (hab : a + b ∈ singularChainsIn X T n) : a ∈ singularChainsIn X T n := by
  classical
  refine (mem_singularChainsIn_iff a).2 fun σ hσ t => (mem_singularChainsIn_iff _).1 hab σ ?_ t
  have hb0 : b σ = 0 := Finsupp.notMem_support_iff.1 fun hσb =>
    Set.disjoint_left.1 h ((mem_singularChainsIn_iff a).1 ha σ hσ t)
      ((mem_singularChainsIn_iff b).1 hb σ hσb t)
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, hb0, add_zero]
  exact Finsupp.mem_support_iff.1 hσ

/-- A cycle is homologous to a sum of chains carried by the members of a cover by three open
sets. -/
theorem exists_add_add_boundary_eq_sub {A B C : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hC : IsOpen C) (hcov : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ C) {n : ℕ} {z : singularChain X (n + 1)}
    (hz : singularChainBoundary X (n + 1) z = 0) :
    ∃ zA ∈ singularChainsIn X A (n + 1), ∃ zB ∈ singularChainsIn X B (n + 1),
      ∃ zC ∈ singularChainsIn X C (n + 1), ∃ w : singularChain X (n + 2),
        singularChainBoundary X (n + 2) w = z - (zA + zB + zC) := by
  classical
  have h𝒰 : ⋃ V ∈ ({A, B, C} : Set (Set X)), interior V = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    simpa [hA.interior_eq, hB.interior_eq, hC.interior_eq] using hcov q
  obtain ⟨z', -, hsmall, v, hv, w, hw⟩ := exists_small_boundary_eq_sub_sub h𝒰 (μ := z) (S := ∅)
    (hz ▸ zero_mem _)
  rw [eq_zero_of_mem_singularChainsIn_of_disjoint disjoint_bot_left hv hv, sub_zero] at hw
  let p : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ → Prop := fun σ =>
    ∀ t, SingularSimplex.toMap σ t ∈ A
  let q : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ → Prop := fun σ =>
    ∀ t, SingularSimplex.toMap σ t ∈ B
  refine ⟨z'.filter p, ?_, (z'.filter fun σ => ¬p σ).filter q, ?_,
    (z'.filter fun σ => ¬p σ).filter fun σ => ¬q σ, ?_, w, ?_⟩
  · refine (mem_singularChainsIn_iff _).2 fun σ hσ => ?_
    simp only [Finsupp.support_filter, Finset.mem_filter] at hσ
    exact hσ.2
  · refine (mem_singularChainsIn_iff _).2 fun σ hσ => ?_
    simp only [Finsupp.support_filter, Finset.mem_filter] at hσ
    exact hσ.2
  · refine (mem_singularChainsIn_iff _).2 fun σ hσ => ?_
    simp only [Finsupp.support_filter, Finset.mem_filter] at hσ
    obtain ⟨V, hV, hσV⟩ := hsmall σ hσ.1.1
    rcases hV with rfl | rfl | rfl
    exacts [absurd hσV hσ.1.2, absurd hσV hσ.2, hσV]
  · rw [hw, add_assoc, Finsupp.filter_add_filter_not, Finsupp.filter_add_filter_not]

end AlgebraicTopology

namespace Knot.GordonLitherland.BranchFrame

open Set AlgebraicTopology

variable {M : Type} [TopologicalSpace M] {F C : Set E3} {f : E3 → ℝ} {π : M → E4}
  (D : BranchFrame F C f π)

/-- A sheet is an embedding. -/
theorem isEmbedding_sheetMap (i : Fin 2) : Topology.IsEmbedding (D.sheetMap i) :=
  .of_comp (D.sheetMap i).continuous D.cover.continuous (by
    rw [show π ∘ D.sheetMap i = Subtype.val from funext fun y => D.sheets.proj i _ y.2]
    exact .subtypeVal)

/-- An open sheet lies in its sheet. -/
theorem sheetSet_subset_range (i : Fin 2) : D.sheetSet i ⊆ range (D.sheetMap i) :=
  fun _ hq => ⟨⟨_, Or.inl hq.1⟩, hq.2.symm⟩

/-- The two open sheets are disjoint. -/
theorem disjoint_sheetSet : Disjoint (D.sheetSet 0) (D.sheetSet 1) :=
  Set.disjoint_left.2 fun _ h0 h1 =>
    absurd (D.sheets.index_eq h0.1 (h0.2.symm.trans h1.2)) zero_ne_one

/-- A chain of an open sheet with boundary over the tube becomes, with the prism of its boundary,
the lift of a chain whose boundary lies in the pushed surface. -/
theorem exists_push_eq_add_prismOperator [T2Space M] {c : ℝ}
    (H : C(unitInterval × ↥(π ⁻¹' D.tube c), M)) (r : C(↥(π ⁻¹' D.tube c), F))
    (h0 : ∀ q, H (0, q) = q) (h1 : ∀ q, H (1, q) = D.sheetMap 0 (D.pushMap (r q)))
    (hH : ∀ i (q : ↥(π ⁻¹' D.tube c)), (q : M) ∈ D.sheetSet i →
      ∀ t, H (t, q) ∈ range (D.sheetMap i))
    (i : Fin 2) {z : singularChain M 2} (hz : z ∈ singularChainsIn M (D.sheetSet i) 2)
    {b : singularChain ↥(π ⁻¹' D.tube c) 1}
    (hb : singularChainPush 1 ((ContinuousMap.id M).restrict (π ⁻¹' D.tube c)) b =
      singularChainBoundary M 2 z) :
    singularChainBoundary _ 1 b = 0 ∧ ∃ u : singularChain (coneDomain F f) 2,
      singularChainPush 2 (D.sheetMap i) u = z + prismOperator H 1 b ∧
      singularChainBoundary _ 2 u = singularChainPush 1 (D.pushMap.comp r) b := by
  set ι := (ContinuousMap.id M).restrict (π ⁻¹' D.tube c)
  have hι : Function.Injective ι := Subtype.val_injective
  have hdb : singularChainBoundary _ 1 b = 0 := by
    apply singularChainPush_injective 0 hι
    refine (singularChainBoundary_singularChainPush 1 ι b).symm.trans ?_
    rw [hb, map_zero, singularChainBoundary_singularChainBoundary_succ 1 z]
  have hbS : b ∈ singularChainsIn _ (ι ⁻¹' D.sheetSet i) 1 := by
    refine mem_singularChainsIn_of_singularChainPush_mem hι ?_
    have hr : range ι = π ⁻¹' D.tube c := Subtype.range_coe
    rw [image_preimage_eq_inter_range, hr, hb]
    have hzS := singularChainBoundary_mem_singularChainsIn (n := 2) hz
    have hzT : singularChainBoundary M 2 z ∈ singularChainsIn M (π ⁻¹' D.tube c) 1 := ⟨b, hb⟩
    exact mem_singularChainsIn_inter hzS hzT
  obtain ⟨u, hu⟩ := exists_singularChainPush_eq_of_isEmbedding (D.isEmbedding_sheetMap i)
    (c := z + prismOperator H 1 b) (add_mem
      (singularChainsIn_mono (D.sheetSet_subset_range i) 2 hz)
      (prismOperator_mem_singularChainsIn H 1 (fun q hq => hH i q hq) hbS))
  refine ⟨hdb, u, hu, singularChainPush_injective 1 (D.isEmbedding_sheetMap i).injective ?_⟩
  refine (singularChainBoundary_singularChainPush 2 _ u).symm.trans ?_
  rw [hu, map_add, singularChainBoundary_prismOperator_succ, hdb, map_zero, sub_zero]
  have e0 : homotopySlice H 0 = ι := ContinuousMap.ext h0
  have e1 : homotopySlice H 1 = (D.sheetMap i).comp (D.pushMap.comp r) := by
    ext q
    refine (h1 q).trans ?_
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · rfl
    · exact DFunLike.congr_fun D.sheetMap_comp_pushMap (r q)
  rw [e0, e1, hb, singularChainPush_comp]
  abel

/-- **Every class is a cone class.**  The class of a 2-cycle of the branched cover is the cone
class of a cycle of the surface. -/
theorem exists_isConeClass_cycleClass [T2Space M] [CompactSpace M] {x : singularChain M 2}
    (hx : singularChainBoundary M 2 x = 0) :
    ∃ a, singularChainBoundary F 1 a = 0 ∧ D.IsConeClass a
      (cycleClass ℤ (singularChainComplexB ℤ M) 2
        ((singularChainLinearEquivFinsupp ℤ M 2).symm x)) := by
  obtain ⟨c, hc, hcF⟩ := D.exists_level
  set T : Set M := π ⁻¹' D.tube c
  obtain ⟨H, r, h0, h1, hH⟩ := D.exists_tubeSlide c
  have hcov : ∀ q, q ∈ D.sheetSet 0 ∨ q ∈ D.sheetSet 1 ∨ q ∈ T := fun q => by
    by_cases hU : π q ∈ cutBall F f
    · obtain ⟨i, hi⟩ := D.sheets.exists_eq q hU
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      exacts [Or.inl ⟨hU, hi⟩, Or.inr (Or.inl ⟨hU, hi⟩)]
    · exact Or.inr (Or.inr (D.cutSet_subset_tube hc.1.le hcF
        (by_contra fun h => hU ⟨D.cover.mem_closedBall q, h⟩)))
  obtain ⟨z0, hz0, z1, hz1, zT, hzT, w, hw⟩ := exists_add_add_boundary_eq_sub
    (D.isOpen_sheetSet 0) (D.isOpen_sheetSet 1)
    ((D.isOpen_tube c).preimage D.cover.continuous) hcov (n := 1) hx
  set ι := (ContinuousMap.id M).restrict T
  have hι : Function.Injective ι := Subtype.val_injective
  obtain ⟨zT', rfl⟩ : ∃ d, singularChainPush 2 ι d = zT := hzT
  -- the boundaries of the pieces in the sheets lie over the tube
  have hd : singularChainBoundary M 2 z0 + singularChainBoundary M 2 z1 +
      singularChainPush 1 ι (singularChainBoundary _ 2 zT') = 0 := by
    have h := congrArg (singularChainBoundary M 2) hw
    rw [singularChainBoundary_singularChainBoundary_succ 2 w, map_sub, hx, zero_sub, eq_comm,
      neg_eq_zero, map_add, map_add, singularChainBoundary_singularChainPush] at h
    exact h
  have h01 : singularChainBoundary M 2 z0 + singularChainBoundary M 2 z1 ∈
      singularChainsIn M T 1 := by
    rw [eq_neg_of_add_eq_zero_left hd]
    exact neg_mem ⟨_, rfl⟩
  have hB0 := singularChainBoundary_mem_singularChainsIn hz0
  have hB1 := singularChainBoundary_mem_singularChainsIn hz1
  obtain ⟨b0, hb0⟩ : ∃ b, singularChainPush 1 ι b = singularChainBoundary M 2 z0 :=
    mem_singularChainsIn_of_add_mem D.disjoint_sheetSet hB0 hB1 h01
  obtain ⟨b1, hb1⟩ : ∃ b, singularChainPush 1 ι b = singularChainBoundary M 2 z1 :=
    mem_singularChainsIn_of_add_mem D.disjoint_sheetSet.symm hB1 hB0 (by rwa [add_comm])
  obtain ⟨-, u0, hu0, hdu0⟩ := D.exists_push_eq_add_prismOperator H r h0 h1 hH 0 hz0 hb0
  obtain ⟨hdb1, u1, hu1, hdu1⟩ := D.exists_push_eq_add_prismOperator H r h0 h1 hH 1 hz1 hb1
  have hbT : singularChainBoundary _ 2 zT' = -b0 - b1 := by
    apply singularChainPush_injective 1 hι
    rw [map_sub, map_neg, hb0, hb1]
    linear_combination (norm := abel) hd
  -- the chain of the cone domain and the cycle of the surface
  set κ : singularChain (coneDomain F f) 2 :=
    u0 + singularChainPush 2 (D.pushMap.comp r) zT' with hκ
  have hdκ : singularChainBoundary _ 2 κ = singularChainPush 1 D.pushMap
      (-singularChainPush 1 r b1) := by
    rw [hκ, map_add, hdu0, singularChainBoundary_singularChainPush, hbT, map_sub, map_neg,
      map_neg, ← singularChainPush_comp]
    abel
  obtain ⟨v, hv⟩ := D.exists_boundary_eq (k := 1) (z := u1 + κ) (by
    rw [map_add, hdu1, hdκ, map_neg, ← singularChainPush_comp, add_neg_cancel])
  refine ⟨-singularChainPush 1 r b1, by
    rw [map_neg, singularChainBoundary_singularChainPush, hdb1, map_zero, neg_zero], κ, hdκ, ?_⟩
  refine (cycleClass_symm_eq_iff _ _ hx (D.boundary_lift hdκ)).2
    ⟨w - prismOperator H 2 zT' + singularChainPush 3 (D.sheetMap 1) v, ?_⟩
  have e0 : homotopySlice H 0 = ι := ContinuousMap.ext h0
  have e1 : homotopySlice H 1 = (D.sheetMap 0).comp (D.pushMap.comp r) := ContinuousMap.ext h1
  rw [map_add, map_sub, hw, singularChainBoundary_prismOperator_succ, e0, e1,
    singularChainBoundary_singularChainPush, hv, hbT, lift, hκ, map_sub (prismOperator H 1),
    map_neg (prismOperator H 1), map_add, map_add, map_add, hu0, hu1,
    singularChainPush_comp 2 (D.sheetMap 0) (D.pushMap.comp r)]
  abel

end Knot.GordonLitherland.BranchFrame
