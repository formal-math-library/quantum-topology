import Canon.Lemmas.Links.Proofs.BlobComplex.SmallBalls
import Canon.Lemmas.StatementNotions.PLSkeinModule.Classes
import Canon.Models.StatementNotions.PLBlobCategory.Maps
import Mathlib.Topology.PartitionOfUnity

/-!
# Homotopic maps in the skein module of a piecewise-linear manifold

Let local relations on maps from piecewise-linear manifolds to a space identify the maps of balls
that are homotopic relative to the boundary.  Then they identify the homotopic maps of every compact
manifold `X`: with a partition of unity the homotopy is the composite of homotopies that move the
points of one small ball only.

## Main results

* `Published.Links.BlobSkein.sub_mem_relations_of_homotopicRel`
-/

open Set Filter Topology PLBlob PLTopology PLFieldsSanity

universe w

noncomputable section

namespace Published.Links.BlobSkein

/-- Maps that agree at the boundary points have the same boundary value. -/
theorem bd_eq_bd {N k : ℕ} {T : Type} [TopologicalSpace T] {X : Manifold (k + 1)}
    {f g : (maps N T).Field X} (h : ∀ p, f.1 (X.incl p) = g.1 (X.incl p)) :
    (maps N T).bd f = (maps N T).bd g :=
  (maps N T).restricts_incl_iff.1 (funext fun p =>
    (congrFun ((maps N T).restricts_bd g) p).trans (h p).symm)

variable {n : ℕ} {T : Type} [TopologicalSpace T] {K : Type w} [CommRing K]
  {U : LocalRelations (maps (n + 1) T) K}
  (hU : ∀ (B : Manifold (n + 1)) (hB : B.IsBall) (f g : (maps (n + 1) T).Field B),
    f.1.HomotopicRel g.1 (range B.incl) →
      Finsupp.single f 1 - Finsupp.single g 1 ∈ U.rel B hB ((maps (n + 1) T).bd f))
  {X : Manifold (n + 1)} {c : (maps (n + 1) T).Field X.boundary}
  {x y : {x : (maps (n + 1) T).Field X // (maps (n + 1) T).bd x = c}}

include hU

/-- A homotopy that moves only the points of one small ball. -/
theorem sub_mem_relations_of_isBallAround {M M' : Manifold (n + 1)} {O : Set X} {a : M → X}
    {b : M' → X} (h : IsBallAround O a b)
    (hxy : x.1.1.HomotopicRel y.1.1 (Oᶜ ∪ range X.incl)) :
    Finsupp.single x 1 - Finsupp.single y 1 ∈ U.relations c := by
  obtain ⟨N, s, s', hab⟩ := h.exists_isCover
  obtain ⟨H⟩ := hxy
  let A : C(M, X) := ⟨a, hab.isPL_left.continuous⟩
  let B : C(M', X) := ⟨b, hab.isPL_right.continuous⟩
  refine LocalRelations.sub_mem_relations U hab h.isBall (y := ⟨x.1.1.comp A, le_rfl⟩)
    (y' := ⟨y.1.1.comp A, le_rfl⟩) (r := ⟨x.1.1.comp B, le_rfl⟩) (hU M h.isBall _ _
      ⟨H.toHomotopy.compContinuousMap A, ?_⟩) rfl rfl rfl (funext fun p => ?_)
  · rintro t _ ⟨m, rfl⟩
    refine H.eq_fst t ?_
    by_cases hm : a (M.incl m) ∈ O
    · exact .inr (h.mem_range_incl m hm)
    · exact .inl hm
  · exact H.fst_eq_snd (.inl fun hp => disjoint_left.1 h.disjoint_range hp ⟨p, rfl⟩)

/-- **Homotopic maps have the same class**: if local relations identify the maps of balls that are
homotopic relative to the boundary, then they identify the maps of a compact manifold that are
homotopic relative to the boundary. -/
theorem sub_mem_relations_of_homotopicRel (hxy : x.1.1.HomotopicRel y.1.1 (range X.incl)) :
    Finsupp.single x 1 - Finsupp.single y 1 ∈ U.relations c := by
  classical
  obtain ⟨H⟩ := hxy
  choose O M M' a b h hz _ using fun z : X => exists_isBallAround z univ_mem
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ O (fun z => (h z).isOpen)
    fun z _ => mem_iUnion.2 ⟨z, hz z⟩
  have hfin := f.locallyFinite.finite_nonempty_of_compact
  have hsum (p : X) {s : Finset X} (hs : hfin.toFinset ⊆ s) : ∑ z ∈ s, f z p = 1 :=
    (finsum_eq_sum_of_support_subset _ fun z hz => hs (hfin.mem_toFinset.2 ⟨p, hz⟩)).symm.trans
      (f.sum_eq_one (mem_univ p))
  -- the partial sums of the partition of unity
  let ρ (s : Finset X) : C(X, unitInterval) := ⟨fun p => ⟨∑ z ∈ s, f z p,
    Finset.sum_nonneg fun z _ => f.nonneg z p,
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun z _ _ =>
      f.nonneg z p).trans_eq (hsum p Finset.subset_union_right)⟩,
    (continuous_finsetSum _ fun z _ => (f z).continuous).subtype_mk _⟩
  let field (s : Finset X) : {x : (maps (n + 1) T).Field X // (maps (n + 1) T).bd x = c} :=
    ⟨⟨H.toContinuousMap.comp ((ρ s).prodMk (.id X)), le_rfl⟩,
      (bd_eq_bd fun p => H.eq_fst (ρ s (X.incl p)) ⟨p, rfl⟩).trans x.2⟩
  have hfield (s : Finset X) : Finsupp.single x 1 - Finsupp.single (field s) 1 ∈ U.relations c := by
    induction s using Finset.induction_on with
    | empty =>
      have : field ∅ = x := Subtype.ext (Subtype.ext (ContinuousMap.ext fun p => H.apply_zero p))
      rw [this, sub_self]
      exact zero_mem _
    | insert z s hz ih =>
      have hρ (p : X) (hp : p ∉ O z) : ρ (insert z s) p = ρ s p := Subtype.ext <|
        (Finset.sum_insert hz).trans (add_eq_right.2 (Function.notMem_support.1 fun h =>
          hp (hf z (subset_closure h))))
      refine sub_add_sub_cancel _ (Finsupp.single (field s) (1 : K)) _ ▸ add_mem ih
        (sub_mem_relations_of_isBallAround hU (h z) ⟨⟨⟨H.toContinuousMap.comp ⟨fun q =>
          (⟨(1 - q.1.1) * ρ s q.2 + q.1.1 * ρ (insert z s) q.2, ?_⟩, q.2), ?_⟩,
            fun p => ?_, fun p => ?_⟩, fun t p hp => ?_⟩⟩)
      · exact convex_Icc 0 1 (ρ s q.2).2 (ρ (insert z s) q.2).2 (sub_nonneg.2 q.1.2.2) q.1.2.1
          (by ring)
      · fun_prop
      · exact congrArg (fun t => H (t, p)) (Subtype.ext (by simp))
      · exact congrArg (fun t => H (t, p)) (Subtype.ext (by simp))
      · obtain hp | hp := hp
        · exact congrArg (fun t => H (t, p)) (Subtype.ext (by rw [hρ p hp]; ring))
        · exact (H.eq_fst _ hp).trans (H.eq_fst _ hp).symm
  have hy : field hfin.toFinset = y := Subtype.ext (Subtype.ext (ContinuousMap.ext fun p =>
    (congrArg (fun t => H (t, p)) (Subtype.ext (hsum p subset_rfl))).trans (H.apply_one p)))
  exact hy ▸ hfield _

end Published.Links.BlobSkein

end
