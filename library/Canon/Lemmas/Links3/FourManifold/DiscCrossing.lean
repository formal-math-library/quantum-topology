/-
Crossings of thickened discs.
-/
import Canon.Lemmas.DiscEmbedding.Plumbing.Crossing

/-!
# Crossings of thickened discs

Finitely many thickened discs in a manifold of twice their dimension, which cross transversally
wherever they meet, cross in finitely many points.

## Main results

* `Published3.FourManifold.forall_exists_add_iff`: two planes span a space of twice their dimension
  exactly when they meet in the origin alone.
* `Published3.FourManifold.finite_setOf_crossing`: there are finitely many crossings.
-/

open Filter Function Metric Set
open scoped ContDiff Manifold Topology

namespace Published3.FourManifold

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]

/-- In a space isomorphic to the product of two planes, two maps of planes span the space exactly
when they are injective and their images meet in the origin alone. -/
theorem forall_exists_add_iff {D D' : ℂ × ℂ →L[ℝ] EM} (hD : Bijective D) :
    (∀ w, ∃ u v : ℂ, D (u, 0) + D' (v, 0) = w) ↔
      ∀ u w : ℂ, D (u, 0) = D' (w, 0) → u = 0 ∧ w = 0 := by
  let T : ℂ × ℂ →ₗ[ℝ] EM := LinearMap.coprod (D.toLinearMap ∘ₗ LinearMap.inl ℝ ℂ ℂ)
    (D'.toLinearMap ∘ₗ LinearMap.inl ℝ ℂ ℂ)
  let e : (ℂ × ℂ) ≃ₗ[ℝ] EM := LinearEquiv.ofBijective D.toLinearMap hD
  have : FiniteDimensional ℝ EM := e.finiteDimensional
  have hT : ∀ u v : ℂ, T (u, v) = D (u, 0) + D' (v, 0) := fun u v => rfl
  have h1 : (∀ w, ∃ u v : ℂ, D (u, 0) + D' (v, 0) = w) ↔ Surjective T :=
    forall_congr' fun w => by simp [hT]
  rw [h1, ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq,
    injective_iff_map_eq_zero]
  have hneg : ∀ w : ℂ, D' (-w, 0) = -D' (w, 0) := fun w => by
    rw [← map_neg, Prod.neg_mk, neg_zero]
  constructor
  · intro h u w huw
    have h0 := h (u, -w) (by rw [hT, hneg, huw, add_neg_cancel])
    exact ⟨congrArg Prod.fst h0, neg_eq_zero.1 (congrArg Prod.snd h0)⟩
  · rintro h ⟨u, w⟩ huw
    obtain ⟨rfl, h2⟩ := h u (-w) (by rw [hneg]; exact eq_neg_of_add_eq_zero_left huw)
    rw [neg_eq_zero.1 h2, Prod.mk_zero_zero]

variable {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M] {ι : Type*}

/-- **Finitely many crossings.**  Finitely many thickened discs which are transverse wherever two
points of them have the same image have only finitely many such pairs of points. -/
theorem finite_setOf_crossing [Finite ι] {F : ι → ℂ × ℂ → M} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hD : closedBall 0 1 ×ˢ {0} ⊆ U) (hF : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ (F i) U)
    (hb : ∀ i, ∀ p ∈ U, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (F i) p)) {P : Set ((ι × ℂ) × ι × ℂ)}
    (hP : ∀ z, z ∈ P ↔ z.1 ≠ z.2 ∧ z.1.2 ∈ closedBall 0 1 ∧ z.2.2 ∈ closedBall 0 1 ∧
      F z.1.1 (z.1.2, 0) = F z.2.1 (z.2.2, 0))
    (htr : ∀ z ∈ P, ∀ w : EM, ∃ u v : ℂ,
      (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (F z.1.1) (z.1.2, 0) (u, 0)) +
        (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (F z.2.1) (z.2.2, 0) (v, 0)) = w) : P.Finite := by
  have hmem : ∀ x ∈ closedBall (0 : ℂ) 1, (x, (0 : ℂ)) ∈ U := fun x hx => hD ⟨hx, rfl⟩
  have hK : ∀ i j, ({p : ℂ × ℂ | ((i, p.1), (j, p.2)) ∈ P}).Finite := fun i j => by
    set Q := {p : ℂ × ℂ | ((i, p.1), (j, p.2)) ∈ P}
    suffices hh : (Q ∩ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1).Finite from
      hh.subset fun p hp => ⟨hp, ((hP _).1 hp).2.1, ((hP _).1 hp).2.2.1⟩
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).induction_on
      (p := fun s => (Q ∩ s).Finite) (by simp) (fun s t hst ht => ht.subset (by gcongr))
      (fun s t hs ht => by rw [inter_union_distrib_left]; exact hs.union ht) fun q hq => ?_
    suffices hev : ∀ᶠ p in 𝓝 q, p ∈ Q → p = q from
      ⟨_, mem_nhdsWithin_of_mem_nhds hev, (finite_singleton q).subset fun p hp => hp.2 hp.1⟩
    by_cases hqQ : q ∈ Q
    · exact (DiscEmbedding.Plumbing.eventually_eq_of_crossing hU (hF i) (hF j) (hmem _ hq.1)
        (hmem _ hq.2) (hb i _ (hmem _ hq.1)) (hb j _ (hmem _ hq.2)) ((hP _).1 hqQ).2.2.2
        ((forall_exists_add_iff (EM := EM) (hb i _ (hmem _ hq.1))).1 (htr _ hqQ))).mono
          fun p hp hpQ => hp ((hP _).1 hpQ).2.2.2
    have hc : ∀ (k : ι), ∀ y ∈ closedBall (0 : ℂ) 1, ContinuousAt (fun y => F k (y, 0)) y :=
      fun k y hy => ((hF k).continuousOn.continuousAt (hU.mem_nhds (hmem _ hy))).comp
        (f := fun y : ℂ => (y, (0 : ℂ))) (continuous_id.prodMk continuous_const).continuousAt
    by_cases he : F i (q.1, 0) = F j (q.2, 0)
    · obtain ⟨rfl, hxy⟩ : i = j ∧ q.1 = q.2 := by
        by_contra hne
        exact hqQ ((hP _).2 ⟨fun h' => hne ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩,
          hq.1, hq.2, he⟩)
      obtain ⟨N, hN, hinj⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
        (((hF i).contMDiffAt (hU.mem_nhds (hmem _ hq.1))).of_le (by simp)) (hb i _ (hmem _ hq.1)).1
      have hN' := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (f := fun y : ℂ => (y, (0 : ℂ))) hN
      filter_upwards [continuousAt_fst.preimage_mem_nhds hN',
        continuousAt_snd.preimage_mem_nhds (hxy ▸ hN')] with p hp1 hp2 hp
      exact absurd (Prod.ext rfl (congrArg Prod.fst (hinj hp1 hp2 ((hP _).1 hp).2.2.2)) :
        ((i, p.1) : ι × ℂ) = (i, p.2)) ((hP _).1 hp).1
    · have hopen := isClosed_diagonal (X := M).isOpen_compl
      have hcont : ContinuousAt (fun p : ℂ × ℂ => (F i (p.1, 0), F j (p.2, 0))) q :=
        ((hc i _ hq.1).comp (f := Prod.fst) continuousAt_fst).prodMk
          ((hc j _ hq.2).comp (f := Prod.snd) continuousAt_snd)
      filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds he)] with p hp hpQ
      exact absurd ((hP _).1 hpQ).2.2.2 hp
  refine (Set.finite_iUnion fun ij : ι × ι =>
    (hK ij.1 ij.2).image fun p => ((ij.1, p.1), (ij.2, p.2))).subset fun z hz => ?_
  exact mem_iUnion.2 ⟨(z.1.1, z.2.1), (z.1.2, z.2.2), hz, rfl⟩

end Published3.FourManifold
