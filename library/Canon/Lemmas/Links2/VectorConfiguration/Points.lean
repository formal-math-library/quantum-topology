import Canon.Lemmas.Links2.VectorConfiguration.Flip
import Canon.Lemmas.Links3.PointConfiguration.Triangulation

/-!
# Point configurations as vector configurations

The points `p j` of a real vector space give the vectors `(1, p j)`, one dimension higher.  The
circuits, triangulations and flips of the points are those of the vectors.
-/

namespace Published2.VectorConfiguration

open PointedCone Published3

variable {J E : Type*} [AddCommGroup E] [Module ℝ E] {p : J → E}

/-- The cone over the vectors consists of the apex and of the rays through the points of the convex
hull. -/
theorem mem_hull_iff {S : Set J} {x : ℝ × E} : x ∈ hull ℝ ((fun j => ((1 : ℝ), p j)) '' S) ↔
    x = 0 ∨ 0 < x.1 ∧ x.1⁻¹ • x.2 ∈ convexHull ℝ (p '' S) := by
  have key (h : 0 < x.1) : x = x.1 • ((1 : ℝ), x.1⁻¹ • x.2) :=
    Prod.ext (mul_one _).symm (smul_inv_smul₀ h.ne' _).symm
  constructor
  · intro h
    obtain ⟨D, hD, c, hc, h'⟩ := exists_subset_pos h
    have h1 : ∑ j ∈ D, c j = x.1 := by simpa [Prod.fst_sum] using congrArg Prod.fst h'
    rcases D.eq_empty_or_nonempty with rfl | hD'
    · exact Or.inl h'.symm
    · have h0 : 0 < x.1 := h1 ▸ Finset.sum_pos hc hD'
      refine Or.inr ⟨h0, mem_convexHull_image_iff.2 ?_⟩
      have h2 := smul_mem (hull ℝ ((fun j => ((1 : ℝ), p j)) '' S)) (inv_nonneg.2 h0.le) h
      rwa [show x.1⁻¹ • x = ((1 : ℝ), x.1⁻¹ • x.2) from Prod.ext (inv_mul_cancel₀ h0.ne') rfl] at h2
  · rintro (rfl | ⟨h0, h⟩)
    · exact zero_mem _
    · rw [key h0]
      exact smul_mem _ h0.le (mem_convexHull_image_iff.1 h)

/-- The vectors are linearly independent when the points are affinely independent. -/
theorem linearIndepOn_points_iff {S : Set J} :
    LinearIndepOn ℝ (fun j => ((1 : ℝ), p j)) S ↔ AffineIndependent ℝ fun j : S => p j := by
  rw [LinearIndepOn, linearIndependent_iff', affineIndependent_iff]
  refine forall₂_congr fun s c => ?_
  rw [Prod.ext_iff]
  simp [Prod.fst_sum, Prod.snd_sum]

variable [DecidableEq J] {P N : Finset J}

/-- **Circuits.**  The circuits of the points are those of the vectors. -/
theorem isCircuit_points_iff : IsCircuit ℝ (fun j => ((1 : ℝ), p j)) P N ↔
    PointConfiguration.IsCircuit p (P : Set J) N := by
  constructor
  · intro h
    obtain ⟨c, hc, hsum⟩ := h.exists_sum_eq
    have h1 : ∑ j ∈ P, c j = ∑ j ∈ N, c j := by simpa [Prod.fst_sum] using congrArg Prod.fst hsum
    have h2 : ∑ j ∈ P, c j • p j = ∑ j ∈ N, c j • p j := by
      simpa [Prod.snd_sum] using congrArg Prod.snd hsum
    have hs : 0 < ∑ j ∈ P, c j := by
      obtain ⟨x, hx⟩ := h.nonempty
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.sum_pos (fun j hj => hc j (Finset.mem_union_left _ hj)) ⟨x, hx⟩
      · exact h1 ▸ Finset.sum_pos (fun j hj => hc j (Finset.mem_union_right _ hj)) ⟨x, hx⟩
    have key {Q : Finset J} (hQ : Q ⊆ P ∪ N) (h1 : ∑ j ∈ Q, c j = ∑ j ∈ P, c j) :
        (∑ j ∈ P, c j)⁻¹ • ∑ j ∈ Q, c j • p j ∈ convexHull ℝ (p '' Q) := by
      rw [← h1]
      exact Finset.centerMass_mem_convexHull Q (fun j hj => (hc j (hQ hj)).le) (h1 ▸ hs)
        fun j hj => ⟨j, hj, rfl⟩
    refine ⟨Finset.disjoint_coe.2 h.disjoint, ⟨_, key Finset.subset_union_left rfl, ?_⟩,
      fun x hx => linearIndepOn_points_iff.1 ?_⟩
    · rw [h2]
      exact key Finset.subset_union_right h1.symm
    · have h3 := h.linearIndepOn _ (Finset.erase_ssubset (a := x) (s := P ∪ N) (by simpa using hx))
      rwa [Finset.coe_erase, Finset.coe_union] at h3
  · intro h
    obtain ⟨x, hxP, hxN⟩ := h.nonempty_inter
    obtain ⟨a, ha, haP⟩ := mem_hull_image_iff.1 (mem_convexHull_image_iff.1 hxP)
    obtain ⟨b, hb, hbN⟩ := mem_hull_image_iff.1 (mem_convexHull_image_iff.1 hxN)
    have hd := Finset.disjoint_coe.1 h.disjoint
    let r (j : J) : ℝ := if j ∈ P then a j else -b j
    have hrP (j : J) (hj : j ∈ P) : r j = a j := if_pos hj
    have hrN (j : J) (hj : j ∈ N) : r j = -b j := if_neg (Finset.disjoint_right.1 hd hj)
    have hr : ∑ j ∈ P ∪ N, r j • ((1 : ℝ), p j) = 0 := by
      rw [Finset.sum_union hd, Finset.sum_congr rfl fun j hj => by rw [hrP j hj], haP,
        Finset.sum_congr rfl fun j hj => by rw [hrN j hj, neg_smul], Finset.sum_neg_distrib, hbN,
        add_neg_cancel]
    have hind (j : J) (hj : j ∈ P ∪ N) :
        LinearIndepOn ℝ (fun j => ((1 : ℝ), p j)) ((P ∪ N).erase j : Finset J) := by
      rw [linearIndepOn_points_iff, Finset.coe_erase, Finset.coe_union]
      exact h.affineIndependent j (by simpa using hj)
    have hr0 (j : J) (hj : j ∈ P ∪ N) : r j ≠ 0 := by
      intro h0
      rw [← Finset.add_sum_erase _ _ hj, h0, zero_smul, zero_add] at hr
      have h1 := linearIndepOn_finset_iff.1 (hind j hj) r hr
      have h2 : ((1 : ℝ), x) = 0 := by
        rw [← haP]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [← hrP i hi]
        by_cases hij : i = j
        · rw [hij, h0, zero_smul]
        · rw [h1 i (Finset.mem_erase.2 ⟨hij, Finset.mem_union_left _ hi⟩), zero_smul]
      exact one_ne_zero (congrArg Prod.fst h2)
    obtain ⟨i, hi⟩ : P.Nonempty := by
      rw [← Finset.coe_nonempty]
      exact (convexHull_nonempty_iff.1 ⟨x, hxP⟩).of_image
    refine ⟨⟨i, Finset.mem_union_left _ hi⟩, hd, ⟨fun j => |r j|, fun j hj => abs_pos.2 (hr0 j hj),
      ?_⟩, fun C hC => ?_⟩
    · beta_reduce
      rw [Finset.sum_congr rfl fun j hj => by rw [hrP j hj, abs_of_nonneg (ha j hj)], haP,
        Finset.sum_congr rfl fun j hj => by rw [hrN j hj, abs_neg, abs_of_nonneg (hb j hj)], hbN]
    · obtain ⟨j, hj, hjC⟩ := Finset.exists_of_ssubset hC
      exact (hind j hj).mono (Finset.coe_subset.2 (Finset.subset_erase.2 ⟨hC.1, hjC⟩))

omit [DecidableEq J] in
/-- **Triangulations.**  Sets of labels whose points have the affine span of the configuration are
the simplices of a triangulation of the points exactly when their finite subsets are the cells of a
triangulation of the vectors. -/
theorem isTriangulation_points_iff {A : Set J} {T : Set (Set J)} (hA : A.Finite) (hA' : A.Nonempty)
    (hT : ∀ s ∈ T, affineSpan ℝ (p '' s) = affineSpan ℝ (p '' A)) :
    IsTriangulation ℝ (fun j => ((1 : ℝ), p j)) A {C | ∃ s ∈ T, (C : Set J) ⊆ s} ↔
      PointConfiguration.IsTriangulation p A T := by
  rw [PointConfiguration.isTriangulation_iff]
  constructor
  · intro h
    have hsub (s : Set J) (hs : s ∈ T) : s ⊆ A := fun j hj =>
      h.subset {j} ⟨s, hs, by simpa using hj⟩ (by simp)
    have hfin (s : Set J) (hs : s ∈ T) : ∃ C : Finset J, (C : Set J) = s :=
      (hA.subset (hsub s hs)).exists_finset_coe
    refine ⟨fun s hs => ⟨hsub s hs, ?_, hT s hs⟩, fun x hx => ?_, fun s hs t ht x hx => ?_⟩
    · obtain ⟨C, rfl⟩ := hfin s hs
      exact linearIndepOn_points_iff.1 (h.linearIndepOn C ⟨_, hs, subset_rfl⟩)
    · obtain ⟨C, ⟨s, hs, hCs⟩, hC⟩ := h.cover _ (mem_convexHull_image_iff.1 hx)
      exact Set.mem_iUnion₂.2 ⟨s, hs, convexHull_mono (Set.image_mono hCs)
        (mem_convexHull_image_iff.2 hC)⟩
    · obtain ⟨C, rfl⟩ := hfin s hs
      obtain ⟨D, rfl⟩ := hfin t ht
      exact mem_convexHull_image_iff.2 (h.inter C ⟨_, hs, subset_rfl⟩ D ⟨_, ht, subset_rfl⟩
        ⟨mem_convexHull_image_iff.1 hx.1, mem_convexHull_image_iff.1 hx.2⟩)
  · rintro ⟨h1, hcover, hinter⟩
    have hsub (s : Set J) (hs : s ∈ T) : s ⊆ A := (h1 s hs).1
    have hli (s : Set J) (hs : s ∈ T) : LinearIndepOn ℝ (fun j => ((1 : ℝ), p j)) s :=
      linearIndepOn_points_iff.2 (h1 s hs).2.1
    have hcell (s : Set J) (hs : s ∈ T) (x : ℝ × E)
        (hx : x ∈ hull ℝ ((fun j => ((1 : ℝ), p j)) '' s)) :
        ∃ C : Finset J, (∃ s ∈ T, (C : Set J) ⊆ s) ∧
          x ∈ hull ℝ ((fun j => ((1 : ℝ), p j)) '' C) := by
      obtain ⟨C, rfl⟩ := (hA.subset (hsub s hs)).exists_finset_coe
      exact ⟨C, ⟨_, hs, subset_rfl⟩, hx⟩
    refine ⟨?_, fun C ⟨s, hs, hC⟩ => hC.trans (hsub s hs), fun C ⟨s, hs, hC⟩ => (hli s hs).mono hC,
      fun C ⟨s, hs, hC⟩ D hD => ⟨s, hs, (Finset.coe_subset.2 hD).trans hC⟩, fun x hx => ?_, ?_⟩
    · refine (hA.toFinset.powerset.finite_toSet).subset fun C ⟨s, hs, hC⟩ => ?_
      rw [Finset.mem_coe, Finset.mem_powerset, ← Finset.coe_subset, hA.coe_toFinset]
      exact hC.trans (hsub s hs)
    · rcases mem_hull_iff.1 hx with rfl | ⟨h0, h⟩
      · obtain ⟨a, ha⟩ := hA'
        obtain ⟨s, hs, -⟩ := Set.mem_iUnion₂.1 (hcover (subset_convexHull ℝ _ ⟨a, ha, rfl⟩))
        exact hcell s hs 0 (zero_mem _)
      · obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 (hcover h)
        exact hcell s hs x (mem_hull_iff.2 (Or.inr ⟨h0, hxs⟩))
    · rintro C ⟨s, hs, hC⟩ D ⟨t, ht, hD⟩ x ⟨hxC, hxD⟩
      have hst : x ∈ hull ℝ ((fun j => ((1 : ℝ), p j)) '' (s ∩ t)) := by
        rcases mem_hull_iff.1 hxC with rfl | ⟨h0, h1⟩
        · exact zero_mem _
        · obtain h2 := ((mem_hull_iff.1 hxD).resolve_left fun h => by simp [h] at h0).2
          exact mem_hull_iff.2 (Or.inr ⟨h0, hinter s hs t ht
            ⟨convexHull_mono (Set.image_mono hC) h1, convexHull_mono (Set.image_mono hD) h2⟩⟩)
      have h1 := hull_inf_hull_le (hli s hs) hC Set.inter_subset_left ⟨hxC, hst⟩
      have h2 := hull_inf_hull_le (hli t ht) hD
        (Set.inter_subset_right.trans Set.inter_subset_right) ⟨hxD, h1⟩
      refine Submodule.span_mono (Set.image_mono ?_) h2
      exact fun j hj => ⟨hj.2.1, hj.1⟩

omit [DecidableEq J] in
/-- Two simplices of a triangulation do not contain the two parts of a circuit. -/
theorem not_subset_of_isCircuit {A P N σ τ : Set J} {T : Set (Set J)} (hA : A.Finite)
    (hT : PointConfiguration.IsTriangulation p A T) (hc : PointConfiguration.IsCircuit p P N)
    (hσ : σ ∈ T) (hτ : τ ∈ T) (hP : P ⊆ σ) : ¬N ⊆ τ := by
  classical
  intro hN
  have hPA := hP.trans (hT.2.1 σ hσ)
  obtain ⟨x, hx⟩ : P.Nonempty :=
    (convexHull_nonempty_iff.1 (hc.nonempty_inter.mono Set.inter_subset_left)).of_image
  obtain ⟨y, hy⟩ : N.Nonempty :=
    (convexHull_nonempty_iff.1 (hc.nonempty_inter.mono Set.inter_subset_right)).of_image
  obtain ⟨P, rfl⟩ := (hA.subset hPA).exists_finset_coe
  obtain ⟨N, rfl⟩ := (hA.subset (hN.trans (hT.2.1 τ hτ))).exists_finset_coe
  exact (isCircuit_points_iff.2 hc).notMem ⟨y, hy⟩ ((isTriangulation_points_iff hA ⟨x, hPA hx⟩
    fun s hs => (hT.2.2.1.1 _ ⟨s, hs, rfl⟩).2).2 hT) ⟨σ, hσ, hP⟩ ⟨τ, hτ, hN⟩

/-- **Flips.**  Two triangulations of the points are connected by a flip exactly when the
triangulations of the vectors are. -/
theorem isFlip_points_iff {A : Set J} {T T' : Set (Set J)} (hA : A.Finite)
    (hT : PointConfiguration.IsTriangulation p A T)
    (hT' : PointConfiguration.IsTriangulation p A T') :
    IsFlip ℝ (fun j => ((1 : ℝ), p j)) {C | ∃ s ∈ T, (C : Set J) ⊆ s}
        {C | ∃ s ∈ T', (C : Set J) ⊆ s} ↔
      ∃ P N, PointConfiguration.IsFlip p P N T T' := by
  constructor
  · rintro ⟨P, N, L, hc, hN, ⟨s₀, hs₀, hNs₀⟩, hd, h1, h2⟩
    -- all simplices have the same number of points
    have hle {C D : Finset J} (hC : (C : Set J) ∈ T ∨ (C : Set J) ∈ T')
        (hD : (D : Set J) ∈ T ∨ (D : Set J) ∈ T') : C.card ≤ D.card := by
      classical
      have key {C : Finset J} (hC : (C : Set J) ∈ T ∨ (C : Set J) ∈ T') : Set.InjOn p C ∧
          AffineIndependent ℝ ((↑) : ↥(p '' (C : Set J)) → E) ∧
            affineSpan ℝ (p '' (C : Set J)) = affineSpan ℝ (p '' A) :=
        hC.elim (fun h => ⟨hT.1.mono (Set.subset_sUnion_of_mem h), hT.2.2.2 _ ⟨_, h, rfl⟩,
            (hT.2.2.1.1 _ ⟨_, h, rfl⟩).2⟩)
          fun h => ⟨hT'.1.mono (Set.subset_sUnion_of_mem h), hT'.2.2.2 _ ⟨_, h, rfl⟩,
            (hT'.2.2.1.1 _ ⟨_, h, rfl⟩).2⟩
      obtain ⟨hiC, haC, hsC⟩ := key hC
      obtain ⟨hiD, -, hsD⟩ := key hD
      rw [← Finset.card_image_of_injOn hiC, ← Finset.card_image_of_injOn hiD]
      refine AffineIndependent.card_le_card_of_subset_affineSpan (k := ℝ) ?_ ?_
      · rwa [← Finset.coe_image] at haC
      · rw [Finset.coe_image, Finset.coe_image, hsD, ← hsC]
        exact subset_affineSpan ℝ _
    have hfin {U : Set (Set J)} (hU : PointConfiguration.IsTriangulation p A U) {s : Set J}
        (hs : s ∈ U) : ∃ C : Finset J, (C : Set J) = s :=
      (hA.subset (hU.2.1 s hs)).exists_finset_coe
    obtain ⟨S, rfl⟩ := hfin hT hs₀
    -- a cell with this number of points is a simplex
    have hmem {C : Finset J} (h : ∃ s ∈ T, (C : Set J) ⊆ s) : C.card ≤ S.card ∧
        (S.card ≤ C.card → (C : Set J) ∈ T) := by
      obtain ⟨s, hs, hCs⟩ := h
      obtain ⟨D, rfl⟩ := hfin hT hs
      rw [Finset.coe_subset] at hCs
      refine ⟨(Finset.card_le_card hCs).trans (hle (Or.inl hs) (Or.inl hs₀)), fun h => ?_⟩
      rwa [Finset.eq_of_subset_of_card_le hCs ((hle (Or.inl hs) (Or.inl hs₀)).trans h)]
    have hmem' {C : Finset J} (h : ∃ s ∈ T', (C : Set J) ⊆ s) : C.card ≤ S.card ∧
        (S.card ≤ C.card → (C : Set J) ∈ T') := by
      obtain ⟨s, hs, hCs⟩ := h
      obtain ⟨D, rfl⟩ := hfin hT' hs
      rw [Finset.coe_subset] at hCs
      refine ⟨(Finset.card_le_card hCs).trans (hle (Or.inr hs) (Or.inl hs₀)), fun h => ?_⟩
      rwa [Finset.eq_of_subset_of_card_le hCs ((hle (Or.inr hs) (Or.inl hs₀)).trans h)]
    -- the simplices of the circuit, joined with a cell of the link
    have hjoin {x : J} (E : Finset J) :
        ((P : Set J) ∪ N) \ {x} ∪ E = ((P ∪ N).erase x ∪ E : Finset J) := by
      rw [Finset.coe_union, Finset.coe_erase, Finset.coe_union]
    have hcard {x : J} (hx : x ∈ P ∪ N) {E : Finset J} (hE : E ∈ L) :
        ((P ∪ N).erase x ∪ E).card + 1 = (P ∪ N).card + E.card := by
      rw [Finset.card_union_of_disjoint ((hd E hE).symm.mono_left (Finset.erase_subset _ _)),
        add_right_comm, Finset.card_erase_add_one hx]
    have herase {x : J} (hx : x ∈ P) : (P ∪ N).erase x = N ∪ P.erase x := by
      rw [Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hc.disjoint hx), Finset.union_comm]
    have herase' {y : J} (hy : y ∈ N) : (P ∪ N).erase y = P ∪ N.erase y := by
      rw [Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hc.disjoint hy)]
    have hold {x : J} (hx : x ∈ P) {E : Finset J} (hE : E ∈ L) :
        ∃ s ∈ T, (((P ∪ N).erase x ∪ E : Finset J) : Set J) ⊆ s := by
      rw [herase hx]
      exact (h1.superset ⟨P.erase x, Finset.erase_ssubset hx, E, hE, rfl⟩).1
    have hnew {y : J} (hy : y ∈ N) {E : Finset J} (hE : E ∈ L) :
        ∃ s ∈ T', (((P ∪ N).erase y ∪ E : Finset J) : Set J) ⊆ s := by
      rw [herase' hy]
      exact h2.superset (Or.inr ⟨N.erase y, Finset.erase_ssubset hy, E, hE, rfl⟩)
    have hstar {C : Finset J} (hC : (C : Set J) ∈ T) (hNC : N ⊆ C) :
        ∃ x ∈ P, ∃ E ∈ L, C = (P ∪ N).erase x ∪ E := by
      obtain ⟨Q, hQ, E, hE, rfl⟩ := h1.subset ⟨⟨_, hC, subset_rfl⟩, hNC⟩
      obtain ⟨x, hx, hxQ⟩ := Finset.exists_of_ssubset hQ
      refine ⟨x, hx, E, hE, Finset.eq_of_subset_of_card_le ?_
        ((hmem (hold hx hE)).1.trans (hle (Or.inl hs₀) (Or.inl hC)))⟩
      rw [herase hx]
      exact Finset.union_subset_union_left
        (Finset.union_subset_union_right (Finset.subset_erase.2 ⟨hQ.1, hxQ⟩))
    have hNx {x : J} (hx : x ∈ P) : (N : Set J) ⊆ ((P : Set J) ∪ N) \ {x} := fun j hj =>
      ⟨Or.inr hj, fun h => Finset.disjoint_left.1 hc.disjoint hx (h ▸ hj)⟩
    refine ⟨P, N, isCircuit_points_iff.1 hc,
      {τ | ∃ E ∈ L, (P ∪ N).card + E.card = S.card + 1 ∧ τ = E}, ?_, ?_, fun x hx => ?_, ?_⟩
    · obtain ⟨x, hx, E, hE, rfl⟩ := hstar hs₀ (Finset.coe_subset.1 hNs₀)
      exact ⟨E, E, hE, (hcard (Finset.mem_union_left _ hx) hE).symm, rfl⟩
    · rintro _ ⟨E, hE, -, rfl⟩
      rw [← Finset.coe_union, Finset.disjoint_coe]
      exact hd E hE
    · ext σ
      constructor
      · rintro ⟨hσ, hsub⟩
        obtain ⟨C, rfl⟩ := hfin hT hσ
        obtain ⟨x', hx', E, hE, rfl⟩ := hstar hσ (Finset.coe_subset.1 ((hNx hx).trans hsub))
        obtain rfl : x = x' := by
          by_contra hne
          have h := hsub ⟨Or.inl hx', Ne.symm hne⟩
          have h' := Finset.disjoint_right.1 (hd E hE) (Finset.mem_union_left N hx')
          simp [h'] at h
        refine ⟨E, ⟨E, hE, ?_, rfl⟩, (hjoin E).symm⟩
        rw [← hcard (Finset.mem_union_left _ hx) hE,
          (hle (Or.inl hσ) (Or.inl hs₀)).antisymm (hle (Or.inl hs₀) (Or.inl hσ))]
      · rintro ⟨_, ⟨E, hE, hE', rfl⟩, rfl⟩
        refine ⟨?_, Set.subset_union_left⟩
        rw [hjoin]
        refine (hmem (hold hx hE)).2 ?_
        rw [← hcard (Finset.mem_union_left _ hx) hE] at hE'
        exact (Nat.succ_injective hE').ge
    · ext σ
      constructor
      · intro hσ
        obtain ⟨C, rfl⟩ := hfin hT' hσ
        obtain ⟨hCT, hNC⟩ | ⟨M, hM, E, hE, rfl⟩ := h2.subset ⟨_, hσ, subset_rfl⟩
        · exact Or.inl ⟨(hmem hCT).2 (hle (Or.inl hs₀) (Or.inr hσ)), fun x hx h =>
            hNC (Finset.coe_subset.1 ((hNx hx).trans h))⟩
        · obtain ⟨y, hy, hyM⟩ := Finset.exists_of_ssubset hM
          have he : P ∪ M ∪ E = (P ∪ N).erase y ∪ E := by
            refine Finset.eq_of_subset_of_card_le ?_
              ((hmem' (hnew hy hE)).1.trans (hle (Or.inl hs₀) (Or.inr hσ)))
            rw [herase' hy]
            exact Finset.union_subset_union_left
              (Finset.union_subset_union_right (Finset.subset_erase.2 ⟨hM.1, hyM⟩))
          rw [he] at hσ ⊢
          refine Or.inr ⟨y, hy, E, ⟨E, hE, ?_, rfl⟩, (hjoin E).symm⟩
          rw [← hcard (Finset.mem_union_right _ hy) hE,
            (hle (Or.inr hσ) (Or.inl hs₀)).antisymm (hle (Or.inl hs₀) (Or.inr hσ))]
      · rintro (⟨hσ, hno⟩ | ⟨y, hy, _, ⟨E, hE, hE', rfl⟩, rfl⟩)
        · obtain ⟨C, rfl⟩ := hfin hT hσ
          refine (hmem' (h2.superset (Or.inl ⟨⟨_, hσ, subset_rfl⟩, fun hNC => ?_⟩))).2
            (hle (Or.inl hs₀) (Or.inl hσ))
          obtain ⟨x, hx, E, hE, rfl⟩ := hstar hσ hNC
          exact hno x hx (hjoin E ▸ Set.subset_union_left)
        · rw [hjoin]
          refine (hmem' (hnew hy hE)).2 ?_
          rw [← hcard (Finset.mem_union_right _ hy) hE] at hE'
          exact (Nat.succ_injective hE').ge
  · rintro ⟨P, N, hc, L, ⟨τ, hτ⟩, hd, hstar, hT'T⟩
    obtain ⟨x, hx⟩ : P.Nonempty :=
      (convexHull_nonempty_iff.1 (hc.nonempty_inter.mono Set.inter_subset_left)).of_image
    obtain ⟨y, hy⟩ : N.Nonempty :=
      (convexHull_nonempty_iff.1 (hc.nonempty_inter.mono Set.inter_subset_right)).of_image
    have hxN (x) (hx : x ∈ P) : N ⊆ (P ∪ N) \ {x} := fun j hj =>
      ⟨Or.inr hj, fun h => hc.disjoint.ne_of_mem hx hj h.symm⟩
    have hyP (y) (hy : y ∈ N) : P ⊆ (P ∪ N) \ {y} := fun j hj =>
      ⟨Or.inl hj, fun h => hc.disjoint.ne_of_mem hj hy h⟩
    have hold (x) (hx : x ∈ P) (τ) (hτ : τ ∈ L) : (P ∪ N) \ {x} ∪ τ ∈ T :=
      ((hstar x hx).superset ⟨τ, hτ, rfl⟩).1
    have hnew (y) (hy : y ∈ N) (τ) (hτ : τ ∈ L) : (P ∪ N) \ {y} ∪ τ ∈ T' :=
      hT'T.superset (Or.inr ⟨y, hy, τ, hτ, rfl⟩)
    have hPA : P ⊆ A := ((hyP y hy).trans Set.subset_union_left).trans (hT'.2.1 _ (hnew y hy τ hτ))
    have hNA : N ⊆ A := ((hxN x hx).trans Set.subset_union_left).trans (hT.2.1 _ (hold x hx τ hτ))
    obtain ⟨P, rfl⟩ := (hA.subset hPA).exists_finset_coe
    obtain ⟨N, rfl⟩ := (hA.subset hNA).exists_finset_coe
    have hc' := isCircuit_points_iff.2 hc
    -- no simplex of `T` contains `P`, and none of `T'` contains `N`
    have hP (s) (hs : s ∈ T) : ¬(P : Set J) ⊆ s := fun h =>
      not_subset_of_isCircuit hA hT hc hs (hold x hx τ hτ) h ((hxN x hx).trans Set.subset_union_left)
    have hN (s) (hs : s ∈ T') : ¬(N : Set J) ⊆ s :=
      not_subset_of_isCircuit hA hT' hc (hnew y hy τ hτ) hs
        ((hyP y hy).trans Set.subset_union_left)
    have hstar' (s) (hs : s ∈ T) (h : (N : Set J) ⊆ s) :
        ∃ x ∈ P, ∃ τ ∈ L, s = ((P : Set J) ∪ N) \ {x} ∪ τ := by
      by_contra! hne
      refine hN s (hT'T.superset (Or.inl ⟨hs, fun x hx hsub => ?_⟩)) h
      obtain ⟨τ, hτ, e⟩ := (hstar x hx).subset ⟨hs, hsub⟩
      exact hne x hx τ hτ e
    have hdτ {τ : Set J} (hτ : τ ∈ L) {j : J} (hj : j ∈ τ) : j ∉ P ∧ j ∉ N := by
      have := Set.disjoint_left.1 (hd τ hτ) hj
      simpa using this
    have hsplit {C : Finset J} {z : J} {τ : Set J}
        (hC : (C : Set J) ⊆ ((P : Set J) ∪ N) \ {z} ∪ τ) :
        ((C \ (P ∪ N) : Finset J) : Set J) ⊆ τ := fun j hj => by
      simp only [Finset.coe_sdiff, Finset.coe_union, Set.mem_sdiff, Finset.mem_coe] at hj
      exact (hC hj.1).resolve_left fun h => hj.2 h.1
    refine ⟨P, N, {E | ∃ τ ∈ L, (E : Set J) ⊆ τ}, hc', ⟨y, hy⟩,
      ⟨_, hold x hx τ hτ, (hxN x hx).trans Set.subset_union_left⟩, fun E ⟨τ, hτ, hE⟩ => ?_, ?_, ?_⟩
    · rw [← Finset.disjoint_coe, Finset.coe_union]
      exact (hd τ hτ).mono_left hE
    · ext C
      constructor
      · rintro ⟨⟨s, hs, hCs⟩, hNC⟩
        obtain ⟨x, hx, τ, hτ, rfl⟩ := hstar' s hs ((Finset.coe_subset.2 hNC).trans hCs)
        have hxC : x ∉ C := fun h => (hCs h).elim (fun h => h.2 rfl) fun h => (hdτ hτ h).1 hx
        refine ⟨C ∩ P, ⟨Finset.inter_subset_right, fun h => hxC (Finset.mem_inter.1 (h hx)).1⟩,
          C \ (P ∪ N), ⟨τ, hτ, hsplit hCs⟩, ?_⟩
        ext j
        have := @hNC j
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      · rintro ⟨Q, hQ, E, ⟨τ, hτ, hE⟩, rfl⟩
        obtain ⟨x, hx, hxQ⟩ := Finset.exists_of_ssubset hQ
        refine ⟨⟨_, hold x hx τ hτ, fun j hj => ?_⟩, fun j hj => by simp [hj]⟩
        rcases Finset.mem_union.1 hj with hj | hj
        · rcases Finset.mem_union.1 hj with hj | hj
          · exact Or.inl (hxN x hx hj)
          · exact Or.inl ⟨Or.inl (hQ.1 hj), fun h => hxQ (h ▸ hj)⟩
        · exact Or.inr (hE hj)
    · ext C
      constructor
      · rintro ⟨s, hs, hCs⟩
        by_cases hPC : P ⊆ C
        · obtain ⟨hsT, -⟩ | ⟨y, hy, τ, hτ, rfl⟩ := hT'T.subset hs
          · exact absurd ((Finset.coe_subset.2 hPC).trans hCs) (hP s hsT)
          · have hyC : y ∉ C := fun h => (hCs h).elim (fun h => h.2 rfl) fun h => (hdτ hτ h).2 hy
            refine Or.inr ⟨C ∩ N, ⟨Finset.inter_subset_right, fun h =>
              hyC (Finset.mem_inter.1 (h hy)).1⟩, C \ (P ∪ N), ⟨τ, hτ, hsplit hCs⟩, ?_⟩
            ext j
            have := @hPC j
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            tauto
        · refine Or.inl ⟨?_, fun h => hN s hs ((Finset.coe_subset.2 h).trans hCs)⟩
          obtain ⟨hsT, -⟩ | ⟨y, hy, τ, hτ, rfl⟩ := hT'T.subset hs
          · exact ⟨s, hsT, hCs⟩
          · obtain ⟨x, hx, hxC⟩ := Finset.not_subset.1 hPC
            exact ⟨_, hold x hx τ hτ, fun j hj => (hCs hj).imp_left fun h =>
              ⟨h.1, fun h => hxC (h ▸ hj)⟩⟩
      · rintro (⟨⟨s, hs, hCs⟩, hNC⟩ | ⟨M, hM, E, ⟨τ, hτ, hE⟩, rfl⟩)
        · by_cases hNs : (N : Set J) ⊆ s
          · obtain ⟨x, hx, τ, hτ, rfl⟩ := hstar' s hs hNs
            obtain ⟨y, hy, hyC⟩ := Finset.not_subset.1 hNC
            exact ⟨_, hnew y hy τ hτ, fun j hj => (hCs hj).imp_left fun h =>
              ⟨h.1, fun h => hyC (h ▸ hj)⟩⟩
          · exact ⟨s, hT'T.superset (Or.inl ⟨hs, fun x hx h => hNs ((hxN x hx).trans h)⟩), hCs⟩
        · obtain ⟨y, hy, hyM⟩ := Finset.exists_of_ssubset hM
          refine ⟨_, hnew y hy τ hτ, fun j hj => ?_⟩
          rcases Finset.mem_union.1 hj with hj | hj
          · rcases Finset.mem_union.1 hj with hj | hj
            · exact Or.inl (hyP y hy hj)
            · exact Or.inl ⟨Or.inr (hM.1 hj), fun h => hyM (h ▸ hj)⟩
          · exact Or.inr (hE hj)

end Published2.VectorConfiguration
