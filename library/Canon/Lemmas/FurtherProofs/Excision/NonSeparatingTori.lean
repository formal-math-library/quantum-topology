/-
Tori of an excision which do not separate the components of the manifold.
-/
import Canon.TopologicalTheories.Excision.Setting
import Canon.Lemmas.FurtherProofs.Excision.ClassSigns
import Canon.Lemmas.FurtherProofs.Excision.CollarSigns

/-!
# Tori which do not separate

A hypersurface which separates a component of a manifold has no dual class with coefficients in
`ZMod 2`.  So the duals of finitely many hypersurfaces, as of the tori of an excision, are those of
some of them, whose complement is connected in each component.

## Main results

* `FarTopology.Excision.VanishesOn.of_sides`: hypersurfaces with two sides.
* `FarTopology.Excision.exists_dualClasses_eq_of_collars`: finitely many hypersurfaces.
* `FarTopology.Excision.TorusExcision.exists_dualClasses_eq`: the tori of an excision.
-/

open Set Filter Topology

namespace FarTopology.Excision

/-- Classes vanish near each point of a manifold. -/
theorem exists_vanishesOn_nhds_of_chartedSpace {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] (m : M) :
    ∃ V ∈ 𝓝 m, ∀ s : signClasses M, VanishesOn s V := by
  let φ := chartAt E m
  obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.1 φ.open_target _ (mem_chart_target E m)
  have : ContractibleSpace (Metric.ball (φ m) δ) :=
    (convex_ball _ δ).contractibleSpace ⟨_, Metric.mem_ball_self hδ⟩
  have he : IsOpenEmbedding fun y : Metric.ball (φ m) δ => φ.symm y :=
    φ.symm.isOpenEmbedding_restrict.comp (.inclusion hB
      (Metric.isOpen_ball.preimage continuous_subtype_val))
  exact ⟨_, he.isOpen_range.mem_nhds ⟨⟨φ m, Metric.mem_ball_self hδ⟩,
    φ.left_inv (mem_chart_source E m)⟩, vanishesOn_range he.isEmbedding⟩

variable {M : Type*} [TopologicalSpace M]

/-- **A hypersurface with two sides** has no dual class: a class which vanishes off it vanishes. -/
theorem VanishesOn.of_sides [LocallyPathConnectedSpace M] {Z : Type*} [TopologicalSpace Z]
    [PreconnectedSpace Z] {c : Z × ℝ → M} (hc : IsOpenEmbedding c)
    (hT : IsClosed (range fun p => c (p, 0))) {R : Set M} (hR : IsOpen R) (hcR : range c ⊆ R)
    (hs : ∀ m ∈ R, ∃ V ∈ 𝓝 m, ∀ s : signClasses M, VanishesOn s V) {A B : Set M} (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hRAB : R \ (range fun p => c (p, 0)) ⊆ A ∪ B)
    (hcB : ∀ p s, c (p, s) ∈ B ↔ s < 0) {s : signClasses M}
    (h : VanishesOn s (R \ range fun p => c (p, 0))) : VanishesOn s R := by
  classical
  obtain ⟨σ, -, hσ, hσ'⟩ := exists_classSigns hR hs
  obtain ⟨ε, hε⟩ := (hσ' s _ (hR.sdiff hT) sdiff_subset).2 h
  obtain ⟨e, ε', he, hε', hjump⟩ := exists_jump hc hT hR (hσ s) hε
  obtain ⟨e₀, he₀⟩ : ∃ e₀, ∀ p, e p = e₀ := by
    obtain hZ | ⟨⟨p₀⟩⟩ := isEmpty_or_nonempty Z
    · exact ⟨1, hZ.elim⟩
    · exact ⟨e p₀, fun p => ((IsLocallyConstant.iff_eventually_eq e).2 fun p =>
        he p (hcR ⟨_, rfl⟩)).apply_eq_of_preconnectedSpace p p₀⟩
  refine (hσ' s R hR Subset.rfl).1 ⟨fun m => ε' m * if m ∈ B then e₀ else 1, fun m hm => ?_⟩
  by_cases hmT : m ∈ range fun p => c (p, 0)
  · obtain ⟨p, rfl⟩ := hmT
    rw [← hc.map_nhds_eq, eventually_map]
    filter_upwards [hjump p hm] with q hq
    rw [hq, he₀, if_congr (hcB q.1 q.2) rfl rfl, if_neg (mt (hcB p 0).1 (lt_irrefl _)), mul_one,
      mul_assoc, Int.units_mul_self, mul_one]
  · have h1 : ∀ᶠ z in 𝓝 m, z ∈ B ↔ m ∈ B := by
      obtain h1 | h1 := hRAB ⟨hm, hmT⟩
      · filter_upwards [hA.mem_nhds h1] with z h2
        exact iff_of_false (disjoint_left.1 hAB h2) (disjoint_left.1 hAB h1)
      · filter_upwards [hB.mem_nhds h1] with z h2 using iff_of_true h2 h1
    filter_upwards [hε' m ⟨hm, hmT⟩, h1] with z h2 h3
    rw [h2, if_congr h3 rfl rfl, mul_right_comm]

/-- A connected hypersurface which divides a connected open set has two sides. -/
theorem exists_sides {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {c : Z × ℝ → M}
    (hc : IsOpenEmbedding c) (hT : IsClosed (range fun p => c (p, 0))) {P : Set M} (hP : IsOpen P)
    (hPc : IsPreconnected P) (hcP : range c ⊆ P)
    (h : ¬IsPreconnected (P \ range fun p => c (p, 0))) : ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧
      Disjoint A B ∧ A ∪ B = P \ (range fun p => c (p, 0)) ∧ ∀ p s, c (p, s) ∈ B ↔ s < 0 := by
  set Q := P \ range fun p => c (p, 0) with hQ
  have hcQ {p s} (hs : s ≠ 0) : c (p, s) ∈ Q := ⟨hcP ⟨_, rfl⟩, by
    rintro ⟨p', hp'⟩
    exact hs (congrArg Prod.snd (hc.injective hp')).symm⟩
  have hside {A B : Set M} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) (hQAB : A ∪ B = Q)
      {I : Set ℝ} (hI : IsPreconnected I) (h0 : 0 ∉ I) :
      (∀ p, ∀ s ∈ I, c (p, s) ∈ A) ∨ ∀ p, ∀ s ∈ I, c (p, s) ∈ B := by
    refine (((isPreconnected_univ.prod hI).image c hc.continuous.continuousOn).subset_or_subset
      hA hB hAB ?_).imp (fun h p s hs => h ⟨_, ⟨trivial, hs⟩, rfl⟩)
        fun h p s hs => h ⟨_, ⟨trivial, hs⟩, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hQAB ▸ hcQ (ne_of_mem_of_not_mem hq.2 h0)
  have key {A B : Set M} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) (hQAB : A ∪ B = Q)
      (hA0 : A.Nonempty) (hB0 : B.Nonempty) (hcA : ∀ p, ∀ s ∈ Ioi 0, c (p, s) ∈ A) :
      ∀ p s, c (p, s) ∈ B ↔ s < 0 := by
    have hBT {p} : c (p, 0) ∉ B := fun h => (hQAB.subset (.inr h)).2 ⟨p, rfl⟩
    obtain h1 | h1 := hside hA hB hAB hQAB isPreconnected_Iio (lt_irrefl (0 : ℝ))
    · have hAP : A ⊆ P := (subset_union_left.trans hQAB.subset).trans sdiff_subset
      have hBP : B ⊆ P := (subset_union_right.trans hQAB.subset).trans sdiff_subset
      have h2 : P ⊆ A ∪ range c ∪ B := fun y hy => by
        by_cases hyT : y ∈ range fun p => c (p, 0)
        · obtain ⟨p, rfl⟩ := hyT
          exact .inl (.inr ⟨_, rfl⟩)
        · exact (hQAB.superset ⟨hy, hyT⟩).imp_left .inl
      obtain ⟨y, -, hy, hyB⟩ := hPc _ B (hA.union hc.isOpen_range) hB h2
        (hA0.mono fun y hy => ⟨hAP hy, .inl hy⟩) (hB0.mono fun y hy => ⟨hBP hy, hy⟩)
      obtain hy | ⟨⟨p, s⟩, rfl⟩ := hy
      · exact (disjoint_left.1 hAB hy hyB).elim
      · obtain hs | rfl | hs := lt_trichotomy s 0
        exacts [(disjoint_left.1 hAB (h1 p s hs) hyB).elim, (hBT hyB).elim,
          (disjoint_left.1 hAB (hcA p s hs) hyB).elim]
    · refine fun p s => ⟨fun h2 => ?_, h1 p s⟩
      by_contra! h3
      obtain rfl | h3 := h3.eq_or_lt
      · exact hBT h2
      · exact disjoint_left.1 hAB (hcA p s h3) h2
  simp only [IsPreconnected, not_forall] at h
  obtain ⟨u, v, hu, hv, huv, hu0, hv0, h0⟩ := h
  have hQo : IsOpen Q := hP.sdiff hT
  have hAB : Disjoint (Q ∩ u) (Q ∩ v) := disjoint_left.2 fun y h1 h2 => h0 ⟨y, h1.1, h1.2, h2.2⟩
  have hQAB : Q ∩ u ∪ Q ∩ v = Q := by rw [← inter_union_distrib_left, inter_eq_left.2 huv]
  obtain h1 | h1 := hside (hQo.inter hu) (hQo.inter hv) hAB hQAB isPreconnected_Ioi
    (lt_irrefl (0 : ℝ))
  · exact ⟨_, _, hQo.inter hu, hQo.inter hv, hAB, hQAB,
      key (hQo.inter hu) (hQo.inter hv) hAB hQAB hu0 hv0 h1⟩
  · rw [union_comm] at hQAB
    exact ⟨_, _, hQo.inter hv, hQo.inter hu, hAB.symm, hQAB,
      key (hQo.inter hv) (hQo.inter hu) hAB.symm hQAB hv0 hu0 h1⟩

/-- **Hypersurfaces which do not separate**: some of finitely many hypersurfaces have the same
duals as all of them and do not separate the components. -/
theorem exists_dualClasses_eq_of_collars {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] {ι : Type*} [Finite ι] {Z : ι → Type*} [∀ k, TopologicalSpace (Z k)]
    [∀ k, PreconnectedSpace (Z k)] {c : ∀ k, Z k × ℝ → M} (hc : ∀ k, IsOpenEmbedding (c k))
    (hdisj : Pairwise fun k l => Disjoint (range (c k)) (range (c l)))
    (hT : ∀ k, IsClosed (range fun p => c k (p, 0))) : ∃ J : Set ι,
      (∀ x, IsPreconnected (connectedComponent x \ ⋃ k ∈ J, range fun p => c k (p, 0))) ∧
        dualClasses (⋃ k ∈ J, range fun p => c k (p, 0)) =
          dualClasses (⋃ k, range fun p => c k (p, 0)) := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  set T : ι → Set M := fun k => range fun p => c k (p, 0)
  have hTU (S : Set ι) : IsClosed (⋃ k ∈ S, T k) := S.toFinite.isClosed_biUnion fun k _ => hT k
  have hcT {k : ι} {S : Set ι} (hk : k ∉ S) : range (c k) ⊆ (⋃ l ∈ S, T l)ᶜ := fun y hy hyS => by
    obtain ⟨l, hl, p, rfl⟩ := mem_iUnion₂.1 hyS
    exact disjoint_left.1 (hdisj (ne_of_mem_of_not_mem hl hk).symm) hy ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ := (toFinite {J : Set ι | ∀ x, IsPreconnected (connectedComponent x \
    ⋃ k ∈ J, T k)}).exists_maximal ⟨∅, fun x => by simpa using isPreconnected_connectedComponent⟩
  refine ⟨J, hJ.prop, AddSubgroup.ext fun s => ⟨fun h x γ hγ => h x γ (hγ.trans
    (compl_subset_compl.2 (iUnion₂_subset_iUnion _ _))), fun h => ?_⟩⟩
  suffices H : ∀ L : Set ι, VanishesOn s (⋃ k ∈ J ∪ L, T k)ᶜ → VanishesOn s (⋃ k ∈ J, T k)ᶜ from
    H univ (by rwa [union_univ, biUnion_univ])
  refine fun L => L.toFinite.induction_on _ (by simp) fun {a L} ha _ hL h => ?_
  by_cases haJ : a ∈ J
  · rw [union_insert, insert_eq_of_mem (.inl haJ)] at h
    exact hL h
  refine hL ?_
  obtain ⟨x, hx⟩ := not_forall.1 (hJ.not_prop_of_gt (ssubset_insert haJ))
  have hPx := hJ.prop x
  set P := connectedComponent x \ ⋃ k ∈ J, T k
  have hP : IsOpen P := isOpen_connectedComponent.sdiff (hTU J)
  have h1 : connectedComponent x \ ⋃ k ∈ insert a J, T k = P \ T a := by
    rw [biUnion_insert, union_comm, sdiff_sdiff]
  rw [h1] at hx
  have hcP : range (c a) ⊆ P := by
    have h2 : (range (c a) ∩ connectedComponent x).Nonempty := by
      by_contra h2
      have h3 : Disjoint P (T a) := disjoint_left.2 fun y hy ⟨p, hp⟩ => h2 ⟨y, ⟨_, hp⟩, hy.1⟩
      exact hx (h3.sdiff_eq_left.symm ▸ hPx)
    obtain ⟨y, hy, hyx⟩ := h2
    exact fun z hz => ⟨connectedComponent_eq hyx ▸ (isPreconnected_range
      (hc a).continuous).subset_connectedComponent hy hz, hcT haJ hz⟩
  obtain ⟨A, B, hA, hB, hAB, hPAB, hcB⟩ := exists_sides (hc a) (hT a) hP hPx hcP hx
  have hBx : B ⊆ connectedComponent x := (subset_union_right.trans hPAB.subset).trans
    (sdiff_subset.trans sdiff_subset)
  refine VanishesOn.of_sides (hc a) (hT a) (hTU _).isOpen_compl (hcT ?_)
    (fun m _ => exists_vanishesOn_nhds_of_chartedSpace (E := E) m)
    (hA.union isClosed_connectedComponent.isOpen_compl) hB (disjoint_union_left.2
      ⟨hAB, disjoint_left.2 fun y hy hyB => hy (hBx hyB)⟩) (fun y hy => ?_) hcB ?_
  · exact fun h => h.elim haJ ha
  · by_cases hyx : y ∈ connectedComponent x
    · exact (hPAB.superset ⟨⟨hyx, fun h => hy.1 (biUnion_subset_biUnion_left subset_union_left h)⟩,
        hy.2⟩).imp_left .inl
    · exact .inl (.inr hyx)
  · rwa [union_insert, biUnion_insert, union_comm, compl_union, ← sdiff_eq] at h

/-- **Some of the tori** of an excision have the same duals as all of them and do not separate the
components. -/
theorem TorusExcision.exists_dualClasses_eq {X X' : TwistedLink} (D : TorusExcision X X') :
    ∃ J : Set (Fin 2),
      (∀ x, IsPreconnected (connectedComponent x \ ⋃ k ∈ J, range fun p => D.collar k (p, 0))) ∧
        dualClasses (⋃ k ∈ J, range fun p => D.collar k (p, 0)) = dualClasses D.tori := by
  refine exists_dualClasses_eq_of_collars (E := EuclideanSpace ℝ (Fin 3))
    (fun k => (D.isCollarPair.1 k).1) (fun k l hkl => ?_) fun k =>
      (isCompact_range ((D.isCollarPair.1 k).1.continuous.comp (by fun_prop))).isClosed
  fin_cases k <;> fin_cases l
  exacts [(hkl rfl).elim, D.isCollarPair.2, D.isCollarPair.2.symm, (hkl rfl).elim]

end FarTopology.Excision
