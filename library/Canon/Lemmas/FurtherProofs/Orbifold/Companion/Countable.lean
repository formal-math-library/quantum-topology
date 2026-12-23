/-
Bundles over an orbifold which are the same near a closed set are countably many.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.NearBundles
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnCover

/-!
# There are countably many bundles which are the same near a closed set

Let `F` be a bundle of quaternion algebras over an orbifold, and `C` a closed set with relatively
compact complement.  The bundles which are the same as `F` near `C` and isomorphic with `F` near
each point are countably many up to isomorphisms which are the identity near `C`.

Each of these bundles has finitely many isomorphisms with parts of `F`, which differ by
automorphisms of `F` over the overlaps.  These automorphisms, multiplied by functions, are points of
a separable space, and two bundles for which they are near each other are isomorphic.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_seq_isRelative`: **countably many bundles**.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Topology

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (basisValues exists_forall_det_meanMap_pos imMatrix meanMap meanMap_apply
  nearestTurn nearestTurn_mul nearestTurn_quaternionBasis opNorm_le_of_forall_quaternionBasis
  quaternionBasis ratioMap ratioMap_congr)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [T2Space M] {n : ℕ} {T T' : MetricFrame I M n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {C : Set M}

/-- The functions `χ · i` are a partition of unity, `Φ · none` is the identity, which is an
isomorphism of `F'` and `F` off the compact set `K`, and the other `Φ · i` are isomorphisms over
parts of `K`. -/
private structure IsAtlas (F' : QuaternionBundle T') (F : QuaternionBundle T) (C : Set M) {r : ℕ}
    (χ : M → Option (Fin r) → ℝ) (Φ : Cover I M → Option (Fin r) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (K : Set M) : Prop where
  onCover : F'.onCover.IsAtlas F.onCover (fun y => χ (proj y)) Φ
  apply_lift {y : Cover I M} {i : Option (Fin r)} : y ∈ regular → χ (proj y) i ≠ 0 →
    Φ (lift (proj y)) i = Φ y i
  apply_none {y : Cover I M} : y ∈ regular → χ (proj y) none ≠ 0 → Φ y none = .refl ℝ ℍ[ℝ]
  isCompact : IsCompact K
  disjoint : Disjoint K C
  eq_zero {x : M} (i : Fin r) : x ∉ K → χ x (some i) = 0
  isIdentification : F'.toMetricBundle.IsIdentification F.toMetricBundle
    (.ofSet Kᶜ isCompact.isClosed.isOpen_compl)

namespace IsAtlas

variable {r : ℕ} {χ : M → Option (Fin r) → ℝ} {Φ : Cover I M → Option (Fin r) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {K : Set M} (h : IsAtlas F' F C χ Φ K) {y : Cover I M}
include h

/-- There is one function off the compact set. -/
private theorem eq_single (hyK : proj y ∉ K) : χ (proj y) = Pi.single none 1 := by
  have h1 (i : Fin r) := h.eq_zero i hyK
  have h2 : χ (proj y) none = 1 := by simpa [Fintype.sum_option, h1] using h.onCover.sum_eq_one y
  exact funext fun i => by cases i <;> simp [h1, h2]

variable (hy : y ∈ regular)
include hy

/-- The automorphisms over the overlaps depend on the point of the orbifold. -/
private theorem ratioMap_eq (i j : Option (Fin r)) :
    ratioMap (χ (proj y)) (Φ (lift (proj y))) i j = ratioMap (χ (proj y)) (Φ y) i j :=
  ratioMap_congr (fun _ hi => h.apply_lift hy hi) i j

/-- The automorphisms off the compact set. -/
private theorem ratioMap_eq_single (hyK : proj y ∉ K) (i j : Option (Fin r)) :
    ratioMap (χ (proj y)) (Φ y) i j = ratioMap (Pi.single none 1) (fun _ => .refl ℝ ℍ[ℝ]) i j := by
  rw [← h.eq_single hyK]
  refine ratioMap_congr (fun i hi => ?_) i j
  cases i
  exacts [h.apply_none hy hi, absurd (h.eq_zero _ hyK) hi]

end IsAtlas

variable [I.Boundaryless]

/-- A bundle which is the same as `F` near `C` has an atlas. -/
private theorem exists_isAtlas (h : F'.IsRelative F C) (hC : IsClosed C) {D : Set M}
    (hD : IsCompact D) (hCD : Cᶜ ⊆ D) : ∃ (r : ℕ) (χ : M → Option (Fin r) → ℝ)
      (Φ : Cover I M → Option (Fin r) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (K : Set M), IsAtlas F' F C χ Φ K := by
  obtain ⟨K, hK, hKc, hKC, hF⟩ := h.exists_isIdentification
  choose O hO U b hxO hU using h.exists_isBundleMap
  obtain ⟨t, htK, ht⟩ := hKc.elim_nhds_subcover (fun x => O x ∩ Cᶜ) fun x hx =>
    ((hO x).inter hC.isOpen_compl).mem_nhds ⟨hxO x, disjoint_left.1 hKC hx⟩
  set p : Fin t.card → M := fun i => (t.equivFin.symm i : M)
  -- a partition of unity
  let O' : Option (Fin t.card) → Set M := fun i => i.elim Kᶜ fun i => O (p i) ∩ Cᶜ
  have hO' (i) : IsOpen (O' i) := by
    cases i
    exacts [hK.isOpen_compl, (hO _).inter hC.isOpen_compl]
  obtain ⟨ρ, hρ, hsub⟩ := exists_smoothPartition I isClosed_univ O' hO' fun x _ => by
    by_cases hx : x ∈ K
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨some (t.equivFin ⟨y, hy⟩), by simpa [O', p] using hxy⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  -- the isomorphisms
  have h1 (i : Option (Fin t.card)) : ∃ (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (s : Set M) (hs : IsOpen s),
      O' i ⊆ s ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
        F'.toMetricBundle.IsCovered F.toMetricBundle (.ofSet s hs) V ∧
          (i = none → ∀ x, V x = .refl ℝ ℍ[ℝ]) := by
    cases i with
    | none => exact ⟨_, _, hK.isOpen_compl, subset_rfl, fun _ _ _ => rfl, hF.isCovered,
        fun _ _ => rfl⟩
    | some i => exact ⟨_, _, hO (p i), inter_subset_left, (hU (p i)).map_mul, (hU (p i)).isCovered,
        fun h => by cases h⟩
  choose V s hs hOs hVmul hV hV0 using h1
  choose Φ hΦmul hΦ hΦV using fun i => QuaternionBundle.exists_isCovered_onCover (hVmul i) (hV i)
  have hs' {x : M} {i : Option (Fin t.card)} (h : ρ i x ≠ 0) : x ∈ s i :=
    hOs i (hsub i (subset_tsupport _ h))
  have hsum (x : M) : ∑ i, ρ i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  set L := ⋃ i, tsupport (ρ (some i)) with hL
  have hLD : L ⊆ Cᶜ := iUnion_subset fun i => (hsub _).trans inter_subset_right
  have hLc : IsCompact L :=
    hD.of_isClosed_subset (isClosed_iUnion_of_finite fun i => isClosed_tsupport _) (hLD.trans hCD)
  have hKL : K ⊆ L := fun x hx => by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hsum x).trans_ne one_ne_zero)
    cases i with
    | none => exact absurd hx (hsub none (subset_tsupport _ hi))
    | some i => exact mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩
  refine ⟨t.card, fun x i => ρ i x, fun y i => Φ i y, L,
    { onCover :=
        { contMDiff := fun i => hρ i
          nonneg := fun y i => ρ.nonneg i _
          sum_eq_one := fun y => hsum _
          map_mul := fun y i => hΦmul i y
          exists_isCovered := fun i => ⟨_, _, ?_, hΦ i⟩ }
      apply_lift := fun {y i} hy hi => ?_
      apply_none := fun {y} hy hi => (hΦV none y hy (hs' hi)).trans (hV0 none rfl _)
      isCompact := hLc
      disjoint := disjoint_compl_left.mono_left hLD
      eq_zero := fun i hx => image_eq_zero_of_notMem_tsupport fun h => hx (mem_iUnion.2 ⟨i, h⟩)
      isIdentification := ?_ }⟩
  · exact (continuous_proj.closure_preimage_subset _).trans (preimage_mono ((hsub i).trans (hOs i)))
  · rw [hΦV i _ (lift_mem_regular_iff.2 hy) (by rw [proj_lift]; exact hs' hi), hΦV i y hy (hs' hi),
      proj_lift]
  · refine (hF.restrOpen hLc.isClosed.isOpen_compl).of_eqOnSource ⟨?_, fun _ _ => rfl⟩
    exact (inter_eq_right.2 (compl_subset_compl.2 hKL)).symm

/-- Two bundles with atlases are isomorphic if the mean is near an isomorphism. -/
private theorem IsAtlas.exists_isEquivalence {T'' : MetricFrame I M n} {F'' : QuaternionBundle T''}
    {r : ℕ} {χ χ' : M → Option (Fin r) → ℝ}
    {Φ Φ' : Cover I M → Option (Fin r) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K K' : Set M}
    (h : IsAtlas F' F C χ Φ K) (h' : IsAtlas F'' F C χ' Φ' K')
    (hT : T'.IsIdentification T'' (.refl M)) (h0 : ∀ y, 0 < (imMatrix (basisValues
      (meanMap (χ (proj y)) (χ' (proj y)) (Φ y) (Φ' y)))).det) :
    ∃ U, F'.IsEquivalence F'' (.refl M) U (K ∪ K') := by
  classical
  let W (y : Cover I M) :=
    nearestTurn (basisValues (meanMap (χ (proj y)) (χ' (proj y)) (Φ y) (Φ' y)))
  have hW : F'.onCover.IsCovered F''.onCover.toMetricBundle (.refl (Cover I M)) W :=
    h.onCover.isCovered_nearestTurn h'.onCover h0
  have hK : IsCompact (K ∪ K') := h.isCompact.union h'.isCompact
  -- at regular points the isomorphism depends on the point of the orbifold
  have h1 {y : Cover I M} (hy : y ∈ regular) : W (lift (proj y)) = W y := by
    refine congrArg (fun L => nearestTurn (basisValues L)) (ContinuousLinearMap.ext fun p => ?_)
    rw [meanMap_apply, meanMap_apply, proj_lift]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : χ (proj y) i = 0
    · simp [hi]
    by_cases hi' : χ' (proj y) i = 0
    · simp [hi']
    · rw [h.apply_lift hy hi, h'.apply_lift hy hi']
  -- off the compact set it is the identity
  have h2 {y : Cover I M} (hy : y ∈ regular) (hyK : proj y ∉ K ∪ K') : W y = .refl ℝ ℍ[ℝ] := by
    have h3 := h.eq_single fun h => hyK (.inl h)
    have h4 := h'.eq_single fun h => hyK (.inr h)
    have h5 : meanMap (χ (proj y)) (χ' (proj y)) (Φ y) (Φ' y) = .id ℝ ℍ[ℝ] := by
      ext1 p
      simp [meanMap_apply, Fintype.sum_option, h3, h4, h.apply_none hy (by simp [h3]),
        h'.apply_none hy (by simp [h4])]
      rfl
    exact (congrArg (fun L => nearestTurn (basisValues L)) h5).trans nearestTurn_quaternionBasis
  have h3 : F'.toMetricBundle.IsIdentification F''.toMetricBundle
      (.ofSet (K ∪ K')ᶜ hK.isClosed.isOpen_compl) :=
    (h.isIdentification.trans h'.isIdentification.symm).of_eqOnSource
      ⟨compl_union K K', fun _ _ => rfl⟩
  refine ⟨fun x => if x ∈ K ∪ K' then W (lift x) else .refl ℝ ℍ[ℝ], rfl, rfl, hT.isPositive,
    fun x _ => ?_, fun x p q => ?_, hK, ?_, fun hx => if_neg hx⟩
  · by_cases hx : x ∈ K ∪ K'
    · refine ⟨_, W, isLift_refl x, hW, fun {y} _ hy => ?_⟩
      by_cases hyK : proj y ∈ K ∪ K'
      · rw [if_pos hyK]
        obtain rfl | hy := hy
        exacts [by rw [proj_lift], (h1 hy).symm]
      · rw [if_neg hyK]
        obtain rfl | hy := hy
        exacts [absurd (by rwa [proj_lift]) hyK, h2 hy hyK]
    · obtain ⟨e, V, he⟩ := h3.isCovered x hx
      exact ⟨e, V, he.congr fun y hy => ⟨trivial, rfl, if_neg (he.proj_mem_source hy)⟩⟩
  · split_ifs
    exacts [nearestTurn_mul _ _ _, rfl]
  · refine h3.of_eqOnSource ⟨?_, fun _ _ => rfl⟩
    exact (univ_inter _).trans hK.isClosed.isOpen_compl.interior_eq

/-- Countably many of given continuous functions on compact sets approximate all of them. -/
private theorem exists_seq_norm_sub_le {α β X G : Type*} [Nonempty α] [Finite β]
    [TopologicalSpace X] [NormedAddCommGroup G] [SecondCountableTopology G] {W : β → Set X}
    (hW : ∀ b, IsCompact (W b)) [∀ b, T2Space (W b)] [∀ b, SecondCountableTopology (W b)]
    {f : α → β → X → G} (hf : ∀ a b, ContinuousOn (f a b) (W b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℕ → α, ∀ a, ∃ i, ∀ b, ∀ x ∈ W b, ‖f (u i) b x - f a b x‖ ≤ ε := by
  have (b : β) : CompactSpace (W b) := isCompact_iff_compactSpace.1 (hW b)
  let g (a : α) : C(Σ b, W b, G) :=
    ⟨fun y => f a y.1 y.2, continuous_sigma fun b => (hf a b).domRestrict⟩
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq (range g)
  choose u hu using fun i => (v i).2
  refine ⟨u, fun a => ?_⟩
  obtain ⟨i, hi⟩ := hv.exists_dist_lt ⟨g a, mem_range_self a⟩ hε
  rw [dist_comm, Subtype.dist_eq, ← hu i] at hi
  exact ⟨i, fun b x hx => (dist_eq_norm _ _).symm.trans_le ((ContinuousMap.dist_apply_le_dist
    (f := g (u i)) (g := g a) ⟨b, x, hx⟩).trans hi.le)⟩

/-- Bundles which have atlases with a given number of isomorphisms are countably many. -/
private theorem exists_seq (F : QuaternionBundle T) (C : Set M) {D : Set M} (hD : IsCompact D)
    (hCD : Cᶜ ⊆ D) (r : ℕ) : ∃ (T' : ℕ → MetricFrame I M n) (F' : ∀ i, QuaternionBundle (T' i)),
      (∀ i, (F' i).IsRelative F C) ∧ ∀ (T'' : MetricFrame I M n) (F'' : QuaternionBundle T''),
        F''.IsRelative F C → (∃ χ Φ K, IsAtlas (r := r) F'' F C χ Φ K) →
          ∃ i U K, Disjoint K C ∧ F''.IsEquivalence (F' i) (.refl M) U K := by
  classical
  let α := {R : Σ T' : MetricFrame I M n, QuaternionBundle T' //
    R.2.IsRelative F C ∧ ∃ χ Φ K, IsAtlas (r := r) R.2 F C χ Φ K}
  cases isEmpty_or_nonempty α
  · exact ⟨fun _ => T, fun _ => F, fun _ => .refl F C, fun T'' F'' h h' =>
      isEmptyElim (⟨⟨T'', F''⟩, h, h'⟩ : α)⟩
  choose χ Φ K hA using fun R : α => R.2.2
  -- compact sets in the gauges which cover the complement of `C`
  have : LocallyCompactSpace (Cover I M) := Manifold.locallyCompact_of_finiteDimensional I
  have : SecondCountableTopology H := I.isClosedEmbedding.isEmbedding.secondCountableTopology
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  let k (x : M) := T.cover.index (lift x)
  choose W hWc hxW hWs using fun x : M => exists_compact_subset
    ((T.cover.isOpen_source (k x)).inter (chartAt H (lift x : Cover I M)).open_source)
      ⟨T.cover.mem_source_index (lift x), mem_chart_source H (lift x : Cover I M)⟩
  obtain ⟨t, -, ht⟩ := hD.elim_nhds_subcover (fun x => proj '' interior (W x)) fun x _ =>
    (isOpenMap_proj _ isOpen_interior).mem_nhds ⟨lift x, hxW x, proj_lift x⟩
  have hW (x : M) : IsEmbedding ((W x).domRestrict (chartAt H (lift x : Cover I M))) :=
    (chartAt H (lift x : Cover I M)).isEmbedding_restrict.comp (.inclusion fun y hy => (hWs x hy).2)
  have (x : M) : T2Space (W x) := (hW x).t2Space
  have (x : M) : SecondCountableTopology (W x) := (hW x).secondCountableTopology
  -- bundles whose automorphisms approximate all others
  obtain ⟨ε, hε, h1⟩ := exists_forall_det_meanMap_pos (Option (Fin r))
  obtain ⟨u, hu⟩ := exists_seq_norm_sub_le (α := α)
    (β := t × Option (Fin r) × Option (Fin r) × Fin 4) (fun b => hWc b.1) (f := fun R b y =>
      F.onCover.readLinear F.onCover (fun y => ratioMap (χ R (proj y)) (Φ R y) b.2.1 b.2.2.1)
        (k b.1) (k b.1) y (quaternionBasis b.2.2.2))
    (fun R b y hy => (((hA R).onCover.contMDiffAt_ratioMap b.2.1 b.2.2.1 (hWs b.1 hy).1).clm_apply
      contMDiffAt_const).continuousAt.continuousWithinAt) (div_pos hε four_pos)
  refine ⟨fun i => (u i).1.1, fun i => (u i).1.2, fun i => (u i).2.1, fun T'' F'' h h' => ?_⟩
  let R : α := ⟨⟨T'', F''⟩, h, h'⟩
  obtain ⟨i, hi⟩ := hu R
  have h2 {y : Cover I M} (hy : y ∈ regular) (a b : Option (Fin r)) :
      ‖ratioMap (χ (u i) (proj y)) (Φ (u i) y) a b - ratioMap (χ R (proj y)) (Φ R y) a b‖ ≤ ε := by
    by_cases hyD : proj y ∈ D
    · obtain ⟨x, hx, y', hy', hyy⟩ := mem_iUnion₂.1 (ht hyD)
      have h3 : y' ∈ regular := lift_mem_regular_iff.1 (hyy ▸ lift_mem_regular_iff.2 hy)
      rw [← (hA R).ratioMap_eq hy, ← (hA (u i)).ratioMap_eq hy, ← hyy, (hA R).ratioMap_eq h3,
        (hA (u i)).ratioMap_eq h3, ← F.onCover.norm_readLinear_sub F.onCover
          (fun y => ratioMap (χ (u i) (proj y)) (Φ (u i) y) a b)
          (fun y => ratioMap (χ R (proj y)) (Φ R y) a b) (k x) (k x)]
      exact opNorm_le_of_forall_quaternionBasis fun m =>
        hi (⟨x, hx⟩, a, b, m) y' (interior_subset hy')
    · have h3 : proj y ∈ C := not_not.1 fun h => hyD (hCD h)
      rw [(hA R).ratioMap_eq_single hy (disjoint_right.1 (hA R).disjoint h3),
        (hA (u i)).ratioMap_eq_single hy (disjoint_right.1 (hA (u i)).disjoint h3)]
      refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun p => ?_
      rw [sub_apply, sub_self, norm_zero]
      positivity
  obtain ⟨U, hU⟩ := (hA R).exists_isEquivalence (hA (u i))
    (by simpa using h.isIdentification_frame.trans (u i).2.1.isIdentification_frame.symm)
    fun y => h1 _ _ _ _ ((hA R).onCover.nonneg y) ((hA R).onCover.sum_eq_one y)
      ((hA (u i)).onCover.nonneg y) ((hA R).onCover.map_mul y) ((hA (u i)).onCover.map_mul y)
        fun a b => (hA R).onCover.norm_ratioMap_sub_le (hA (u i)).onCover dense_regular
          (fun y hy => h2 hy a b) y
  exact ⟨i, U, _, disjoint_union_left.2 ⟨(hA R).disjoint, (hA (u i)).disjoint⟩, hU⟩

/-- Bundles which are the same as `F` near a closed set with relatively compact complement are
**countably many** up to isomorphisms which are the identity near this set. -/
theorem QuaternionBundle.exists_seq_isRelative (F : QuaternionBundle T) {D : Set M}
    (hC : IsClosed C) (hD : IsCompact D) (hCD : Cᶜ ⊆ D) :
    ∃ (T' : ℕ → MetricFrame I M n) (F' : ∀ i, QuaternionBundle (T' i)),
      (∀ i, (F' i).IsRelative F C) ∧ ∀ (T'' : MetricFrame I M n) (F'' : QuaternionBundle T''),
        F''.IsRelative F C → ∃ i U K, Disjoint K C ∧ F''.IsEquivalence (F' i) (.refl M) U K := by
  choose T' F' h1 h2 using exists_seq F C hD hCD
  refine ⟨fun i => T' i.unpair.1 i.unpair.2, fun i => F' i.unpair.1 i.unpair.2,
    fun i => h1 _ _, fun T'' F'' h => ?_⟩
  obtain ⟨r, hr⟩ := exists_isAtlas h hC hD hCD
  obtain ⟨i, hi⟩ := h2 r T'' F'' h hr
  obtain ⟨m, hm⟩ := Nat.surjective_unpair (r, i)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hm
  exact ⟨m, hi⟩

end FurtherProofs.Orbifold
