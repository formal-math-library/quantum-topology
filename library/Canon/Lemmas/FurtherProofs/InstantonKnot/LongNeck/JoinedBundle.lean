/-
Four-manifolds with bundles which consist of two others whose ends are joined.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Neck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretched

/-!
# Joined ends and bundles

Let a four-manifold `M` with a bundle consist of two others, whose metrics and connections are
products on the ends, and of slices between them.  Then `M` has metrics and connections with necks
of every length between the two parts.  The manifold `M` may be closed.

## Main definition

* `FurtherProofs.InstantonKnot.IsJoin F W' W'' a a' c`: the bundle `F` consists of
  two others, whose ends are joined.

## Main result

* `FurtherProofs.InstantonKnot.IsJoin.exists_joinsEnds`: the long necks.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T T' : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {S : MetricFrame I' N n} {F : MetricBundle T V} {F' : MetricBundle T' V}
  {B : MetricBundle S V}

private theorem agreesAlong {j : OpenPartialHomeomorph N M} (h : B.IsIdentification F j) :
    B.AgreesAlong F j :=
  ⟨h.toIsIdentification.isPositive, h.isCovered⟩

private theorem agreesAlong_refl
    (h : ∀ p, ∃ i : OpenPartialHomeomorph M M, p ∈ i.source ∧ i =ᶠ[𝓝 p] id ∧ F.AgreesAlong F' i) :
    F.AgreesAlong F' (.refl M) :=
  ⟨.of_forall contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn fun p _ =>
    let ⟨i, hi, he, h⟩ := h p
    ⟨i, hi, he, h.isPositive⟩, .of_forall fun p _ =>
    let ⟨i, hi, he, h⟩ := h p
    ⟨_, .rfl, i, hi, he, h.isCovered⟩⟩

variable [FiniteDimensional ℝ V]

/-- Bundles which agree with a third one along maps which are equal near a point. -/
private theorem exists_eventuallyEq_id {i j : OpenPartialHomeomorph N M} (hi : B.AgreesAlong F i)
    (hj : B.AgreesAlong F' j) {x : N} (hx : x ∈ i.source) (hx' : x ∈ j.source) (he : i =ᶠ[𝓝 x] j)
    {p : M} (hp : i x = p) :
    ∃ i : OpenPartialHomeomorph M M, p ∈ i.source ∧ i =ᶠ[𝓝 p] id ∧ F.AgreesAlong F' i := by
  subst hp
  refine ⟨i.symm.trans j, ⟨i.map_source hx, ?_⟩, ?_, hi.symm.trans hj⟩
  · show i.symm (i x) ∈ j.source
    rwa [i.left_inv hx]
  · have h1 := (i.continuousAt_symm (i.map_source hx)).eventually (by rwa [i.left_inv hx])
    filter_upwards [h1, i.open_target.mem_nhds (i.map_source hx)] with p hp hp'
    exact hp.symm.trans (i.right_inv hp')

/-- A cylinder does not see a change of the time. -/
private theorem exists_agreesAlong_cylinder (F : MetricBundle T V) {f : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hc : Convex ℝ S) (hf : ContDiffOn ℝ ∞ f S) (hd : ∀ t ∈ S, 0 < deriv f t) :
    ∃ φ : OpenPartialHomeomorph (ℝ × M) (ℝ × M), (∀ p, p ∈ φ.source ↔ p.1 ∈ S) ∧
      (∀ p, φ p = (f p.1, p.2)) ∧ F.cylinder.AgreesAlong F.cylinder φ := by
  obtain ⟨φ, h1, -, h2, h3⟩ := PropertyP.exists_smooth_inverse hS hc hf hd
  refine ⟨φ.prod (.refl M), fun p => ?_, fun p => ?_, (MetricBundle.AgreesAlong.refl F).prod ?_ h3
    ?_⟩
  · rw [← h1]
    exact and_iff_left (mem_univ _)
  · rw [← h2]
    rfl
  · rwa [h1, h2]
  · rwa [h1, h2]

end General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- The four-manifold `M` with the bundle `F` consists of the images of `L` and `R` and of slices
between them: the ends `.inl k` of `W'` and `W''` are the two sides of the neck `c k`. -/
structure IsJoin (F : QuaternionBundle T)
    (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε'))
    (a : OpenPartialHomeomorph L M) (a' : OpenPartialHomeomorph R M)
    (c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Slice) M) : Prop where
  source_left : a.source = univ
  source_right : a'.source = univ
  agreesAlong_left : F'.AgreesAlong F.toMetricBundle a
  agreesAlong_right : F''.AgreesAlong F.toMetricBundle a'
  disjoint : Disjoint a.target a'.target
  mem_source_neck (k : η) (y : (K k).Slice) : (0, y) ∈ (c k).source
  agreesAlong_neck (k : η) : (K k).bundle.cylinder.AgreesAlong F.toMetricBundle (c k)
  exists_neck_left (k : η) : ∃ r, ∀ t > r, ∀ y,
    c k (-(1 + t)⁻¹, y) = a ((W'.endAt (.inl k)).map (t, y))
  exists_neck_right (k : η) : ∃ r, ∀ t > r, ∀ y,
    c k ((1 + t)⁻¹, y) = a' ((W''.endAt (.inl k)).map (-t, y))
  injective_neck : Injective fun p : Σ k, (K k).Slice => c p.1 (0, p.2)
  /-- The slices in the middle of the necks are the rest of the manifold. -/
  compl_eq : (a.target ∪ a'.target)ᶜ = ⋃ k, range fun y => c k (0, y)

namespace IsJoin

variable {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {a : OpenPartialHomeomorph L M} {a' : OpenPartialHomeomorph R M}
  {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Slice) M}

/-- The ends of the first part which are joined. -/
private def leftEnd (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)) (k : η) : T'.End J :=
  (W'.toEnd (.inl k)).toEnd

/-- The ends of the second part which are joined. -/
private def rightEnd (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) (k : η) :
    T''.End J :=
  (W''.toEnd (.inl k)).toEnd

open scoped Classical in
/-- The necks between the ends of the metrics. -/
private def neckMap (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) (a : L → M) (a' : R → M)
    (c : ∀ k, ℝ × (K k).Slice → M) (k : η) (p : ℝ × (K k).Slice) : M :=
  if p.1 < 0 then a ((leftEnd W' k).map (-p.1⁻¹ - 1, p.2))
  else if 0 < p.1 then a' ((rightEnd W'' k).map (1 - p.1⁻¹, p.2)) else c k p

private theorem neckMap_of_neg {k : η} {p : ℝ × (K k).Slice} (hp : p.1 < 0) :
    neckMap W' W'' a a' (fun k => c k) k p = a ((leftEnd W' k).map (-p.1⁻¹ - 1, p.2)) :=
  if_pos hp

private theorem neckMap_of_pos {k : η} {p : ℝ × (K k).Slice} (hp : 0 < p.1) :
    neckMap W' W'' a a' (fun k => c k) k p = a' ((rightEnd W'' k).map (1 - p.1⁻¹, p.2)) :=
  (if_neg hp.not_gt).trans (if_pos hp)

variable (h : IsJoin F W' W'' a a' c)
include h

/-- Near the middle the necks are those of the manifold. -/
private theorem neckMap_eventuallyEq (k : η) (y : (K k).Slice) :
    neckMap W' W'' a a' (fun k => c k) k =ᶠ[𝓝 (0, y)] c k := by
  obtain ⟨r₁, h₁⟩ := h.exists_neck_left k
  obtain ⟨r₂, h₂⟩ := h.exists_neck_right k
  have h1 : {p : ℝ × (K k).Slice | |p.1| < (|r₁| + |r₂| + 1)⁻¹} ∈ 𝓝 (0, y) :=
    (isOpen_lt continuous_fst.abs continuous_const).mem_nhds (by
      show |(0 : ℝ)| < _
      rw [abs_zero]
      positivity)
  filter_upwards [h1] with p (hp : |p.1| < _)
  have h2 (h0 : p.1 ≠ 0) : |r₁| + |r₂| + 1 < |p.1|⁻¹ :=
    (lt_inv_comm₀ (by positivity) (abs_pos.2 h0)).2 hp
  rcases lt_trichotomy p.1 0 with h0 | h0 | h0
  · have h4 := h2 h0.ne
    rw [abs_of_neg h0, inv_neg] at h4
    have h5 := h₁ (-p.1⁻¹ - 1) (by linarith [le_abs_self r₁, abs_nonneg r₂]) p.2
    rw [add_sub_cancel, inv_neg, inv_inv, neg_neg] at h5
    exact (neckMap_of_neg h0).trans h5.symm
  · exact (if_neg h0.not_lt).trans (if_neg h0.not_gt)
  · have h4 := h2 h0.ne'
    rw [abs_of_pos h0] at h4
    have h5 := h₂ (p.1⁻¹ - 1) (by linarith [le_abs_self r₂, abs_nonneg r₁]) p.2
    rw [add_sub_cancel, inv_inv, neg_sub] at h5
    exact (neckMap_of_pos h0).trans h5.symm

private theorem isJoined :
    IsJoined I (leftEnd W') (rightEnd W'') (fun k => .refl (K k).Slice)
      a a' (neckMap W' W'' a a' (fun k => c k)) := by
  have hl (x : L) : x ∈ a.source := h.source_left ▸ mem_univ x
  have hr (x : R) : x ∈ a'.source := h.source_right ▸ mem_univ x
  have hl' : range a = a.target := by
    rw [← a.image_source_eq_target, h.source_left, image_univ]
  have hr' : range a' = a'.target := by
    rw [← a'.image_source_eq_target, h.source_right, image_univ]
  have h0 (k : η) (y : (K k).Slice) :
      neckMap W' W'' a a' (fun k => c k) k (0, y) = c k (0, y) :=
    (neckMap_eventuallyEq h k y).eq_of_nhds
  refine ⟨⟨?_, ?_, fun _ => rfl, fun k =>
    (K k).bundle.toMetricBundle.isIdentification_refl.toIsIdentification⟩, fun x => ?_, fun x => ?_,
      fun x y hxy => a.injOn (hl x) (hl y) hxy, fun x y hxy => a'.injOn (hr x) (hr y) hxy,
        ?_, fun k y => ?_, ?_, ?_, fun k t y ht ht1 => ?_, fun k t y ht ht1 => ?_⟩
  · exact W'.isEndSystem.disjoint.comp_of_injective Sum.inl_injective
  · exact W''.isEndSystem.disjoint.comp_of_injective Sum.inl_injective
  · have h1 := h.agreesAlong_left.isPositive
    exact isLocalDiffeomorphAt_of_symm_contMDiffOn a h1.contMDiffOn h1.contMDiffOn_symm (hl x)
  · have h1 := h.agreesAlong_right.isPositive
    exact isLocalDiffeomorphAt_of_symm_contMDiffOn a' h1.contMDiffOn h1.contMDiffOn_symm (hr x)
  · rw [hl', hr']
    exact h.disjoint
  · have h1 := (h.agreesAlong_neck k).isPositive
    exact (isLocalDiffeomorphAt_of_symm_contMDiffOn (c k) h1.contMDiffOn h1.contMDiffOn_symm
      (h.mem_source_neck k y)).congr_of_eventuallyEq (neckMap_eventuallyEq h k y)
  · exact fun p q hpq => h.injective_neck ((h0 _ _).symm.trans (hpq.trans (h0 _ _)))
  · rw [hl', hr', h.compl_eq]
    exact iUnion_congr fun k => congrArg range (funext fun y => (h0 k y).symm)
  · have h1 : (leftEnd W' k).sign = 1 := rfl
    rw [h1, one_mul, neg_mul, one_mul]
    refine (neckMap_of_neg (neg_lt_zero.2 ht)).trans ?_
    rw [inv_neg, neg_neg, one_div]
    rfl
  · have h1 : (leftEnd W' k).sign = 1 := rfl
    rw [h1, one_mul, neg_mul, one_mul, neg_sub, one_div]
    exact neckMap_of_pos ht

/-- On the necks the bundle is that of the slices. -/
private theorem exists_agreesAlong_neckMap (k : η) {u : ℝ} (hu : |u| < 1) (y : (K k).Slice) :
    ∃ j : OpenPartialHomeomorph (ℝ × (K k).Slice) M, (u, y) ∈ j.source ∧
      j =ᶠ[𝓝 (u, y)] neckMap W' W'' a a' (fun k => c k) k ∧
        (K k).bundle.toMetricBundle.cylinder.AgreesAlong F.toMetricBundle j := by
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  rcases lt_trichotomy u 0 with h0 | rfl | h0
  · obtain ⟨φ, hφ, hφ', h1⟩ := exists_agreesAlong_cylinder (K k).bundle.toMetricBundle
      (f := fun u => -u⁻¹ - 1) isOpen_Iio (convex_Iio 0)
        ((contDiffOn_id.inv fun t (ht : t < 0) => ht.ne).neg.sub contDiffOn_const)
          fun t (ht : t < 0) => by
            rw [((hasDerivAt_inv ht.ne).fun_neg.sub_const 1).deriv, neg_neg]
            exact inv_pos.2 (even_two.pow_pos ht.ne)
    have h2 := agreesAlong (W'.endAt (.inl k)).isIdentification
    refine ⟨φ.trans ((leftEnd W' k).map.trans a), ⟨(hφ _).2 h0, ?_, h.source_left ▸
      mem_univ _⟩, ?_, h1.trans (h2.trans h.agreesAlong_left)⟩
    · refine ((leftEnd W' k).mem_source_map (φ (u, y))).2 ?_
      rw [hφ']
      have h3 := (one_lt_inv₀ (neg_pos.2 h0)).2 (by linarith)
      rw [inv_neg] at h3
      show 0 < (1 : ℝ) * (-u⁻¹ - 1)
      linarith
    · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h0] with p hp
      exact (congrArg (fun q => a ((leftEnd W' k).map q)) (hφ' p)).trans
        (neckMap_of_neg hp).symm
  · exact ⟨c k, h.mem_source_neck k y, (neckMap_eventuallyEq h k y).symm, h.agreesAlong_neck k⟩
  · obtain ⟨φ, hφ, hφ', h1⟩ := exists_agreesAlong_cylinder (K k).bundle.toMetricBundle
      (f := fun u => 1 - u⁻¹) isOpen_Ioi (convex_Ioi 0)
        (contDiffOn_const.sub (contDiffOn_id.inv fun t (ht : 0 < t) => ht.ne'))
          fun t (ht : 0 < t) => by
            rw [((hasDerivAt_inv ht.ne').const_sub 1).deriv, neg_neg]
            exact inv_pos.2 (pow_pos ht 2)
    have h2 := agreesAlong (W''.endAt (.inl k)).isIdentification
    refine ⟨φ.trans ((rightEnd W'' k).map.trans a'), ⟨(hφ _).2 h0, ?_, h.source_right ▸
      mem_univ _⟩, ?_, h1.trans (h2.trans h.agreesAlong_right)⟩
    · refine ((rightEnd W'' k).mem_source_map (φ (u, y))).2 ?_
      rw [hφ']
      have h3 := (one_lt_inv₀ h0).2 hu2
      show 0 < (-1 : ℝ) * (1 - u⁻¹)
      linarith
    · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h0] with p hp
      exact (congrArg (fun q => a' ((rightEnd W'' k).map q)) (hφ' p)).trans
        (neckMap_of_pos hp).symm

variable {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

/-- The bundle agrees with each one which comes from the two halves. -/
private theorem agreesAlong_of_isStretched (hs : IsEndTime (leftEnd W') s)
    (hs' : IsEndTime (rightEnd W'') s') (hr : 0 < r) {b : ℝ → ℝ}
    (hb : ∀ t ∈ Ioo 0 (2 * r + 6), |b t| < 1 ∧ ContDiffAt ℝ ∞ b t ∧ 0 < deriv b t)
    (hb0 : ∀ t ∈ Ioc 0 2, b t = -(1 / (1 + t)))
    (hb1 : ∀ t ∈ Ioc 0 2, b (2 * r + 6 - t) = 1 / (1 + t))
    {j : OpenPartialHomeomorph L M} {j' : OpenPartialHomeomorph R M}
    (st : IsStretched (leftEnd W') (rightEnd W'') (fun k => .refl (K k).Slice) a a'
      (neckMap W' W'' a a' (fun k => c k)) r j j' b)
    {T₁ : MetricFrame I M 4} {F₁ : MetricBundle T₁ ℍ[ℝ]}
    (hj : F'.toMetricBundle.IsIdentification F₁ j)
    (hj' : F''.toMetricBundle.IsIdentification F₁ j') :
    F.toMetricBundle.AgreesAlong F₁ (.refl M) := by
  have h1 := isJoined h
  refine agreesAlong_refl fun p => ?_
  obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨k, t, ht, y, rfl⟩ := h1.exists_eq (by linarith)
    (fun t ht => (hb t ht).2.1.continuousAt.continuousWithinAt) hb0 hb1 p
  · exact exists_eventuallyEq_id h.agreesAlong_left (agreesAlong hj)
      (h.source_left ▸ mem_univ x) (st.apply_left x hx).1
        (h1.eventuallyEq_left st hr hs hb0 hx).symm rfl
  · exact exists_eventuallyEq_id h.agreesAlong_right (agreesAlong hj')
      (h.source_right ▸ mem_univ x) (st.apply_right x hx).1
        (h1.eventuallyEq_right st hr hs' hb1 hx).symm rfl
  have h2 : (leftEnd W' k).sign = 1 := rfl
  rw [h2, one_mul]
  obtain ⟨i, hi, hi', h3⟩ := exists_agreesAlong_neckMap h k (hb t ht).1 y
  obtain ⟨φ, hφ, hφ', h4⟩ := exists_agreesAlong_cylinder (K k).bundle.toMetricBundle (f := b)
    isOpen_Ioo (convex_Ioo 0 (2 * r + 6)) (fun t ht => (hb t ht).2.1.contDiffWithinAt)
      fun t ht => (hb t ht).2.2
  have h5 : φ.trans i =ᶠ[𝓝 (t, y)] fun p =>
      neckMap W' W'' a a' (fun k => c k) k (b p.1, p.2) := by
    have h6 : Filter.Tendsto φ (𝓝 (t, y)) (𝓝 (b t, y)) :=
      hφ' (t, y) ▸ φ.continuousAt ((hφ _).2 ht)
    filter_upwards [h6.eventually hi'] with p hp using hp.trans (congrArg _ (hφ' p))
  have h6 : (t, y) ∈ (φ.trans i).source := ⟨(hφ _).2 ht, by
    show φ (t, y) ∈ i.source
    rwa [hφ']⟩
  rcases lt_or_ge t (2 * r + 3) with h7 | h7
  · have h8 {p : ℝ × (K k).Slice} (hp : p.1 ∈ Ioo 0 (2 * r + 3)) := st.apply_map_left k p.1 p.2 hp
    simp only [h2, one_mul] at h8
    refine exists_eventuallyEq_id (h4.trans h3)
      (agreesAlong ((W'.endAt (.inl k)).isIdentification.trans hj)) h6
        ⟨((leftEnd W' k).mem_source_map _).2 (by
          rw [h2, one_mul]
          exact ht.1), (h8 (p := (t, y)) ⟨ht.1, h7⟩).1⟩ ?_ h5.eq_of_nhds
    filter_upwards [h5, (isOpen_Ioo.preimage continuous_fst).mem_nhds
      (show (t, y).1 ∈ Ioo 0 (2 * r + 3) from ⟨ht.1, h7⟩)] with p hp hp'
    exact hp.trans (h8 hp').2.symm
  · have h8 {p : ℝ × (K k).Slice} (hp : p.1 ∈ Ioo 3 (2 * r + 6)) := st.apply_map_right k p.1 p.2 hp
    simp only [h2, one_mul] at h8
    refine exists_eventuallyEq_id (h4.trans h3)
      (agreesAlong (((K k).bundle.toMetricBundle.isIdentification_translate (-(2 * r + 6))).trans
        ((W''.endAt (.inl k)).isIdentification.trans hj'))) h6
          ⟨trivial, ((rightEnd W'' k).mem_source_map _).2 ?_,
            (h8 (p := (t, y)) ⟨by linarith, ht.2⟩).1⟩ ?_ h5.eq_of_nhds
    · show 0 < (-1 : ℝ) * (t + -(2 * r + 6))
      linarith [ht.2]
    filter_upwards [h5, (isOpen_Ioo.preimage continuous_fst).mem_nhds
      (show (t, y).1 ∈ Ioo 3 (2 * r + 6) from ⟨by linarith, ht.2⟩)] with p hp hp'
    exact hp.trans (h8 hp').2.symm

/-- **Necks of every length**: metrics and connections on the manifold whose halves are those of the
two parts.  Off the joined ends the parts lie where they were. -/
theorem exists_joinsEnds [Nonempty L] [Nonempty R]
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => (W''.toEnd (.inl k)).toEnd) s') (hr : 0 < r) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (X : LongNeck T' s T'' s' T₁ r),
      X.JoinsEnds F₁ W' W'' ∧ F.AgreesAlong F₁.toMetricBundle (.refl M) ∧
        (∀ x ∉ ⋃ k, (W'.endAt (.inl k)).map.target, X.left x = a x) ∧
          ∀ x ∉ ⋃ k, (W''.endAt (.inl k)).map.target, X.right x = a' x := by
  obtain ⟨b, hb, hb0, hb1⟩ := exists_neckPlace (ℓ := 2 * r + 6) (T := 2) (by linarith)
  have h0 := isJoined h
  obtain ⟨j, j', hj, st, Y, hY, hY'⟩ := h0.exists_longNeck_of_neckPlace hs hs' hr hb hb0 hb1
  have hF : F'.toMetricBundle.IsIdentification F''.toMetricBundle (j.trans j'.symm) :=
    st.isIdentification h0.toAreOpposite (B := fun k => (K k).bundle.toMetricBundle)
      (B' := fun k => (K k).bundle.toMetricBundle)
      (fun k => (W'.endAt (.inl k)).isIdentification)
      (fun k => (W''.endAt (.inl k)).isIdentification)
      fun k => (K k).bundle.toMetricBundle.isIdentification_refl
  have h1 := MetricBundle.isIdentification_union_left hj hF
  have h2 := MetricBundle.isIdentification_union_right hj hF
  refine ⟨hj.union, F'.union hj F'' hF, Y, ⟨?_, ?_, hs, hs', fun k t y ht => ?_⟩,
    agreesAlong_of_isStretched h hs hs' hr hb hb0 hb1 st h1 h2, fun x hx => ?_, fun x hx => ?_⟩
  · rwa [hY]
  · rwa [hY']
  · have h3 := (st.apply_map_left k t y ⟨by linarith [ht.1], ht.2⟩).2
    have h4 := (st.apply_map_right k t y ⟨ht.1, by linarith [ht.2]⟩).2
    have h5 : (leftEnd W' k).sign = 1 := rfl
    simp only [h5, one_mul] at h3 h4
    rw [hY, hY']
    exact h3.trans h4.symm
  · rw [hY]
    exact (st.apply_left x hx).2
  · rw [hY']
    exact (st.apply_right x hx).2

end IsJoin

end FurtherProofs.InstantonKnot
