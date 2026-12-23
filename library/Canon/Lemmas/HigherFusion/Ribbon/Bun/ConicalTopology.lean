import Canon.Lemmas.HigherFusion.Ribbon.Bun.Charts
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Models

/-!
# The topology of a conically smooth family

The coordinates of a conically smooth family are homeomorphisms for the topology of its smooth maps.
So it is a locally compact Hausdorff space with a countable basis.

## Main results

* `HigherFusion.SmoothSpace.IsChart.isOpenEmbedding`: the coordinates.
* `HigherFusion.SmoothSpace.IsConicallySmooth.t2Space`
* `HigherFusion.SmoothSpace.IsConicallySmooth.locallyCompactSpace`
* `HigherFusion.SmoothSpace.IsConicallySmooth.secondCountableTopology`
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion

/-- The parameters are a closed subset of their normed space. -/
theorem ParameterSpace.isClosedEmbedding_vec (P : ParameterSpace) : IsClosedEmbedding P.vec :=
  Function.LeftInverse.isClosedEmbedding P.retract_vec P.continuous_retract P.continuous_vec

namespace SmoothSpace

variable {P : ParameterSpace} {Y : SmoothSpace P 0} {e : Prop} {m : Set ℝ × Set ℝ}
  {O : Set (P.Places 0)} {t : P.Places 0 → Fin 3 → ℝ} {κ : (Fin 3 → ℝ) × P.Point → P.Places 0}

/-- Conically smooth families are separated. -/
theorem IsConicallySmooth.t2Space (hY : Y.IsConicallySmooth) : T2Space Y.Carrier where
  t2 x y hxy :=
    have ⟨_, _, hO, hO', hx, hy, hd⟩ := hY.separated x.1 x.2 y.1 y.2 fun h => hxy (Carrier.ext h)
    ⟨_, _, hO.isOpen_carrier, hO'.isOpen_carrier, hx, hy, hd.preimage Carrier.val⟩

/-- The standard manifolds are closed. -/
theorem isClosed_of_mem_wallModels (hm : m ∈ wallModels) :
    IsClosed {z : (Fin 3 → ℝ) × P.Point | z.1 2 ∈ m.1} := by
  have h : IsClosed m.1 := by
    simp only [wallModels, mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    exacts [isClosed_univ, isClosed_univ, isClosed_Ici, isClosed_Iic, isClosed_singleton]
  exact h.preimage (by fun_prop)

variable [FiniteDimensional ℝ P.Vec]

/-- **Coordinates are homeomorphisms** to open parts of the standard manifold. -/
theorem IsChart.isOpenEmbedding (h : Y.IsChart e m O t κ) :
    IsOpenEmbedding (fun x => ⟨(t x.1.1, x.1.1.1.1), (h.left_inv _ x.2).1⟩ :
      {x : Y.Carrier | x.1 ∈ O} → {z : (Fin 3 → ℝ) × P.Point | z.1 2 ∈ m.1}) := by
  refine .of_continuous_injective_isOpenMap ?_ (fun x y hxy => ?_)
    (isOpenMap_iff_nhds_le.2 fun x U hU => ?_)
  · refine Continuous.subtype_mk (continuous_def.2 fun N hN => ?_) _
    refine ⟨_, (h.isOpen_inter_preimage hN).isOpen_carrier, Set.ext fun x => ?_⟩
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  · have hxy := congrArg Subtype.val hxy
    refine Subtype.ext (Carrier.ext ?_)
    rw [← (h.left_inv _ x.2).2, ← (h.left_inv _ y.2).2]
    exact congrArg κ hxy
  · obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 (mem_map.1 hU)
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    rw [nhds_subtype_eq_comap, mem_comap]
    refine ⟨_, (h.eventually_mem x.2 hW ⟨_, hxV, rfl⟩).and (h.right_inv _ x.2), ?_⟩
    rintro ⟨z, hz⟩ ⟨h₁, h₂⟩
    obtain ⟨y, hy, e⟩ := h₁ hz
    obtain ⟨h₃, h₄, h₅⟩ := h₂ hz
    refine (congrArg (· ∈ U) (Subtype.ext (Prod.ext ?_ ?_))).mp
      (hVU (a := ⟨y, (congrArg (· ∈ O) e).mpr h₃⟩) hy)
    · exact (congrArg t e).trans h₄
    · exact (congrArg (fun x => x.1.1) e).trans h₅

/-- Conically smooth families are locally compact. -/
theorem IsConicallySmooth.locallyCompactSpace (hY : Y.IsConicallySmooth) :
    LocallyCompactSpace Y.Carrier := by
  have := hY.t2Space
  have : LocallyCompactSpace P.Point := P.isClosedEmbedding_vec.locallyCompactSpace
  have : WeaklyLocallyCompactSpace Y.Carrier := ⟨fun x => by
    obtain ⟨m, hm, O, t, κ, hx, h⟩ := hY.exists_isChart x.2
    have h' := (isClosed_of_mem_wallModels (P := P) hm).isClosedEmbedding_subtypeVal
    have := h'.locallyCompactSpace
    have := h.isOpenEmbedding.locallyCompactSpace
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : {x : Y.Carrier | x.1 ∈ O})
    exact ⟨_, hK.image continuous_subtype_val,
      h.isOpen.isOpen_carrier.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hxK⟩⟩
  infer_instance

/-- Conically smooth families have a countable basis. -/
theorem IsConicallySmooth.secondCountableTopology (hY : Y.IsConicallySmooth) :
    SecondCountableTopology Y.Carrier := by
  have : SecondCountableTopology P.Point :=
    P.isClosedEmbedding_vec.isEmbedding.secondCountableTopology
  obtain ⟨O, hO, H⟩ := hY.exists_isCharts
  choose m hm t κ h using H
  have (i : ℕ) : SecondCountableTopology {x : Y.Carrier | x.1 ∈ O i} :=
    (h i).isOpenEmbedding.isEmbedding.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun i => (h i).isOpen.isOpen_carrier) (eq_univ_of_forall fun x => ?_)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hO x.2)
  exact mem_iUnion.2 ⟨i, hi⟩

variable {O' : Set (P.Places 0)} {t' : P.Places 0 → Fin 3 → ℝ}
  {κ' : (Fin 3 → ℝ) × P.Point → P.Places 0}

omit [FiniteDimensional ℝ P.Vec] in
/-- The coordinates are continuous. -/
theorem IsChart.continuousAt (h : Y.IsChart e m O t κ) {y : Y.Carrier} (hy : y.1 ∈ O) :
    ContinuousAt (fun z : Y.Carrier => (t z.1, z.1.1.1)) y :=
  tendsto_nhds.2 fun _ hN hyN => mem_of_superset
    ((h.isOpen_inter_preimage hN).isOpen_carrier.mem_nhds ⟨hy, hyN⟩) fun _ hz => hz.2

/-- The sign of a number on one side. -/
theorem sign_eq_of_nonneg {s : ℤˣ} {a : ℝ} (h : 0 ≤ ((s : ℤ) : ℝ) * a) (ha : a ≠ 0) :
    (SignType.sign a : ℝ) = (s : ℤ) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [sign_pos (lt_of_le_of_ne (by simpa using h) ha.symm)]
  · simp [sign_neg (lt_of_le_of_ne (by simpa using h) ha)]

/-- The sides of the wall in two charts. -/
theorem IsChart.exists_sign_eq (h : Y.IsChart True (univ, {0}) O t κ)
    (h' : Y.IsChart True (univ, {0}) O' t' κ') {y : Y.Carrier} (hy : y.1 ∈ O) (hy' : y.1 ∈ O')
    (hyw : y.1 ∈ Y.wall) : ∃ s : ℤˣ, ∀ᶠ z : Y.Carrier in 𝓝 y,
      (SignType.sign (t' z.1 2) : ℝ) = (s : ℤ) * SignType.sign (t z.1 2) := by
  have key (s : ℤˣ) : ∃ s' : ℤˣ, ∀ᶠ z : Y.Carrier in 𝓝 y, 0 ≤ ((s : ℤ) : ℝ) * t z.1 2 →
      0 ≤ ((s' : ℤ) : ℝ) * t' z.1 2 := by
    obtain ⟨k, c, hc, σ, hσ, H⟩ := h.exists_side s
    have H x (hx : x ∈ O) (hs : 0 ≤ ((s : ℤ) : ℝ) * t x 2) :
        σ (t x, x.1.1) ∈ c.domain ∧ c.point (σ (t x, x.1.1)) = x := by
      simpa only [(h.left_inv x hx).2, and_true, hx, true_imp_iff] using H (t x, x.1.1) hs
    have h0 : t y.1 2 = 0 := (h.mem_wall _ hy).1 hyw
    obtain ⟨hv, hcv⟩ := H _ hy (by rw [h0, mul_zero])
    let d : Plot P (0 : Fin 1) k := ⟨c.domain ∩ {w | c.point w ∈ O'}, c.base, c.place,
      c.contDiffOn.mono inter_subset_left⟩
    have hd : ∀ w ∈ d.domain, d.point w ∈ O' := fun w hw => hw.2
    obtain ⟨s', hs'⟩ := ((h'.mem_smooth k d hd).1 (restrict_mem_smooth hc inter_subset_left)).2
      trivial ⟨0, rfl⟩ _ ⟨hv, (congrArg (· ∈ O') hcv).mpr hy'⟩
    refine ⟨s', ?_⟩
    filter_upwards [(hσ.continuousAt.comp (h.continuousAt hy)).eventually
      (eventually_nhdsWithin_iff.1 hs'), h.isOpen.isOpen_carrier.mem_nhds hy,
        h'.isOpen.isOpen_carrier.mem_nhds hy'] with z hz hzO hzO' hs
    obtain ⟨h₁, h₂⟩ := H _ hzO hs
    exact (congrArg (fun x => 0 ≤ ((s' : ℤ) : ℝ) * t' x 2) h₂).mp
      (hz ⟨h₁, (congrArg (· ∈ O') h₂).mpr hzO'⟩)
  obtain ⟨s, hs⟩ := key 1
  obtain ⟨s', hs'⟩ := key (-1)
  have h0 : t' y.1 2 = 0 := (h'.mem_wall _ hy').1 hyw
  -- otherwise all points near `y` would lie on the same side
  have hss' : s' = -s := Int.units_ne_iff_eq_neg.1 fun e => by
    subst e
    have h₁ : ∀ᶠ z : Y.Carrier in 𝓝 y, 0 ≤ ((s' : ℤ) : ℝ) * t' z.1 2 := by
      filter_upwards [hs, hs'] with z h₁ h₂
      rcases le_total 0 (t z.1 2) with h | h
      · exact h₁ (by simpa using h)
      · exact h₂ (by simpa using h)
    obtain ⟨N, hN, hNo, hyN⟩ := eventually_nhds_iff.1 h₁
    let q (r : ℝ) : (Fin 3 → ℝ) × P.Point := (Function.update (t' y.1) 2 (-((s' : ℤ) * r)), y.1.1.1)
    have h₂ : Tendsto q (𝓝[>] 0) (𝓝 (t' y.1, y.1.1.1)) := by
      have : Continuous q := by fun_prop
      refine (this.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
      simp only [q]
      rw [mul_zero, neg_zero, ← h0, Function.update_eq_self]
    obtain ⟨r, ⟨h₃, h₄⟩, hr⟩ := ((h₂.eventually ((h'.eventually_mem hy' hNo ⟨y, hyN, rfl⟩).and
      (h'.right_inv _ hy'))).and self_mem_nhdsWithin).exists
    obtain ⟨z, hz, e⟩ := h₃ trivial
    have h₅ : 0 ≤ ((s' : ℤ) : ℝ) * -((s' : ℤ) * r) := by
      simpa only [e, (h₄ trivial).2.1, q, Function.update_self] using hN z hz
    rw [mul_neg, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul] at h₅
    exact (neg_nonneg.1 h₅).not_gt hr
  subst hss'
  refine ⟨s, ?_⟩
  filter_upwards [hs, hs', h.isOpen.isOpen_carrier.mem_nhds hy,
    h'.isOpen.isOpen_carrier.mem_nhds hy'] with z h₁ h₂ hzO hzO'
  have hw : t z.1 2 = 0 ↔ t' z.1 2 = 0 := (h.mem_wall _ hzO).symm.trans (h'.mem_wall _ hzO')
  rcases lt_trichotomy (t z.1 2) 0 with h₃ | h₃ | h₃
  · rw [sign_eq_of_nonneg (h₂ (by simpa using h₃.le)) (hw.not.1 h₃.ne), sign_neg h₃]
    simp
  · simp [h₃, hw.1 h₃]
  · rw [sign_eq_of_nonneg (h₁ (by simpa using h₃.le)) (hw.not.1 h₃.ne'), sign_pos h₃]
    simp

end SmoothSpace

end HigherFusion

end
