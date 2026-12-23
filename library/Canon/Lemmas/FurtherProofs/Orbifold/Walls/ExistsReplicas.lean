/-
Four-orbifolds with walls which correspond to each other.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CopiedParts

/-!
# Walls which correspond exist

The orbifolds with bundles which are compared in the proof of the skein triangle correspond to each
other: one of them is changed near a wall, or a part of it is found in the other one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.isReplica`,
  `FurtherProofs.Orbifold.QuaternionBundle.isEquivalence_of_isCovered`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.of_stretch`: bundles which are changed
  on a compact set.
* `FurtherProofs.Orbifold.QuaternionBundle.isReplica_of_isIdentification`: common parts.
* `FurtherProofs.Orbifold.Wall.exists_isReplica_refl`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_wall`,
  `FurtherProofs.Orbifold.Wall.isReplica_of_isCompact`: the walls.
* `FurtherProofs.Orbifold.WallPart.IsReplica.exists_symm`,
  `FurtherProofs.Orbifold.WallPart.IsReplica.exists_isCopy_symm`: the other direction.
* `FurtherProofs.Orbifold.WallPart.IsReplica.hasDimensionsAlong_of_forall`: the dimensions of all
  complete data.
-/

open scoped Manifold Quaternion
open Set Manifold

namespace FurtherProofs.Orbifold

section Bundles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I M']
  {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {i : OpenPartialHomeomorph M' M} {K : Set M'}

/-- **Equivalent bundles** correspond. -/
theorem QuaternionBundle.IsEquivalence.isReplica [T2Space M'] {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : F'.IsEquivalence F i U K) : F'.IsReplica F i U K (h.comap 1) where
  isCovered := h.isCovered
  map_mul := h.map_mul
  isCompact := h.isCompact
  isIdentification := h.isIdentification
  lift_eq := h.lift_eq
  isIsometry x hx := by
    obtain ⟨d, hd, h1⟩ := h.isIsometry_comap 1 x hx
    obtain ⟨e, he, h2⟩ := (F.toMetricBundle.isIdentification_stretch (G := 1) isOpen_univ
      fun _ _ => rfl).symm.toIsIdentification.isIsometry (i x) (mem_univ _)
    exact ⟨_, (hd.trans he).of_eqOnSource ⟨(inter_univ _).symm, fun _ _ => rfl⟩, h1.trans h2⟩
  metric_eq_one hx := h.comap_toFun 1 hx Matrix.PosDef.one
  isStraight x := (h.posDef_comap 1 x).isStraight

/-- **Common parts** of two orbifolds with bundles correspond. -/
theorem QuaternionBundle.isReplica_of_isIdentification
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle i) :
    F'.IsReplica F i (fun _ => .refl ℝ ℍ[ℝ]) ∅ 1 where
  isCovered := h.isCovered
  map_mul _ _ _ := rfl
  isCompact := isCompact_empty
  isIdentification := h.of_eqOnSource ⟨by simp, fun _ _ => rfl⟩
  lift_eq _ := rfl
  isIsometry := MetricBundle.IsIdentification.toIsIdentification
    (((F'.toMetricBundle.isIdentification_stretch (G := 1) isOpen_univ fun _ _ => rfl).symm.trans
      h).of_eqOnSource ⟨(univ_inter _).symm, fun _ _ => rfl⟩) |>.isIsometry
  metric_eq_one _ := rfl
  isStraight _ := .one

omit [I.Boundaryless] in
/-- **A bundle which is changed on a compact set** is equivalent to the given one. -/
theorem QuaternionBundle.isEquivalence_of_isCovered {T' : MetricFrame I M 4}
    {F' : QuaternionBundle T'} (hT : T'.IsPositive T (.refl M)) {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hF : F.toMetricBundle.IsCovered F'.toMetricBundle (.refl M) V) {D : Set M} (hD : IsOpen D)
    (hDc : IsCompact Dᶜ) (hVD : ∀ x ∈ D, V x = .refl ℝ ℍ[ℝ])
    (hFD : F.toMetricBundle.IsIdentification F'.toMetricBundle (OpenPartialHomeomorph.ofSet D hD)) :
    F.IsEquivalence F' (.refl M) V Dᶜ where
  source_eq := rfl
  target_eq := rfl
  isPositive := hT.symm
  isCovered := hF
  map_mul := hV
  isCompact := hDc
  isIdentification := hFD.of_eqOnSource ⟨by simp [hD.interior_eq], fun _ _ => rfl⟩
  lift_eq hx := hVD _ (not_not.1 hx)

omit [I.Boundaryless] in
/-- The given bundle is equivalent to the changed one. -/
theorem QuaternionBundle.IsEquivalence.symm_refl [T2Space M] {T' : MetricFrame I M 4}
    {F' : QuaternionBundle T'} {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {D : Set M}
    (h : F.IsEquivalence F' (.refl M) V D) :
    F'.IsEquivalence F (.refl M) (fun x => (V x).symm) D := by
  have h1 := h.symm
  rwa [show ⇑(OpenPartialHomeomorph.refl M) '' D = D from image_id D] at h1

/-- **Another metric** of the given bundle, which differs on a compact set. -/
theorem QuaternionBundle.IsEquivalence.of_stretch [T2Space M] {T' : MetricFrame I M 4}
    {F' : QuaternionBundle T'} {G G' : T.Stretch} {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {D D' : Set M}
    (h : (F.stretch G).IsEquivalence F' (.refl M) V D) (hD' : IsCompact D')
    (hG : ∀ x ∉ D', G'.toFun x = G.toFun x) :
    (F.stretch G').IsEquivalence F' (.refl M) V (D ∪ D') := by
  have h1 := F.toMetricBundle.agreesAlong_stretch G
  have h2 := F.toMetricBundle.agreesAlong_stretch G'
  have h3 := h.isCompact.union hD'
  have h4 : IsOpen (D ∪ D')ᶜ := h3.isClosed.isOpen_compl
  have h5 := (h2.isPositive.trans h1.isPositive.symm).trans h.isPositive
  have h6 := (h2.isCovered.trans h1.isCovered.symm).trans h.isCovered
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans,
    OpenPartialHomeomorph.refl_trans] at h5 h6
  refine ⟨rfl, rfl, h5, h6, h.map_mul, h3, ?_, fun hx => h.lift_eq fun hx' => hx (.inl hx')⟩
  refine (((F.toMetricBundle.isIdentification_ofSet h4).stretch (G := G) (G' := G')
    fun x (hx : x ∈ (D ∪ D')ᶜ) => (hG x fun hx' => hx (.inr hx')).symm).trans
      h.isIdentification).of_eqOnSource ⟨ext fun x => ?_, fun _ _ => rfl⟩
  rw [OpenPartialHomeomorph.restr_source, h4.interior_eq]
  refine ⟨fun hx => ⟨hx.2, trivial, ?_⟩, fun hx => ⟨trivial, hx.1⟩⟩
  rw [h.isCompact.isClosed.isOpen_compl.interior_eq]
  exact fun hx' => hx.2 (.inl hx')

end Bundles

section Walls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I M']
  {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {i : OpenPartialHomeomorph M' M} {K : Set M'} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : SliceDatum J} {r : ℝ} {w : Wall F N r} {w' : Wall F' N r}

/-- **Walls which are carried** correspond. -/
theorem Wall.isReplica_of_core_eq (hc : w.core = i '' w'.core) (hs : w'.core ⊆ i.source)
    (hm : ∀ p ∈ w'.map.source, w.map p = i (w'.map p))
    (hp : ∀ x ∈ i.source, min (w.place (i x)) (r + 4) = min (w'.place x) (r + 4))
    (hG : ∀ x ∈ w'.core, w.metric.toFun (i x) = w'.metric.toFun x) (hK : Disjoint K w'.core) :
    w'.IsReplica w i K where
  mem_core_iff {x} hx := by
    rw [hc]
    exact ⟨fun ⟨y, hy, h⟩ => i.injOn (hs hy) hx h ▸ hy, fun h => mem_image_of_mem i h⟩
  metric_eq {x} hx := by
    by_cases h : x ∈ w'.core
    · exact hG x h
    · rw [w'.metric_eq_one h, w.metric_eq_one]
      rw [hc]
      exact fun ⟨y, hy, h'⟩ => h (i.injOn (hs hy) hx h' ▸ hy)
  map_eq hp _ := (hm _ hp).symm
  min_place hx := hp _ hx
  disjoint_core := hK

/-- Corresponding walls in the other direction. -/
theorem Wall.IsReplica.symm (h : w'.IsReplica w i K) : w.IsReplica w' i.symm ∅ where
  mem_core_iff {y} hy := by
    have h1 := h.mem_core_iff (i.map_target hy)
    rw [i.right_inv hy] at h1
    exact h1.symm
  metric_eq {y} hy := by
    have h1 := h.metric_eq (i.map_target hy)
    rw [i.right_inv hy] at h1
    exact h1.symm
  map_eq {p} hp hy := by
    have h1 := h.min_place (i.map_target hy)
    have hp' := hp
    rw [w.source_eq] at hp'
    rw [i.right_inv hy, w.place_map hp, min_eq_left hp'.1.2.le] at h1
    have h2 : w'.place (i.symm (w.map p)) = p.1 := by
      rcases min_choice (w'.place (i.symm (w.map p))) (r + 4) with h2 | h2
      · exact (h1.trans h2).symm
      · exact (hp'.1.2.ne (h1.trans h2)).elim
    have h3 : i.symm (w.map p) ∈ w'.map.target := w'.mem_target_iff.2 (h2 ▸ abs_lt.2 hp'.1)
    have h4 := w'.map.map_target h3
    have h5 := h.map_eq h4 ((w'.map.right_inv h3).symm ▸ i.map_target hy)
    rw [w'.map.right_inv h3, i.right_inv hy] at h5
    have h6 := w.map.injOn hp (w.source_eq ▸ w'.source_eq ▸ h4) h5
    exact (w'.map.right_inv h3).symm.trans (congrArg w'.map h6.symm)
  min_place {y} hy := by
    have h1 := h.min_place (i.map_target hy)
    rw [i.right_inv hy] at h1
    exact h1.symm
  disjoint_core := empty_disjoint _

/-- **Walls where the bundle is not changed.** -/
theorem Wall.exists_isReplica_refl [T2Space M] {T' : MetricFrame I M 4} {F' : QuaternionBundle T'}
    {D : Set M} {hD : IsOpen D}
    (hFD : F.toMetricBundle.IsIdentification F'.toMetricBundle (OpenPartialHomeomorph.ofSet D hD))
    (w : Wall F N r) (hw : w.core ⊆ D) : ∃ w' : Wall F' N r, w'.core = w.core ∧
      w'.place = w.place ∧ (∀ p, w'.map p = w.map p) ∧
      (∀ x, w'.metric.toFun x = w.metric.toFun x) ∧ w.IsReplica w' (.refl M) Dᶜ := by
  obtain ⟨w', h1, h2, h3, h4⟩ := w.exists_carry hFD hw w.continuous_place (fun _ _ => rfl)
    fun y hy => ⟨y, w.mem_target_iff.2 hy, rfl⟩
  have h5 : w'.core = w.core := h1.trans (image_id _)
  have h6 (x : M) : w'.metric.toFun x = w.metric.toFun x := by
    by_cases hx : x ∈ D
    · exact h4 x hx
    · rw [w.metric_eq_one fun h => hx (hw h), w'.metric_eq_one fun h => hx (hw (h5 ▸ h))]
  have h7 (p) : w'.map p = w.map p := by
    rw [h3]
    rfl
  exact ⟨w', h5, h2, h7, h6, ⟨fun _ => by rw [h5]; rfl, fun _ => h6 _, fun _ _ => (h7 _).symm,
    fun _ => by rw [h2]; rfl, disjoint_compl_left_iff_subset.2 hw⟩⟩

/-- **Walls off the compact set** on which a bundle is changed. -/
theorem QuaternionBundle.IsEquivalence.exists_wall [T2Space M] {T' : MetricFrame I M 4}
    {F' : QuaternionBundle T'} {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {D : Set M}
    (h : F'.IsEquivalence F (.refl M) V D) (w : Wall F N r) (hw : Disjoint D w.core) :
    ∃ w' : Wall F' N r, w'.core = w.core ∧ w'.place = w.place ∧ (∀ p, w'.map p = w.map p) ∧
      w'.IsReplica w (.refl M) D := by
  have hD : IsOpen Dᶜ := h.isCompact.isClosed.isOpen_compl
  obtain ⟨w', h1, h2, h3, h4, -⟩ := w.exists_isReplica_refl (h.isIdentification.symm.of_eqOnSource
    (i := .ofSet Dᶜ hD) ⟨by simp [hD.interior_eq], fun _ _ => rfl⟩)
      (disjoint_right.1 hw : w.core ⊆ Dᶜ)
  exact ⟨w', h1, h2, h3, ⟨fun _ => by rw [h1]; rfl, fun _ => (h4 _).symm, fun _ _ => h3 _,
    fun _ => by rw [h2]; rfl, h1 ▸ hw⟩⟩

/-- **Walls which are found in another orbifold** correspond, as they are given by
`exists_walls_of_isCovered`. -/
theorem Wall.isReplica_of_isCompact {j : OpenPartialHomeomorph M M'} {s C : Set M} {hs : IsOpen s}
    (hC : C ⊆ s) (hCj : C ⊆ j.source) (hw : w.core ⊆ C) (hw' : ∀ x, w.place x < r + 4 → x ∈ C)
    (h1 : w'.core = j '' w.core) (h2 : ∀ p ∈ w.map.source, w'.map p = j (w.map p))
    (h3 : ∀ x ∈ C, w'.place (j x) = min (w.place x) (r + 4) ∧
      w'.metric.toFun (j x) = w.metric.toFun x) (h4 : ∀ y ∉ j '' C, w'.place y = r + 4) :
    w.IsReplica w' (j.restrOpen s hs) ∅ :=
  isReplica_of_core_eq h1 (fun x hx => ⟨hCj (hw hx), hC (hw hx)⟩) h2 (fun x hx => by
    show min (w'.place (j x)) (r + 4) = _
    by_cases hxC : x ∈ C
    · rw [(h3 x hxC).1, min_assoc, min_self]
    · rw [h4 _ fun ⟨y, hy, h⟩ => hxC (j.injOn (hCj hy) hx.1 h ▸ hy), min_self,
        min_eq_right (not_lt.1 fun h => hxC (hw' x h))]) (fun x hx => (h3 x (hw hx)).2)
    (empty_disjoint _)

end Walls

namespace WallPart

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {M' : Type} [TopologicalSpace M'] [T2Space M'] [MeasurableSpace M']
  [BorelSpace M'] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M']
  {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4} {F' : QuaternionBundle T'} {r c : ℝ}
  {i : OpenPartialHomeomorph M' M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M'} {G : T'.Stretch}
  {κ : Type} [Finite κ] {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {w : ∀ k, Wall F (N k) r}
  {w' : ∀ k, Wall F' (N k) r} {X : WallPart w ε} {X' : WallPart w' ε}

/-- **Parts which are the same** correspond in the other direction as well. -/
theorem IsReplica.exists_symm (hX : X'.IsReplica X i K) (hF : F'.IsReplica F i U K G)
    (hr : 0 ≤ r) (hK : ∀ x ∈ K, x ∉ X'.part) : ∃ j : OpenPartialHomeomorph M M', ⇑j.symm = i ∧
      X.IsReplica X' j ∅ ∧ F.IsReplica F' j (fun _ => .refl ℝ ℍ[ℝ]) ∅ 1 := by
  obtain ⟨j, -, h, hj, -⟩ := X'.exists_isEquivalence X hF hX.isReplica hX.mem_source
    hX.mem_target hr
  let i₁ := i.restrOpen X'.part X'.part.2
  have hi (y : X.part) : (y : M) ∈ i₁.target := by
    rw [← h.apply_symm_apply y, hj]
    exact i₁.map_source ⟨hX.mem_source _, (j.symm y).2⟩
  have h1 : F'.toMetricBundle.IsIdentification F.toMetricBundle i₁ :=
    (hF.isIdentification.restrOpen X'.part.2).of_eqOnSource ⟨by
      ext x
      refine ⟨fun hx => ⟨⟨hx.1, ?_⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
      exact hF.isCompact.isClosed.isOpen_compl.interior_eq.superset fun hxK => hK x hxK hx.2,
        fun _ _ => rfl⟩
  have h2 (k : κ) : (w' k).IsReplica (w k) i₁ K :=
    have h2 := hX.isReplica k
    ⟨fun hx => h2.mem_core_iff hx.1, fun hx => h2.metric_eq hx.1, fun hp hx => h2.map_eq hp hx.1,
      fun hx => h2.min_place hx.1, h2.disjoint_core⟩
  exact ⟨i₁.symm, rfl, ⟨fun k => (h2 k).symm, hi, fun x => ⟨hX.mem_source x, x.2⟩⟩,
    QuaternionBundle.isReplica_of_isIdentification h1.symm⟩

/-- **Copies in the other direction.** -/
theorem IsReplica.exists_isCopy_symm (hX : X'.IsReplica X i K) (hF : F'.IsReplica F i U K G)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hN : ∀ k, (N k).IsMorse) (hr : 0 ≤ r)
    (hK : ∀ x ∈ K, x ∉ X'.part) (hc : 3 ≤ c) {V' : Family X'.bundle Unit}
    (hV : X'.IsComplete V' c) :
    ∃ V : Family X.bundle Unit, X.IsComplete V c ∧ IsCopy i V' V ∧
      ∀ {m}, V'.HasDimensionsAlong X'.ends ⊤ m → V.HasDimensionsAlong X.ends ⊤ m := by
  obtain ⟨j, hj, h1, h2⟩ := hX.exists_symm hF hr hK
  obtain ⟨V, h3, h4⟩ := h1.exists_isCopy h2 hM hN hr (fun _ h => h.elim) hc hV
  exact ⟨V, h3, hj ▸ h4.symm h1.mem_source,
    h4.hasDimensionsAlong h1 h2 hM hN hr (fun _ h => h.elim) hV h3⟩

/-- **Dimensions on parts which are the same.**  If they are known for all complete data on one of
them, then they are known on the other one. -/
theorem IsReplica.hasDimensionsAlong_of_forall (hX : X'.IsReplica X i K)
    (hF : F'.IsReplica F i U K G) (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (hM' : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M') (hN : ∀ k, (N k).IsMorse) (hr : 0 ≤ r)
    (hK : ∀ x ∈ K, x ∉ X'.part) (hc : 3 ≤ c) {m : ℤ}
    (h : ∀ V : Family X.bundle Unit, X.IsComplete V c → V.HasDimensionsAlong X.ends ⊤ m)
    (V' : Family X'.bundle Unit) (hV' : X'.IsComplete V' c) :
    V'.HasDimensionsAlong X'.ends ⊤ m := by
  obtain ⟨V, hV, hVV', -⟩ := hX.exists_isCopy_symm hF hM hN hr hK hc hV'
  exact hVV'.hasDimensionsAlong hX hF hM' hN hr hK hV hV' (h V hV)

end WallPart

end FurtherProofs.Orbifold
