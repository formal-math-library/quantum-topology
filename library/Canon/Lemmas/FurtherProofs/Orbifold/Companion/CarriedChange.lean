/-
Changes of bundles over orbifolds which are carried to other orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Reglued
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Glue
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationMap

/-!
# Changes of bundles which are carried along

A bundle of quaternion algebras over a part of an orbifold is also one over a part of another
orbifold.  If it is changed on a compact set in this part, then the same change is possible over the
other orbifold.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.exists_isIdentification_map`
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L]

section Local

variable {n : ℕ} {T : MetricFrame I M n} {S : MetricFrame I₁ L n} {F : QuaternionBundle T}
  {G : QuaternionBundle S} {j : OpenPartialHomeomorph M L}

omit [I₁.Boundaryless] in
/-- Maps of bundles may be given near each point, where only the values at this point and at the
regular points of a dense set matter. -/
theorem exists_isBundleMap_of_forall_dense {D : Set M} (hD : Dense (proj ⁻¹' D : Set (Cover I M)))
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (h : ∀ x ∈ j.source, ∃ i V B b, F.IsBundleMap G i V B b ∧ x ∈ i.source ∧ B x = 1 ∧ U x = V x ∧
      ∀ y ∈ i.source, y ∈ j.source ∧ j y = i y ∧
        (y ∈ D → (lift y : Cover I M) ∈ regular → U y = V y)) :
    ∃ b, F.IsBundleMap G j U (fun _ => 1) b := by
  have h1 (x) (hx : x ∈ j.source) : ∃ e W, (OrbifoldSpace.IsLift j x e ∧
      F.cover.IsCovered G.cover e W ∧ ∀ y ∈ e.source,
        proj y ∈ D ∩ {x | (lift x : Cover I M) ∈ regular} → W y = U (proj y)) ∧
      W (lift x) = U x ∧ T.cover.derivMatrix S.cover e (lift x) = 1 := by
    obtain ⟨i, V, B, b, h1, hxi, hB, hUV, h2⟩ := h x hx
    obtain ⟨e, W, C, c, he⟩ := h1.exists_lift hxi
    refine ⟨e, W, ⟨he.toIsLift.congr fun y hy => ⟨(h2 _ (he.proj_mem_source hy)).1,
      (h2 _ (he.proj_mem_source hy)).2.1⟩, he.isBundleMap.isCovered, fun y hy hyD => ?_⟩, ?_,
        he.derivMatrix_eq.trans hB⟩
    · rw [(he.apply_eq hy (.inr (lift_mem_regular_iff.1 hyD.2))).1,
        (h2 _ (he.proj_mem_source hy)).2.2 hyD.1 hyD.2]
    · rw [(he.apply_eq he.lift_mem_source (mem_insert _ _)).1, proj_lift, hUV]
  choose! e W h1 h2 h3 using h1
  have h4 : Dense (proj ⁻¹' (D ∩ {x | (lift x : Cover I M) ∈ regular}) : Set (Cover I M)) := by
    have h5 : (proj ⁻¹' {x | (lift x : Cover I M) ∈ regular} : Set (Cover I M)) = regular :=
      ext fun y => lift_mem_regular_iff
    rw [preimage_inter, h5]
    exact hD.inter_of_isOpen_right dense_regular isOpen_regular
  refine exists_isBundleMap_of_derivMatrix (MetricFrame.isPositive_of_det_pos fun x hx =>
    ⟨_, (h1 x hx).1, by simp [h3 x hx]⟩) hmul fun x hx => ⟨_, W x, ?_, h3 x hx⟩
  have h5 := MetricBundle.isCoveredLift_of_dense (F := G.toMetricBundle) (F' := F.toMetricBundle)
    h4 h1 hx
  exact ⟨h5.toIsLift, h5.isCovered, fun hy hy' => (h5.apply_eq hy hy').trans
    (h2 _ (h5.proj_mem_source hy))⟩

omit [I₁.Boundaryless] in
/-- Maps of bundles may be given near each point, where only the values at this point and at the
regular points matter. -/
theorem exists_isBundleMap_of_forall_regular {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (h : ∀ x ∈ j.source, ∃ i V B b, F.IsBundleMap G i V B b ∧ x ∈ i.source ∧ B x = 1 ∧ U x = V x ∧
      ∀ y ∈ i.source, y ∈ j.source ∧ j y = i y ∧
        ((lift y : Cover I M) ∈ regular → U y = V y)) :
    ∃ b, F.IsBundleMap G j U (fun _ => 1) b :=
  exists_isBundleMap_of_forall_dense (D := univ) (by simp) hmul (by simpa using h)

omit [I₁.Boundaryless] in
/-- Maps of bundles may be given near each point. -/
theorem exists_isBundleMap_of_forall {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (h : ∀ x ∈ j.source, ∃ i V B b, F.IsBundleMap G i V B b ∧ x ∈ i.source ∧ B x = 1 ∧
      ∀ y ∈ i.source, y ∈ j.source ∧ j y = i y ∧ U y = V y) :
    ∃ b, F.IsBundleMap G j U (fun _ => 1) b :=
  exists_isBundleMap_of_forall_regular hmul fun x hx => by
    obtain ⟨i, V, B, b, h1, hxi, hB, h2⟩ := h x hx
    exact ⟨i, V, B, b, h1, hxi, hB, (h2 x hxi).2.2, fun y hy =>
      ⟨(h2 y hy).1, (h2 y hy).2.1, fun _ => (h2 y hy).2.2⟩⟩

end Local

variable [T2Space L] {T T' : MetricFrame I M 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {S : MetricFrame I₁ L 4} {G : QuaternionBundle S} {j : OpenPartialHomeomorph M L} {D : Set M}

/-- **Changes of a bundle on a compact set** are carried along identifications. -/
theorem IsRelative.exists_isIdentification_map (h : F'.IsRelative F Dᶜ) (hD : IsCompact D)
    (hDj : D ⊆ j.source) (hj : F.toMetricBundle.IsIdentification G.toMetricBundle j) :
    ∃ (S' : MetricFrame I₁ L 4) (G' : QuaternionBundle S'), G'.IsRelative G (j '' D)ᶜ ∧
      F'.toMetricBundle.IsIdentification G'.toMetricBundle j ∧
      ∀ Q ⊆ j.source, ∀ B ⊆ D, F'.IsReglued F Q B → G'.IsReglued G (j '' Q) (j '' B) := by
  obtain ⟨K, hK, hKc, hKD, hF⟩ := h.exists_isIdentification
  replace hKD : K ⊆ D := disjoint_compl_right_iff_subset.1 hKD
  have hKj := hKD.trans hDj
  have hO : IsOpen (j '' K)ᶜ :=
    (hKc.image_of_continuousOn (j.continuousOn.mono hKj)).isClosed.isOpen_compl
  have hcov : (j '' K)ᶜ ∪ j.target = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ j '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      exact .inr (j.map_source (hKj hx))
    · exact .inl hy
  have hT : T'.IsIdentification S j := by
    simpa only [OpenPartialHomeomorph.refl_trans] using
      h.isIdentification_frame.trans hj.toIsIdentification
  have hFG : F'.toMetricBundle.IsIdentification G.toMetricBundle
      (j.trans (.ofSet (j '' K)ᶜ hO)) := by
    refine (hF.trans hj).of_eqOnSource ⟨?_, fun _ _ => rfl⟩
    ext x
    refine ⟨fun hx => ⟨fun h => hx.2 (mem_image_of_mem j h), hx.1⟩, fun hx => ⟨hx.2, ?_⟩⟩
    rintro ⟨z, hz, hzx⟩
    exact hx.1 (j.injOn (hKj hz) hx.2 hzx ▸ hz)
  -- the bundle
  obtain ⟨S₁, G₁, -, hG, hG'⟩ := G.exists_glued F' hO hT.isPositive hcov
    ⟨hFG.toIsIdentification.isPositive, hFG.isCovered⟩
  obtain ⟨S', G', -, h1, h2⟩ := exists_isIdentification_pair hG'.isPositive hG'.isCovered
    hG.isPositive hG.isCovered (union_comm _ _ ▸ hcov) hFG
  have h3 : G'.toMetricBundle.IsIdentification G.toMetricBundle (.ofSet (j '' K)ᶜ hO) := h2.symm
  have hS : S'.IsIdentification S (.refl L) := fun y _ => by
    by_cases hy : y ∈ j '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨e, he⟩ := h1.symm.toIsIdentification.trans hT (j x)
        ⟨j.map_source (hKj hx), j.map_target (j.map_source (hKj hx))⟩
      exact ⟨e, he.toIsLift.congr fun z hz =>
        ⟨mem_univ _, (j.right_inv (he.proj_mem_source hz).1).symm⟩, he.mfderiv_frame⟩
    · obtain ⟨e, he⟩ := h3.toIsIdentification y hy
      exact ⟨e, he.toIsLift.congr fun z hz => ⟨mem_univ _, rfl⟩, he.mfderiv_frame⟩
  -- maps of bundles
  have ha := isBundleMap_of_isIdentification h1.symm
  have hc := isBundleMap_of_isIdentification hj
  have hd := isBundleMap_of_isIdentification h3
  have hloc {P : Set M} {hP : IsOpen P} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}
      (hU : F'.IsBundleMap F (.ofSet P hP) U (fun _ => 1) b) {O : Set L}
      (hPO : ∀ y ∈ j.target, j.symm y ∈ P → y ∈ O) {y : L} (hy : y ∈ j.target)
      (hyP : j.symm y ∈ P) : ∃ i V B b, G'.IsBundleMap G i V B b ∧ y ∈ i.source ∧ B y = 1 ∧
        ∀ z ∈ i.source, z ∈ O ∧ z = i z ∧ U (j.symm z) = V z :=
    ⟨_, _, _, _, (ha.trans hU).trans hc, ⟨⟨hy, hyP⟩, j.map_target hy⟩, by simp,
      fun z hz => ⟨hPO z hz.1.1 hz.1.2, (j.right_inv hz.1.1).symm, rfl⟩⟩
  refine ⟨S', G', ⟨hS, ⟨j '' K, isOpen_compl_iff.1 hO, hKc.image_of_continuousOn
    (j.continuousOn.mono hKj), disjoint_compl_right_iff_subset.2 (image_mono hKD), h3⟩,
      fun y => ?_⟩, h1, fun Q hQ B hB ⟨P, w, U, b, b', hP, hw, hg⟩ => ?_⟩
  · by_cases hy : y ∈ j '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨P, hP, U, b, hxP, hU⟩ := h.exists_isBundleMap x
      have hO' : IsOpen (j.target ∩ j.symm ⁻¹' P) := (j.symm.trans (.ofSet P hP)).open_source
      obtain ⟨b', hb'⟩ := exists_isBundleMap_of_forall (j := .ofSet _ hO')
        (fun y => hU.map_mul (j.symm y)) fun y hy =>
          hloc hU (O := j.target ∩ j.symm ⁻¹' P) (fun _ h h' => ⟨h, h'⟩) hy.1 hy.2
      refine ⟨_, hO', _, b', ⟨j.map_source (hKj hx), ?_⟩, hb'⟩
      rwa [mem_preimage, j.left_inv (hKj hx)]
    · exact ⟨_, hO, _, _, hy, hd⟩
  · have hPD : Pᶜ ⊆ j.source := (hP.trans hB).trans hDj
    have hPo : IsOpen (j '' Pᶜ)ᶜ := ((hD.of_isClosed_subset hg.isOpen.isClosed_compl
      (hP.trans hB)).image_of_continuousOn (j.continuousOn.mono hPD)).isClosed.isOpen_compl
    have hmem {y : L} (hy : y ∈ j.target) : y ∈ (j '' Pᶜ)ᶜ ↔ j.symm y ∈ P := by
      refine ⟨fun h1 => by_contra fun h2 => h1 ⟨_, h2, j.right_inv hy⟩, ?_⟩
      rintro h1 ⟨x, hx, rfl⟩
      exact hx (j.left_inv (hPD hx) ▸ h1)
    have hQo : IsOpen (j '' Q) := j.isOpen_image_of_subset_source hg.isOpen' hQ
    obtain ⟨b₁, hb₁⟩ := exists_isBundleMap_of_forall (F := G') (G := G) (j := .ofSet _ hPo)
      (U := fun _ => .refl ℝ ℍ[ℝ]) (fun _ _ _ => rfl) fun y hy => by
        by_cases hyj : y ∈ j.target
        · exact hloc hg.isBundleMap (fun z hz => (hmem hz).2) hyj ((hmem hyj).1 hy)
        · exact ⟨_, _, _, _, hd.restrOpen hPo, ⟨fun ⟨x, hx, hxy⟩ => hyj (hxy ▸
            j.map_source (hKj hx)), hy⟩, rfl, fun z hz => ⟨hz.2, rfl, rfl⟩⟩
    obtain ⟨b₂, hb₂⟩ := exists_isBundleMap_of_forall (F := G') (G := G) (j := .ofSet _ hQo)
      (fun y => hg.isBundleMap'.map_mul (j.symm y)) fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        exact hloc hg.isBundleMap' (O := j '' Q) (fun z hz hzQ => ⟨_, hzQ, j.right_inv hz⟩)
          (j.map_source (hQ hx)) (by rwa [j.left_inv (hQ hx)])
    refine ⟨_, w ∘ j.symm, _, b₁, b₂, (compl_compl _).trans_subset (image_mono hP), ?_, hPo, hQo,
      ?_, hb₁, hb₂, ?_⟩
    · rintro _ ⟨hy, x, hx, rfl⟩
      have hxP := (hmem (j.map_source (hQ hx))).1 hy
      rw [j.left_inv (hQ hx)] at hxP
      obtain ⟨h4, h5⟩ := hw x ⟨hxP, hx⟩
      refine ⟨(hj.isSmoothAt_comp_iff (hQ hx)).1 (h4.congr_of_eventuallyEq ?_), ?_⟩
      · filter_upwards [j.open_source.mem_nhds (hQ hx)] with z hz
        exact congrArg w (j.left_inv hz)
      · rwa [Function.comp_apply, j.left_inv (hQ hx)]
    · refine eq_univ_of_forall fun y => or_iff_not_imp_left.2 fun hy => ?_
      obtain ⟨x, hx, rfl⟩ := not_not.1 hy
      exact ⟨x, (hg.union_eq.ge (mem_univ x)).resolve_left hx, rfl⟩
    · rintro _ q hy ⟨x, hx, rfl⟩
      have hxP := (hmem (j.map_source (hQ hx))).1 hy
      rw [Function.comp_apply, j.left_inv (hQ hx)]
      rw [j.left_inv (hQ hx)] at hxP
      exact hg.apply_eq q hxP hx

end FurtherProofs.Orbifold.QuaternionBundle
