/-
Changes of bundles which are carried along equivalences.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames

/-!
# Related bundles on equivalent orbifolds

Let two bundles over orbifolds be equivalent.  If the first one is changed off a closed set, then
the same change is possible for the second one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_isRelative`: the changed bundles
  are equivalent.
-/

open scoped Manifold Quaternion
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {M₁ : Type*}
  [TopologicalSpace M₁] [OrbifoldSpace I' M₁] [T2Space M₁] {T : MetricFrame I M n}
  {F : QuaternionBundle T} {T₁ T₁' : MetricFrame I' M₁ n} {F₁ : QuaternionBundle T₁}
  {F₁' : QuaternionBundle T₁'} {j : OpenPartialHomeomorph M₁ M} {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {K : Set M₁} {C : Set M}

/-- **Changes of a bundle off a closed set** are carried along equivalences. -/
theorem QuaternionBundle.IsEquivalence.exists_isRelative (e : F₁.IsEquivalence F j U K)
    (hC : IsClosed C) (h : F₁'.IsRelative F₁ (j ⁻¹' C)) :
    ∃ (T' : MetricFrame I M n) (F' : QuaternionBundle T') (U' : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (K' : Set M₁), F'.IsRelative F C ∧ F₁'.IsEquivalence F' j U' K' ∧
        ∀ x ∈ K', x ∈ K ∨ j x ∉ C := by
  classical
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  obtain ⟨K₁, hK₁, hKc, hKC, hF₁⟩ := h.exists_isIdentification
  have hjp : T₁'.IsPositive T j := by
    have h1 := h.isIdentification_frame.isPositive.trans e.isPositive
    rwa [OpenPartialHomeomorph.refl_trans] at h1
  -- the bundle is carried to the other orbifold
  obtain ⟨T₂, F₂, hT₂, hF₂⟩ := F₁'.exists_carried hjp e.target_eq
  have hK : IsCompact (j '' K₁) := hKc.image e.continuous
  have hO : IsOpen (j '' K₁)ᶜ := hK.isClosed.isOpen_compl
  obtain ⟨L, hL, hKL, hLC⟩ := exists_compact_between hK hC.isOpen_compl (by
    rintro _ ⟨x, hx, rfl⟩ hxC
    exact disjoint_left.1 hKC hx hxC)
  have hV : F.toMetricBundle.IsCovered F₂.toMetricBundle (.ofSet _ hO)
      fun y => (U (j.symm y)).symm := by
    have h1 := (e.isCovered.symm.trans hF₁.symm.isCovered).trans hF₂.isCovered
    refine .of_forall fun y hy => ⟨_, .of_forall fun _ => rfl, _, ?_, .of_forall fun z => ?_, h1⟩
    · refine ⟨⟨e.mem_target y, fun hy' => hy ⟨_, hy', e.apply_symm_apply y⟩⟩, e.mem_source _⟩
    · exact e.apply_symm_apply z
  -- off a compact set it becomes the given one
  obtain ⟨T', F', R, D, hD, hT', hR, hF', hRV, hLD, hDO, hFD⟩ := hT₂.exists_isIdentification
    (F := F) hO (fun y p q => (U (j.symm y)).injective (by simp [e.map_mul])) hV
      isOpen_interior.isClosed_compl (compl_subset_compl.2 hKL)
  have hDL : Dᶜ ⊆ L := (compl_subset_comm.1 hLD).trans interior_subset
  have hDc : IsCompact Dᶜ := hL.of_isClosed_subset hD.isClosed_compl hDL
  have hj : IsCompact (j ⁻¹' Dᶜ) := e.homeomorph.isCompact_preimage.2 hDc
  have hK' : IsClosed (K ∪ j ⁻¹' Dᶜ) := (e.isCompact.union hj).isClosed
  have hK₀ : interior Kᶜ = Kᶜ := e.isCompact.isClosed.isOpen_compl.interior_eq
  have hF₁F' : F₁'.toMetricBundle.IsCovered F'.toMetricBundle j fun x => R (j x) := by
    simpa only [OpenPartialHomeomorph.trans_refl, LinearIsometryEquiv.refl_trans] using
      hF₂.isCovered.trans hF'
  have hF₁F : F₁'.toMetricBundle.IsIdentification F'.toMetricBundle
      (j.restr (K ∪ j ⁻¹' Dᶜ)ᶜ) := by
    refine (hF₁.trans (e.isIdentification.trans hFD)).of_eqOnSource ⟨?_, fun _ _ => rfl⟩
    ext x
    rw [j.restr_source, hK'.isOpen_compl.interior_eq]
    refine ⟨fun hx => ⟨fun h => hDO (not_not.1 fun h' => hx.2 (.inr h')) ⟨x, h, rfl⟩, ?_,
      not_not.1 fun h' => hx.2 (.inr h')⟩, fun hx => ⟨hx.2.1.1, fun h => h.elim (fun h' => ?_)
        fun h' => h' hx.2.2⟩⟩
    · exact ⟨hx.1, hK₀.symm ▸ fun h => hx.2 (.inl h)⟩
    · exact (hK₀ ▸ hx.2.1.2) h'
  have hDC {y : M} (hy : y ∈ C) : y ∈ D := by_contra fun h => hLC (hDL h) hy
  refine ⟨T', F', (K ∪ j ⁻¹' Dᶜ).piecewise (fun x => R (j x)) fun _ => .refl ℝ ℍ[ℝ],
    K ∪ j ⁻¹' Dᶜ, ⟨hT', ⟨Dᶜ, hD.isClosed_compl, hDc, disjoint_compl_left_iff_subset.2 fun y => hDC,
      hFD.symm.of_eqOnSource ⟨compl_compl D, fun _ _ => rfl⟩⟩, fun x => ?_⟩,
      ⟨e.source_eq, e.target_eq, ?_, ?_, fun x p q => ?_, e.isCompact.union hj, hF₁F,
        fun hx => piecewise_eq_of_notMem _ _ _ hx⟩, fun x hx => hx.imp_right fun h h' => h (hDC h')⟩
  · obtain ⟨O, hO, V, b, hxO, hb⟩ := h.exists_isBundleMap (j.symm x)
    have hO' : IsOpen (j.symm ⁻¹' O) := hO.preimage e.homeomorph.symm.continuous
    have h1 := (hF'.symm.trans hF₂.isCovered.symm).trans (hb.isCovered.trans e.isCovered)
    have hRs (y : M) (p q : ℍ[ℝ]) : (R y).symm (p * q) = (R y).symm p * (R y).symm q :=
      (R y).injective (by simp [hR])
    have h2 : F'.toMetricBundle.IsCovered F.toMetricBundle (.ofSet _ hO') fun y =>
        (R y).symm.trans ((V (j.symm y)).trans (U (j.symm y))) :=
      .of_forall fun y hy => ⟨_, .of_forall fun _ => ?_, _, ?_, .of_forall fun z => ?_, h1⟩
    · obtain ⟨V', b', hb', -⟩ := ((hT'.restrOpen hO').of_eqOnSource (i := .ofSet _ hO')
        ⟨(univ_inter _).symm, fun _ _ => rfl⟩).exists_isBundleMap (F := F) (F' := F')
          (fun y p q => by simp [hRs, hb.map_mul, e.map_mul]) h2
      exact ⟨_, hO', V', b', hxO, hb'⟩
    · rfl
    · exact ⟨⟨mem_univ _, e.mem_target y⟩, hy, e.mem_source _⟩
    · exact e.apply_symm_apply z
  · have h1 := hjp.trans hT'.isPositive.symm
    rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h1
  · intro x hx
    by_cases hx' : x ∈ K ∪ j ⁻¹' Dᶜ
    · obtain ⟨d, W, hd⟩ := hF₁F' x hx
      refine ⟨d, W, hd.toIsLift, hd.isCovered, fun {y} hy hy' => (hd.apply_eq hy hy').trans ?_⟩
      by_cases hyK : proj y ∈ K ∪ j ⁻¹' Dᶜ
      · rw [piecewise_eq_of_mem _ _ _ hyK]
      · rw [piecewise_eq_of_notMem _ _ _ hyK]
        obtain rfl | hr := hy'
        · exact absurd hx' (by rwa [proj_lift] at hyK)
        · have h1 : j (proj y) ∈ D := not_not.1 fun h => hyK (.inr h)
          have h2 : lift (j (proj y)) ∈ (regular : Set (Cover I M)) := by
            rw [← hd.proj_apply hy, lift_mem_regular_iff]
            exact (hd.mem_regular_iff hy).2 hr
          rw [hRV _ (hDO h1) h2, e.symm_apply_apply, e.lift_eq fun h => hyK (.inl h)]
          rfl
    · obtain ⟨d, W, hd⟩ := hF₁F.isCovered x ⟨hx, by rwa [hK'.isOpen_compl.interior_eq]⟩
      refine ⟨d, W, hd.congr fun y hy => ?_⟩
      have h1 := hd.proj_mem_source hy
      rw [j.restr_source, hK'.isOpen_compl.interior_eq] at h1
      exact ⟨h1.1, rfl, piecewise_eq_of_notMem _ _ _ h1.2⟩
  · by_cases hx : x ∈ K ∪ j ⁻¹' Dᶜ
    · rw [piecewise_eq_of_mem _ _ _ hx, hR]
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      rfl

end FurtherProofs.Orbifold
