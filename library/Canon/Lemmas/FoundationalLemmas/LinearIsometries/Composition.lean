import Canon.Lemmas.FoundationalLemmas.LinearIsometries.Free

/-!
# Composition of compact families of isometries on Thom spaces

Composition of linear isometries is continuous on products of compact sets, and the Thom spaces
of two compact families map to that of the composed family by a proper map
`((k, w'), (h, w)) ↦ (k ∘ h, k w + w')`. So a twisted map stays continuous along composition.
-/

universe u

open CategoryTheory OnePoint Topology Filter

noncomputable section

namespace FoundationalLemmas.LinearIsometries

open SphereLSpectrum (allLevels)

open CoordinateFree FoundationalLemmas.SpectrumGenerators
open IndexingSet (mapIsometry)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Composition is continuous on the product of a compact set of isometries with any other. -/
theorem continuousOn_compose {K H : Set (Isometries U)} (hH : IsCompact H) :
    Continuous fun p : K × H =>
        (⟨p.1.1.toLinearIsometry.comp p.2.1.toLinearIsometry⟩ : Isometries U) := by
  refine continuous_induced_rng.2
      ((@ContinuousMap.continuous_compactOpen _ U U _ (colimitTopology U)
    (colimitTopology U) _).2 fun C hC O hO => ?_)
  let S : Submodule ℝ U := Submodule.span ℝ C
  have hS : FiniteDimensional ℝ S := finiteDimensional_span_of_isCompact hC
  have hH' : CompactSpace H := isCompact_iff_compactSpace.1 hH
  let ξ : C(H, (Isometries U)) := ⟨Subtype.val, continuous_subtype_val⟩
  let W₀ : Submodule ℝ U := ⨆ h : H, S.map h.1.toLinearIsometry.toLinearMap
  have hW₀ : FiniteDimensional ℝ W₀ := finiteDimensional_iSup_map ξ S
  have hmid : Continuous fun r : (K × H) × S =>
      (⟨r.1.2.1 (r.2 : U), le_iSup (fun h : H => S.map h.1.toLinearIsometry.toLinearMap) r.1.2
        (Submodule.mem_map_of_mem r.2.2)⟩ : W₀) :=
    ((continuous_linearIsometrySpace_apply_norm S).comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)).subtype_mk _
  have hpair : Continuous fun r : (K × H) × S => (r.1.1.1, (⟨r.1.2.1 (r.2 : U), le_iSup
      (fun h : H => S.map h.1.toLinearIsometry.toLinearMap) r.1.2
        (Submodule.mem_map_of_mem r.2.2)⟩ : W₀)) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk hmid
  have hopen : IsOpen ((fun r : (K × H) × S => r.1.1.1 (r.1.2.1 (r.2 : U))) ⁻¹' O) :=
    ((@continuous_def _ _ _ (colimitTopology U) _).1
      (continuous_linearIsometrySpace_apply (U' := U) W₀) O hO).preimage hpair
  have hCn : IsCompact C := by
    have := @IsCompact.image U U (colimitTopology U) _ C id hC continuous_id_colimitTopology
    rwa [Set.image_id] at this
  have hC' : IsCompact ((Subtype.val : S → U) ⁻¹' C) :=
    S.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage hCn
  refine isOpen_iff_mem_nhds.2 fun p hp => Filter.mem_of_superset
    (hC'.eventually_forall_of_forall_eventually (x₀ := p) (P := fun q r => q.1.1 (q.2.1 r.1) ∈ O)
      fun r hr => hopen.mem_nhds (x := (p, r)) (hp hr)) ?_
  intro q hq x hx
  exact hq ⟨x, Submodule.subset_span hx⟩ hx

/-- A twisted map is jointly continuous along the composition of two compact families. -/
theorem continuous_compositeThom {X Y : Prespectrum.{u, u} (allLevels U)}
    (f : TwistedHom (ContinuousMap.id (Isometries U)) X Y) {K H : Set (Isometries U)}
        (hK : IsCompact K) (hH : IsCompact H)
    (V W W' : allLevels U) (hW : ∀ h ∈ H, (mapIsometry h.toLinearIsometry V).1 ≤ W.1)
    (hW' : ∀ k ∈ K, (mapIsometry k.toLinearIsometry W).1 ≤ W'.1) :
    Continuous fun q : (OnePoint {p : (Isometries U) × W'.1 //
          p.1 ∈ K ∧ (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry W).1ᗮ} ×
        OnePoint {p : (Isometries U) × W.1 //
          p.1 ∈ H ∧ (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V).1ᗮ}) × X.space V =>
      q.1.1.elim (Y.base W') fun a => q.1.2.elim (Y.base W') fun b =>
        Y.structureMap
          (mapIsometry (a.1.1.toLinearIsometry.comp b.1.1.toLinearIsometry) V) W'
          (((le_of_eq (congrArg Subtype.val (mapIsometry_comp _ _ V))).trans
            (Submodule.map_mono (hW _ b.2.1))).trans (hW' _ a.2.1))
          ((f.hom ⟨a.1.1.toLinearIsometry.comp b.1.1.toLinearIsometry⟩).map V q.2,
            OnePoint.some ⟨a.1.1 (b.1.2 : U) + (a.1.2 : U),
              add_mem (hW' _ a.2.1 (Submodule.mem_map_of_mem b.1.2.2)) a.1.2.2, by
                rw [mapIsometry_comp]
                refine add_mem ((Submodule.mem_orthogonal _ _).2 ?_) (Submodule.orthogonal_le
                  (Submodule.map_mono (hW _ b.2.1)) a.2.2)
                rintro _ ⟨v, hv, rfl⟩
                exact (a.1.1.toLinearIsometry.inner_map_map v _).trans
                  ((Submodule.mem_orthogonal _ _).1 b.2.2 v hv)⟩) := by
  have : T2Space (Isometries U) := t2Space_linearIsometrySpace
  have : FiniteDimensional ℝ W.1 := W.2
  have : FiniteDimensional ℝ W'.1 := W'.2
  have hK' : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hH' : CompactSpace H := isCompact_iff_compactSpace.1 hH
  let c : K × H → (Isometries U) := fun p => ⟨p.1.1.toLinearIsometry.comp p.2.1.toLinearIsometry⟩
  let C : Set (Isometries U) := Set.range c
  have hC : IsCompact C := isCompact_range (continuousOn_compose hH)
  have hCW : ∀ t ∈ C, (mapIsometry t.toLinearIsometry V).1 ≤ W'.1 := by
    rintro _ ⟨⟨k, h⟩, rfl⟩
    rw [mapIsometry_comp]
    exact (Submodule.map_mono (hW _ h.2)).trans (hW' _ k.2)
  let P :=
      {p : (Isometries U) × W'.1 // p.1 ∈ K ∧ (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry W).1ᗮ}
  let R :=
      {p : (Isometries U) × W.1 // p.1 ∈ H ∧ (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V).1ᗮ}
  let F : P × R → {p : (Isometries U) × W'.1 //
      p.1 ∈ C ∧ (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V).1ᗮ} := fun q =>
    ⟨(c (⟨q.1.1.1, q.1.2.1⟩, ⟨q.2.1.1, q.2.2.1⟩),
      ⟨q.1.1.1 (q.2.1.2 : U) + (q.1.1.2 : U),
        add_mem (hW' _ q.1.2.1 (Submodule.mem_map_of_mem q.2.1.2.2)) q.1.1.2.2⟩), ⟨_, rfl⟩, by
      rw [mapIsometry_comp]
      refine add_mem ((Submodule.mem_orthogonal _ _).2 ?_) (Submodule.orthogonal_le
        (Submodule.map_mono (hW _ q.2.2.1)) q.1.2.2)
      rintro _ ⟨v, hv, rfl⟩
      exact (q.1.1.1.toLinearIsometry.inner_map_map v _).trans
        ((Submodule.mem_orthogonal _ _).1 q.2.2.2 v hv)⟩
  have hkw : Continuous fun q : P × R => q.1.1.1 (q.2.1.2 : U) :=
    (continuous_linearIsometrySpace_apply_norm (U' := U) W.1).comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  have hF : Continuous F := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuousOn_compose hH).comp
        (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
          fun q : P × R => q.1.2.1).prodMk
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
            fun q : P × R => q.2.2.1))
    · exact (hkw.add (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).subtype_mk _
  have hproper : Tendsto F (coclosedCompact _) (coclosedCompact _) := by
    refine hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact |>.2 ?_
    rintro S ⟨hS, hSc⟩
    refine ⟨F ⁻¹' S, ⟨hS.preimage hF, ?_⟩, fun p hp => hp⟩
    obtain ⟨r, hr⟩ := ((hSc.image (continuous_snd.comp continuous_subtype_val)).isBounded
      ).subset_closedBall (0 : W'.1)
    let DP : Set W'.1 := Metric.closedBall 0 r
    let DR : Set W.1 := Metric.closedBall 0 r
    have hcP : IsCompact (Subtype.val ⁻¹' {p : (Isometries U) × W'.1 | (p.1 ∈ K ∧ p.2 ∈ DP) ∧
        (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry W).1ᗮ} : Set P) :=
      IsInducing.subtypeVal.isCompact_preimage'
        (isCompact_thom_inter hK W W' (isCompact_closedBall 0 r))
        fun p hp => ⟨⟨p, hp.1.1, hp.2⟩, rfl⟩
    have hcR : IsCompact (Subtype.val ⁻¹' {p : (Isometries U) × W.1 | (p.1 ∈ H ∧ p.2 ∈ DR) ∧
        (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V).1ᗮ} : Set R) :=
      IsInducing.subtypeVal.isCompact_preimage'
        (isCompact_thom_inter hH V W (isCompact_closedBall 0 r))
        fun p hp => ⟨⟨p, hp.1.1, hp.2⟩, rfl⟩
    refine (hcP.prod hcR).of_isClosed_subset (hS.preimage hF) fun q hq => ?_
    have hq' := hr ⟨F q, hq, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hq'
    have horth : inner ℝ (q.1.1.1 (q.2.1.2 : U)) (q.1.1.2 : U) = 0 :=
      (Submodule.mem_orthogonal _ _).1 q.1.2.2 _ (Submodule.mem_map_of_mem q.2.1.2.2)
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    have hsum : ‖q.1.1.1 (q.2.1.2 : U) + (q.1.1.2 : U)‖ ≤ r := hq'
    have hn : ‖q.1.1.1 (q.2.1.2 : U)‖ = ‖(q.2.1.2 : U)‖ :=
      q.1.1.1.toLinearIsometry.norm_map _
    refine ⟨⟨⟨q.1.2.1, ?_⟩, q.1.2.2⟩, ⟨q.2.2.1, ?_⟩, q.2.2.2⟩
    · rw [Metric.mem_closedBall, dist_zero_right, Submodule.coe_norm]
      nlinarith [norm_nonneg (q.1.1.1 (q.2.1.2 : U)), norm_nonneg (q.1.1.2 : U),
        norm_nonneg (q.1.1.1 (q.2.1.2 : U) + (q.1.1.2 : U))]
    · rw [Metric.mem_closedBall, dist_zero_right, Submodule.coe_norm, ← hn]
      nlinarith [norm_nonneg (q.1.1.1 (q.2.1.2 : U)), norm_nonneg (q.1.1.2 : U),
        norm_nonneg (q.1.1.1 (q.2.1.2 : U) + (q.1.1.2 : U))]
  refine (continuous_congr fun q => ?_).1 ((f.continuous_thom C hC V W' hCW).comp
    ((((OnePoint.continuous_map hF hproper).comp continuous_onePointSmash).comp
      continuous_fst).prodMk continuous_snd))
  obtain ⟨⟨a, b⟩, x⟩ := q
  induction a using OnePoint.rec with
  | infty => rfl
  | coe a =>
    induction b using OnePoint.rec with
    | infty => rfl
    | coe b => rfl

end FoundationalLemmas.LinearIsometries
