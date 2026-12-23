/-
The surface less a point retracts onto the graph with an edge round this point.
-/
import Canon.Lemmas.Manifold.SuperlevelPush
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchGraph
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.SubGraph
import Canon.Lemmas.Skein.StripGraph.RestrictOpens
import Canon.Lemmas.Topology.ChartSupportedHomeomorph

/-!
# The retraction onto the graph with an edge round a new hole

If the surface retracts by deformation onto a banded graph with a single univalent vertex, the
surface less a point outside the rim retracts onto the graph with a loop round this point.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsArchSite.isDeformationRetract_archGraph`.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Topology

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : Skein.StripGraph F nV nE} {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F}
  [T2Space F]

/-- A homeomorphism of the surface which carries the part `ρ ≥ 0` with the body of the new strip and
disc to the part `ρ ≥ 0`. -/
theorem exists_homeomorph_archBody (hX : IsRimChart ρ X) :
    ∃ φ : F ≃ₜ F, 0 < ρ (φ (X (3, 0))) ∧ ∀ x, 0 ≤ ρ (φ x) ↔ 0 ≤ ρ x ∨ x ∈ X '' archBody := by
  let ψ := hX.isOpenEmbedding.toOpenPartialHomeomorph X
  obtain ⟨φ, -, hφ, hφ'⟩ := ψ.symm.exists_homeomorph_homotopic_id
    (C := Icc (3 / 2) (9 / 2) ×ˢ Icc (-13) 10) (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (by simp [ψ]) (rimPush continuous_archBase)
    fun p hp => rimPush_eq _ (by
      have h1 := archBase_mem p.1
      by_contra h
      push Not at h
      have h2 := abs_le.1 (abs_le_of_archBase_le h.1.le)
      exact hp ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩,
        ⟨by linarith [h.2.2, mem_Ici.1 h1], by linarith [h.2.1, mem_Ici.1 h1]⟩⟩)
  have hψ : ∀ p, ψ.symm (X p) = p := fun p => ψ.left_inv (mem_univ p)
  have hsrc : ∀ p, X p ∈ ψ.symm.source := fun p => ψ.map_source (mem_univ p)
  have hφX : ∀ p, φ (X p) = X (rimPush continuous_archBase p) := fun p => by
    obtain ⟨h1, h2⟩ := hφ _ (hsrc p)
    rw [hψ] at h2
    rw [← h2]
    exact (ψ.right_inv h1).symm
  refine ⟨φ, ?_, fun x => ?_⟩
  · rw [hφX]
    refine (hX.eq_zero _).symm.trans_lt (hX.strictMono _ (four_lt_rimPush continuous_archBase ?_))
    have h1 : √(121 / 64 - ((3 : ℝ) - 3) ^ 2) = 11 / 8 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    simp only [archBase, h1]
    norm_num
  · by_cases hx : x ∈ ψ.symm.source
    · obtain ⟨p, rfl⟩ : x ∈ range X := ⟨_, ψ.right_inv hx⟩
      rw [hφX, show ρ (X (rimPush continuous_archBase p)) = ρ (X ((rimPush continuous_archBase p).1,
        (rimPush continuous_archBase p).2)) from rfl, hX.nonneg_iff, four_le_rimPush_iff,
        show ρ (X p) = ρ (X (p.1, p.2)) from rfl, hX.nonneg_iff, hX.injective.mem_set_image]
      refine ⟨fun h => ?_, fun h => h.imp_right And.left⟩
      rcases le_total 4 p.2 with h' | h'
      · exact Or.inl h'
      · exact h.imp_right fun h => ⟨h, h'⟩
    · rw [hφ' x hx]
      refine ⟨Or.inl, fun h => h.resolve_right ?_⟩
      rintro ⟨p, -, rfl⟩
      exact hx (hsrc p)

variable [IsManifold (𝓡 2) ∞ F]

/-- The surface less the new hole retracts onto the part `ρ ≥ 0` with the body of the new strip and
disc. -/
theorem isDeformationRetract_archBody (hX : IsRimChart ρ X) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hc : ∀ c, IsCompact {x | c ≤ ρ x}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    IsDeformationRetract {x : punctured (X (3, 0)) | 0 ≤ ρ x ∨ (x : F) ∈ X '' archBody} := by
  obtain ⟨φ, hφ, hφρ⟩ := exists_homeomorph_archBody hX
  obtain ⟨f, hf0, hf1, hfix, hneg⟩ := Manifold.exists_homotopy_onto_nonneg hρ hc h0
  have hne : ∀ (t : I) (x : punctured (X (3, 0))), φ.symm (f (t, φ x)) ∈ punctured (X (3, 0)) :=
    fun t x hx => by
      have h1 : f (t, φ x) = φ (X (3, 0)) := φ.symm_apply_eq.1 hx
      rcases le_total (ρ (φ x)) 0 with h | h
      · exact (hneg t _ h).not_gt (h1 ▸ hφ)
      · rw [hfix t _ h] at h1
        exact x.2 (φ.injective h1)
  refine ⟨⟨fun x => ⟨φ.symm (f (1, φ x)), hne 1 x⟩, by fun_prop⟩, fun x => ?_, ⟨
    { toFun := fun p => ⟨φ.symm (f (p.1, φ p.2)), hne p.1 p.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (by simp [hf0])
      map_one_left := fun x => rfl
      prop' := fun t x hx => Subtype.ext ?_ }⟩⟩
  · refine (hφρ _).1 ?_
    show 0 ≤ ρ (φ (φ.symm (f (1, φ x))))
    rw [φ.apply_symm_apply]
    exact hf1 _
  · show φ.symm (f (t, φ x)) = x
    rw [hfix t _ ((hφρ x).2 hx), φ.symm_apply_apply]

omit [IsManifold (𝓡 2) ∞ F]

theorem isClosed_pointSurface (G : Skein.StripGraph F nV nE) : IsClosed G.pointSurface := by
  convert isClosed_partSupport G {v | (G.halfEdges v).card ≠ 1} univ
  simp [Skein.StripGraph.pointSurface, partSupport]

/-- The disc of the univalent vertex may be collapsed. -/
theorem IsArchSite.isDeformationRetract_pointSurface (hs : IsArchSite G h ρ X)
    (hG : IsDeformationRetract G.support) : IsDeformationRetract G.pointSurface := by
  obtain ⟨φ⟩ := G.disc_homeomorph (G.ends h.1 h.2)
  have hu : G.support = G.pointSurface ∪ G.disc (G.ends h.1 h.2) := by
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨v, hv⟩ := mem_iUnion.1 hx
        by_cases h' : v = G.ends h.1 h.2
        · exact Or.inr (h' ▸ hv)
        · exact Or.inl (hs.disc_subset h' hv)
      · exact Or.inl (Or.inr hx)
    · rintro ((hx | hx) | hx)
      · obtain ⟨v, -, hv⟩ := mem_iUnion₂.1 hx
        exact G.disc_subset_support v hv
      · exact Or.inr hx
      · exact G.disc_subset_support _ hx
  refine isDeformationRetract_of_union_arc (isClosed_pointSurface G)
    (isCompact_disc G (G.ends h.1 h.2)).isClosed (hu ▸ hG) (convex_closedBall _ _) φ
    (γ := fun t => G.strip h.1 (if h.2 then 1 else 0, t))
    ((G.contMDiffOn_strip h.1).continuousOn.comp (by fun_prop) fun t => IsArchSite.end_mem h.2)
    (fun t ht t' ht' htt => congrArg Prod.snd (G.strip_injective _ _ _ (IsArchSite.end_mem h.2 ht) _
      (IsArchSite.end_mem h.2 ht') htt).2) ?_
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx | hx, hx'⟩
    · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hx
      exact (disjoint_left.1 (G.disjoint_disc v _ fun h' => hv ((hs.card_eq_one_iff v).2 h'))
        hxv hx').elim
    · obtain ⟨e, hxe⟩ := mem_iUnion.1 hx
      obtain ⟨b, hb, s, hs', rfl⟩ := (G.strip_inter_disc e _).subset ⟨hxe, hx'⟩
      obtain rfl := hs.eq_of_ends_eq hb
      exact ⟨s, hs', rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨IsArchSite.strip_mem (IsArchSite.end_mem h.2 ht),
      ((G.strip_inter_disc h.1 _).superset ⟨h.2, rfl, t, ht, rfl⟩).2⟩

variable [IsManifold (𝓡 2) ∞ F]

/-- The surface less the new hole retracts onto the old graph with the body of the new strip and
disc. -/
theorem IsArchSite.isDeformationRetract_union_archBody (hs : IsArchSite G h ρ X)
    (hG : IsDeformationRetract G.support) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hc : ∀ c, IsCompact {x | c ≤ ρ x}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    IsDeformationRetract
      {x : punctured (X (3, 0)) | (x : F) ∈ G.pointSurface ∪ X '' archBody} := by
  have hX := hs.isRimChart
  obtain ⟨r, hr, ⟨H⟩⟩ := hs.isDeformationRetract_pointSurface hG
  obtain ⟨f, hf0, hf1, hfix, hneg⟩ := Manifold.exists_homotopy_onto_nonneg hρ hc h0
  have hq : ρ (X (3, 0)) < 0 := hX.neg_iff.2 (by norm_num)
  refine isDeformationRetract_of_union (D := {x : punctured (X (3, 0)) | 0 ≤ ρ x})
    (((isClosed_pointSurface G).union (isCompact_archBody.image
      hX.isOpenEmbedding.continuous).isClosed).preimage continuous_subtype_val)
    ((isClosed_le continuous_const hρ.continuous).preimage continuous_subtype_val) ?_ ?_
  · convert isDeformationRetract_archBody hX hρ hc h0 using 1
    ext x
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (hs.nonneg _ h)
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
  · have hne : ∀ x, f (1, x) ∈ punctured (X (3, 0)) := fun x hx => by
      have h1 := hf1 x
      rw [show f (1, x) = X (3, 0) from hx] at h1
      exact h1.not_gt hq
    have hmem : ∀ x : F, 0 ≤ ρ x → x ∈ G.pointSurface ∪ X '' archBody → x ∈ G.pointSurface := by
      rintro _ hx (h | ⟨⟨x, y⟩, hp, rfl⟩)
      · exact h
      · obtain rfl : y = 4 := le_antisymm hp.2 (hX.nonneg_iff.1 hx)
        exact hs.mem_of_abs_le (abs_le_of_archBase_le hp.1)
    refine ⟨⟨fun x => ⟨⟨f (1, r x), hne _⟩, hf1 _⟩, by fun_prop⟩, fun x => ?_, ⟨
      { toFun := fun p => ⟨⟨f (1, H (p.1, p.2)), hne _⟩, hf1 _⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun x => Subtype.ext (Subtype.ext ?_)
        map_one_left := fun x => Subtype.ext (Subtype.ext ?_)
        prop' := fun t x hx => Subtype.ext (Subtype.ext ?_) }⟩⟩
    · show f (1, r x) ∈ G.pointSurface ∪ X '' archBody
      rw [hfix 1 _ (hs.nonneg _ (hr _))]
      exact Or.inl (hr _)
    · show f (1, H (0, x)) = x
      rw [H.apply_zero]
      exact hfix 1 _ x.2
    · show f (1, H (1, x)) = f (1, r x)
      rw [H.apply_one]
    · show f (1, H (t, x)) = x
      rw [H.eq_fst t (hmem _ x.2 hx)]
      exact hfix 1 _ x.2

/-- **The surface less the new hole retracts by deformation onto the new graph.** -/
theorem IsArchSite.isDeformationRetract_archGraph (hs : IsArchSite G h ρ X)
    (hG : IsDeformationRetract G.support) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hc : ∀ c, IsCompact {x | c ≤ ρ x}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    IsDeformationRetract ((archGraph hs).restrictOpens (punctured (X (3, 0)))
      (support_archGraph_subset hs)).support := by
  have hX := hs.isRimChart
  have hXc := hX.isOpenEmbedding.continuous
  rw [Skein.StripGraph.support_restrictOpens, support_archGraph]
  refine isDeformationRetract_of_union (D := {x : punctured (X (3, 0)) | (x : F) ∈ X '' holeDisc})
    (((isClosed_pointSurface G).union ((isCompact_archDisc.union isCompact_archStrip).image
      hXc).isClosed).preimage continuous_subtype_val)
    ((isCompact_holeDisc.image hXc).isClosed.preimage continuous_subtype_val) ?_ ?_
  · convert hs.isDeformationRetract_union_archBody hG hρ hc h0 using 1
    rw [← archDisc_union, image_union X _ holeDisc, ← union_assoc]
    rfl
  · let ψ := hX.isOpenEmbedding.toOpenPartialHomeomorph X
    have hψ : ∀ p, ψ.symm (X p) = p := fun p => ψ.left_inv (mem_univ p)
    have hne : ∀ x : {x : punctured (X (3, 0)) | (x : F) ∈ X '' holeDisc},
        ψ.symm x ≠ (3, 0) ∧ ψ.symm x ∈ holeDisc ∧ X (ψ.symm x) = x := fun x => by
      obtain ⟨p, hp, hpx⟩ := x.2
      rw [← hpx, hψ]
      exact ⟨fun h => x.1.2 (by rw [← hpx, h]; rfl), hp, rfl⟩
    have hcont : Continuous fun x : {x : punctured (X (3, 0)) | (x : F) ∈ X '' holeDisc} =>
        ψ.symm x := ψ.symm.continuousOn.comp_continuous (by fun_prop) fun x => by
      rw [← (hne x).2.2]
      exact ψ.map_source (mem_univ _)
    let f : I × {x : punctured (X (3, 0)) | (x : F) ∈ X '' holeDisc} →
        {x : punctured (X (3, 0)) | (x : F) ∈ X '' holeDisc} := fun p =>
      ⟨⟨X (holePush p.1 (ψ.symm p.2)), fun h => holePush_ne p.1.2 (hne p.2).1 (hX.injective h)⟩,
        mem_image_of_mem X (holePush_mem p.1.2 (hne p.2).1 (hne p.2).2.1)⟩
    have hf : Continuous f := .subtype_mk (.subtype_mk (hXc.comp
      (continuousOn_holePush.comp_continuous (f := fun p : I × {x : punctured (X (3, 0)) |
        (x : F) ∈ X '' holeDisc} => ((p.1 : ℝ), ψ.symm p.2))
        ((continuous_subtype_val.comp continuous_fst).prodMk (hcont.comp continuous_snd))
        fun p => (hne p.2).1)) _) _
    refine ⟨⟨fun x => f (1, x), by fun_prop⟩, fun x => ?_, ⟨
      { toFun := f
        continuous_toFun := hf
        map_zero_left := fun x => Subtype.ext (Subtype.ext ?_)
        map_one_left := fun x => rfl
        prop' := fun t x hx => Subtype.ext (Subtype.ext ?_) }⟩⟩
    · exact Or.inr (mem_image_of_mem X (archDisc_inter.superset (holePush_one_mem (hne x).1)).1)
    · show X (holePush 0 (ψ.symm x)) = x
      rw [holePush_zero, (hne x).2.2]
    · have hx' : X (ψ.symm x) ∈ G.pointSurface ∪
          X '' (archDisc ∪ archStrip '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
        rw [(hne x).2.2]
        exact hx
      show X (holePush t (ψ.symm x)) = x
      rw [holePush_eq, (hne x).2.2]
      rcases hx' with h | h
      · have h1 : 4 ≤ (ψ.symm x).2 := hX.nonneg_iff.1 (hs.nonneg _ h)
        have h2 : ((ψ.symm x).1 - 3) ^ 2 + (ψ.symm x).2 ^ 2 ≤ 25 / 16 := (hne x).2.1
        nlinarith [sq_nonneg ((ψ.symm x).1 - 3)]
      · exact archDisc_inter.subset ⟨hX.injective.mem_set_image.1 h, (hne x).2.1⟩

end FurtherTheorems.GraphLikeBasis
