/-
Foams are brought into standard position at their tetrahedral points.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.InstantonFloer.Webs.OppositeArcs
import Canon.Lemmas.MarkedSurface.PlanarImplant

/-!
# Standard position of foams

Near a tetrahedral point a foam is, in smooth coordinates, the cone on four points of a sphere and
six arcs between them.  Whatever these are, an isotopy near the point makes the foam the cone on the
edges of a regular tetrahedron there.  A foam has finitely many tetrahedral points, so this is done
at all of them at once.

## Main results

* `InstantonWeb.StandardPosition.exists_isotopy_at`: one tetrahedral point.
* `InstantonWeb.StandardPosition.finite_tetrahedralPoints`: there are finitely many of them.
* `InstantonWeb.StandardPosition.exists_isotopy_regular`: every foam is brought into standard
  position at its tetrahedral points.
-/

open Set Filter Function InstantonWeb ConeMotion FurtherNotions.FoamSeams
open FoamBifolds (tetrahedralCone)
open scoped Topology

noncomputable section

namespace InstantonWeb.StandardPosition

variable {X : Set SpaceTime} {q : SpaceTime}

/-- A local model depends only on the set near the point. -/
theorem hasLocalModel_congr {X Y S : Set SpaceTime} {q : SpaceTime} (h : HasLocalModel X q S)
    (hXY : ∀ᶠ x in 𝓝 q, x ∈ X ↔ x ∈ Y) : HasLocalModel Y q S := by
  obtain ⟨V, hV, hVo, hq⟩ := eventually_nhds_iff.1 hXY
  exact h.congr hVo hq hV

/-- **One tetrahedral point:** it is brought into standard position by an isotopy near it. -/
theorem exists_isotopy_at {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space}
    (hv : IsTetrahedralData v mid) (h : HasLocalModel X q (tetrahedralModel v mid))
    {O : Set SpaceTime} (hO : O ∈ 𝓝 q) :
    ∃ Φ : unitInterval → (SpaceTime ≃ₜ SpaceTime),
      (Continuous fun p : unitInterval × SpaceTime => Φ p.1 p.2) ∧ Φ 0 = Homeomorph.refl _ ∧
        (∀ t, ∀ x ∉ O, Φ t x = x) ∧ (∀ t, Φ t q = q) ∧
          HasLocalModel (Φ 1 '' X) q tetrahedralCone := by
  obtain ⟨w, hw, h1⟩ := exists_isMovable_edges hv
  obtain ⟨w', h0, h2⟩ := exists_isMovable_tetrahedron hw
  obtain ⟨φ, hp, hφ0, hφ, hφ', hX⟩ := h
  -- a ball in the image of the chart
  have hsymm : φ.symm 0 = q := by rw [← hφ0, φ.left_inv hp]
  have ht : (0 : SpaceTime) ∈ φ.target := hφ0 ▸ φ.map_source hp
  have hn : φ.target ∩ φ.symm ⁻¹' O ∈ 𝓝 0 :=
    inter_mem (φ.open_target.mem_nhds ht)
      ((φ.symm.continuousAt ht).preimage_mem_nhds (by rwa [hsymm]))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
  obtain ⟨G, hG, hG0, hGs, hGf, hS⟩ := (h1.trans h2) _ (Metric.closedBall_mem_nhds 0 hr)
  obtain ⟨Φ, hΦ, hΦ0, hΦs, hΦG⟩ := MarkedSurface.exists_isotopy_of_chart φ
    (isCompact_closedBall 0 r) (fun x hx => (hball hx).1) (fun t => G t) (fun t => (G t).symm) hG
    (fun t => (G t).symm.continuous) (fun t => (G t).symm_apply_apply)
    (fun t => (G t).apply_symm_apply) hGs (by simp [hG0])
  have hq (t) : Φ t q = q := by rw [hΦG t q hp, hφ0, hGf, hsymm]
  refine ⟨Φ, hΦ, hΦ0, fun t x hx => hΦs t x ?_, hq, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact hx (hball hy).2
  rw [hasLocalModel_tetrahedralCone_iff
    (Supplements.FoamVertices.affineIndependent_of_mem_interior h0) h0, ← cone_edges]
  have h3 : HasLocalModel (φ ⁻¹' cone edges fun j => ((0 : ℝ), w' j)) q
    (cone edges fun j => ((0 : ℝ), w' j)) := ⟨φ, hp, hφ0, hφ, hφ', fun _ _ => Iff.rfl⟩
  refine hasLocalModel_congr h3 ?_
  -- near the point the set is moved like its model
  have h4 : ∀ᶠ y in 𝓝 q, Φ 1 y ∈ φ ⁻¹' (cone edges fun j => ((0 : ℝ), w' j)) ↔
      Φ 1 y ∈ Φ 1 '' X := by
    have h5 : Tendsto φ (𝓝 q) (𝓝 0) := hφ0 ▸ φ.continuousAt hp
    have h6 : ∀ᶠ y in 𝓝 q, G 1 (φ y) ∈ φ.target := by
      have : Tendsto (fun y => G 1 (φ y)) (𝓝 q) (𝓝 0) := by
        have := (G 1).continuous.tendsto 0
        rw [hGf] at this
        exact this.comp h5
      exact this.eventually (φ.open_target.mem_nhds ht)
    filter_upwards [h5.eventually hS, φ.open_source.mem_nhds hp, h6] with y h5 hy h6
    rw [(Φ 1).injective.mem_set_image, hX y hy, ← h5, mem_preimage, hΦG 1 y hy, φ.right_inv h6]
  have h7 : Tendsto (Φ 1).symm (𝓝 q) (𝓝 q) := by
    have := (Φ 1).symm.continuous.tendsto q
    rwa [(Φ 1).symm_apply_eq.2 (hq 1).symm] at this
  exact (h7.eventually h4).mono fun x h => by simpa only [Homeomorph.apply_symm_apply] using h

/-- A homeomorphism that fixes a point of space-time carries a set to one with the same points
there. -/
theorem mem_image_iff_of_eq {Ψ : SpaceTime ≃ₜ SpaceTime} {x : SpaceTime} (h : Ψ x = x) :
    x ∈ Ψ '' X ↔ x ∈ X := by
  conv_lhs => rw [← h]
  exact Ψ.injective.mem_set_image

/-- **Finitely many points:** if a local model can be reached at each of them by an isotopy near it,
then it can be reached at all of them at once. -/
theorem exists_isotopy_of_finite {T S : Set SpaceTime} (hT : T.Finite)
    (h : ∀ q ∈ T, ∀ O ∈ 𝓝 q, ∃ Φ : unitInterval → (SpaceTime ≃ₜ SpaceTime),
      (Continuous fun p : unitInterval × SpaceTime => Φ p.1 p.2) ∧ Φ 0 = Homeomorph.refl _ ∧
        (∀ t, ∀ x ∉ O, Φ t x = x) ∧ (∀ t, Φ t q = q) ∧ HasLocalModel (Φ 1 '' X) q S)
    {O : Set SpaceTime} (hO : IsOpen O) (hTO : T ⊆ O) :
    ∃ Φ : unitInterval → (SpaceTime ≃ₜ SpaceTime),
      (Continuous fun p : unitInterval × SpaceTime => Φ p.1 p.2) ∧ Φ 0 = Homeomorph.refl _ ∧
        (∀ t, ∀ x ∉ O, Φ t x = x) ∧ ∀ q ∈ T, (∀ t, Φ t q = q) ∧ HasLocalModel (Φ 1 '' X) q S := by
  induction T, hT using Set.Finite.induction_on generalizing O with
  | empty => exact ⟨fun _ => Homeomorph.refl _, continuous_snd, rfl, fun _ _ _ => rfl, by simp⟩
  | @insert q T hq hT ih =>
    obtain ⟨U, U', hU, hU', hqU, hTU, hd⟩ :=
      SeparatedNhds.of_isCompact_isCompact isCompact_singleton hT.isCompact
        (disjoint_singleton_left.2 hq)
    rw [singleton_subset_iff] at hqU
    obtain ⟨Φ, hΦ, hΦ0, hΦs, hΦT⟩ := ih (fun p hp => h p (mem_insert_of_mem q hp)) (hO.inter hU')
      (subset_inter ((subset_insert q T).trans hTO) hTU)
    obtain ⟨Ψ, hΨ, hΨ0, hΨs, hΨq, hm⟩ := h q (mem_insert q T) (O ∩ U)
      ((hO.inter hU).mem_nhds ⟨hTO (mem_insert q T), hqU⟩)
    have h1 (t) {x} (hx : x ∈ U) : Φ t x = x := hΦs t x fun hx' => hd.ne_of_mem hx hx'.2 rfl
    have h2 (t) {x} (hx : x ∈ U') : Ψ t x = x := hΨs t x fun hx' => hd.ne_of_mem hx'.2 hx rfl
    refine ⟨fun t => (Φ t).trans (Ψ t), hΨ.comp (continuous_fst.prodMk hΦ), ?_, fun t x hx => ?_,
      ?_⟩
    · simp only [hΦ0, hΨ0]
      rfl
    · rw [Homeomorph.trans_apply, hΦs t x fun h => hx h.1, hΨs t x fun h => hx h.1]
    rintro p (rfl | hp)
    · refine ⟨fun t => by rw [Homeomorph.trans_apply, h1 t hqU, hΨq], hasLocalModel_congr hm ?_⟩
      have h3 : Tendsto (Ψ 1).symm (𝓝 p) (𝓝 p) := by
        have := (Ψ 1).symm.continuous.tendsto p
        rwa [(Ψ 1).symm_apply_eq.2 (hΨq 1).symm] at this
      filter_upwards [h3.eventually (hU.mem_nhds hqU)] with x hx
      change _ ↔ x ∈ (Ψ 1 ∘ Φ 1) '' X
      rw [image_comp, ← (Ψ 1).preimage_symm, mem_preimage, mem_preimage,
        mem_image_iff_of_eq (h1 1 hx)]
    · refine ⟨fun t => by rw [Homeomorph.trans_apply, (hΦT p hp).1, h2 t (hTU hp)],
        hasLocalModel_congr (hΦT p hp).2 ?_⟩
      filter_upwards [hU'.mem_nhds (hTU hp)] with x hx
      change _ ↔ x ∈ (Ψ 1 ∘ Φ 1) '' X
      rw [image_comp, mem_image_iff_of_eq (h2 1 hx)]

variable {K₀ K₁ : Web}

/-- A set which near a point is a web times the line has no tetrahedral point there. -/
theorem hasSeamModel_of_web {K : Web} {V : Set SpaceTime} (hV : IsOpen V) (hq : q ∈ V)
    (h : ∀ x ∈ V, x ∈ X ↔ x.2 ∈ K.carrier) (hX : q ∈ X) : HasSeamModel X q := by
  have hK := (h q hq).1 hX
  by_cases hv : q.2 ∈ K.vertices
  · obtain ⟨d, h1, h2, -, h3⟩ := K.planar_vertex q.2 hv
    exact .inr ⟨d, h1, h2, (h3.line_prod q.1).congr hV hq fun x hx => (h x hx).symm⟩
  · exact .inl (((K.smooth_edge q.2 ⟨hK, hv⟩).line_prod q.1).congr hV hq fun x hx => (h x hx).symm)

/-- A foam has finitely many tetrahedral points. -/
theorem finite_tetrahedralPoints (F : Foam K₀ K₁) : F.tetrahedralPoints.Finite := by
  by_contra hF
  obtain ⟨q, hq, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hF F.isCompact_carrier
    fun q hq => hq.1
  have key {z : SpaceTime} (h : HasSeamModel F.carrier z) : z ∉ F.tetrahedralPoints :=
    fun ⟨_, _, _, _, hv, hz⟩ => not_hasSeamModel_of_data hv hz h
  refine accPt_iff_frequently_nhdsNE.1 hacc ?_
  by_cases h : q.1 ∈ Ioo 0 1
  · have h1 : ∀ᶠ z in 𝓝[≠] q, z ∈ F.carrier → HasSeamModel F.carrier z := by
      obtain h | h | ⟨v, mid, hv, h⟩ := F.model q hq h.1 h.2
      · exact (HasSeamModel.eventually (.inl h)).filter_mono nhdsWithin_le_nhds
      · exact (HasSeamModel.eventually (.inr h)).filter_mono nhdsWithin_le_nhds
      · exact eventually_of_data hv h
    exact h1.mono fun z h1 hz => key (h1 hz.1) hz
  · -- near the ends the foam is a product
    obtain ⟨ε, hε, hc⟩ := F.exists_collar
    have h2 := (F.subset_slab hq).1
    have h1 : ∀ᶠ z : SpaceTime in 𝓝 q, z.1 < ε ∨ 1 - ε < z.1 := by
      refine ((isOpen_lt continuous_fst continuous_const).union
        (isOpen_lt continuous_const continuous_fst)).mem_nhds ?_
      by_contra! h3
      exact h ⟨hε.trans_le (not_lt.1 fun h4 => h3 (.inl h4)),
        (not_lt.1 fun h4 => h3 (.inr h4)).trans_lt (sub_lt_self 1 hε)⟩
    refine (h1.filter_mono nhdsWithin_le_nhds).mono fun z h1 hz => key ?_ hz
    obtain h1 | h1 := h1
    · exact hasSeamModel_of_web (K := K₀) ((isOpen_Ioo.prod isOpen_univ)) (V := Ioo 0 ε ×ˢ univ)
        ⟨⟨hz.2.1.1, h1⟩, trivial⟩ (fun x hx => (hc x.1 x.2).1 hx.1.1.le hx.1.2) hz.1
    · exact hasSeamModel_of_web (K := K₁) ((isOpen_Ioo.prod isOpen_univ))
        (V := Ioo (1 - ε) 1 ×ˢ univ) ⟨⟨h1, hz.2.1.2⟩, trivial⟩
        (fun x hx => (hc x.1 x.2).2 hx.1.1 hx.1.2.le) hz.1

/-- **Standard position of foams:** every foam is brought into standard position at its tetrahedral
points by an isotopy that rests outside a given neighbourhood of them. -/
theorem exists_isotopy_regular (F : Foam K₀ K₁) {O : Set SpaceTime} (hO : IsOpen O)
    (h : F.tetrahedralPoints ⊆ O) :
    ∃ Φ : unitInterval → (SpaceTime ≃ₜ SpaceTime),
      (Continuous fun p : unitInterval × SpaceTime => Φ p.1 p.2) ∧ Φ 0 = Homeomorph.refl _ ∧
        (∀ t, ∀ q ∉ O, Φ t q = q) ∧ ∀ q ∈ F.tetrahedralPoints,
          (∀ t, Φ t q = q) ∧ HasLocalModel (Φ 1 '' F.carrier) q tetrahedralCone :=
  exists_isotopy_of_finite (finite_tetrahedralPoints F)
    (fun _ ⟨_, _, _, _, hv, hq⟩ _ hO => exists_isotopy_at hv hq hO) hO h

end InstantonWeb.StandardPosition
