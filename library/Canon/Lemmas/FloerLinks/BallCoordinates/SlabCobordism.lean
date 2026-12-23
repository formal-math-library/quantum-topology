/-
The link cobordism of a surface of four-space read on a slab.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.SlabOrientation

/-!
# The cobordism of a surface in a slab

A parametrised surface of four-space, read by a diffeomorphism around the slab `ℝ³ × [0, 1]` that
meets it in cylinders over two links near the ends, is a link cobordism between them, with the
order of the positive pairs exchanged.

## Main results

* `FloerLinks.LinkedBall.exists_linkCobordism_of_slab`: that cobordism.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ³ × ℝ`. -/
private abbrev G4 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- The plane `ℝ²`. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

variable {F C : Set E4} {P : Set (E4 × E4 × E4)} {M : OpenPartialHomeomorph G4 E4}

/-- A point of the surface between the ends lies in a positive chart of its preimage. -/
theorem exists_isPositiveChart_interior
    (hpar : ∀ z ∈ F, ∃ (D : Set E2) (e : E2 → E4) (q : E2), q ∈ D ∧ 0 ≤ q 0 ∧ e q = z ∧
      IsSurfaceParam F C P D e)
    (hM : ContDiffOn ℝ ∞ M M.source) (hM' : ContDiffOn ℝ ∞ M.symm M.target) {T : Set G4}
    (hT : ∀ p : G4, p.2 ∈ Ioo (0 : ℝ) 1 → p ∈ M.source ∧ M p ∉ C ∧ (p ∈ T ↔ M p ∈ F))
    {c : G4 → (G4 →L[ℝ] ℝ) × (G4 →L[ℝ] ℝ)}
    (hc : ∀ p ∈ T, p.2 ∈ Ioo (0 : ℝ) 1 → ∀ u v,
      (M p, fderiv ℝ M p v, fderiv ℝ M p u) ∈ P → 0 < Knot.wedge (c p) u v)
    {p : G4} (hp : p ∈ T) (hpt : p.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ V φ, Knot.IsPositiveChart T c V φ ∧ p ∈ φ '' V := by
  obtain ⟨hpM, hpC, hpT⟩ := hT p hpt
  obtain ⟨D, e, q₀, hq₀, h0, he, h⟩ := hpar _ (hpT.1 hp)
  have hq₀0 : 0 < q₀ 0 := h0.lt_of_ne fun h' => hpC (he ▸ (h.mem_edge q₀ hq₀ h0).2 h'.symm)
  obtain ⟨W, ρ, D₁, -, -, hD₁, hq₁, hD₁D, hρe⟩ :=
    exists_left_inverse_immersion h.isOpen hq₀ h.contDiffOn (h.injective q₀ hq₀)
  set D₂ : Set E2 := D₁ ∩ {q | 0 < q 0}
  have hD₂ : IsOpen D₂ := hD₁.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous)
  set slab : Set G4 := {v | v.2 ∈ Ioo (0 : ℝ) 1}
  have hslab : IsOpen slab := isOpen_Ioo.preimage continuous_snd
  set O : Set E4 := M.target ∩ M.symm ⁻¹' slab
  have hO : IsOpen O := M.symm.continuousOn.isOpen_inter_preimage M.open_target hslab
  let π : ℝ × ℝ →L[ℝ] E2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have hπ0 : ∀ w, π w 0 = w.2 := fun w => by simp [π]
  have hπ1 : ∀ w, π w 1 = w.1 := fun w => by simp [π]
  have hπinj : Injective π := fun w w' e' =>
    Prod.ext (by rw [← hπ1, e', hπ1]) (by rw [← hπ0, e', hπ0])
  have hπsur : ∀ q : E2, π (q 1, q 0) = q := fun q => PiLp.ext fun i => by
    fin_cases i
    · exact hπ0 _
    · exact hπ1 _
  have hec : ContinuousOn e D₂ := h.contDiffOn.continuousOn.mono fun q hq => hD₁D hq.1
  set D₃ : Set E2 := D₂ ∩ e ⁻¹' O
  have hD₃ : IsOpen D₃ := hec.isOpen_inter_preimage hD₂ hO
  have hD₃D : D₃ ⊆ D := fun q hq => hD₁D hq.1.1
  set φ : ℝ × ℝ → G4 := fun w => M.symm (e (π w))
  refine ⟨π ⁻¹' D₃, φ, ⟨hD₃.preimage π.continuous, ?_, ?_, fun V' hV' hV'o => ?_,
    fun w hw => ?_⟩, (q₀ 1, q₀ 0), ?_, ?_⟩
  · exact hM'.comp (h.contDiffOn.comp π.contDiff.contDiffOn fun w hw => hD₃D hw)
      fun w hw => hw.2.1
  · intro w hw w' hw' e'
    have e'' := congrArg ρ (M.symm.injOn hw.2.1 hw'.2.1 e')
    rw [(hρe _ hw.1.1).2, (hρe _ hw'.1.1).2] at e''
    exact hπinj e''
  · have hsub : π '' V' ⊆ D₃ := image_subset_iff.2 hV'
    have hopen : IsOpen (π '' V') := by
      have : π '' V' = (fun q : E2 => (q 1, q 0)) ⁻¹' V' := by
        ext q
        constructor
        · rintro ⟨w, hw, rfl⟩
          show (π w 1, π w 0) ∈ V'
          rwa [hπ0, hπ1]
        · exact fun hq => ⟨_, hq, hπsur q⟩
      rw [this]
      exact hV'o.preimage (by fun_prop)
    obtain ⟨U, hU, hUe⟩ := h.image _ (hsub.trans hD₃D) hopen
    have hhalf : π '' V' ⊆ {q : E2 | (0 : ℝ) ≤ q 0} := fun q hq => by
      have h1 : (0 : ℝ) < q 0 := (hsub hq).1.2
      exact h1.le
    rw [inter_eq_left.2 hhalf] at hUe
    refine ⟨slab ∩ (M.source ∩ M ⁻¹' U),
      hslab.inter (M.continuousOn.isOpen_inter_preimage M.open_source hU), ?_⟩
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨-, htgt, hsl⟩ := hsub (mem_image_of_mem π hw)
      have hm : e (π w) ∈ F ∩ U := hUe.le ⟨_, mem_image_of_mem π hw, rfl⟩
      refine ⟨((hT _ hsl).2.2).2 ?_, hsl, M.map_target htgt, ?_⟩
      · show M (φ w) ∈ F
        rw [M.right_inv htgt]
        exact hm.1
      · show M (φ w) ∈ U
        rw [M.right_inv htgt]
        exact hm.2
    · rintro ⟨hvT, hsl, hvs, hvU⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, hwe⟩ := hUe.ge ⟨((hT v hsl).2.2).1 hvT, hvU⟩
      exact ⟨w, hw, by show M.symm (e (π w)) = v; rw [hwe, M.left_inv hvs]⟩
  · obtain ⟨⟨hq1, hq0⟩, htgt, hsl⟩ := hw
    have hφM : M (φ w) = e (π w) := M.right_inv htgt
    have hsrc : φ w ∈ M.source := M.map_target htgt
    have hqD := hD₁D hq1
    have hd1 := ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hqD)).differentiableAt
      (by simp)).hasFDerivAt.comp w π.hasFDerivAt
    have hd2 : HasFDerivAt φ _ w := ((hM'.contDiffAt (M.open_target.mem_nhds htgt)).differentiableAt
      (by simp)).hasFDerivAt.comp w hd1
    have hd3 := ((hM.contDiffAt (M.open_source.mem_nhds hsrc)).differentiableAt
      (by simp)).hasFDerivAt.comp w hd2
    have hev : M ∘ φ =ᶠ[𝓝 w] e ∘ π :=
      eventually_of_mem ((hD₃.preimage π.continuous).mem_nhds ⟨⟨hq1, hq0⟩, htgt, hsl⟩)
        fun w' hw' => M.right_inv hw'.2.1
    have hchain := hd3.unique (hd1.congr_of_eventuallyEq hev)
    have hφd : ∀ u, fderiv ℝ M (φ w) (fderiv ℝ φ w u) = fderiv ℝ e (π w) (π u) := fun u => by
      rw [hd2.fderiv]
      exact DFunLike.congr_fun hchain u
    refine hc _ (((hT _ hsl).2.2).2 ?_) hsl _ _ ?_
    · show M (φ w) ∈ F
      rw [hφM]
      obtain ⟨U, -, hUe⟩ := h.image D subset_rfl h.isOpen
      exact (hUe.le ⟨_, ⟨hqD, show (0 : ℝ) ≤ π w 0 from le_of_lt hq0⟩, rfl⟩).1
    · rw [hφd, hφd, hφM, h.mem_pairs_iff hqD (le_of_lt hq0)]
      simp [planeDet, hπ0, hπ1]
  · show π (q₀ 1, q₀ 0) ∈ D₃
    rw [hπsur]
    refine ⟨⟨hq₁, hq₀0⟩, ?_, ?_⟩
    · rw [he]
      exact M.map_source hpM
    · show M.symm (e q₀) ∈ slab
      rw [he, M.left_inv hpM]
      exact hpt
  · show M.symm (e (π (q₀ 1, q₀ 0))) = p
    rw [hπsur, he, M.left_inv hpM]

/-- **The cobordism of a surface in a slab.** -/
theorem exists_linkCobordism_of_slab
    (hpar : ∀ z ∈ F, ∃ (D : Set E2) (e : E2 → E4) (q : E2), q ∈ D ∧ 0 ≤ q 0 ∧ e q = z ∧
      IsSurfaceParam F C P D e)
    (hM : ContDiffOn ℝ ∞ M M.source) (hM' : ContDiffOn ℝ ∞ M.symm M.target)
    (hMd : ∀ p ∈ M.source, Bijective (fderiv ℝ M p))
    (hsrc : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ M.source) (hF : IsCompact F)
    (hcov : ∀ z ∈ F, ∃ x, ∃ t ∈ Icc (0 : ℝ) 1, M (x, t) = z)
    (hC : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, M (x, t) ∉ C) {m n : ℕ} {K : Knot.Link (𝓡 3) E3 m}
    {K' : Knot.Link (𝓡 3) E3 n} {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hbot : ∀ x, ∀ t ∈ Ico 0 ε, (M (x, t) ∈ F ↔ x ∈ K.carrier))
    (htop : ∀ x, ∀ t ∈ Ioc (1 - ε) 1, (M (x, t) ∈ F ↔ x ∈ K'.carrier))
    (hbot' : ∀ i s,
      (M (K i s, 0), fderiv ℝ M (K i s, 0) (0, 1),
        fderiv ℝ M (K i s, 0) (deriv (K i) s, 0)) ∈ P)
    (htop' : ∀ i s,
      (M (K' i s, 1), fderiv ℝ M (K' i s, 1) (0, 1),
        fderiv ℝ M (K' i s, 1) (deriv (K' i) s, 0)) ∈ P) :
    ∃ S : Knot.LinkCobordism K K',
      (∀ x, ∀ t ∈ Icc (0 : ℝ) 1, ((x, t) ∈ S.carrier ↔ M (x, t) ∈ F)) ∧
      ∀ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → G4), Knot.IsPositiveChart S.carrier S.coframe V φ →
        ∀ v ∈ V, (φ v).2 ∈ Ioo (0 : ℝ) 1 →
          (M (φ v), fderiv ℝ M (φ v) (fderiv ℝ φ v (0, 1)),
            fderiv ℝ M (φ v) (fderiv ℝ φ v (1, 0))) ∈ P := by
  classical
  obtain ⟨w₀, hw₀⟩ := K.exists_velocity_field
  obtain ⟨w₁, hw₁⟩ := K'.exists_velocity_field
  let T : Set G4 := {p | (p.2 < 0 ∧ p.1 ∈ K.carrier) ∨ (p.2 ∈ Icc (0 : ℝ) 1 ∧ M p ∈ F) ∨
    (1 < p.2 ∧ p.1 ∈ K'.carrier)}
  have hTI : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, ((x, t) ∈ T ↔ M (x, t) ∈ F) := fun x t ht => by
    simp only [T, mem_ofPred_eq, ht, true_and, not_lt.2 ht.1, not_lt.2 ht.2, false_and, false_or,
      or_false]
  have hTK : ∀ x, ∀ t < ε, ((x, t) ∈ T ↔ x ∈ K.carrier) := fun x t ht => by
    rcases lt_or_ge t 0 with h0 | h0
    · simp only [T, mem_ofPred_eq, h0, true_and, mem_Icc, not_le.2 h0, false_and,
        not_lt.2 (h0.le.trans zero_le_one), or_false]
    · rw [hTI x t ⟨h0, by linarith⟩, hbot x t ⟨h0, ht⟩]
  have hTK' : ∀ x, ∀ t, 1 - ε < t → ((x, t) ∈ T ↔ x ∈ K'.carrier) := fun x t ht => by
    rcases le_or_gt t 1 with h1 | h1
    · rw [hTI x t ⟨by linarith, h1⟩, htop x t ⟨ht, h1⟩]
    · simp only [T, mem_ofPred_eq, h1, true_and, mem_Icc, not_le.2 h1, and_false, false_and,
        false_or, not_lt.2 (zero_le_one.trans h1.le)]
  let Q : G4 → (G4 →L[ℝ] ℝ) × (G4 →L[ℝ] ℝ) → Prop := fun p ab =>
    ∀ u v, (M p, fderiv ℝ M p v, fderiv ℝ M p u) ∈ P → 0 < Knot.wedge ab u v
  let c : G4 → (G4 →L[ℝ] ℝ) × (G4 →L[ℝ] ℝ) := fun p =>
    if p.2 < ε then Knot.collarCoframe (w₀ p.1)
    else if 1 - ε < p.2 then Knot.collarCoframe (w₁ p.1)
    else if h : ∃ ab, Q p ab then h.choose else 0
  have hcK : ∀ i s, ∀ t < ε, c (K i s, t) = Knot.collarCoframe (deriv (K i) s) :=
    fun i s t ht => by simp only [c, ht, if_true, hw₀]
  have hcK' : ∀ i s, ∀ t, 1 - ε < t → c (K' i s, t) = Knot.collarCoframe (deriv (K' i) s) :=
    fun i s t ht => by
      simp only [c, not_lt.2 (show ε ≤ t by linarith), ht, if_true, if_false, hw₁]
  -- the forms are positive on the positive pairs between the ends
  have hcyl : ∀ {l : ℕ} (L : Knot.Link (𝓡 3) E3 l) {J : Set ℝ}, IsPreconnected J →
      UniqueDiffOn ℝ J → J ⊆ Icc 0 1 → (∀ x, ∀ t ∈ J, (M (x, t) ∈ F ↔ x ∈ L.carrier)) →
      ∀ {t₀}, t₀ ∈ J → ∀ i s, (M (L i s, t₀), fderiv ℝ M (L i s, t₀) (0, 1),
        fderiv ℝ M (L i s, t₀) (deriv (L i) s, 0)) ∈ P →
      ∀ t ∈ J, Q (L i s, t) (Knot.collarCoframe (deriv (L i) s)) := by
    intro l L J hJ hJd hJI hJF t₀ ht₀ i s h₀ t ht
    have hsub : ∀ r, ∀ t ∈ J, (L i r, t) ∈ M.source ∧ M (L i r, t) ∈ F := fun r t ht =>
      ⟨hsrc _ _ (hJI ht), (hJF _ t ht).2 (mem_iUnion.2 ⟨i, r, rfl⟩)⟩
    obtain ⟨D, e, q, hq, h0, he, h⟩ := hpar _ (hsub s t ht).2
    exact forall_wedge_pos_of_pos h hq h0 he (hMd _ (hsub s t ht).1)
      ((mem_pairs_cylinder_iff hpar M.open_source hM hMd L i s hJ hJd hsub ht₀ ht).1 h₀)
      (Knot.wedge_collarCoframe_pos (L.deriv_ne_zero i s))
  have hQ : ∀ p ∈ T, p.2 ∈ Ioo (0 : ℝ) 1 → Q p (c p) := by
    rintro ⟨x, t⟩ hp ht
    have hpF : M (x, t) ∈ F := (hTI x t (Ioo_subset_Icc_self ht)).1 hp
    by_cases h0 : t < ε
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hTK x t h0).1 hp)
      rw [hcK i s t h0]
      exact hcyl K isPreconnected_Ico (uniqueDiffOn_Ico 0 ε)
        (fun r hr => ⟨hr.1, by linarith [hr.2]⟩) hbot ⟨le_rfl, hε⟩ i s (hbot' i s) t ⟨ht.1.le, h0⟩
    by_cases h1 : 1 - ε < t
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hTK' x t h1).1 hp)
      rw [hcK' i s t h1]
      exact hcyl K' isPreconnected_Ioc (uniqueDiffOn_Ioc (1 - ε) 1)
        (fun r hr => ⟨by linarith [hr.1], hr.2⟩) htop ⟨by linarith, le_rfl⟩ i s (htop' i s) t
        ⟨h1, ht.2.le⟩
    have hex : ∃ ab, Q (x, t) ab :=
      exists_forms_pos hpar hpF (hMd _ (hsrc x t (Ioo_subset_Icc_self ht)))
    simp only [c, h0, h1, if_false, dif_pos hex]
    exact hex.choose_spec
  let S : Knot.LinkCobordism K K' :=
    { carrier := T
      coframe := c
      exists_chart' := fun p hp => by
        by_cases h0 : p.2 < ε
        · exact Knot.IsCollarOn.exists_chart (I := Iio ε) (L := K)
            (fun t ht => ⟨fun x => hTK x t ht, fun i s => hcK i s t ht⟩) isOpen_Iio hp h0
        by_cases h1 : 1 - ε < p.2
        · exact Knot.IsCollarOn.exists_chart (I := Ioi (1 - ε)) (L := K')
            (fun t ht => ⟨fun x => hTK' x t ht, fun i s => hcK' i s t ht⟩) isOpen_Ioi hp h1
        exact exists_isPositiveChart_interior hpar hM hM' (T := T) (c := c)
          (fun v hv => ⟨hsrc v.1 v.2 (Ioo_subset_Icc_self hv), hC v.1 v.2 hv,
            hTI v.1 v.2 (Ioo_subset_Icc_self hv)⟩) hQ hp ⟨by linarith, by linarith⟩
      isCompact' := by
        have hsubset : F ⊆ M.target := fun z hz => by
          obtain ⟨x, t, ht, rfl⟩ := hcov z hz
          exact M.map_source (hsrc x t ht)
        convert hF.image_of_continuousOn (M.symm.continuousOn.mono hsubset) using 1
        ext p
        constructor
        · rintro ⟨hp, hp2⟩
          exact ⟨M p, (hTI p.1 p.2 hp2).1 hp, M.left_inv (hsrc p.1 p.2 hp2)⟩
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨x, t, ht, rfl⟩ := hcov z hz
          rw [M.left_inv (hsrc x t ht)]
          exact ⟨(hTI x t ht).2 hz, ht⟩
      bottom' := ⟨ε, hε, fun t ht => ⟨fun x => hTK x t ht, fun i s => hcK i s t ht⟩⟩
      top' := ⟨ε, hε, fun t ht => ⟨fun x => hTK' x t ht, fun i s => hcK' i s t ht⟩⟩ }
  refine ⟨S, hTI, fun V φ hφ v hv ht => ?_⟩
  have hpT : φ v ∈ T := hφ.mapsTo hv
  have hsr : φ v ∈ M.source := hsrc _ _ (Ioo_subset_Icc_self ht)
  obtain ⟨D, e, q, hq, h0, he, h, htan⟩ :=
    exists_plane_tangent (M := M) hpar ((hTI _ _ (Ioo_subset_Icc_self ht)).1 hpT)
  have hd := ((hM.contDiffAt (M.open_source.mem_nhds hsr)).differentiableAt (by simp)).hasFDerivAt
  have hφd := (hφ.differentiableAt hv).hasFDerivAt
  have hmem : ∀ u, fderiv ℝ M (φ v) (fderiv ℝ φ v u) ∈ range (fderiv ℝ e q) := fun u => by
    have hl : HasDerivAt (fun r : ℝ => v + r • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
    have hγ := (hd.comp v hφd).comp_hasDerivAt_of_eq 0 hl (by simp)
    refine htan hγ.hasDerivWithinAt uniqueDiffWithinAt_univ (by simp) ?_
    rw [nhdsWithin_univ]
    have hc : ContinuousAt (fun r : ℝ => φ (v + r • u)) 0 :=
      ContinuousAt.comp (g := φ) (by simpa using hφd.continuousAt) hl.continuousAt
    filter_upwards [hl.continuousAt.preimage_mem_nhds (hφ.isOpen.mem_nhds (by simpa using hv)),
      hc.preimage_mem_nhds ((isOpen_Ioo.preimage continuous_snd).mem_nhds (by simpa using ht))]
      with r hr hr'
    exact (hTI _ _ (Ioo_subset_Icc_self hr')).1 (hφ.mapsTo hr)
  exact mem_pairs_of_wedge_pos h hq h0 he (hMd _ hsr) (hQ _ hpT ht) (hmem (1, 0)) (hmem (0, 1))
    (hφ.wedge_pos hv)

end FloerLinks.LinkedBall

end
