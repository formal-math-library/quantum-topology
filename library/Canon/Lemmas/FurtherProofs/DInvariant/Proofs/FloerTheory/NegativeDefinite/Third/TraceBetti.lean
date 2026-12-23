import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.TraceClass

/-!
# The second Betti number of a trace

In the trace of a two-handle the complement of the cocore deforms into the top of the cylinder,
so on a rational homology sphere it has no rational class of degree two, and the open handle less
the cocore deforms onto a circle.  By Mayer-Vietoris the classes of degree two are the multiples
of one.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.finrank_secondCohomology_eq_one`: the rank,
  over `ℤ`. -/

open Set Metric Topology AlgebraicTopology Module

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

open FloerTheory.NegativeDefinite.TraceSquare

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}

/-- A point of the handle off the cocore pushed towards the attaching region. -/
def pushOut (t : ℝ) (q : Plane × Plane) : Plane × Plane :=
  (((1 - t) + t * ‖q.1‖⁻¹) • q.1, q.2)

theorem norm_pushOut (t : I) {q : Plane × Plane} (h0 : q.1 ≠ 0) :
    ‖(pushOut t q).1‖ = (1 - (t : ℝ)) * ‖q.1‖ + t := by
  have hn : 0 < ‖q.1‖ := norm_pos_iff.2 h0
  rw [pushOut, norm_smul, Real.norm_of_nonneg (add_nonneg (sub_nonneg.2 t.2.2)
    (mul_nonneg t.2.1 (inv_nonneg.2 hn.le))), add_mul, mul_assoc, inv_mul_cancel₀ hn.ne', mul_one]

theorem pushOut_mem (t : I) {q : Plane × Plane} (h0 : q.1 ≠ 0) (hq : q ∈ fullHandle) :
    pushOut t q ∈ fullHandle ∧ (pushOut t q).1 ≠ 0 := by
  have hn : 0 < ‖q.1‖ := norm_pos_iff.2 h0
  have h1 := mem_closedBall_zero_iff.1 hq.1
  refine ⟨⟨mem_closedBall_zero_iff.2 ?_, hq.2⟩, fun h' => ?_⟩
  · rw [norm_pushOut t h0]
    nlinarith [t.2.1, t.2.2]
  · have h2 := norm_pushOut t h0
    rw [h', norm_zero] at h2
    rcases eq_or_lt_of_le t.2.1 with h3 | h3 <;> nlinarith [t.2.2]

/-- The complement of the cocore deforms into the top of the cylinder. -/
theorem exists_homotopic_top (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) :
    ∃ (r : C(↥(cocoreCompl h), M.carrier)) (i : C(M.carrier, ↥(cocoreCompl h))),
      (i.comp r).Homotopic (ContinuousMap.id _) := by
  classical
  have : CompactSpace ↥fullHandle := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hE : IsClosedEmbedding fun q : ↥fullHandle => h q :=
    hS.2.1.domRestrict.isClosedEmbedding hS.2.2.1.injective
  let e := hE.isEmbedding.toHomeomorph
  let d := hS.1.isEmbedding.toHomeomorph
  have hrange : ∀ v : W.carrier, v ∉ range c → v ∈ range fun q : ↥fullHandle => h q :=
      fun v hv => by
    obtain ⟨q, hq, hqv⟩ :=
      (hS.2.2.2.1.symm ▸ mem_univ v : v ∈ range c ∪ h '' fullHandle).resolve_left hv
    exact ⟨⟨q, hq⟩, hqv⟩
  have hne : ∀ (q : ↥fullHandle), h q ∈ cocoreCompl h → (q : Plane × Plane).1 ≠ 0 :=
    fun q hq h0 => hq ⟨q, ⟨h0, q.2.2⟩, rfl⟩
  have hoff : ∀ q, q ∈ fullHandle → q.1 ≠ 0 → h q ∈ cocoreCompl h := fun q hq h0 ⟨p, hp, hpq⟩ =>
    h0 (hS.2.2.1 (openHandle_subset (cocore_subset_openHandle hp)) hq hpq ▸ hp.1)
  -- the deformation on the two closed parts
  let F : I × ↥(cocoreCompl h) → W.carrier := fun p =>
    if hp : (p.2 : W.carrier) ∈ range c then p.2
    else h (pushOut p.1 (e.symm ⟨p.2, hrange _ hp⟩).1)
  have hfix : ∀ (t : I) (q : ↥fullHandle), h q ∈ range c → pushOut t q = (q : Plane × Plane) := by
    rintro t q ⟨z, hz⟩
    have h1 : ‖(q : Plane × Plane).1‖ = 1 := hS.2.2.2.2.2.1 z q q.2 hz
    simp [pushOut, h1]
  have hFB : ∀ (p : I × ↥(cocoreCompl h))
      (hp : (p.2 : W.carrier) ∈ range fun q : ↥fullHandle => h q),
      F p = h (pushOut p.1 (e.symm ⟨p.2, hp⟩).1) := by
    intro p hp
    by_cases hc : (p.2 : W.carrier) ∈ range c
    · have he : h (e.symm ⟨p.2, hp⟩).1 = p.2 := congrArg Subtype.val (e.apply_symm_apply ⟨p.2, hp⟩)
      simp only [F, dif_pos hc]
      rw [hfix p.1 _ (he.symm ▸ hc), he]
    · simp only [F, dif_neg hc]
  have hF : Continuous F := by
    have hA : IsClosed {p : I × ↥(cocoreCompl h) | (p.2 : W.carrier) ∈ range c} :=
      hS.1.isClosed_range.preimage (continuous_subtype_val.comp continuous_snd)
    have hB : IsClosed
        {p : I × ↥(cocoreCompl h) | (p.2 : W.carrier) ∈ range fun q : ↥fullHandle => h q} :=
      hE.isClosed_range.preimage (continuous_subtype_val.comp continuous_snd)
    have h1 : ContinuousOn F {p | (p.2 : W.carrier) ∈ range c} :=
      (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp => dif_pos hp
    have h2 : ContinuousOn F
        {p | (p.2 : W.carrier) ∈ range fun q : ↥fullHandle => h q} := by
      rw [continuousOn_iff_continuous_domRestrict]
      let B := {p : I × ↥(cocoreCompl h) | (p.2 : W.carrier) ∈ range fun q : ↥fullHandle => h q}
      have hz : Continuous fun p : B => ((e.symm ⟨p.1.2, p.2⟩).1 : Plane × Plane) :=
        continuous_subtype_val.comp (e.symm.continuous.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
      have hz0 : ∀ p : B, (e.symm ⟨p.1.2, p.2⟩).1.1 ≠ 0 := fun p => hne _ (by
        rw [show h (e.symm ⟨p.1.2, p.2⟩).1 = p.1.2 from
          congrArg Subtype.val (e.apply_symm_apply ⟨p.1.2, p.2⟩)]
        exact p.1.2.2)
      have ht : Continuous fun p : B => ((p.1.1 : I) : ℝ) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hn : Continuous fun p : B => ‖(e.symm ⟨p.1.2, p.2⟩).1.1‖⁻¹ :=
        hz.fst.norm.inv₀ fun p => norm_ne_zero_iff.2 (hz0 p)
      refine (hS.2.1.comp_continuous
        ((((continuous_const.sub ht).add (ht.mul hn)).smul hz.fst).prodMk
        hz.snd) fun p => (pushOut_mem p.1.1 (hz0 p) (e.symm ⟨p.1.2, p.2⟩).2).1).congr fun p => ?_
      exact (hFB p.1 p.2).symm
    refine continuousOn_univ.1 ((h1.union_of_isClosed h2 hA hB).mono fun p _ => ?_)
    exact (em ((p.2 : W.carrier) ∈ range c)).imp_right (hrange _)
  have hFV : ∀ p, F p ∈ cocoreCompl h := fun p => by
    by_cases hp : (p.2 : W.carrier) ∈ range c
    · simp only [F, dif_pos hp]; exact p.2.2
    · have he : h (e.symm ⟨p.2, hrange _ hp⟩).1 = p.2 :=
        congrArg Subtype.val (e.apply_symm_apply ⟨p.2, hrange _ hp⟩)
      have h0 := hne _ (he ▸ p.2.2)
      have hm := pushOut_mem p.1 h0 (e.symm ⟨p.2, hrange _ hp⟩).2
      simp only [F, dif_neg hp]
      exact hoff _ hm.1 hm.2
  have hend : ∀ v, F (1, v) ∈ range c := fun v => by
    by_cases hp : (v : W.carrier) ∈ range c
    · simp only [F, dif_pos hp]; exact hp
    · have he : h (e.symm ⟨v, hrange _ hp⟩).1 = v :=
        congrArg Subtype.val (e.apply_symm_apply ⟨v, hrange _ hp⟩)
      have h0 := hne _ (he ▸ v.2)
      have hm := pushOut_mem 1 h0 (e.symm ⟨v, hrange _ hp⟩).2
      have h1 := norm_pushOut 1 h0
      simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add] at h1
      simp only [F, dif_neg hp]
      exact ⟨_, (apply_attach hS ⟨_, mem_sphere_zero_iff_norm.2 h1⟩ ⟨_, hm.1.2⟩).symm⟩
  let proj : C(↥(cocoreCompl h), M.carrier × I) := ⟨fun v => d.symm ⟨F (1, v), hend v⟩,
    d.symm.continuous.comp ((hF.comp (Continuous.prodMk_right (1 : I))).subtype_mk _)⟩
  have hcV : ∀ z, c z ∈ cocoreCompl h := fun z ⟨q, hq, hqz⟩ =>
    handle_notMem_range hS (cocore_subset_openHandle hq) ⟨z, hqz.symm⟩
  let cyl : C(M.carrier × I, ↥(cocoreCompl h)) :=
    ⟨fun z => ⟨c z, hcV z⟩, hS.1.continuous.subtype_mk _⟩
  let slide : C(M.carrier × I, M.carrier × I) :=
    ⟨fun z => (z.1, 1), continuous_fst.prodMk continuous_const⟩
  refine ⟨ContinuousMap.fst.comp proj, cyl.comp ⟨fun x => (x, 1), Continuous.prodMk_left 1⟩, ?_⟩
  have hslide : slide.Homotopic (ContinuousMap.id _) := by
    let g : I × (M.carrier × I) → I := fun p =>
      ⟨(1 - (p.1 : ℝ)) + p.1 * p.2.2, ⟨by nlinarith [p.1.2.1, p.1.2.2, p.2.2.2.1],
        by nlinarith [p.1.2.1, p.1.2.2, p.2.2.2.2]⟩⟩
    refine ⟨⟨⟨fun p => (p.2.1, g p), (continuous_fst.comp continuous_snd).prodMk
      (Continuous.subtype_mk (by fun_prop) _)⟩, fun z => ?_, fun z => ?_⟩⟩ <;>
      simp [g, slide]
  have hcp : (cyl.comp proj).Homotopic (ContinuousMap.id _) := by
    let H : C(I × ↥(cocoreCompl h), ↥(cocoreCompl h)) := ⟨fun p => ⟨F p, hFV p⟩, hF.subtype_mk _⟩
    refine ContinuousMap.Homotopic.symm ⟨⟨H, fun v => Subtype.ext ?_, fun v => Subtype.ext ?_⟩⟩
    · show F (0, v) = (v : W.carrier)
      by_cases hp : (v : W.carrier) ∈ range c
      · simp only [F, dif_pos hp]
      · simp only [F, dif_neg hp]
        simp only [pushOut, Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨v, hrange _ hp⟩)
    · show F (1, v) = c (proj v)
      exact (congrArg Subtype.val (d.apply_symm_apply ⟨F (1, v), hend v⟩)).symm
  exact (((ContinuousMap.Homotopic.refl cyl).comp hslide).comp
    (ContinuousMap.Homotopic.refl proj)).trans hcp

/-- The model of the open handle less the cocore. -/
@[reducible]
def puncturedHandle : Set (Plane × Plane) := (ball (0 : Plane) 1 \ {0}) ×ˢ closedBall 0 1

theorem puncturedHandle_subset : puncturedHandle ⊆ openHandle :=
  prod_mono sdiff_subset subset_rfl

/-- The punctured handle deforms onto a circle. -/
theorem exists_homotopic_circle :
    ∃ (ρ : C(↥puncturedHandle, Circle)) (l : C(Circle, ↥puncturedHandle)),
      (l.comp ρ).Homotopic (ContinuousMap.id _) := by
  have hn : ∀ p : ↥puncturedHandle, 0 < ‖p.1.1‖ := fun p => norm_pos_iff.2 p.2.1.2
  have hc : Continuous fun p : ↥puncturedHandle => p.1.1 :=
    continuous_fst.comp continuous_subtype_val
  let ρ : C(↥puncturedHandle, Circle) :=
    ⟨fun p => ⟨planeOfComplex.symm (‖p.1.1‖⁻¹ • p.1.1), mem_sphere_zero_iff_norm.2 (by
        rw [planeOfComplex.symm.norm_map, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (hn p).ne'])⟩,
      Continuous.subtype_mk (planeOfComplex.symm.continuous.comp
        ((hc.norm.inv₀ fun p => (hn p).ne').smul hc)) _⟩
  have hu : ∀ u : Circle,
      ((1 / 2 : ℝ) • planeOfComplex (u : ℂ), (0 : Plane)) ∈ puncturedHandle := by
    intro u
    have hnu := norm_smul_planeOfComplex (by norm_num : (0 : ℝ) ≤ 1 / 2) u
    refine ⟨⟨mem_ball_zero_iff.2 (by rw [hnu]; norm_num), fun h0 => ?_⟩,
      mem_closedBall_self zero_le_one⟩
    rw [show (1 / 2 : ℝ) • planeOfComplex (u : ℂ) = 0 from h0, norm_zero] at hnu
    norm_num at hnu
  let l : C(Circle, ↥puncturedHandle) := ⟨fun u => ⟨_, hu u⟩,
    ((continuous_planeOfComplex.const_smul (1 / 2 : ℝ)).prodMk continuous_const).subtype_mk _⟩
  have hpos : ∀ (s : I) (p : ↥puncturedHandle), 0 < (s : ℝ) + (1 - s) / 2 * ‖p.1.1‖⁻¹ :=
      fun s p => by
    rcases eq_or_lt_of_le s.2.1 with hs | hs
    · rw [← hs]; simpa using hn p
    · exact add_pos_of_pos_of_nonneg hs
        (mul_nonneg (div_nonneg (sub_nonneg.2 s.2.2) zero_le_two) (inv_nonneg.2 (hn p).le))
  have hmem : ∀ (s : I) (p : ↥puncturedHandle),
      (((s : ℝ) + (1 - s) / 2 * ‖p.1.1‖⁻¹) • p.1.1, (s : ℝ) • p.1.2) ∈ puncturedHandle :=
      fun s p => by
    refine ⟨⟨mem_ball_zero_iff.2 ?_, fun h0 => ?_⟩, mem_closedBall_zero_iff.2 ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (hpos s p).le, add_mul, mul_assoc,
        inv_mul_cancel₀ (hn p).ne', mul_one]
      have h1 := mem_ball_zero_iff.1 p.2.1.1
      rcases eq_or_lt_of_le s.2.1 with hs | hs
      · rw [← hs]; norm_num
      · nlinarith [mul_pos hs (sub_pos.2 h1), s.2.2]
    · exact (smul_eq_zero.1 h0).elim (hpos s p).ne' p.2.1.2
    · rw [norm_smul, Real.norm_of_nonneg s.2.1]
      exact mul_le_one₀ s.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 p.2.2)
  have hs : Continuous fun q : I × ↥puncturedHandle => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hK : Continuous fun q : I × ↥puncturedHandle =>
      (((q.1 : ℝ) + (1 - q.1) / 2 * ‖q.2.1.1‖⁻¹) • q.2.1.1, (q.1 : ℝ) • q.2.1.2) :=
    ((hs.add (((continuous_const.sub hs).div_const 2).mul
      ((hc.comp continuous_snd).norm.inv₀ fun q => (hn q.2).ne'))).smul
      (hc.comp continuous_snd)).prodMk
      (hs.smul (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  refine ⟨ρ, l, ⟨⟨⟨fun q => ⟨_, hmem q.1 q.2⟩, hK.subtype_mk _⟩,
    fun p => Subtype.ext ?_, fun p => Subtype.ext ?_⟩⟩⟩
  · show ((((0 : I) : ℝ) + (1 - ((0 : I) : ℝ)) / 2 * ‖p.1.1‖⁻¹) • p.1.1, ((0 : I) : ℝ) • p.1.2) =
      ((1 / 2 : ℝ) • planeOfComplex (planeOfComplex.symm (‖p.1.1‖⁻¹ • p.1.1)), (0 : Plane))
    rw [planeOfComplex.apply_symm_apply, smul_smul, Set.Icc.coe_zero, zero_smul, zero_add,
      sub_zero]
  · simp

/-- Coordinates on the open handle less the cocore. -/
theorem exists_overlap_section (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) :
    ∃ (i : C(↥puncturedHandle, ↥(range (handleMap hS) ∩ cocoreCompl h)))
      (p : C(↥(range (handleMap hS) ∩ cocoreCompl h), ↥puncturedHandle)),
      i.comp p = ContinuousMap.id _ := by
  let e := (isOpenEmbedding_handle hS).isEmbedding.toHomeomorph
  have hoff : ∀ q : ↥puncturedHandle, h q ∈ cocoreCompl h := fun q ⟨p, hp, hpq⟩ =>
    q.2.1.2 ((congrArg Prod.fst (hS.2.2.1 (openHandle_subset (cocore_subset_openHandle hp))
      (openHandle_subset (puncturedHandle_subset q.2)) hpq)).symm.trans hp.1)
  let i : C(↥puncturedHandle, ↥(range (handleMap hS) ∩ cocoreCompl h)) :=
    ⟨fun q => ⟨h q, ⟨⟨q, puncturedHandle_subset q.2⟩, rfl⟩, hoff q⟩,
      (hS.2.1.comp_continuous continuous_subtype_val fun q =>
        openHandle_subset (puncturedHandle_subset q.2)).subtype_mk _⟩
  have hin : ∀ v : ↥(range (handleMap hS) ∩ cocoreCompl h),
      (e.symm ⟨v, v.2.1⟩).1 ∈ puncturedHandle := fun v =>
    ⟨⟨(e.symm ⟨v, v.2.1⟩).2.1, fun h0 => v.2.2 ⟨(e.symm ⟨v, v.2.1⟩).1,
      ⟨h0, (e.symm ⟨v, v.2.1⟩).2.2⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, v.2.1⟩)⟩⟩,
      (e.symm ⟨v, v.2.1⟩).2.2⟩
  refine ⟨i, ⟨fun v => ⟨_, hin v⟩, (continuous_subtype_val.comp (e.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩, ?_⟩
  refine ContinuousMap.ext fun v => Subtype.ext ?_
  show h (e.symm ⟨v, v.2.1⟩).1 = v
  exact congrArg Subtype.val (e.apply_symm_apply ⟨v, v.2.1⟩)

/-- The classes of degree one of the open handle less the cocore are the multiples of one. -/
theorem exists_forall_smul_eq_overlap (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) :
    ∃ g₀ : singularCohomologyB ℚ ↥(range (handleMap hS) ∩ cocoreCompl h) ℚ 1,
      ∀ g, ∃ x : ℚ, g = x • g₀ := by
  obtain ⟨i, p, hip⟩ := exists_overlap_section hS
  obtain ⟨ρ, l, hl⟩ := exists_homotopic_circle
  let E := singularCohomologyOneCircle ℚ ℚ
  refine ⟨singularCohomologyB.map ℚ ℚ 1 p (singularCohomologyB.map ℚ ℚ 1 ρ (E.symm 1)),
    fun g => ⟨E (singularCohomologyB.map ℚ ℚ 1 l (singularCohomologyB.map ℚ ℚ 1 i g)), ?_⟩⟩
  rw [← map_smul, ← map_smul, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply,
    singularCohomologyB.map_map (f := ρ) (g := l), singularCohomologyB.map_eq_of_homotopic ℚ ℚ 1 hl,
    singularCohomologyB.map_id, LinearMap.id_apply, singularCohomologyB.map_map, hip,
    singularCohomologyB.map_id, LinearMap.id_apply]

/-- **The second Betti number of a trace** on a rational homology sphere is one. -/
theorem finrank_secondCohomology_eq_one (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 1 := by
  rw [finrank_singularCohomologyB_int_of_compactSpace (𝓡∂ 4) W.carrier 1]
  have hV := isOpen_cocoreCompl hS
  have hUV := union_cocoreCompl hS
  have hU := (isOpenEmbedding_handle hS).isOpen_range
  have hU2 : Subsingleton (singularCohomologyB ℚ ↥(range (handleMap hS)) ℚ (1 + 1)) := by
    have := contractibleSpace_handle hS
    exact subsingleton_singularCohomology_of_contractibleSpace (R := ℚ) (A := ℚ)
      (X := ↥(range (handleMap hS))) (by norm_num)
  have hV2 : Subsingleton (singularCohomologyB ℚ ↥(cocoreCompl h) ℚ (1 + 1)) := by
    obtain ⟨r, i, hri⟩ := exists_homotopic_top hS
    have := hM.subsingleton_singularCohomologyB_two M.orientation
    refine subsingleton_of_forall_eq 0 fun β => ?_
    rw [← LinearMap.id_apply (R := ℚ) β, ← singularCohomologyB.map_id ℚ ℚ (1 + 1),
      ← singularCohomologyB.map_eq_of_homotopic ℚ ℚ (1 + 1) hri, ← singularCohomologyB.map_map,
      Subsingleton.elim (singularCohomologyB.map ℚ ℚ (1 + 1) i β) 0, map_zero]
  obtain ⟨g₀, hg₀⟩ := exists_forall_smul_eq_overlap hS
  obtain ⟨γ₀, hγ₀⟩ := IsMayerVietorisLift.exists_left hU hV hUV g₀
  have hspan : ∀ γ : singularCohomologyB ℚ W.carrier ℚ (1 + 1), ∃ x : ℚ, x • γ₀ = γ := fun γ => by
    obtain ⟨g, hg⟩ := IsMayerVietorisLift.exists_right γ
      (Subsingleton.elim (α := singularCohomologyB ℚ ↥(range (handleMap hS)) ℚ (1 + 1)) _ _)
      (Subsingleton.elim (α := singularCohomologyB ℚ ↥(cocoreCompl h) ℚ (1 + 1)) _ _)
    obtain ⟨x, hx⟩ := hg₀ g
    refine ⟨x, (sub_eq_zero.1 (IsMayerVietorisLift.eq_zero hU hV hUV 0 0 ?_)).symm⟩
    have := hg.add (hγ₀.smul (-x))
    rw [hx, neg_smul, neg_smul, add_neg_cancel] at this
    rwa [map_zero, map_zero, add_zero, sub_eq_add_neg]
  obtain ⟨γ, hγ⟩ := exists_class_ne_zero hS hM
  obtain ⟨x, rfl⟩ := hspan γ
  exact finrank_eq_one γ₀ (fun h0 => hγ (by rw [h0, smul_zero])) hspan

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
