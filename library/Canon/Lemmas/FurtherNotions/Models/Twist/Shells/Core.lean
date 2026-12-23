/-
Diagrams with radial collars and the same points.
-/
import Canon.Models.StatementNotions.Shapes.Carried
import Canon.Lemmas.FurtherNotions.Models.Twist.Shells.Cut
import Canon.Lemmas.Lasagna.Twist.Shells.Angles
import Canon.Lemmas.Lasagna.Twist.Shells.Straighten

/-!
# Diagrams with radial collars and the same points

Let an algebra ignore the framings of all links, and let two diagrams with one centred ball have
the same points, a product with a segment near both ends.  If every function without zeros on the
surface that is `1` on the boundary has an angle, the two framings differ by a turning supported in
the collars, so the middle parts agree and the collars act by the identity.

## Main results

* `Lasagna.Theory.totalMap_eq_of_isIsotopicRel`: isotopic diagrams have the same map.
* `Lasagna.Diagram.exists_middle`: the part between two radial collars.
* `Lasagna.Theory.totalMap_eq_of_collars`: diagrams with the same points have the same map.
-/

open scoped Manifold ContDiff DirectSum RealInnerProductSpace
open Metric Set Function Bundle

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {R : Type w} [CommRing R] {N : ℕ} {K K' : SphereLink}

/-- **Isotopic diagrams have the same map.** -/
theorem Theory.totalMap_eq_of_isIsotopicRel (A : Theory.{v} R N)
    {D D' : Diagram (fun _ : Unit => K) K'} (h : D.IsIsotopicRel D') :
    A.totalMap D = A.totalMap D' := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of]
  exact (A.evaluate_isotopic' D D' h (fun _ => d) fun _ => x).symm

namespace Diagram

/-- The tangent map of a scaling is injective. -/
theorem injective_tangentMap_smul {c : ℝ} (hc : c ≠ 0) :
    Injective (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => c • x) := by
  have e : ∀ a : TangentBundle (𝓡 4) E4, tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => c • x) a =
      ⟨c • a.proj, c • fibreVec a⟩ := fun a => by
    rw [tangentMap_euclidean_apply]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact DFunLike.congr_fun ((hasFDerivAt_id a.proj).const_smul c).fderiv (fibreVec a)
  intro a b h
  rw [e, e] at h
  exact Bundle.TotalSpace.ext (smul_right_injective E4 hc (congrArg TotalSpace.proj h))
    (heq_of_eq (smul_right_injective E4 hc (congrArg fibreVec h)))

/-- **The part between two radial collars.**  If the framing is radial at the inner ends of both
collars, the diagram has the map of the part between them. -/
theorem exists_middle {A : Theory.{v} R N} (hI : ∀ K : SphereLink, A.IgnoresFraming K)
    (F : Diagram (fun _ : Unit => K) K') {r ρ σ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρσ : ρ < σ)
    (hσ : σ < 1) (hb : ∀ p ∈ closedBall (0 : E4) 1, (F.ball ()).toFun p = r • p)
    (hin : ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc r ρ,
      t • (p : E4) ∈ F.surface.carrier ↔ p ∈ K.carrier)
    (hout : ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc σ 1,
      t • (p : E4) ∈ F.surface.carrier ↔ p ∈ K'.carrier)
    (hn : ∀ v ∈ K.framing,
      (⟨ρ • (v.proj : E4), ρ • sphereVec v⟩ : TangentBundle (𝓡 4) E4) ∈ F.surface.normal)
    (hn' : ∀ v ∈ K'.framing,
      (⟨σ • (v.proj : E4), σ • sphereVec v⟩ : TangentBundle (𝓡 4) E4) ∈ F.surface.normal) :
    ∃ D : Diagram (fun _ : Unit => K) K', A.totalMap F = A.totalMap D ∧
      (∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = (ρ / σ) • p) ∧
      (fun x : E4 => σ • x) '' D.surface.carrier =
        {x | x ∈ F.surface.carrier ∧ ρ ≤ ‖x‖ ∧ ‖x‖ ≤ σ} ∧
      Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => σ • x)
          (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => σ • x) '' D.surface.frames =
        {q | q ∈ F.surface.frames ∧ ρ ≤ ‖q.1.proj‖ ∧ ‖q.1.proj‖ ≤ σ} ∧
      tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => σ • x) '' D.surface.normal =
        {v | v ∈ F.surface.normal ∧ ρ ≤ ‖v.proj‖ ∧ ‖v.proj‖ ≤ σ} := by
  have hρ : 0 < ρ := hr.trans hrρ
  have hσ0 : 0 < σ := hρ.trans hρσ
  have hball : ∀ p : sphere (0 : E4) 1, ‖(p : E4)‖ = 1 := fun p =>
    mem_sphere_zero_iff_norm.1 p.2
  have hst : ∀ p ∈ closedBall (0 : E4) 1, Ball.standard.toFun p = (1 : ℝ) • p := fun p _ => by
    rw [one_smul]
    rfl
  have hnorm : ∀ (p : sphere (0 : E4) 1) (t : ℝ), 0 ≤ t → ‖t • (p : E4)‖ = t := fun p t ht => by
    rw [norm_smul, hball, mul_one, Real.norm_of_nonneg ht]
  -- the inner collar
  have hM : F.surface.Crosses (Ball.affine 0 ρ (hr.trans hrρ)) K := by
    refine Surface.crosses_centred _ (fun p => hin p ρ ⟨hrρ.le, le_rfl⟩) (fun v hv => ?_) hn
    obtain ⟨a, ha, hfr⟩ := ((F.crosses' ()).exists_centred hr hb).1 v hv
    exact F.surface.cone_mem_frames hr hrρ (fun p hp t ht => (hin p t ht).2 hp) hv
      ⟨le_rfl, hrρ.le⟩ ha hfr ρ ⟨hrρ.le, le_rfl⟩
  obtain ⟨D₁, D₂, hmap, hb₁, hb₂, hc₁, -, -, hc₂, hf₂, hn₂⟩ :=
    F.exists_cut A hr hrρ (hρσ.trans hσ) hb hM
  have hcyl₁ : D₁.IsCylinder := by
    refine ⟨r / ρ, div_pos hr hρ, (div_lt_one hρ).2 hrρ, hb₁, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨hxF, hxρ⟩ := hc₁.subset (mem_image_of_mem _ hx)
      have hrx := F.le_norm_of_mem_carrier hr hb hxF
      obtain ⟨p, hp⟩ := exists_smul_sphere (norm_ne_zero_iff.1 (hr.trans_le hrx).ne')
      refine ⟨p, (hin p _ ⟨hrx, hxρ⟩).1 (hp ▸ hxF), ‖ρ • x‖ / ρ,
        ⟨div_le_div_of_nonneg_right hrx hρ.le, (div_le_one hρ).2 hxρ⟩,
        smul_right_injective E4 hρ.ne' ?_⟩
      simp only
      rw [smul_smul, mul_div_cancel₀ _ hρ.ne', ← hp]
    · rintro ⟨p, hp, t, ht, rfl⟩
      have ht' : ρ * t ∈ Icc r ρ :=
        ⟨mul_comm t ρ ▸ (div_le_iff₀ hρ).1 ht.1, mul_le_of_le_one_right hρ.le ht.2⟩
      have hmem : ρ • t • (p : E4) ∈ {x | x ∈ F.surface.carrier ∧ ‖x‖ ≤ ρ} := by
        rw [smul_smul]
        exact ⟨(hin p _ ht').2 hp, (hnorm p _ (hr.le.trans ht'.1)).trans_le ht'.2⟩
      obtain ⟨y, hy, he⟩ := hc₁.symm.subset hmem
      exact smul_right_injective E4 hρ.ne' he ▸ hy
  -- the outer collar
  have hM' : D₂.surface.Crosses (Ball.affine 0 σ (hρ.trans hρσ)) K' := by
    refine Surface.crosses_centred _ (fun p => ?_) (fun v hv => ?_) fun v hv => ?_
    · rw [hc₂]
      exact ⟨fun h => (hout p σ ⟨le_rfl, hσ.le⟩).1 h.1,
        fun h => ⟨(hout p σ ⟨le_rfl, hσ.le⟩).2 h, (hnorm p σ hσ0.le).symm ▸ hρσ.le⟩⟩
    · obtain ⟨a, ha, hfr⟩ := (F.crosses_standard'.exists_centred one_pos hst).1 v hv
      rw [hf₂]
      exact ⟨F.surface.cone_mem_frames hσ0 hσ (fun p hp t ht => (hout p t ht).2 hp) hv
        ⟨hσ.le, le_rfl⟩ ha hfr σ ⟨le_rfl, hσ.le⟩, (hnorm _ σ hσ0.le).symm ▸ hρσ.le⟩
    · rw [hn₂]
      exact ⟨hn' v hv, (hnorm _ σ hσ0.le).symm ▸ hρσ.le⟩
  obtain ⟨D, D₃, hmap', hbD, hb₃, hcD, hfD, hnD, hc₃, -, -⟩ :=
    D₂.exists_cut A hρ hρσ hσ (fun p _ => hb₂ p) hM'
  have hcyl₃ : D₃.IsCylinder := by
    refine ⟨σ, hσ0, hσ, fun p _ => hb₃ p, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨hx₂, hσx⟩ := hc₃.subset hx
      obtain ⟨hxF, -⟩ := hc₂.subset hx₂
      obtain ⟨p, hp⟩ := exists_smul_sphere (norm_ne_zero_iff.1 (hσ0.trans_le hσx).ne')
      have ht : ‖x‖ ∈ Icc σ 1 := ⟨hσx, mem_closedBall_zero_iff.1 (F.carrier_subset' hxF)⟩
      exact ⟨p, (hout p _ ht).1 (hp ▸ hxF), _, ht, hp⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      have hn0 := hnorm p t (hσ0.le.trans ht.1)
      refine hc₃.symm.subset ⟨hc₂.symm.subset ⟨(hout p t ht).2 hp, ?_⟩, ?_⟩
      · rw [hn0]
        exact hρσ.le.trans ht.1
      · rw [hn0]
        exact ht.1
  refine ⟨D, ?_, hbD, ?_, ?_, ?_⟩
  · rw [hmap, hmap', (hI K).totalMap_eq_id hcyl₁, (hI K').totalMap_eq_id hcyl₃,
      LinearMap.comp_id, LinearMap.id_comp]
  · rw [hcD, hc₂]
    exact Set.ext fun x => and_assoc
  · rw [hfD, hf₂]
    exact Set.ext fun x => and_assoc
  · rw [hnD, hn₂]
    exact Set.ext fun x => and_assoc

end Diagram

/-- **Diagrams with the same points have the same map.** -/
theorem Theory.totalMap_eq_of_collars {A : Theory.{v} R N}
    (hI : ∀ K : SphereLink, A.IgnoresFraming K) (E E' : Diagram (fun _ : Unit => K) K') {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p)
    (hb' : ∀ p ∈ closedBall (0 : E4) 1, (E'.ball ()).toFun p = r • p)
    (hc : E.surface.carrier = E'.surface.carrier)
    (hang : HasAngles E.surface.carrier E.surface.boundary)
    (hin : ∃ δ > (0 : ℝ), ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc r (r + δ),
      t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K.carrier)
    (hout : ∃ δ > (0 : ℝ), ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc (1 - δ) 1,
      t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K'.carrier) :
    A.totalMap E = A.totalMap E' := by
  obtain ⟨δ₁, hδ₁, hin⟩ := hin
  obtain ⟨δ₂, hδ₂, hout⟩ := hout
  set δ := min (min δ₁ δ₂) ((1 - r) / 3) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by linarith)
  have hδa : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ ≤ (1 - r) / 3 := min_le_right _ _
  have hinδ : ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc r (r + δ),
      t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K.carrier := fun p t ht =>
    hin p t ⟨ht.1, by linarith [ht.2]⟩
  have houtδ : ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc (1 - δ) 1,
      t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K'.carrier := fun p t ht =>
    hout p t ⟨by linarith [ht.1], ht.2⟩
  have hst : ∀ p ∈ closedBall (0 : E4) 1, Ball.standard.toFun p = (1 : ℝ) • p := fun p _ => by
    rw [one_smul]
    rfl
  have hball : ∀ p : sphere (0 : E4) 1, ‖(p : E4)‖ = 1 := fun p =>
    mem_sphere_zero_iff_norm.1 p.2
  -- the boundary
  have hbd : E.surface.boundary = (fun p : sphere (0 : E4) 1 => (1 : ℝ) • (p : E4)) '' K'.carrier ∪
      (fun p : sphere (0 : E4) 1 => r • (p : E4)) '' K.carrier := by
    rw [E.boundary_eq', show (⋃ i, (E.ball i).sphereMap '' K.carrier) =
      (E.ball ()).sphereMap '' K.carrier from iSup_unique _]
    exact congrArg₂ _ (image_congr fun p _ => hst p (sphere_subset_closedBall p.2))
      (image_congr fun p _ => hb p (sphere_subset_closedBall p.2))
  have hbd' : E'.surface.boundary = E.surface.boundary := by
    rw [E.boundary_eq', E'.boundary_eq']
    exact congrArg _ (iUnion_congr fun i => image_congr fun p _ => by
      rw [show (E'.ball i).sphereMap p = r • (p : E4) from hb' p (sphere_subset_closedBall p.2),
        show (E.ball i).sphereMap p = r • (p : E4) from hb p (sphere_subset_closedBall p.2)])
  -- the positive bases
  have hf : E.surface.frames = E'.surface.frames := by
    refine Surface.frames_eq_of_side hc fun x hx => ?_
    obtain ⟨P, hP, hPc, hxP, z, hzP, hzB⟩ := hang.meets x hx
    have key : ∀ (s : ℝ) (M : SphereLink), 0 < s →
        (∀ v ∈ M.tangents, ∃ a : E4, 0 < ⟪a, (v.proj : E4)⟫ ∧
          ((⟨s • (v.proj : E4), a⟩ : TangentBundle (𝓡 4) E4),
            (⟨s • (v.proj : E4), s • sphereVec v⟩ : TangentBundle (𝓡 4) E4)) ∈
              E.surface.frames) →
        (∀ v ∈ M.tangents, ∃ a : E4, 0 < ⟪a, (v.proj : E4)⟫ ∧
          ((⟨s • (v.proj : E4), a⟩ : TangentBundle (𝓡 4) E4),
            (⟨s • (v.proj : E4), s • sphereVec v⟩ : TangentBundle (𝓡 4) E4)) ∈
              E'.surface.frames) →
        z ∈ (fun p : sphere (0 : E4) 1 => s • (p : E4)) '' M.carrier →
        ∃ C ⊆ E.surface.carrier, IsPreconnected C ∧ x ∈ C ∧
          ∃ q ∈ E.surface.frames, ∃ q' ∈ E'.surface.frames, q'.2 = q.2 ∧ q.2.proj ∈ C ∧
            ∃ ℓ : E4 →ₗ[ℝ] ℝ, ℓ q.2.2 = 0 ∧ 0 < ℓ q.1.2 ∧ 0 < ℓ q'.1.2 := by
      intro s M _ h h' hz
      obtain ⟨p, hp, rfl⟩ := hz
      obtain ⟨v, hv, rfl⟩ := id hp
      obtain ⟨a, ha, hq⟩ := h v hv
      obtain ⟨a', ha', hq'⟩ := h' v hv
      refine ⟨P, hP, hPc, hxP, _, hq, _, hq', rfl, hzP, innerₛₗ ℝ (v.proj : E4), ?_,
        ha.trans_eq (real_inner_comm _ _), ha'.trans_eq (real_inner_comm _ _)⟩
      show ⟪(v.proj : E4), s • sphereVec v⟫ = (0 : ℝ)
      rw [real_inner_smul_right]
      exact mul_eq_zero.2 (.inr (inner_sphereVec v))
    rcases hbd.subset hzB with hz | hz
    · exact key 1 K' one_pos (E.crosses_standard'.exists_centred one_pos hst).1
        (E'.crosses_standard'.exists_centred one_pos hst).1 hz
    · exact key r K hr ((E.crosses' ()).exists_centred hr hb).1
        ((E'.crosses' ()).exists_centred hr hb').1 hz
  obtain ⟨E₀, β, hβ, hβδ, hball₀, hc₀, hb₀, hf₀, hiso₀, hn₁, hn₂⟩ :=
    E.exists_radial_collars hr hδ (by linarith) hb hinδ houtδ
  rw [A.totalMap_eq_of_isIsotopicRel hiso₀]
  have hb₀' : ∀ p ∈ closedBall (0 : E4) 1, (E₀.ball ()).toFun p = r • p := fun p hp =>
    hball₀ ▸ hb p hp
  obtain ⟨n, hnc, hn, hnt⟩ := E₀.surface.exists_framingField
  obtain ⟨m, hms, hm⟩ := E₀.surface.exists_partner hnc hnt
  obtain ⟨n', hn'c, hn', hn't⟩ := E'.surface.exists_framingField
  have hcE' : E'.surface.carrier = E₀.surface.carrier := hc.symm.trans hc₀.symm
  have hfE' : E'.surface.frames = E₀.surface.frames := hf.symm.trans hf₀.symm
  obtain ⟨g, hgc, hg⟩ := E₀.surface.exists_code hm hnc hms.continuous.continuousOn
    (hcE' ▸ hn'c)
  have hne : ∀ x ∈ E₀.surface.carrier, g x ≠ 0 := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := E₀.surface.exists_frame hx
    exact hg.ne_zero hq (hn't q (hfE'.symm ▸ hq))
  -- on the boundary the framings agree
  have hend : ∀ x ∈ E.surface.boundary, x ∈ E₀.surface.carrier ∧ n' x = n x ∧
      (‖x‖ = r ∨ ‖x‖ = 1) := by
    intro x hx
    rcases hbd.subset hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
      obtain ⟨v, hv, rfl⟩ := SphereLink.exists_mem_framing _ hp
    · have h₀ := (E₀.crosses_standard'.exists_centred one_pos hst).2 v hv
      refine ⟨E₀.surface.proj_mem_carrier_of_mem_normal h₀, ?_, .inr (by simp [hball])⟩
      exact (Surface.field_eq_of_mem_normal hn'
        ((E'.crosses_standard'.exists_centred one_pos hst).2 v hv)).trans
          (Surface.field_eq_of_mem_normal hn h₀).symm
    · have h₀ := ((E₀.crosses' ()).exists_centred hr hb₀').2 v hv
      refine ⟨E₀.surface.proj_mem_carrier_of_mem_normal h₀, ?_, .inl ?_⟩
      · exact (Surface.field_eq_of_mem_normal hn' (((E'.crosses' ()).exists_centred hr hb').2 v hv)).trans
          (Surface.field_eq_of_mem_normal hn h₀).symm
      · rw [norm_smul, hball, mul_one, Real.norm_of_nonneg hr.le]
  have hg1 : ∀ x ∈ E.surface.boundary, g x = 1 := fun x hx => by
    obtain ⟨q, hq, hqx⟩ := E₀.surface.exists_frame (hend x hx).1
    rw [← hqx]
    exact hg.eq_one hm hq (hqx ▸ (hend x hx).2.1)
  obtain ⟨θ, hθc, hθ⟩ := hang.exists_angle g (hc₀ ▸ hgc) (hc₀ ▸ hne) hg1
  rw [← hc₀] at hθc hθ
  have hcos : ∀ x ∈ E.surface.boundary, Real.cos (θ x) = 1 := fun x hx =>
    cos_eq_one_of_eq_one (hg1 x hx) (hθ x (hend x hx).1).1
  have hclosed : IsClosed E.surface.boundary := by
    have hK : ∀ M : SphereLink, IsCompact M.carrier := fun M => by
      obtain ⟨k, ⟨h⟩⟩ := M.exists_homeomorph_carrier
      exact isCompact_iff_compactSpace.2 h.compactSpace
    rw [hbd]
    exact (((hK K').image (by fun_prop)).union ((hK K).image (by fun_prop))).isClosed
  obtain ⟨G, hG, hGθ⟩ := exists_contDiff_of_discrete hclosed
    (hθc.mono fun x hx => (hend x hx).1) hcos
  let w : E4 → ℝ := fun x => radialCut r (r + β) x + (1 - radialCut (1 - β) 1 x)
  let θ' : E4 → ℝ := fun x => w x * G x
  have hθ's : ContDiff ℝ ∞ θ' :=
    ((contDiff_radialCut _ _).add (contDiff_const.sub (contDiff_radialCut _ _))).mul hG
  have hw0 : ∀ x : E4, r + β ≤ ‖x‖ → ‖x‖ ≤ 1 - β → θ' x = 0 := fun x h₁ h₂ => by
    have e₁ := radialCut_eq_zero hr.le (by linarith : r < r + β) h₁
    have e₂ := radialCut_eq_one (b := 1) (by linarith) (by linarith : 1 - β < 1) h₂
    simp [θ', w, e₁, e₂]
  have hθ'b : ∀ x ∈ E.surface.boundary, θ' x = θ x := fun x hx => by
    rcases (hend x hx).2.2 with h | h
    · have e₁ := radialCut_eq_one hr.le (by linarith : r < r + β) h.le
      have e₂ := radialCut_eq_one (b := 1) (by linarith) (by linarith : 1 - β < 1)
        (show ‖x‖ ≤ 1 - β by linarith)
      simp [θ', w, e₁, e₂, hGθ hx]
    · have e₁ := radialCut_eq_zero hr.le (by linarith : r < r + β) (show r + β ≤ ‖x‖ by linarith)
      have e₂ := radialCut_eq_zero (a := 1 - β) (by linarith) (by linarith : 1 - β < 1) h.ge
      simp [θ', w, e₁, e₂, hGθ hx]
  have hturn : ∀ x : E4, Real.cos (θ' x) = 1 → Surface.turnField n m θ' x = n x := fun x h => by
    have hs : Real.sin (θ' x) = 0 := Real.sin_eq_zero_iff_cos_eq.2 (.inl h)
    simp [Surface.turnField, h, hs]
  obtain ⟨E₂, hball₂, hc₂, hb₂, hf₂, hn₂'⟩ := E₀.exists_turned hm hms hn hθ's fun x hx => by
    rw [hb₀] at hx
    exact hturn x (hθ'b x hx ▸ hcos x hx)
  have hiso : E'.IsIsotopicRel E₂ := by
    refine E'.isIsotopicRel_of_angle E₂ (fun _ p hp => (hb' p hp).trans ?_)
      (hcE'.trans hc₂.symm) (hfE'.trans hf₂.symm) hn' hn'c hn't (hcE'.symm ▸ hn₂')
      (fun q hq => hm q (hfE' ▸ hq)) (hcE'.symm ▸ hnc) hms.continuous.continuousOn
      (g := g) (hcE'.symm ▸ hgc) (fun q hq => hg q (hfE' ▸ hq)) (θ := θ) (hcE'.symm ▸ hθc)
      hθ's.continuous.continuousOn (hcE'.symm ▸ hθ) fun x hx => ?_
    · rw [hball₂]
      exact (hb₀' p hp).symm
    rw [hbd'] at hx
    refine ⟨(hθ'b x hx).symm, by rw [hg1 x hx, norm_one], (hend x hx).2.1.trans ?_⟩
    have hs : Real.sin (θ x) = 0 := Real.sin_eq_zero_iff_cos_eq.2 (.inl (hcos x hx))
    simp [Surface.turnField, hcos x hx, hs]
  rw [A.totalMap_eq_of_isIsotopicRel hiso]
  -- the middle parts agree
  have hmid : {v | v ∈ E₀.surface.normal ∧ r + β ≤ ‖v.proj‖ ∧ ‖v.proj‖ ≤ 1 - β} =
      {v | v ∈ E₂.surface.normal ∧ r + β ≤ ‖v.proj‖ ∧ ‖v.proj‖ ≤ 1 - β} := by
    rw [hn, hn₂']
    ext v
    constructor <;> rintro ⟨⟨x, hx, rfl⟩, h₁, h₂⟩ <;> refine ⟨⟨x, hx, ?_⟩, h₁, h₂⟩ <;>
      simp only [hturn x (by rw [hw0 x h₁ h₂, Real.cos_zero])]
  have hnorm : ∀ (p : sphere (0 : E4) 1) (t : ℝ), 0 ≤ t → ‖t • (p : E4)‖ = t := fun p t ht => by
    rw [norm_smul, hball, mul_one, Real.norm_of_nonneg ht]
  have hρσ : r + β < 1 - β := by linarith
  have hn₁r : ∀ v ∈ K.framing,
      (⟨(r + β) • (v.proj : E4), (r + β) • sphereVec v⟩ : TangentBundle (𝓡 4) E4) ∈
        E₂.surface.normal := fun v hv => by
    have hx := hnorm v.proj (r + β) (by linarith)
    exact (hmid.subset ⟨hn₁ v hv (r + β) ⟨by linarith, le_rfl⟩, hx.ge, hx.le.trans hρσ.le⟩).1
  have hn₂r : ∀ v ∈ K'.framing,
      (⟨(1 - β) • (v.proj : E4), (1 - β) • sphereVec v⟩ : TangentBundle (𝓡 4) E4) ∈
        E₂.surface.normal := fun v hv => by
    have hx := hnorm v.proj (1 - β) (by linarith)
    exact (hmid.subset ⟨hn₂ v hv (1 - β) ⟨le_rfl, by linarith⟩, hρσ.le.trans hx.ge, hx.le⟩).1
  obtain ⟨D, hD, hbD, hcD, hfD, hnD⟩ := E₀.exists_middle hI hr (by linarith) hρσ (by linarith) hb₀'
    (fun p t ht => hc₀ ▸ hinδ p t ⟨ht.1, by linarith [ht.2]⟩)
    (fun p t ht => hc₀ ▸ houtδ p t ⟨by linarith [ht.1], ht.2⟩)
    (fun v hv => hn₁ v hv (r + β) ⟨by linarith, le_rfl⟩)
    (fun v hv => hn₂ v hv (1 - β) ⟨le_rfl, by linarith⟩)
  obtain ⟨D', hD', hbD', hcD', hfD', hnD'⟩ := E₂.exists_middle hI hr (by linarith) hρσ
    (by linarith) (fun p hp => hball₂ ▸ hb₀' p hp)
    (fun p t ht => hc₂.symm ▸ hc₀ ▸ hinδ p t ⟨ht.1, by linarith [ht.2]⟩)
    (fun p t ht => hc₂.symm ▸ hc₀ ▸ houtδ p t ⟨by linarith [ht.1], ht.2⟩) hn₁r hn₂r
  have hσ0 : (1 - β) ≠ 0 := by linarith
  have hinj := Diagram.injective_tangentMap_smul hσ0
  have hcc : D.surface.carrier = D'.surface.carrier :=
    (smul_right_injective E4 hσ0).image_injective (hcD.trans (hc₂.symm ▸ hcD'.symm))
  have hff : D.surface.frames = D'.surface.frames :=
    (hinj.prodMap hinj).image_injective (hfD.trans (hf₂.symm ▸ hfD'.symm))
  have hnn : D.surface.normal = D'.surface.normal :=
    hinj.image_injective (hnD.trans (hmid.trans hnD'.symm))
  rw [hD, hD']
  refine (A.totalMap_eq_of_carried D D' (Diffeomorph.refl _ _ ∞)
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
    (fun _ _ => rfl) (fun p hp => (hbD p hp).trans (hbD' p hp).symm) ?_ ?_ ?_).symm
  · simpa [Diffeomorph.coe_refl] using hcc
  · simpa [tangentMap_id, Prod.map, Diffeomorph.coe_refl] using hff
  · simpa [tangentMap_id, Diffeomorph.coe_refl] using hnn

end Lasagna

end
