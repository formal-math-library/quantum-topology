/-
Cylinders over a link that negate its framing.
-/
import Canon.Lemmas.FurtherNotions.Models.Discs.DotPassage

/-!
# Half turns of framings

A cylinder over a framed link whose framing makes a full turn on its way out is cut where half of
the turn is made.  The inner part goes to the link with the negative framing; it acts injectively,
as the whole cylinder acts as the identity, and it carries dots to dots.

## Main results

* `StatementNotions.exists_cutCone`: the cylinder cut along a link.
* `StatementNotions.totalMap_comp_dotMap_cone`: dots pass through cylinders.
* `StatementNotions.exists_negatedLink`: the link with the negative framing.
* `StatementNotions.exists_halfTurn`: the half turn.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Module
open Lasagna

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {K K' : SphereLink}

/-- The norm of a point on a ray. -/
theorem norm_smul_sphere {t : ℝ} (ht : 0 ≤ t) (p : S3) : ‖t • (p : E4)‖ = t := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht]

/-- A point at a radius of the cone over a link lies on it if it is over the link. -/
theorem smul_mem_cone_iff {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc r 1) (p : S3) :
    t • (p : E4) ∈ K.cone r ↔ p ∈ K.carrier := by
  refine ⟨fun ⟨q, hq, s, hs, e⟩ => ?_, fun hp => ⟨p, hp, t, ht, rfl⟩⟩
  have h := congrArg norm e
  rw [norm_smul_sphere (hr.le.trans ht.1), norm_smul_sphere (hr.le.trans hs.1)] at h
  subst h
  rwa [Subtype.ext (smul_right_injective E4 (hr.trans_le ht.1).ne' e)]

/-- The boundary of the surface of a diagram with one centred ball lies on the two spheres. -/
theorem norm_eq_of_mem_boundary {D : Diagram (fun _ : Unit => K) K'} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = r • p) {x : E4}
    (hx : x ∈ D.surface.boundary) : ‖x‖ = r ∨ ‖x‖ = 1 := by
  rw [D.boundary_eq'] at hx
  rcases hx with ⟨p, -, rfl⟩ | hx
  · exact .inr (norm_eq_of_mem_sphere p)
  · obtain ⟨⟨⟩, p, -, rfl⟩ := mem_iUnion.1 hx
    exact .inl ((congrArg norm (hb p (sphere_subset_closedBall p.2))).trans
      (norm_smul_sphere hr p))

/-- **The cylinder cut along a link.**  If the algebra ignores the framing of the link, the part of
a cylinder over it between the inner sphere and a link with the same points acts injectively. -/
theorem exists_cutCone {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (hI : A.IgnoresFraming K) {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρ : ρ < 1)
    {G : Diagram (fun _ : Unit => K) K}
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (G.ball ()).toFun p = r • p)
    (hc : G.surface.carrier = K.cone r)
    (hM : G.surface.Crosses (Ball.affine 0 ρ (hr.trans hrρ)) K') :
    ∃ D : Diagram (fun _ : Unit => K) K', Injective (A.totalMap D) ∧
      (∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = (r / ρ) • p) ∧
      D.surface.carrier = K.cone (r / ρ) := by
  have hρ0 := hr.trans hrρ
  obtain ⟨D₁, D₂, hmap, hb₁, -, hc₁, -⟩ := G.exists_cut A hr hrρ hρ hb hM
  refine ⟨D₁, ?_, hb₁, ?_⟩
  · rw [hI.totalMap_eq_id ⟨r, hr, hrρ.trans hρ, hb, hc⟩] at hmap
    exact LeftInverse.injective (g := A.totalMap D₂) fun v => (LinearMap.congr_fun hmap v).symm
  · ext x
    have h : x ∈ D₁.surface.carrier ↔ ρ • x ∈ K.cone r ∧ ‖ρ • x‖ ≤ ρ := by
      rw [← hc]
      exact ((smul_right_injective E4 hρ0.ne').mem_set_image).symm.trans (Set.ext_iff.1 hc₁ _)
    rw [h]
    constructor
    · rintro ⟨⟨q, hq, t, ht, e⟩, hx⟩
      rw [e, norm_smul_sphere (hr.le.trans ht.1)] at hx
      refine ⟨q, hq, t / ρ, ⟨by gcongr; exact ht.1, (div_le_one hρ0).2 hx⟩,
        smul_right_injective E4 hρ0.ne' ?_⟩
      simp only
      rw [e, smul_smul, mul_div_cancel₀ _ hρ0.ne']
    · rintro ⟨q, hq, t, ht, rfl⟩
      have h1 : r ≤ ρ * t := by
        have := ht.1
        rwa [div_le_iff₀' hρ0] at this
      have h2 : ρ * t ≤ ρ := mul_le_of_le_one_right hρ0.le ht.2
      rw [smul_smul, norm_smul_sphere (hr.le.trans h1)]
      exact ⟨⟨q, hq, _, ⟨h1, h2.trans hρ.le⟩, rfl⟩, h2⟩

/-- **Dots pass through cylinders** whose ends have the same points. -/
theorem totalMap_comp_dotMap_cone {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}
    (hI : A.IgnoresFraming K) (hI' : A.IgnoresFraming K') (hcar : K'.carrier = K.carrier) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) {D : Diagram (fun _ : Unit => K) K'}
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = r • p)
    (hc : D.surface.carrier = K.cone r) {q : S3} (hq : q ∈ K.carrier) {s s' : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    {C : Diagram (fun _ : Unit => K) K} {C' : Diagram (fun _ : Unit => K') K'}
    (hbC : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p)
    (hbC' : ∀ p ∈ closedBall (0 : E4) 1, (C'.ball ()).toFun p = s' • p)
    (hcC : C.surface.carrier = K.cone s) (hcC' : C'.surface.carrier = K'.cone s')
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K}
    {F' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K') K'}
    (hF : C.IsDottedOn F) (hF' : C'.IsDottedOn F')
    (h0 : ∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (q : E4))
    (h0' : ∃ t : ℝ, 0 < t ∧ (F'.ball none).toFun 0 = t • (q : E4)) {p : ℤ × ℤ} (hp : Even p.1)
    (x : A.space roundUnknot p) :
    A.totalMap D ∘ₗ A.dotMap F x = A.dotMap F' x ∘ₗ A.totalMap D := by
  have hr1 := hr.2
  refine totalMap_comp_dotMap_of_collars hI hI' hr hb ⟨1 - r, by linarith, fun p t ht => ?_⟩
    ⟨1 - r, by linarith, fun p t ht => ?_⟩
    (Z := (fun t : ℝ => t • (q : E4)) '' Ioo r 1) (isPreconnected_Ioo.image _ (by fun_prop))
    ?_ hq (hcar ▸ hq) ?_ ?_ hs hs' hbC hbC' hcC hcC' hF hF' h0 h0' hp x
  · rw [hc]
    exact smul_mem_cone_iff hr.1 ⟨ht.1, by linarith [ht.2]⟩ p
  · rw [hc, hcar]
    exact smul_mem_cone_iff hr.1 ⟨by linarith [ht.1], ht.2⟩ p
  · rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := hr.1.trans ht.1
    refine ⟨hc ▸ ⟨q, hq, t, Ioo_subset_Icc_self ht, rfl⟩, fun h => ?_⟩
    have hn := norm_eq_of_mem_boundary hr.1.le hb h
    rw [norm_smul_sphere ht0.le] at hn
    exact hn.elim ht.1.ne' ht.2.ne
  · exact Filter.mem_of_superset (Ioo_mem_nhdsGT hr.2) fun t ht => ⟨t, ht, rfl⟩
  · exact Filter.mem_of_superset (Ioo_mem_nhdsLT hr.2) fun t ht => ⟨t, ht, rfl⟩

/-- The negative of a smooth field along a curve is smooth. -/
theorem contMDiff_neg_curve {ν : ℝ → TangentBundle (𝓡 3) S3}
    (hν : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ ν) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ fun t =>
      (⟨(ν t).proj, -(ν t).2⟩ : TangentBundle (𝓡 3) S3) := by
  intro t
  have h := hν t
  rw [Bundle.contMDiffAt_totalSpace] at h ⊢
  refine ⟨h.1, h.2.neg.congr_of_eventuallyEq ?_⟩
  set e := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) (ν t).proj
  refine Filter.eventually_of_mem (h.1.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' (ν t).proj))) fun s hs => ?_
  exact (e.linear ℝ hs).map_neg (ν s).2

/-- **The link with the negative framing.** -/
theorem exists_negatedLink (K : SphereLink) : ∃ K' : SphereLink, K'.tangents = K.tangents ∧
    ∀ v : TangentBundle (𝓡 3) S3,
      v ∈ K'.framing ↔ (⟨v.proj, -v.2⟩ : TangentBundle (𝓡 3) S3) ∈ K.framing := by
  obtain ⟨n, L, ν, hν, hper, hproj, hne, htan, hfra⟩ := K.exists_parametrization'
  let N : TangentBundle (𝓡 3) S3 → TangentBundle (𝓡 3) S3 := fun v => ⟨v.proj, -v.2⟩
  have hNN : ∀ v, N (N v) = v := fun v =>
    Bundle.TotalSpace.ext rfl (heq_of_eq (neg_neg v.2))
  refine ⟨{
    tangents := K.tangents
    framing := {v | N v ∈ K.framing}
    exists_parametrization' := ⟨n, L, fun i t => N (ν i t), fun i => contMDiff_neg_curve (hν i),
      fun i t => congrArg N (hper i t), hproj, fun i t c h => hne i t (-c) ?_, htan, ?_⟩ }, rfl,
    fun _ => Iff.rfl⟩
  · exact (hNN _).symm.trans ((congrArg N h).trans
      (Bundle.TotalSpace.ext rfl (heq_of_eq (neg_smul c _).symm)))
  · ext v
    refine (show N v ∈ K.framing ↔ _ by rw [hfra]; rfl).trans (exists₂_congr fun i t => ?_)
    exact ⟨fun h => (hNN v).symm.trans (congrArg N h), fun h => (congrArg N h).trans (hNN _)⟩

/-- **A half turn of the framing.**  The cylinder over a link whose framing makes a half turn has
an injective map, if the algebra ignores the framing of the link. -/
theorem exists_halfTurn {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N) {K K' : SphereLink}
    (hI : A.IgnoresFraming K) (ht : K'.tangents = K.tangents)
    (hf : ∀ v : TangentBundle (𝓡 3) S3,
      v ∈ K'.framing ↔ (⟨v.proj, -v.2⟩ : TangentBundle (𝓡 3) S3) ∈ K.framing) :
    ∃ D : Diagram (fun _ : Unit => K) K', Injective (A.totalMap D) ∧
      (∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = (1 / 5 : ℝ) • p) ∧
      D.surface.carrier = K.cone (1 / 5) := by
  have hr : (0 : ℝ) < 1 / 7 := by norm_num
  have hrρ : (1 / 7 : ℝ) < 5 / 7 := by norm_num
  have hcar : K'.carrier = K.carrier := by rw [OrientedFramedLink.carrier, ht]; rfl
  obtain ⟨C, hb, hc, hn, hfr⟩ := exists_coneDiagram K hr (by norm_num)
  obtain ⟨n, hnc, hnn, hnt⟩ := C.surface.exists_framingField
  obtain ⟨m, hms, hm⟩ := C.surface.exists_partner hnc hnt
  let ψ : E4 → ℝ := fun x => 2 * Real.pi * (49 / 48 * (‖x‖ ^ 2 - 1 / 49))
  have hψ : ContDiff ℝ ∞ ψ :=
    contDiff_const.mul (contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const))
  obtain ⟨G, hGb, hGc, -, hGf, hGn⟩ := C.exists_turned hm hms hnn hψ fun x hx => by
    have hx' : ψ x = 0 ∨ ψ x = 2 * Real.pi :=
      (norm_eq_of_mem_boundary hr.le hb hx).imp (fun h => by simp only [ψ, h]; ring)
        fun h => by simp only [ψ, h]; ring
    rcases hx' with h | h <;> simp [Surface.turnField, h]
  have hbG : ∀ p ∈ closedBall (0 : E4) 1, (G.ball ()).toFun p = (1 / 7 : ℝ) • p := hGb ▸ hb
  have hcG : G.surface.carrier = K.cone (1 / 7) := hGc.trans hc
  have hmem : ∀ p : S3, (5 / 7 : ℝ) • (p : E4) ∈ G.surface.carrier ↔ p ∈ K.carrier := fun p =>
    hcG ▸ smul_mem_cone_iff hr ⟨hrρ.le, by norm_num⟩ p
  have hM : G.surface.Crosses (Ball.affine 0 (5 / 7) (hr.trans hrρ)) K' := by
    refine Surface.crosses_centred _ (fun p => ?_) (fun v hv => ?_) fun v hv => ?_
    · rw [hmem p, hcar]
    · rw [hGf, hfr]
      exact ⟨v, ht ▸ hv, 5 / 7, ⟨hrρ.le, by norm_num⟩, 1, 0, 0, 5 / 7, by norm_num, by simp⟩
    · have hx : (5 / 7 : ℝ) • (v.proj : E4) ∈ C.surface.carrier := hGc.subset
        ((hmem _).2 (hcar ▸ K'.proj_mem_carrier_of_mem_framing hv))
      have hn' : n ((5 / 7 : ℝ) • (v.proj : E4)) = -((5 / 7 : ℝ) • sphereVec v) := by
        refine (Surface.field_eq_of_mem_normal hnn (hn.superset
          ⟨_, (hf v).1 hv, 5 / 7, ⟨hrρ.le, by norm_num⟩, rfl⟩)).trans ?_
        rw [← smul_neg]
        exact congrArg _ (map_neg (mfderiv (𝓡 3) (𝓡 4) (fun q : S3 => (q : E4)) v.proj) v.2)
      rw [hGn]
      refine ⟨_, hx, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
      have hψ' : ψ ((5 / 7 : ℝ) • (v.proj : E4)) = Real.pi := by
        simp only [ψ, norm_smul_sphere (by norm_num : (0 : ℝ) ≤ 5 / 7)]
        ring
      simp only [Surface.turnField, hψ', hn', Real.cos_pi, Real.sin_pi, zero_smul, add_zero,
        neg_smul, one_smul, neg_neg]
      rfl
  obtain ⟨D, hD, hDb, hDc⟩ := exists_cutCone A hI hr hrρ (by norm_num) hbG hcG hM
  have h5 : (1 / 7 : ℝ) / (5 / 7) = 1 / 5 := by norm_num
  exact ⟨D, hD, h5 ▸ hDb, h5 ▸ hDc⟩

end StatementNotions

end
