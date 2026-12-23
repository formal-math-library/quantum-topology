/-
Framings made radial on collars.
-/
import Canon.Lemmas.Lasagna.Decomposition.LinkEuler
import Canon.Lemmas.Lasagna.SupportedIsotopy
import Canon.Lemmas.Lasagna.Twist.Base.Cylinder
import Canon.Lemmas.Lasagna.Twist.Multiples
import Canon.Lemmas.Lasagna.Twist.Shells.Collar
import Canon.Lemmas.Lasagna.Twist.Turn
import Canon.Lemmas.Lasagna.UnitBall.LinkField
import Canon.Lemmas.Lasagna.UnitBall.StraightenLocal
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial framings on collars

On a radial collar of a diagram the framing may be replaced near the crossed sphere by the
framing of the link scaled along the segments: both agree on the sphere, so near it they are
joined by transverse fields, and the diagrams are isotopic rel boundary.

## Main results

* `Lasagna.Surface.exists_combinedField`: the surface framed by `a • n + Q`.
* `Lasagna.Diagram.exists_reframed`: a diagram with another framing of its surface.
* `Lasagna.exists_contDiff_of_discrete`: smooth extensions of angles of the number `1`.
* `Lasagna.Diagram.exists_radial_collars`: radial framings on both collars.
-/

open scoped Manifold ContDiff Topology
open Module Metric Set Filter Function Bundle

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Continuous angles of the number `1` on a closed set extend smoothly. -/
theorem exists_contDiff_of_discrete {s : Set E4} (hs : IsClosed s) {F : E4 → ℝ}
    (hF : ContinuousOn F s) (h1 : ∀ x ∈ s, Real.cos (F x) = 1) :
    ∃ G : E4 → ℝ, ContDiff ℝ ∞ G ∧ EqOn G F s := by
  classical
  let t : E4 → Set ℝ := fun y => {c | y ∈ s → c = F y}
  have htc : ∀ y, Convex ℝ (t y) := fun y a ha b hb α β _ _ hαβ hy => by
    rw [ha hy, hb hy, ← add_smul, hαβ, one_smul]
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    𝓘(ℝ, E4) htc fun y => by
    by_cases hy : y ∈ s
    · refine ⟨F y, ?_⟩
      have hev : ∀ᶠ z in 𝓝[s] y, F z ∈ Metric.ball (F y) Real.pi :=
        hF y hy (ball_mem_nhds _ Real.pi_pos)
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with z hz hzs
      obtain ⟨i, hi⟩ := (Real.cos_eq_one_iff _).1 (h1 z hzs)
      obtain ⟨j, hj⟩ := (Real.cos_eq_one_iff _).1 (h1 y hy)
      have h := mem_ball.1 (hz hzs)
      rw [Real.dist_eq, ← hi, ← hj, ← sub_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
      have h' : |(i : ℝ) - j| < 1 := by nlinarith [Real.pi_pos, abs_nonneg ((i : ℝ) - j)]
      have hij : i = j := by
        have h'' : |i - j| < 1 := by exact_mod_cast h'
        exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h'')
      rw [← hi, ← hj, hij]
    · exact ⟨0, eventually_of_mem (hs.isOpen_compl.mem_nhds hy) fun z hz h => absurd h hz⟩
  exact ⟨G, G.contMDiff.contDiff, fun y hy => hG y hy⟩

/-- A point of `ℝ⁴` that is not `0` is on the ray of a point of the sphere. -/
theorem exists_smul_sphere {x : E4} (hx : x ≠ 0) :
    ∃ p : sphere (0 : E4) 1, x = ‖x‖ • (p : E4) := by
  refine ⟨⟨‖x‖⁻¹ • x, ?_⟩, (smul_inv_smul₀ (norm_ne_zero_iff.2 hx) x).symm⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- A smooth function that is `1` up to the radius `a` and `0` from the radius `b` on. -/
def radialCut (a b : ℝ) (x : E4) : ℝ :=
  Real.smoothTransition ((b ^ 2 - ‖x‖ ^ 2) / (b ^ 2 - a ^ 2))

theorem contDiff_radialCut (a b : ℝ) : ContDiff ℝ ∞ (radialCut a b) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem radialCut_eq_one {a b : ℝ} {x : E4} (ha : 0 ≤ a) (hab : a < b) (hx : ‖x‖ ≤ a) :
    radialCut a b x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (by nlinarith)).2 (by nlinarith [norm_nonneg x]))

theorem radialCut_eq_zero {a b : ℝ} {x : E4} (ha : 0 ≤ a) (hab : a < b) (hx : b ≤ ‖x‖) :
    radialCut a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith))

theorem radialCut_mem_Icc (a b : ℝ) (x : E4) : radialCut a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- **The framing of a link scaled along the segments**, as a smooth field: on the segments of
radius between `a` and `b` it is the scaled vector of the framing. -/
theorem SphereLink.exists_scaledField (K : SphereLink) {r a b : ℝ} (hr : 0 < r) (ha : 0 < a)
    {n : E4 → E4} (hn : ∀ v ∈ K.framing, n (r • (v.proj : E4)) = r • sphereVec v) :
    ∃ Q : E4 → E4, ContDiff ℝ ∞ Q ∧
      ∀ v ∈ K.framing, ∀ t ∈ Icc a b, Q (t • (v.proj : E4)) = t • sphereVec v := by
  classical
  obtain ⟨U, R, V, hU, hKU, -, hV, hUV, hR⟩ := K.exists_linkField
  let t : E4 → Set E4 := fun y =>
    {w | ∀ v ∈ K.framing, ∀ s ∈ Icc a b, y = s • (v.proj : E4) → w = s • sphereVec v}
  have htc : ∀ y, Convex ℝ (t y) := fun y w hw w' hw' α β _ _ hαβ v hv s hs hy => by
    rw [hw v hv s hs hy, hw' v hv s hs hy, ← add_smul, hαβ, one_smul]
  have hunique : ∀ v ∈ K.framing, ∀ w ∈ K.framing, (w.proj : E4) = v.proj →
      sphereVec w = sphereVec v := fun v hv w hw h => by
    have := hn w hw
    rw [h, hn v hv] at this
    exact (smul_right_injective E4 hr.ne' this).symm
  let C₀ : Set E4 := (fun q : ℝ × sphere (0 : E4) 1 => q.1 • (q.2 : E4)) ''
    (Icc a b ×ˢ closure (K.carrier))
  have hC₀ : IsClosed C₀ :=
    ((isCompact_Icc.prod isClosed_closure.isCompact).image (by fun_prop)).isClosed
  let W : Set E4 := {x | x ≠ 0 ∧ ‖x‖⁻¹ • x ∈ U}
  have hW : IsOpen W := by
    have hc : ContinuousOn (fun x : E4 => ‖x‖⁻¹ • x) {x | x ≠ 0} :=
      (continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul continuousOn_id
    exact hc.isOpen_inter_preimage isOpen_ne hU
  obtain ⟨Q, hQ⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
    𝓘(ℝ, E4) htc fun y => by
    by_cases hy : ∃ v ∈ K.framing, ∃ s ∈ Icc a b, y = s • (v.proj : E4)
    · obtain ⟨v₀, hv₀, s₀, hs₀, rfl⟩ := hy
      have hnorm : ∀ v : TangentBundle (𝓡 3) (sphere (0 : E4) 1), ∀ s : ℝ, 0 < s →
          ‖s • (v.proj : E4)‖ = s := fun v s hs => by
        rw [norm_smul, Real.norm_of_nonneg hs.le, mem_sphere_zero_iff_norm.1 v.proj.2, mul_one]
      have hmem : ∀ v ∈ K.framing, ∀ s ∈ Icc a b, s • (v.proj : E4) ∈ W ∧
          ‖s • (v.proj : E4)‖⁻¹ • (s • (v.proj : E4)) = v.proj := fun v hv s hs => by
        have hs0 : 0 < s := ha.trans_le hs.1
        have e : ‖s • (v.proj : E4)‖⁻¹ • (s • (v.proj : E4)) = v.proj := by
          rw [hnorm v s hs0, inv_smul_smul₀ hs0.ne']
        refine ⟨⟨norm_ne_zero_iff.1 (by rw [hnorm v s hs0]; exact hs0.ne'), ?_⟩, e⟩
        rw [e]
        exact hKU (mem_image_of_mem _ (K.proj_mem_carrier_of_mem_framing hv))
      refine ⟨W, hW.mem_nhds (hmem v₀ hv₀ s₀ hs₀).1, fun x => ‖x‖ • V (‖x‖⁻¹ • x),
        contMDiffOn_iff_contDiffOn.2 ?_, ?_⟩
      · have hn1 : ContDiffOn ℝ ∞ (fun x : E4 => ‖x‖) W := fun x hx =>
          (contDiffAt_norm ℝ hx.1).contDiffWithinAt
        exact hn1.smul (hV.comp ((hn1.inv fun x hx => norm_ne_zero_iff.2 hx.1).smul contDiffOn_id)
          fun x hx => hx.2)
      · intro x hx v hv s hs hxe
        subst hxe
        obtain ⟨hW', e⟩ := hmem v hv s hs
        simp only
        rw [e, hnorm v s (ha.trans_le hs.1)]
        obtain ⟨w, hw, hRw, hVw⟩ := hUV _ (e ▸ hW'.2)
        rw [hR v hv] at hRw
        rw [hVw, hunique v hv w hw hRw.symm]
    · refine ⟨(C₀ \ {x | ∃ v ∈ K.framing, ∃ s ∈ Icc a b, x = s • (v.proj : E4)})ᶜ ∩
        {x | ∃ v ∈ K.framing, ∃ s ∈ Icc a b, x = s • (v.proj : E4)}ᶜ, ?_, fun _ => 0,
        contMDiffOn_const, fun x hx v hv s hs hxe => absurd ⟨v, hv, s, hs, hxe⟩ hx.2⟩
      have he : {x : E4 | ∃ v ∈ K.framing, ∃ s ∈ Icc a b, x = s • (v.proj : E4)} = C₀ := by
        have hcl : closure K.carrier = K.carrier := by
          obtain ⟨k, ⟨h⟩⟩ := K.exists_homeomorph_carrier
          exact (isCompact_iff_compactSpace.2 h.compactSpace).isClosed.closure_eq
        ext x
        constructor
        · rintro ⟨v, hv, s, hs, rfl⟩
          exact ⟨(s, v.proj),
            ⟨hs, subset_closure (K.proj_mem_carrier_of_mem_framing hv)⟩, rfl⟩
        · rintro ⟨⟨s, p⟩, ⟨hs, hp⟩, rfl⟩
          rw [hcl] at hp
          obtain ⟨v, hv, rfl⟩ := K.exists_mem_framing hp
          exact ⟨v, hv, s, hs, rfl⟩
      rw [he, Set.sdiff_self, compl_empty, univ_inter]
      exact hC₀.isOpen_compl.mem_nhds (he ▸ hy)
  exact ⟨Q, Q.contMDiff.contDiff, fun v hv s hs => hQ _ v hv s hs rfl⟩

namespace Surface

variable {S : Surface (𝓡 4) E4}

/-- Every point of a surface is under a positive basis. -/
theorem exists_frame (S : Surface (𝓡 4) E4) {x : E4} (hx : x ∈ S.carrier) :
    ∃ q ∈ S.frames, q.1.proj = x := by
  obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := S.exists_local_frames hx
  exact ⟨_, hT x ⟨hx, mem_of_mem_nhds hO⟩, rfl⟩

/-- The vectors of the framing are those of its field. -/
theorem field_eq_of_mem_normal {n : E4 → E4}
    (hn : S.normal = (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' S.carrier) {x u : E4}
    (h : (⟨x, u⟩ : TangentBundle (𝓡 4) E4) ∈ S.normal) : n x = u := by
  rw [hn] at h
  obtain ⟨y, -, e⟩ := h
  obtain ⟨rfl, e'⟩ := Bundle.TotalSpace.mk.injEq _ _ _ _ ▸ e
  exact eq_of_heq e'

/-- **The surface framed by `a • n + Q`.** -/
theorem exists_combinedField {n : E4 → E4}
    (hn : S.normal = (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' S.carrier) {a : E4 → ℝ}
    {Q : E4 → E4} (ha : ContDiff ℝ ∞ a) (hQ : ContDiff ℝ ∞ Q)
    (ht : ∀ q ∈ S.frames,
      a q.1.proj • n q.1.proj + Q q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4)) :
    ∃ S' : Surface (𝓡 4) E4, S'.carrier = S.carrier ∧ S'.boundary = S.boundary ∧
      S'.frames = S.frames ∧ S'.normal =
        (fun x => (⟨x, a x • n x + Q x⟩ : TangentBundle (𝓡 4) E4)) '' S.carrier := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hii, hid, hν, hνp, -, hc, hb, hf, hnor⟩ :=
    S.exists_parametrization'
  have hνn : ∀ s, fibreVec (ν s) = n (i s) := fun s => by
    have h := mem_range_self (f := ν) s
    rw [← hnor, hn] at h
    obtain ⟨x, -, hx⟩ := h
    have hxs : x = i s := (congrArg TotalSpace.proj hx).trans (hνp s)
    rw [← hx, ← hxs]
  refine ⟨{
    carrier := S.carrier
    boundary := S.boundary
    frames := S.frames
    normal := (fun x => (⟨x, a x • n x + Q x⟩ : TangentBundle (𝓡 4) E4)) '' S.carrier
    exists_parametrization' := ⟨X, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, oX, i, fun s => ⟨i s, a (i s) • n (i s) + Q (i s)⟩, hi, hii, hid, ?_,
      fun _ => rfl, fun s w h => ?_, hc, hb, hf, by rw [hc, ← range_comp]; rfl⟩ },
    rfl, rfl, rfl, rfl⟩
  · intro s
    rw [contMDiffAt_totalSpace]
    refine ⟨hi s, ?_⟩
    have hν2 : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ fun y => fibreVec (ν y) :=
      (contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4)).comp hν
    have h := ((ha.contMDiff.comp hi).smul hν2).add (hQ.contMDiff.comp hi)
    exact (h s).congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp [hνn, Pi.smul_apply', Function.comp_def])
  · let o₂ := _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun s)
    let c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    set b := c.adjustToOrientation o₂
    have hq : ((⟨i s, mfderiv (𝓡∂ 2) (𝓡 4) i s (b 0)⟩ : TangentBundle (𝓡 4) E4),
        (⟨i s, mfderiv (𝓡∂ 2) (𝓡 4) i s (b 1)⟩ : TangentBundle (𝓡 4) E4)) ∈ S.frames :=
      hf.ge ⟨s, b, c.orientation_adjustToOrientation o₂, rfl⟩
    refine ht _ hq (Submodule.mem_span_pair.2 ⟨b.repr w 0, b.repr w 1, ?_⟩)
    refine Eq.trans ?_ (eq_of_heq ((TotalSpace.mk.injEq _ _ _ _).mp h).2).symm
    conv_rhs => rw [← b.sum_repr w, Fin.sum_univ_two, map_add, map_smul, map_smul]
    rfl

end Surface

namespace Diagram

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- **A diagram with another framing** of its surface, the same on the boundary. -/
theorem exists_reframed (D : Diagram L T) {S : Surface (𝓡 4) E4}
    (hc : S.carrier = D.surface.carrier) (hb : S.boundary = D.surface.boundary)
    (hf : S.frames = D.surface.frames)
    (hn : ∀ v ∈ D.surface.normal, v.proj ∈ D.surface.boundary → v ∈ S.normal) :
    ∃ D' : Diagram L T, D'.ball = D.ball ∧ D'.surface = S := by
  have hbd : ∀ {φ : Ball (Manifold.Orientation.euclidean 4)} {K : SphereLink},
      φ.sphereMap '' K.carrier ⊆ D.surface.boundary → D.surface.Crosses φ K → S.Crosses φ K := by
    intro φ K hsub h
    refine ⟨hc.symm ▸ h.1, hf.symm ▸ h.2.1, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hmem := h.2.2 (mem_image_of_mem _ hv)
    exact hn _ hmem (hsub (h.1 ▸ ⟨D.surface.proj_mem_carrier_of_mem_normal hmem, v.proj, rfl⟩))
  refine ⟨{
    ball := D.ball
    surface := S
    disjoint' := D.disjoint'
    inter_image' := fun i => hc.symm ▸ D.inter_image' i
    crosses' := fun i => hbd (fun x hx => ?_) (D.crosses' i)
    image_subset' := D.image_subset'
    carrier_subset' := hc.symm ▸ D.carrier_subset'
    crosses_standard' := hbd (fun x hx => ?_) D.crosses_standard'
    boundary_eq' := hb.trans D.boundary_eq' }, rfl, rfl⟩
  · exact D.boundary_eq' ▸ Or.inr (mem_iUnion.2 ⟨i, hx⟩)
  · exact D.boundary_eq' ▸ Or.inl hx

variable {K K' : SphereLink} {r δ : ℝ}

/-- The surface of a diagram with a centred ball lies outside that ball. -/
theorem le_norm_of_mem_carrier (E : Diagram (fun _ : Unit => K) K') (hr : 0 < r)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p) {x : E4}
    (hx : x ∈ E.surface.carrier) : r ≤ ‖x‖ := by
  by_contra hlt
  have hy : r⁻¹ • x ∈ closedBall (0 : E4) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    exact (inv_mul_le_iff₀ hr).2 (by linarith [not_le.1 hlt])
  have hmem : x ∈ (E.ball ()).image := ⟨r⁻¹ • x, hy, by rw [hb _ hy, smul_inv_smul₀ hr.ne']⟩
  obtain ⟨p, -, hp⟩ := (E.inter_image' ()).subset ⟨hx, hmem⟩
  rw [← hp, show (E.ball ()).sphereMap p = r • (p : E4) from
    hb p (sphere_subset_closedBall p.2), norm_smul, mem_sphere_zero_iff_norm.1 p.2, mul_one,
    Real.norm_of_nonneg hr.le] at hlt
  exact hlt le_rfl

/-- **Radial framings on collars.**  A diagram with one centred ball and radial collars is
isotopic rel boundary to one whose framing is radial near both ends. -/
theorem exists_radial_collars (E : Diagram (fun _ : Unit => K) K') (hr : 0 < r) (hδ : 0 < δ)
    (hδ1 : r + δ < 1 - δ) (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p)
    (hin : ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc r (r + δ),
      t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K.carrier)
    (hout : ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc (1 - δ) 1,
      t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K'.carrier) :
    ∃ (E₀ : Diagram (fun _ : Unit => K) K') (β : ℝ), 0 < β ∧ β ≤ δ ∧ E₀.ball = E.ball ∧
      E₀.surface.carrier = E.surface.carrier ∧ E₀.surface.boundary = E.surface.boundary ∧
      E₀.surface.frames = E.surface.frames ∧ E.IsIsotopicRel E₀ ∧
      (∀ v ∈ K.framing, ∀ t ∈ Icc r (r + β),
        (⟨t • (v.proj : E4), t • sphereVec v⟩ : TangentBundle (𝓡 4) E4) ∈ E₀.surface.normal) ∧
      ∀ v ∈ K'.framing, ∀ t ∈ Icc (1 - β) 1,
        (⟨t • (v.proj : E4), t • sphereVec v⟩ : TangentBundle (𝓡 4) E4) ∈ E₀.surface.normal := by
  obtain ⟨n, hnc, hn, hnt⟩ := E.surface.exists_framingField
  obtain ⟨m, hms, hm⟩ := E.surface.exists_partner hnc hnt
  have hst : ∀ p ∈ closedBall (0 : E4) 1, Ball.standard.toFun p = (1 : ℝ) • p := fun p _ => by
    rw [one_smul]
    rfl
  have hn₁ : ∀ v ∈ K.framing, n (r • (v.proj : E4)) = r • sphereVec v := fun v hv =>
    Surface.field_eq_of_mem_normal hn (((E.crosses' ()).exists_centred hr hb).2 v hv)
  have hn₂ : ∀ v ∈ K'.framing, n ((1 : ℝ) • (v.proj : E4)) = (1 : ℝ) • sphereVec v :=
    fun v hv => Surface.field_eq_of_mem_normal hn
      ((E.crosses_standard'.exists_centred one_pos hst).2 v hv)
  obtain ⟨Q₁, hQ₁, hQ₁e⟩ := K.exists_scaledField (a := r) (b := r + δ) hr hr hn₁
  obtain ⟨Q₂, hQ₂, hQ₂e⟩ := K'.exists_scaledField (a := 1 - δ) (b := 1) one_pos (by linarith) hn₂
  obtain ⟨g₁, hg₁c, hg₁⟩ := E.surface.exists_code hm hnc hms.continuous.continuousOn
    hQ₁.continuous.continuousOn
  obtain ⟨g₂, hg₂c, hg₂⟩ := E.surface.exists_code hm hnc hms.continuous.continuousOn
    hQ₂.continuous.continuousOn
  have hball : ∀ p : sphere (0 : E4) 1, ‖(p : E4)‖ = 1 := fun p =>
    mem_sphere_zero_iff_norm.1 p.2
  have hnorm : ∀ x ∈ E.surface.carrier, r ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := fun x hx =>
    ⟨E.le_norm_of_mem_carrier hr hb hx, mem_closedBall_zero_iff.1 (E.carrier_subset' hx)⟩
  -- near the ends the scaled fields point along `n`
  have hg₁1 : ∀ x ∈ E.surface.carrier, ‖x‖ = r → g₁ x = 1 := fun x hx hxr => by
    obtain ⟨p, hp⟩ := exists_smul_sphere (norm_ne_zero_iff.1 (hxr ▸ hr.ne'))
    rw [hxr] at hp
    obtain ⟨v, hv, rfl⟩ := K.exists_mem_framing ((hin p r ⟨le_rfl, by linarith⟩).1 (hp ▸ hx))
    obtain ⟨q, hq, hqx⟩ := E.surface.exists_frame hx
    rw [← hqx]
    refine hg₁.eq_one hm hq ?_
    rw [hqx, hp, hQ₁e v hv r ⟨le_rfl, by linarith⟩, hn₁ v hv]
  have hg₂1 : ∀ x ∈ E.surface.carrier, ‖x‖ = 1 → g₂ x = 1 := fun x hx hxr => by
    obtain ⟨p, hp⟩ := exists_smul_sphere (norm_ne_zero_iff.1 (hxr ▸ one_ne_zero))
    rw [hxr] at hp
    obtain ⟨v, hv, rfl⟩ := K'.exists_mem_framing ((hout p 1 ⟨by linarith, le_rfl⟩).1 (hp ▸ hx))
    obtain ⟨q, hq, hqx⟩ := E.surface.exists_frame hx
    rw [← hqx]
    refine hg₂.eq_one hm hq ?_
    rw [hqx, hp, hQ₂e v hv 1 ⟨by linarith, le_rfl⟩, hn₂ v hv]
  have hcl : IsCompact E.surface.carrier := by
    obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, -, -, -, -, -, hc, -, -, -⟩ :=
      E.surface.exists_parametrization'
    exact hc ▸ isCompact_range hi.continuous
  -- the widths
  have hwidth : ∀ (g : E4 → ℂ) (c : ℝ), ContinuousOn g E.surface.carrier →
      (∀ x ∈ E.surface.carrier, ‖x‖ = c → g x = 1) →
      ∃ η > 0, ∀ x ∈ E.surface.carrier, |‖x‖ - c| ≤ η → 0 < (g x).re := fun g c hgc hg1 => by
    have hK : IsCompact (E.surface.carrier ∩ (fun x => (g x).re) ⁻¹' Iic 0) :=
      hcl.of_isClosed_subset
        ((Complex.continuous_re.comp_continuousOn hgc).preimage_isClosed_of_isClosed hcl.isClosed
          isClosed_Iic) inter_subset_left
    rcases (E.surface.carrier ∩ (fun x => (g x).re) ⁻¹' Iic 0).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ => not_le.1 fun h => (he ▸ ⟨hx, h⟩ : x ∈ (∅ : Set E4))⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
      (f := fun x : E4 => |‖x‖ - c|) (by fun_prop)
    have hpos : 0 < |‖x₀‖ - c| := abs_pos.2 fun h => by
      have := hx₀.2
      simp [hg1 x₀ hx₀.1 (sub_eq_zero.1 h)] at this
      linarith
    refine ⟨|‖x₀‖ - c| / 2, half_pos hpos, fun x hx hxc => not_le.1 fun h => ?_⟩
    have : |‖x₀‖ - c| ≤ |‖x‖ - c| := hmin ⟨hx, h⟩
    linarith
  obtain ⟨η₁, hη₁, hre₁⟩ := hwidth g₁ r hg₁c hg₁1
  obtain ⟨η₂, hη₂, hre₂⟩ := hwidth g₂ 1 hg₂c hg₂1
  set β := min δ (min η₁ η₂) / 2 with hβdef
  have hβ : 0 < β := half_pos (lt_min hδ (lt_min hη₁ hη₂))
  have hβδ : 2 * β ≤ δ := by
    rw [hβdef]
    linarith [min_le_left δ (min η₁ η₂)]
  have hβη₁ : 2 * β ≤ η₁ := by
    rw [hβdef]
    linarith [min_le_right δ (min η₁ η₂), min_le_left η₁ η₂]
  have hβη₂ : 2 * β ≤ η₂ := by
    rw [hβdef]
    linarith [min_le_right δ (min η₁ η₂), min_le_right η₁ η₂]
  let h₁ : E4 → ℝ := radialCut (r + β) (r + 2 * β)
  let h₂ : E4 → ℝ := fun x => 1 - radialCut (1 - 2 * β) (1 - β) x
  let Q : E4 → E4 := fun x => h₁ x • Q₁ x + h₂ x • Q₂ x
  let a : E4 → ℝ := fun x => 1 - h₁ x - h₂ x
  have hh₁ : ∀ x : E4, h₁ x ∈ Icc (0 : ℝ) 1 ∧ (r + 2 * β ≤ ‖x‖ → h₁ x = 0) := fun x =>
    ⟨radialCut_mem_Icc _ _ _, radialCut_eq_zero (by linarith) (by linarith)⟩
  have hh₂ : ∀ x : E4, h₂ x ∈ Icc (0 : ℝ) 1 ∧ (‖x‖ ≤ 1 - 2 * β → h₂ x = 0) := fun x => by
    have := radialCut_mem_Icc (1 - 2 * β) (1 - β) x
    refine ⟨⟨by simp only [h₂]; linarith [this.2], by simp only [h₂]; linarith [this.1]⟩,
      fun hx => ?_⟩
    have e := radialCut_eq_one (a := 1 - 2 * β) (b := 1 - β) (by linarith) (by linarith) hx
    simp only [h₂, e, sub_self]
  have hone₁ : ∀ x : E4, ‖x‖ ≤ r + β → a x = 0 ∧ Q x = Q₁ x := fun x hx => by
    have e₁ : h₁ x = 1 := radialCut_eq_one (by linarith) (by linarith) hx
    have e₂ : h₂ x = 0 := (hh₂ x).2 (by linarith)
    simp [a, Q, e₁, e₂]
  have hone₂ : ∀ x : E4, 1 - β ≤ ‖x‖ → a x = 0 ∧ Q x = Q₂ x := fun x hx => by
    have e₂ : h₂ x = 1 := by
      have e := radialCut_eq_zero (a := 1 - 2 * β) (b := 1 - β) (by linarith) (by linarith) hx
      simp only [h₂, e, sub_zero]
    have e₁ : h₁ x = 0 := (hh₁ x).2 (by linarith)
    simp [a, Q, e₁, e₂]
  have hmid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ E.surface.frames,
      ((1 - t) + t * a q.1.proj) • n q.1.proj + t • Q q.1.proj ∉
        Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := fun t ht q hq => by
    set x := q.1.proj
    have hx := (E.surface.proj_mem_carrier_of_mem_frames hq).1
    have key : ∀ (c : ℝ) (g : E4 → ℂ) (P : E4 → E4), c ∈ Icc (0 : ℝ) 1 →
        E.surface.IsCode n m P g → (c ≠ 0 → 0 < (g x).re) →
        (1 - c) • n x + c • P x ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
      intro c g P hc hg hpos
      obtain ⟨u, w, e⟩ := hg q hq
      have e' : (1 - c) • n x + c • P x = (c * u) • fibreVec q.1 + (c * w) • fibreVec q.2 +
          ((1 - c) + c * (g x).re) • n x + (c * (g x).im) • m x := by
        rw [e]
        module
      rw [e']
      refine hm.notMem_span hq (.inl (ne_of_gt ?_))
      rcases eq_or_ne c 0 with rfl | hc0
      · simp
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hc.2)
          (mul_pos (lt_of_le_of_ne hc.1 (Ne.symm hc0)) (hpos hc0))
    by_cases h1 : ‖x‖ ≤ 1 - 2 * β
    · have e₂ := (hh₂ x).2 h1
      have e : ((1 - t) + t * a x) • n x + t • Q x = (1 - t * h₁ x) • n x + (t * h₁ x) • Q₁ x := by
        simp only [a, Q, e₂, zero_smul, add_zero, sub_zero, smul_smul]
        congr 2
        ring
      rw [e]
      refine key _ g₁ Q₁ ⟨mul_nonneg ht.1 (hh₁ x).1.1, mul_le_one₀ ht.2 (hh₁ x).1.1 (hh₁ x).1.2⟩
        hg₁ fun hne => ?_
      refine hre₁ x hx (abs_le.2 ⟨by linarith [(hnorm x hx).1], ?_⟩)
      by_contra hlt
      exact hne (by rw [(hh₁ x).2 (by linarith), mul_zero])
    · have e₁ := (hh₁ x).2 (by linarith [not_le.1 h1])
      have e : ((1 - t) + t * a x) • n x + t • Q x = (1 - t * h₂ x) • n x + (t * h₂ x) • Q₂ x := by
        simp only [a, Q, e₁, zero_smul, zero_add, sub_zero, smul_smul]
        congr 2
        ring
      rw [e]
      refine key _ g₂ Q₂ ⟨mul_nonneg ht.1 (hh₂ x).1.1, mul_le_one₀ ht.2 (hh₂ x).1.1 (hh₂ x).1.2⟩
        hg₂ fun _ => ?_
      exact hre₂ x hx (abs_le.2 ⟨by linarith [not_le.1 h1], by linarith [(hnorm x hx).2]⟩)
  have hac : ContDiff ℝ ∞ a := (contDiff_const.sub (contDiff_radialCut _ _)).sub
    (contDiff_const.sub (contDiff_radialCut _ _))
  have hQc : ContDiff ℝ ∞ Q := ((contDiff_radialCut _ _).smul hQ₁).add
    ((contDiff_const.sub (contDiff_radialCut _ _)).smul hQ₂)
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := Surface.exists_combinedField hn hac hQc fun q hq => by
    simpa using hmid 1 ⟨zero_le_one, le_rfl⟩ q hq
  -- on the boundary nothing changes
  have hbd : ∀ x ∈ E.surface.boundary, a x • n x + Q x = n x := by
    rw [E.boundary_eq']
    rintro x (⟨p, hp, rfl⟩ | hx)
    · obtain ⟨v, hv, rfl⟩ := K'.exists_mem_framing hp
      have e : Ball.standard.sphereMap v.proj = (1 : ℝ) • (v.proj : E4) := (one_smul ℝ _).symm
      obtain ⟨e₁, e₂⟩ := hone₂ _ (show 1 - β ≤ ‖(1 : ℝ) • (v.proj : E4)‖ by
        rw [one_smul, hball]; linarith)
      rw [e, e₁, e₂, zero_smul, zero_add, hQ₂e v hv 1 ⟨by linarith, le_rfl⟩, hn₂ v hv]
    · obtain ⟨_, p, hp, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨v, hv, rfl⟩ := K.exists_mem_framing hp
      have e : (E.ball ()).sphereMap v.proj = r • (v.proj : E4) :=
        hb _ (sphere_subset_closedBall v.proj.2)
      obtain ⟨e₁, e₂⟩ := hone₁ _ (show ‖r • (v.proj : E4)‖ ≤ r + β by
        rw [norm_smul, hball, mul_one, Real.norm_of_nonneg hr.le]; linarith)
      rw [e, e₁, e₂, zero_smul, zero_add, hQ₁e v hv r ⟨le_rfl, by linarith⟩, hn₁ v hv]
  obtain ⟨E₀, hball₀, hS₀⟩ := E.exists_reframed hSc hSb hSf fun v hv hvb => by
    rw [hn] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    rw [hSn]
    exact ⟨x, hx, congrArg (fun w : E4 => (⟨x, w⟩ : TangentBundle (𝓡 4) E4)) (hbd x hvb)⟩
  have hrad : ∀ (x u : E4), x ∈ E.surface.carrier → a x • n x + Q x = u →
      (⟨x, u⟩ : TangentBundle (𝓡 4) E4) ∈ E₀.surface.normal := fun x u hx he => by
    rw [hS₀, hSn]
    exact ⟨x, hx, congrArg (fun w : E4 => (⟨x, w⟩ : TangentBundle (𝓡 4) E4)) he⟩
  refine ⟨E₀, β, hβ, by linarith, hball₀, hS₀ ▸ hSc, hS₀ ▸ hSb, hS₀ ▸ hSf, ?_,
    fun v hv t ht => ?_, fun v hv t ht => ?_⟩
  · refine E.isIsotopicRel_of_fields E₀ (fun i p _ => by rw [hball₀]) (by rw [hS₀, hSc])
      (by rw [hS₀, hSf]) (fun t x => ((1 - t) + t * a x) • n x + t • Q x) ?_ ?_ ?_ hmid ?_
    · have hnt' : ContinuousOn (fun p : ℝ × E4 => n p.2) (Icc 0 1 ×ˢ E.surface.carrier) :=
        hnc.comp continuous_snd.continuousOn fun p hp => hp.2
      have hac' := hac.continuous
      have hQc' := hQc.continuous
      exact (Continuous.continuousOn (by fun_prop : Continuous fun p : ℝ × E4 =>
        (1 - p.1) + p.1 * a p.2)).smul hnt' |>.add
          (Continuous.continuousOn (by fun_prop : Continuous fun p : ℝ × E4 => p.1 • Q p.2))
    · rw [hn]
      exact image_congr fun x _ => by simp
    · rw [hS₀, hSn, hSc]
      exact image_congr fun x _ => by simp
    · intro t _ x hx
      have := hbd x hx
      calc ((1 - t) + t * a x) • n x + t • Q x = (1 - t) • n x + t • (a x • n x + Q x) := by module
        _ = ((1 - 0) + 0 * a x) • n x + (0 : ℝ) • Q x := by rw [this]; module
  · have hx : t • (v.proj : E4) ∈ E.surface.carrier := by
      exact (hin v.proj t ⟨ht.1, by linarith [ht.2]⟩).2 (K.proj_mem_carrier_of_mem_framing hv)
    obtain ⟨e₁, e₂⟩ := hone₁ (t • (v.proj : E4)) (by
      rw [norm_smul, hball, mul_one, Real.norm_of_nonneg (hr.le.trans ht.1)]; exact ht.2)
    refine hrad _ _ hx ?_
    rw [e₁, e₂, zero_smul, zero_add, hQ₁e v hv t ⟨ht.1, by linarith [ht.2]⟩]
  · have hx : t • (v.proj : E4) ∈ E.surface.carrier := by
      exact (hout v.proj t ⟨by linarith [ht.1], ht.2⟩).2 (K'.proj_mem_carrier_of_mem_framing hv)
    obtain ⟨e₁, e₂⟩ := hone₂ (t • (v.proj : E4)) (by
      rw [norm_smul, hball, mul_one, Real.norm_of_nonneg (by linarith [ht.1])]; exact ht.1)
    refine hrad _ _ hx ?_
    rw [e₁, e₂, zero_smul, zero_add, hQ₂e v hv t ⟨by linarith [ht.1], ht.2⟩]

end Diagram

end Lasagna

end
