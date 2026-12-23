/-
Diagrams with turned framings and the angle of a field on a cone.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.Twist.Field
import Canon.Lemmas.Lasagna.SurfaceField
import Canon.Lemmas.Lasagna.UnitBall.Straight
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Diagrams with turned framings

The framing of a diagram may be turned by any smooth angle which is a multiple of `2π` on the
boundary.  Two diagrams whose framings have angles that agree on the boundary are isotopic rel
boundary.  A code without zeros on the product of a link with an interval which is `1` at the
outer end has an angle which vanishes there.

## Main results

* `Lasagna.Diagram.exists_turned`: the diagram with a turned framing.
* `Lasagna.Diagram.isIsotopicRel_of_angle`: equal angles on the boundary give isotopic diagrams.
* `Lasagna.SphereLink.exists_angle_cone`: the angle of a code on a cone.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Bundle

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

namespace Surface

/-- The framing of a surface of `ℝ⁴` as a continuous transverse field of vectors. -/
theorem exists_framingField (S : Surface (𝓡 4) E4) :
    ∃ n : E4 → E4, ContinuousOn n S.carrier ∧
      S.normal = (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' S.carrier ∧
      ∀ q ∈ S.frames, n q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
  obtain ⟨N, hN, hNp, hn, ht⟩ := S.exists_continuousOn_field
  refine ⟨fun x => fibreVec (N x),
    (contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4) (n := ∞)).continuous.comp_continuousOn hN,
    hn.trans (image_congr fun x hx => TotalSpace.ext (hNp x hx) HEq.rfl), ht⟩

/-- The code of a turned field is the unit number of the angle. -/
theorem isCode_turnField (S : Surface (𝓡 4) E4) (n m : E4 → E4) (θ : E4 → ℝ) :
    S.IsCode n m (turnField n m θ) fun x => ⟨Real.cos (θ x), Real.sin (θ x)⟩ :=
  fun q _ => ⟨0, 0, by simp [turnField]⟩

/-- The partner serves every surface with some of the positive bases. -/
theorem IsPartner.mono {S S' : Surface (𝓡 4) E4} {n m : E4 → E4} (h : S.IsPartner n m)
    (hsub : S'.frames ⊆ S.frames) : S'.IsPartner n m :=
  fun q hq => h q (hsub hq)

end Surface

namespace Diagram

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- **The diagram with a turned framing.** -/
theorem exists_turned (D : Diagram L T) {n m : E4 → E4} {θ : E4 → ℝ}
    (hm : D.surface.IsPartner n m) (hms : ContDiff ℝ ∞ m)
    (hn : D.surface.normal = (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier)
    (hθ : ContDiff ℝ ∞ θ) (hb : ∀ x ∈ D.surface.boundary, Surface.turnField n m θ x = n x) :
    ∃ D' : Diagram L T, D'.ball = D.ball ∧ D'.surface.carrier = D.surface.carrier ∧
      D'.surface.boundary = D.surface.boundary ∧ D'.surface.frames = D.surface.frames ∧
      D'.surface.normal = (fun x => (⟨x, Surface.turnField n m θ x⟩ : TangentBundle (𝓡 4) E4)) ''
        D.surface.carrier := by
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := hm.exists_turned hms hn hθ
  have key : ∀ v ∈ D.surface.normal, v.proj ∈ D.surface.boundary → v ∈ S.normal := by
    intro v hv hvb
    rw [hn] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    rw [hSn]
    exact ⟨x, hx, congrArg (fun w : E4 => (⟨x, w⟩ : TangentBundle (𝓡 4) E4)) (hb x hvb)⟩
  have hbd : ∀ {φ : Ball (Manifold.Orientation.euclidean 4)} {K : SphereLink},
      φ.sphereMap '' K.carrier ⊆ D.surface.boundary → D.surface.Crosses φ K → S.Crosses φ K := by
    intro φ K hsub h
    refine ⟨hSc.symm ▸ h.1, hSf.symm ▸ h.2.1, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hmem := h.2.2 (mem_image_of_mem _ hv)
    refine key _ hmem (hsub (h.1 ▸ ⟨D.surface.proj_mem_carrier_of_mem_normal hmem, v.proj, rfl⟩))
  refine ⟨{
    ball := D.ball
    surface := S
    disjoint' := D.disjoint'
    inter_image' := fun i => hSc.symm ▸ D.inter_image' i
    crosses' := fun i => hbd (fun x hx => ?_) (D.crosses' i)
    image_subset' := D.image_subset'
    carrier_subset' := hSc.symm ▸ D.carrier_subset'
    crosses_standard' := hbd (fun x hx => ?_) D.crosses_standard'
    boundary_eq' := hSb.trans D.boundary_eq' }, rfl, hSc, hSb, hSf, hSn⟩
  · exact D.boundary_eq' ▸ Or.inr (mem_iUnion.2 ⟨i, hx⟩)
  · exact D.boundary_eq' ▸ Or.inl hx

/-- **Equal angles on the boundary give isotopic diagrams.** -/
theorem isIsotopicRel_of_angle (D D' : Diagram L T) {n m v : E4 → E4} {g : E4 → ℂ} {θ θ' : E4 → ℝ}
    (hball : ∀ i, ∀ p ∈ closedBall (0 : E4) 1, (D.ball i).toFun p = (D'.ball i).toFun p)
    (hc : D.surface.carrier = D'.surface.carrier) (hf : D.surface.frames = D'.surface.frames)
    (hv : D.surface.normal = (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier)
    (hvc : ContinuousOn v D.surface.carrier)
    (hvt : ∀ q ∈ D.surface.frames, v q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4))
    (hv' : D'.surface.normal = (fun x => (⟨x, Surface.turnField n m θ' x⟩ :
      TangentBundle (𝓡 4) E4)) '' D.surface.carrier)
    (hm : D.surface.IsPartner n m) (hn : ContinuousOn n D.surface.carrier)
    (hmc : ContinuousOn m D.surface.carrier) (hgc : ContinuousOn g D.surface.carrier)
    (hg : D.surface.IsCode n m v g) (hθ : ContinuousOn θ D.surface.carrier)
    (hθ' : ContinuousOn θ' D.surface.carrier)
    (hgθ : ∀ x ∈ D.surface.carrier, (g x).re = ‖g x‖ * Real.cos (θ x) ∧
      (g x).im = ‖g x‖ * Real.sin (θ x))
    (hb : ∀ x ∈ D.surface.boundary,
      θ x = θ' x ∧ ‖g x‖ = 1 ∧ v x = Surface.turnField n m θ x) :
    D.IsIsotopicRel D' := by
  obtain ⟨H, hHc, hHt, hHb, hH⟩ := hm.exists_homotopy hn hmc hvc hvt hgc hg hθ hθ' hgθ hb
  have hbd : D'.surface.boundary = D.surface.boundary := by
    rw [D.boundary_eq', D'.boundary_eq']
    exact congrArg _ (iUnion_congr fun i => image_congr fun p _ =>
      (hball i _ (sphere_subset_closedBall p.2)).symm)
  refine ⟨hball, fun _ => Diffeomorph.refl _ _ ∞, H, contDiff_snd, fun _ => rfl,
    fun _ p => ⟨rfl, fun _ => rfl⟩, ?_, ?_, hc ▸ hHc, hf ▸ hHt,
    fun t _ x hx => hHb t x (hbd ▸ hx), ?_, ?_⟩
  · simpa [Diffeomorph.coe_refl] using hc
  · simpa [tangentMap_id, Prod.map, Diffeomorph.coe_refl] using hf
  · simp only [Diffeomorph.coe_refl, tangentMap_id, image_id, hv, ← hc]
    exact image_congr fun x hx => by rw [(hH x hx).1]
  · rw [hv', ← hc]
    exact image_congr fun x hx => by rw [(hH x hx).2]

/-- Turned framings with the same angle on the boundary give isotopic diagrams. -/
theorem isIsotopicRel_of_turned (D D' : Diagram L T) {n m : E4 → E4} {θ θ' : E4 → ℝ}
    (hball : ∀ i, ∀ p ∈ closedBall (0 : E4) 1, (D.ball i).toFun p = (D'.ball i).toFun p)
    (hc : D.surface.carrier = D'.surface.carrier) (hf : D.surface.frames = D'.surface.frames)
    (hv : D.surface.normal = (fun x => (⟨x, Surface.turnField n m θ x⟩ :
      TangentBundle (𝓡 4) E4)) '' D.surface.carrier)
    (hv' : D'.surface.normal = (fun x => (⟨x, Surface.turnField n m θ' x⟩ :
      TangentBundle (𝓡 4) E4)) '' D.surface.carrier)
    (hm : D.surface.IsPartner n m) (hn : ContinuousOn n D.surface.carrier)
    (hmc : ContinuousOn m D.surface.carrier) (hθ : ContinuousOn θ D.surface.carrier)
    (hθ' : ContinuousOn θ' D.surface.carrier)
    (hb : ∀ x ∈ D.surface.boundary, θ x = θ' x) : D.IsIsotopicRel D' := by
  have hcos := Real.continuous_cos.comp_continuousOn hθ
  have hsin := Real.continuous_sin.comp_continuousOn hθ
  have hone : ∀ x, ‖(⟨Real.cos (θ x), Real.sin (θ x)⟩ : ℂ)‖ = 1 := fun x => by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  exact D.isIsotopicRel_of_angle D' hball hc hf hv ((hcos.smul hn).add (hsin.smul hmc))
    (fun q hq => hm.turnField_notMem θ hq) hv' hm hn hmc
    (g := fun x => ⟨Real.cos (θ x), Real.sin (θ x)⟩)
    (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hcos.prodMk hsin))
    (D.surface.isCode_turnField n m θ) hθ hθ' (fun x _ => by simp [hone])
    fun x hx => ⟨hb x hx, hone x, rfl⟩

end Diagram

/-- **The angle of a code on a cone.**  A function without zeros on the product of a link with
`[r, 1]` which is `1` at the outer end has a continuous angle there which vanishes at that end. -/
theorem SphereLink.exists_angle_cone (T : SphereLink) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {g : E4 → ℂ} (hg : ContinuousOn g (T.cone r)) (hne : ∀ x ∈ T.cone r, g x ≠ 0)
    (h1 : ∀ p ∈ T.carrier, g p = 1) :
    ∃ θ : E4 → ℝ, ContinuousOn θ (T.cone r) ∧ (∀ p ∈ T.carrier, θ p = 0) ∧
      ∀ x ∈ T.cone r, (g x).re = ‖g x‖ * Real.cos (θ x) ∧ (g x).im = ‖g x‖ * Real.sin (θ x) := by
  classical
  have h1r : (0 : ℝ) < 1 - r := sub_pos.2 hr1
  let pt : ↑unitInterval × ↥T.carrier → E4 := fun q =>
    (1 - (q.1 : ℝ) * (1 - r)) • ((q.2 : sphere (0 : E4) 1) : E4)
  have hpt : ∀ q, pt q ∈ T.cone r := fun q => ⟨q.2, q.2.2, _,
    ⟨by nlinarith [q.1.2.2], by nlinarith [q.1.2.1]⟩, rfl⟩
  have hptc : Continuous pt := by fun_prop
  have hgc : Continuous fun q => g (pt q) := hg.comp_continuous hptc hpt
  let H : C(↑unitInterval × ↥T.carrier, Circle) :=
    ⟨fun q => ⟨‖g (pt q)‖⁻¹ • g (pt q), mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (hne _ (hpt q)))⟩,
      ((hgc.norm.inv₀ fun q => norm_ne_zero_iff.2 (hne _ (hpt q))).smul hgc).subtype_mk _⟩
  have hH0 : ∀ a : ↥T.carrier, H (0, a) = Circle.exp (0 : ℝ) := fun a => by
    rw [Circle.exp_zero]
    refine Subtype.ext ?_
    show ‖g (pt (0, a))‖⁻¹ • g (pt (0, a)) = 1
    rw [show pt (0, a) = ((a : sphere (0 : E4) 1) : E4) by simp [pt], h1 _ a.2]
    simp
  let F := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const ↥T.carrier 0) hH0
  let θ : E4 → ℝ := fun x => if h : x ∈ T.cone r then
    F (projIcc 0 1 zero_le_one ((1 - ‖x‖) / (1 - r)), ⟨h.choose, h.choose_spec.1⟩) else 0
  have hθpt : ∀ q, θ (pt q) = F q := fun q => by
    have hq := hpt q
    set t := 1 - (q.1 : ℝ) * (1 - r)
    have ht : 0 < t := by nlinarith [q.1.2.2]
    obtain ⟨hp, s, hs, e⟩ := hq.choose_spec
    have hn : ‖pt q‖ = t := by
      simp [pt, norm_smul, norm_eq_of_mem_sphere, abs_of_pos ht, t]
    have hst : s = t := by
      rw [← hn, e, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (hr.le.trans hs.1)]
    have hpq : hq.choose = (q.2 : sphere (0 : E4) 1) :=
      Subtype.ext (smul_right_injective E4 ht.ne' ((hst ▸ e).symm))
    simp only [θ, dif_pos hq, hn]
    refine congrArg F (Prod.ext ?_ (Subtype.ext hpq))
    have hu : (1 - t) / (1 - r) = q.1 := by simp [t, h1r.ne']
    rw [hu, projIcc_val]
  have hsurj : ∀ x ∈ T.cone r, ∃ q, pt q = x := by
    rintro _ ⟨p, hp, t, ht, rfl⟩
    refine ⟨(⟨(1 - t) / (1 - r), div_nonneg (by linarith [ht.2]) h1r.le,
      (div_le_one h1r).2 (by linarith [ht.1])⟩, ⟨p, hp⟩), ?_⟩
    show (1 - (1 - t) / (1 - r) * (1 - r)) • (p : E4) = t • (p : E4)
    rw [div_mul_cancel₀ _ h1r.ne', sub_sub_cancel]
  refine ⟨θ, ?_, fun p hp => ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let back : T.cone r → ↑unitInterval × ↥T.carrier := fun x =>
      (projIcc 0 1 zero_le_one ((1 - ‖(x : E4)‖) / (1 - r)),
        ⟨⟨‖(x : E4)‖⁻¹ • (x : E4), by
          obtain ⟨p, hp, t, ht, e⟩ := x.2
          rw [e, norm_smul, norm_eq_of_mem_sphere, mul_one,
            Real.norm_of_nonneg (hr.le.trans ht.1), inv_smul_smul₀ (hr.trans_le ht.1).ne']
          exact p.2⟩, by
          obtain ⟨p, hp, t, ht, e⟩ := x.2
          convert hp
          rw [e, norm_smul, norm_eq_of_mem_sphere, mul_one,
            Real.norm_of_nonneg (hr.le.trans ht.1), inv_smul_smul₀ (hr.trans_le ht.1).ne']⟩)
    have hne0 : ∀ x : T.cone r, ‖(x : E4)‖ ≠ 0 := fun x => by
      obtain ⟨p, hp, t, ht, e⟩ := x.2
      rw [e, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_ne_zero_iff]
      exact (hr.trans_le ht.1).ne'
    have hback : Continuous back := by
      refine (continuous_projIcc.comp (by fun_prop)).prodMk ?_
      exact ((((continuous_subtype_val.norm).inv₀ hne0).smul
        continuous_subtype_val).subtype_mk _).subtype_mk _
    refine (F.continuous.comp hback).congr fun x => ?_
    show F (back x) = θ x
    have hx : pt (back x) = x := by
      obtain ⟨p, hp, t, ht, e⟩ := x.2
      have hn : ‖(x : E4)‖ = t := by
        rw [e, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hr.le.trans ht.1)]
      show (1 - (projIcc 0 1 zero_le_one ((1 - ‖(x : E4)‖) / (1 - r)) : ℝ) * (1 - r)) •
        (‖(x : E4)‖⁻¹ • (x : E4)) = x
      rw [hn, projIcc_of_mem _ ⟨div_nonneg (by linarith [ht.2]) h1r.le,
        (div_le_one h1r).2 (by linarith [ht.1])⟩]
      rw [div_mul_cancel₀ _ h1r.ne', sub_sub_cancel, smul_inv_smul₀ (hr.trans_le ht.1).ne']
    rw [← hθpt (back x), hx]
  · have h : pt (0, ⟨p, hp⟩) = (p : E4) := by simp [pt]
    rw [← h, hθpt]
    exact Circle.isCoveringMap_exp.liftHomotopy_zero H _ hH0 _
  · obtain ⟨q, rfl⟩ := hsurj x hx
    have hn : (0 : ℝ) < ‖g (pt q)‖ := norm_pos_iff.2 (hne _ hx)
    have h := congrArg (fun z : Circle => (z : ℂ))
      (congrFun
        (Circle.isCoveringMap_exp.liftHomotopy_lifts H (ContinuousMap.const ↥T.carrier 0) hH0) q)
    simp only [comp_apply] at h
    rw [Circle.coe_exp, ← hθpt] at h
    have he : g (pt q) = ‖g (pt q)‖ • Complex.exp (θ (pt q) * Complex.I) := by
      rw [h]
      exact (smul_inv_smul₀ hn.ne' _).symm
    constructor
    · conv_lhs => rw [he, Complex.smul_re, Complex.exp_ofReal_mul_I_re, smul_eq_mul]
    · conv_lhs => rw [he, Complex.smul_im, Complex.exp_ofReal_mul_I_im, smul_eq_mul]

end Lasagna

end
