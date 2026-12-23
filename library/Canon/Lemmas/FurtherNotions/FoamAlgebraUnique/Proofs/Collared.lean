/-
Diagrams with one ball have radial collars after a motion.
-/
import Canon.Lemmas.Manifold.DiscTheoremLarge
import Canon.Lemmas.FurtherNotions.Models.Twist.ForwardRule
import Canon.Models.StatementNotions.Shapes.Carried

/-!
# Radial collars of diagrams with one ball

Every diagram with one ball has the values, in all lasagna algebras, of a diagram with the round ball
of radius `1/2` about the origin whose surface is the cone over the links near both spheres.

## Main results

* `Lasagna.Diagram.exists_collared`: the collared diagram.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The last stage of a supported family of motions of `ℝ⁴`, as a diffeomorphism that preserves the
orientation. -/
theorem exists_diffeomorph_of_supportedFamily {O : Set E4} {Θ : ℝ → E4 → E4}
    (h : Manifold.IsSupportedFamily O Θ) :
    ∃ f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, (∀ x, f x = Θ 1 x) ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f := by
  obtain ⟨Θ', hΘ', hinv⟩ := h.exists_inverse
  refine ⟨{ toEquiv := ⟨Θ 1, Θ' 1, fun x => (hinv 1 x).1, fun x => (hinv 1 x).2⟩
            contMDiff_toFun := (h.contDiff 1).contMDiff
            contMDiff_invFun := (hΘ'.contDiff 1).contMDiff }, fun _ => rfl, fun x => ?_⟩
  let B : E4 ≃L[ℝ] E4 := (LinearEquiv.ofBijective (fderiv ℝ (Θ 1) x : E4 →ₗ[ℝ] E4)
    (h.bijective_fderiv 1 x)).toContinuousLinearEquiv
  obtain ⟨C, hC, hCo⟩ :=
    Manifold.Orientation.euclidean_preserves_of_det_pos B (h.det_fderiv_pos 1 x) x
  refine ⟨C, fun v => (hC v).trans ?_, hCo⟩
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, B.fderiv]
  rfl

/-- A bijection that fixes the points outside a set in the open unit ball keeps the closed ball. -/
theorem image_closedBall_of_fixed {f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {C : Set E4}
    (hC : C ⊆ Metric.ball 0 1) (hf : ∀ x ∉ C, f x = x) : f '' closedBall 0 1 = closedBall 0 1 := by
  have key : ∀ x, f x ∈ closedBall (0 : E4) 1 ↔ x ∈ closedBall (0 : E4) 1 := fun x => by
    by_cases hx : x ∈ C
    · refine iff_of_true ?_ (ball_subset_closedBall (hC hx))
      by_contra hn
      have hfx : f x ∉ C := fun h => hn (ball_subset_closedBall (hC h))
      have h2 : f x = x := f.injective (hf _ hfx)
      exact hfx (h2.symm ▸ hx)
    · rw [hf x hx]
  refine Subset.antisymm (image_subset_iff.2 fun x hx => (key x).2 hx) fun y hy =>
    ⟨f.symm y, (key _).1 (by rwa [f.apply_symm_apply]), f.apply_symm_apply y⟩

variable {K T : SphereLink}

/-- Diagrams with one ball that agree up to a parametrisation of the ball fixed on the sphere have
the same map. -/
theorem Theory.totalMap_eq_of_sphere {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    (D D' : Diagram (fun _ : Unit => K) T) (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4)
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hball : f '' closedBall 0 1 = closedBall 0 1) (hfix : ∀ p ∈ sphere (0 : E4) 1, f p = p)
    (hi : f '' (D.ball ()).image = (D'.ball ()).image)
    (hb : ∀ p, f ((D.ball ()).sphereMap p) = (D'.ball ()).sphereMap p)
    (hs : D'.surface = D.surface.push f) : A.totalMap D' = A.totalMap D := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of]
  have hG : IsCarriedTo f (Equiv.refl Unit)
      (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞) D.ball (fun _ => K) D.surface
      D'.ball (fun _ => K) D'.surface :=
    ⟨by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl, fun _ => hi, fun _ p => hb p,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => K.isMappedTo_refl⟩
  refine (A.of_evaluate_eq_of_isCarriedTo D D' hG hf hball hfix (d := fun _ => d) (d' := fun _ => d)
    (v := fun _ => x) (v' := fun _ => x) fun _ => congrArg _ (A.transport_refl' _ _ _ _ _).symm).trans
    (by rw [koszulSign_refl, Units.val_one, one_smul])

/-- A ball inside the open unit ball is made round about the origin, with any radius, on a smaller
concentric ball. -/
theorem Ball.exists_rounded (B : Ball (Manifold.Orientation.euclidean 4))
    (hB : B.image ⊆ Metric.ball 0 1) {s c : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) φ ∧
      (∃ C, IsCompact C ∧ C ⊆ Metric.ball 0 1 ∧ ∀ x ∉ C, φ x = x) ∧
      ∀ v ∈ closedBall (0 : E4) 1, φ (B.toFun (s • v)) = c • v := by
  obtain ⟨U, hU, hUc, hb, hinj, hdet⟩ := GlTwo.det_fderiv_ball_pos B
  obtain ⟨Θ, hΘ, hev⟩ := Manifold.exists_supportedFamily_eqOn_ball hU hUc hb hinj
    (fun x hx => (LinearEquiv.ofIsUnitDet (v := Module.finBasis ℝ E4)
      (v' := Module.finBasis ℝ E4) (f := (fderiv ℝ B.toFun x).toLinearMap)
      (by rw [LinearMap.det_toMatrix]; exact (hdet x hx).ne'.isUnit)).bijective)
    (hdet 0 (hUc (mem_closedBall_self zero_le_one)))
  obtain ⟨Φ, hΦ, hΦo⟩ := exists_diffeomorph_of_supportedFamily hΘ
  have hΦB : ∀ p ∈ closedBall (0 : E4) 1, Φ p = B.toFun p := fun p hp =>
    (hΦ p).trans (hev.self_of_nhdsSet p hp)
  obtain ⟨χ, hχ, hχi, hχo, hχb, hχs⟩ :=
    Manifold.exists_isLocalDiffeomorph_smul (n := 4) hs.1 hs.2
  obtain ⟨χ', hχ', hχi', hχo', hχb', hχs'⟩ :=
    Manifold.exists_isLocalDiffeomorph_smul (n := 4) hc.1 hc.2
  obtain ⟨φ, hφ, hC, hφΦ⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (Manifold.Orientation.euclidean 4) isOpen_ball (convex_ball (0 : E4) 1).isPreconnected
    (fun x _ => BoundarylessManifold.isInteriorPoint) (i := Φ ∘ χ) (i' := χ')
    (fun v => IsLocalDiffeomorphAt.comp _ _ (hχ v) (Φ.isLocalDiffeomorph (χ v)))
    (Φ.injective.comp hχi)
    (fun v => Manifold.Orientation.PreservesAt.comp (hΦo (χ v)) (hχo v)
      (Φ.mdifferentiable (by simp) _) (hχ.mdifferentiable (by simp) v))
    (fun v => hB ⟨χ v, ball_subset_closedBall (hχb v),
      (hΦB _ (ball_subset_closedBall (hχb v))).symm⟩) hχ' hχi' hχo' hχb'
  refine ⟨φ, hφ _, hC, fun v hv => ?_⟩
  have h := hφΦ v hv
  rw [comp_apply, hχs v hv, hχs' v hv, hΦB] at h
  · exact h
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
    exact (mul_le_of_le_one_right hs.1.le (mem_closedBall_zero_iff.1 hv)).trans hs.2.le

/-- **Diagrams with one ball have collars.**  A diagram with one ball has, in every lasagna algebra,
the map of one with the round ball of radius `1/2` whose surface is radial near both spheres. -/
theorem Diagram.exists_collared (D : Diagram (fun _ : Unit => K) T) :
    ∃ (E : Diagram (fun _ : Unit => K) T) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      (∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = (1 / 2 : ℝ) • p) ∧
      (∀ p : sphere (0 : E4) 1, ∀ r ∈ Icc (1 / 2 : ℝ) (1 / 2 + δ),
        r • (p : E4) ∈ E.surface.carrier ↔ p ∈ K.carrier) ∧
      (∀ p : sphere (0 : E4) 1, ∀ r ∈ Icc (1 - δ) 1,
        r • (p : E4) ∈ E.surface.carrier ↔ p ∈ T.carrier) ∧
      ∀ {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N), A.totalMap E = A.totalMap D := by
  obtain ⟨f₁, D₁, a, hf₁, hD₁, him₁⟩ := D.exists_isStraight_image
  have hv₁ : ∀ {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N),
      A.totalMap D₁ = A.totalMap D := by
    intro R _ N A
    obtain ⟨-, -, -, hv⟩ := A.exists_homeomorph_of_isImageUnder hf₁ him₁
    refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of]
    exact hv (fun _ => d) fun _ => x
  have hnorm : ∀ (p : sphere (0 : E4) 1) (t : ℝ), 0 ≤ t → ‖t • (p : E4)‖ = t := fun p t ht => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht]
  have hfixed : ∀ (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) (S : Set E4) (x : E4), f x = x →
      (x ∈ f '' S ↔ x ∈ S) := fun f S x h =>
    ⟨fun ⟨y, hy, e⟩ => f.injective (e.trans h.symm) ▸ hy, fun hx => ⟨x, hx, h⟩⟩
  -- the collar of the ball
  obtain ⟨c, hac, hc1⟩ := exists_between hD₁.lt_one
  obtain ⟨Ξ, hΞ, hΞsph, hΞimg, B, ρ, hρ0, hρ1, hBΩ, hbeq, hS⟩ := D₁.exists_collar_family ()
    isOpen_ball ((hD₁.image_subset ()).trans (closedBall_subset_ball hac))
  obtain ⟨f, hfΞ, hfo⟩ := exists_diffeomorph_of_supportedFamily hΞ
  have hffix : ∀ x ∉ Metric.ball (0 : E4) c, f x = x := fun x hx =>
    (hfΞ x).trans (hΞ.eq_of_notMem 1 hx)
  have hfsph : ∀ p ∈ sphere (0 : E4) 1, f p = p := fun p hp => hffix p fun h =>
    (mem_ball_zero_iff.1 h).not_ge (by rw [mem_sphere_zero_iff_norm.1 hp]; exact hc1.le)
  have hfcl := image_closedBall_of_fixed (ball_subset_ball hc1.le) hffix
  have hfc : (f : E4 → E4) = Ξ 1 := funext hfΞ
  obtain ⟨D₂, hb₂, hs₂⟩ := D₁.exists_carried f hfo hfcl hfsph
  obtain ⟨hX, -, hcone⟩ := hS D₂.surface (fun x _ => by rw [hs₂, ← hfc]; rfl)
    (fun q hq _ => by rw [hs₂, ← hfc]; exact mem_image_of_mem _ hq)
    fun u hu _ => by rw [hs₂, ← hfc]; exact mem_image_of_mem _ hu
  have hbimg : f '' (D₁.ball ()).image = (D₁.ball ()).image := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [hfΞ]
      exact (hΞimg 1 x).2 hx
    · refine ⟨f.symm y, (hΞimg 1 _).1 ?_, f.apply_symm_apply y⟩
      rwa [← hfΞ, f.apply_symm_apply]
  have hbsph : ∀ p, f ((D₁.ball ()).sphereMap p) = (D₁.ball ()).sphereMap p := fun p =>
    (hfΞ _).trans (hΞsph 1 p)
  have hi₂ : ∀ i, (D₂.ball i).image = (D₁.ball i).image := fun i => by
    rw [hb₂, Ball.image_push]
    exact hbimg
  have hp₂ : ∀ i, (D₂.ball i).sphereMap = (D₁.ball i).sphereMap := fun i => funext fun p => by
    rw [hb₂]
    exact hbsph p
  let D₃ : Diagram (fun _ : Unit => K) T :=
    { ball := D₁.ball
      surface := D₂.surface
      disjoint' := D₁.disjoint'
      inter_image' := fun i => by
        have h := D₂.inter_image' i
        rwa [hi₂, hp₂] at h
      crosses' := fun _ => hX
      image_subset' := D₁.image_subset'
      carrier_subset' := D₂.carrier_subset'
      crosses_standard' := D₂.crosses_standard'
      boundary_eq' := by simpa only [hp₂] using D₂.boundary_eq' }
  -- the round ball
  obtain ⟨s, hρs, hs⟩ := exists_between (show ρ < min 1 (2 * ρ) from lt_min hρ1 (by linarith))
  have hs0 : 0 < s := hρ0.trans hρs
  have hs1 : s < 1 := hs.trans_le (min_le_left _ _)
  have hs2 : s < 2 * ρ := hs.trans_le (min_le_right _ _)
  set κ := s / (2 * ρ) with hκ
  have hκ0 : 1 / 2 < κ := by
    rw [hκ, div_lt_div_iff₀ two_pos (by linarith)]
    linarith
  have hκ1 : κ < 1 := (div_lt_one (by linarith)).2 hs2
  obtain ⟨φ, hφo, ⟨C, hC, hC1, hφfix⟩, hφB⟩ := B.exists_rounded
    (hBΩ.trans (ball_subset_ball hc1.le)) ⟨hs0, hs1⟩ (c := κ) ⟨by linarith, hκ1⟩
  have hφv : ∀ x : E4, ‖x‖ ≤ s → φ (B.toFun x) = (2 * ρ)⁻¹ • x := fun x hx => by
    have h := hφB (s⁻¹ • x) (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le]
      exact (inv_mul_le_one₀ hs0).2 hx)
    rw [smul_inv_smul₀ hs0.ne', smul_smul] at h
    rw [h, hκ]
    congr 1
    field_simp
  obtain ⟨b, hb1, hCb⟩ := exists_lt_subset_ball hC.isClosed hC1
  have hφsph : ∀ p ∈ sphere (0 : E4) 1, φ p = p := fun p hp => hφfix p fun h =>
    (mem_ball_zero_iff.1 (hC1 h)).ne (mem_sphere_zero_iff_norm.1 hp)
  have hφcl := image_closedBall_of_fixed hC1 hφfix
  obtain ⟨D₄, hb₄, hs₄⟩ := D₃.exists_carried φ hφo hφcl hφsph
  have hball : ∀ p ∈ closedBall (0 : E4) 1, (D₄.ball ()).toFun p = (1 / 2 : ℝ) • p := by
    intro p hp
    rw [hb₄]
    show φ ((D₁.ball ()).toFun p) = _
    rw [hbeq p hp, hφv, smul_smul]
    · congr 1
      field_simp
    · rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.1 hp)).trans hρs.le
  have hcar : D₄.surface.carrier = φ '' D₂.surface.carrier := by rw [hs₄]; rfl
  obtain ⟨U, -, hUc, -, hBinj, -⟩ := B.exists_open'
  have hm1 : max c b < 1 := max_lt hc1 hb1
  refine ⟨D₄, min (κ - 1 / 2) ((1 - max c b) / 2), lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans (by linarith), hball, fun p r hr => ?_, fun p r hr => ?_, fun A => ?_⟩
  · have hr0 : 0 < r := by linarith [hr.1]
    have hrκ : r ≤ κ := by linarith [hr.2, min_le_left (κ - 1 / 2) ((1 - max c b) / 2)]
    have hx : ‖(2 * ρ * r) • (p : E4)‖ ≤ s := by
      rw [hnorm p _ (by positivity)]
      have := mul_le_mul_of_nonneg_left hrκ (show (0 : ℝ) ≤ 2 * ρ by linarith)
      rwa [hκ, mul_div_cancel₀ _ (by linarith)] at this
    have hxc : (2 * ρ * r) • (p : E4) ∈ closedBall (0 : E4) 1 :=
      mem_closedBall_zero_iff.2 (hx.trans hs1.le)
    have e : r • (p : E4) = φ (B.toFun ((2 * ρ * r) • (p : E4))) := by
      rw [hφv _ hx, smul_smul]
      congr 1
      field_simp
    rw [hcar, e, (show Injective (φ : E4 → E4) from φ.injective).mem_set_image]
    constructor
    · intro h
      obtain ⟨y, ⟨q, hq, t, ht, rfl⟩, hy⟩ := hcone.subset ⟨h, mem_image_of_mem _ hxc⟩
      have ht0 : 0 < t := hρ0.trans_le ht.1
      have hyc : t • (q : E4) ∈ closedBall (0 : E4) 1 :=
        mem_closedBall_zero_iff.2 ((hnorm q t ht0.le).trans_le ht.2)
      have h2 := hBinj (hUc hyc) (hUc hxc) hy
      have h3 := congrArg norm h2
      rw [hnorm q t ht0.le, hnorm p _ (by positivity)] at h3
      rw [h3] at h2
      have h4 := smul_right_injective E4 (show (2 * ρ * r) ≠ 0 by positivity) h2
      rwa [← Subtype.ext h4]
    · intro hp
      refine (hcone.symm.subset ⟨_, ⟨p, hp, 2 * ρ * r, ⟨?_, ?_⟩, rfl⟩, rfl⟩).1
      · nlinarith [hr.1]
      · rw [hnorm p _ (by positivity)] at hx
        exact hx.trans hs1.le
  · have hrm : max c b < r := by linarith [hr.1, min_le_right (κ - 1 / 2) ((1 - max c b) / 2)]
    have hcr : c < r := (le_max_left _ _).trans_lt hrm
    have hr0 : 0 < r := hD₁.pos.trans (hac.trans hcr)
    have hn := hnorm p r hr0.le
    rw [hcar, hfixed φ _ _ (hφfix _ fun h => by
      have := mem_ball_zero_iff.1 (hCb h)
      rw [hn] at this
      exact this.not_ge ((le_max_right _ _).trans hrm.le)), hs₂]
    show r • (p : E4) ∈ f '' D₁.surface.carrier ↔ _
    rw [hfixed f _ _ (hffix _ fun h => by
      have := mem_ball_zero_iff.1 h
      rw [hn] at this
      exact this.not_ge hcr.le)]
    constructor
    · intro h
      obtain ⟨q, hq, t, ht, e⟩ := hD₁.carrier_inter.subset
        ⟨h, show a ≤ ‖r • (p : E4)‖ by rw [hn]; exact (hac.trans hcr).le⟩
      have ht0 : 0 < t := hD₁.pos.trans_le ht.1
      have h3 := congrArg norm e
      rw [hn, hnorm q t ht0.le] at h3
      rw [← h3] at e
      rwa [Subtype.ext (smul_right_injective E4 hr0.ne' e)]
    · exact fun hp => (hD₁.carrier_inter.symm.subset
        ⟨p, hp, r, ⟨(hac.trans hcr).le, hr.2⟩, rfl⟩).1
  · refine (A.totalMap_eq_of_carried D₃ D₄ φ hφo hφcl hφsph (fun p _ => by rw [hb₄]; rfl)
      (by rw [hs₄]; rfl) (by rw [hs₄]; rfl) (by rw [hs₄]; rfl)).trans (Eq.trans ?_ (hv₁ A))
    exact A.totalMap_eq_of_sphere D₁ D₃ f hfo hfcl hfsph hbimg hbsph hs₂

end Lasagna

end
