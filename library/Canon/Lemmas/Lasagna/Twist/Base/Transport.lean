/-
Algebras that ignore framings and isotopies of the sphere.
-/
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer
import Canon.Lemmas.Lasagna.Twist.Basic

/-!
# Transport of ignored framings

The end of an isotopy of the sphere from the identity extends over the ball, keeping the norm and
radially outside any given radius: conjugate the extension by a scaling.  It pulls a cylinder
over the image of a link back to a cylinder over the link, so an algebra ignores the framing of
the image if it ignores that of the link.

## Main results

* `Lasagna.exists_shellExtension_of_pos`: the extension, radial outside the radius `r`.
* `Lasagna.Diagram.IsCylinder.exists_carried`: the cylinder pulled back.
* `Lasagna.Theory.ignoresFraming_iff_of_isMappedTo`: transport.
-/

open scoped Manifold ContDiff DirectSum Topology
open Metric Set Bundle

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {g : sphere (0 : E4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1}

/-- **The extension of the end of an isotopy, radial outside any given radius.** -/
theorem exists_shellExtension_of_pos (hi : Manifold.IsSmoothlyIsotopicRefl g) {r : ℝ}
    (hr : 0 < r) :
    ∃ Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ ∧
        (∀ x, ‖Φ x‖ = ‖x‖) ∧
        ∀ (p : sphere (0 : E4) 1) (ρ : ℝ), r ≤ ρ → Φ (ρ • (p : E4)) = ρ • (g p : E4) := by
  obtain ⟨Φ, hΦo, hn, hΦ⟩ := exists_shellExtension hi
  set c : ℝ := (2 * r)⁻¹
  have hc : 0 < c := by positivity
  have hs : ∀ (a : ℝ) {f : E4 → E4}, ContDiff ℝ ∞ f → ContMDiff (𝓡 4) (𝓡 4) ∞ fun x =>
      a⁻¹ • f (a • x) := fun a f hf =>
    (show ContDiff ℝ ∞ fun x => a⁻¹ • f (a • x) by fun_prop).contMDiff
  let Ψ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := fun x => c⁻¹ • Φ (c • x)
      invFun := fun x => c⁻¹ • Φ.symm (c • x)
      left_inv := fun x => by simp [smul_inv_smul₀ hc.ne', inv_smul_smul₀ hc.ne']
      right_inv := fun x => by simp [smul_inv_smul₀ hc.ne', inv_smul_smul₀ hc.ne']
      contMDiff_toFun := hs c (contMDiff_iff_contDiff.1 Φ.contMDiff)
      contMDiff_invFun := hs c (contMDiff_iff_contDiff.1 Φ.symm.contMDiff) }
  refine ⟨Ψ, fun x => ?_, fun x => ?_, fun p ρ hρ => ?_⟩
  · obtain ⟨B, hB, hBo⟩ := hΦo (c • x)
    refine ⟨B, fun u => (hB u).trans ?_, hBo⟩
    have hd : HasFDerivAt Φ (fderiv ℝ Φ (c • x)) (c • x) :=
      ((contMDiff_iff_contDiff.1 Φ.contMDiff).differentiable (by simp) _).hasFDerivAt
    have h : HasFDerivAt Ψ (fderiv ℝ Φ (c • x)) x := by
      refine ((hd.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c)).const_smul c⁻¹).congr_fderiv
        (ContinuousLinearMap.ext fun w => ?_)
      simp [inv_smul_smul₀ hc.ne']
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, h.fderiv]
    rfl
  · show ‖c⁻¹ • Φ (c • x)‖ = ‖x‖
    rw [norm_smul, hn, norm_smul, ← mul_assoc, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc.ne'),
      one_mul]
  · have h2 : 1 / 2 ≤ c * ρ :=
      le_trans (le_of_eq (by simp only [c]; field_simp)) (mul_le_mul_of_nonneg_left hρ hc.le)
    show c⁻¹ • Φ (c • ρ • (p : E4)) = ρ • (g p : E4)
    rw [smul_smul, hΦ p _ h2, smul_smul, inv_mul_cancel_left₀ hc.ne']

/-- **A cylinder over the image of a link is carried from one over the link.** -/
theorem Diagram.IsCylinder.exists_carried (hi : Manifold.IsSmoothlyIsotopicRefl g)
    {K K' : SphereLink} (hK : K.IsMappedTo g K') {E' : Diagram (fun _ : Unit => K') K'}
    (hE : E'.IsCylinder) :
    ∃ (E : Diagram (fun _ : Unit => K) K) (Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4), E.IsCylinder ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ ∧
      Φ '' closedBall 0 1 = closedBall 0 1 ∧ (∀ p : sphere (0 : E4) 1, Φ p = g p) ∧
      IsCarriedTo Φ (Equiv.refl Unit) (fun _ => g) E.ball (fun _ : Unit => K) E.surface
        E'.ball (fun _ : Unit => K') E'.surface := by
  obtain ⟨r, h0, h1, hb, hc⟩ := hE
  obtain ⟨Φ, hΦo, hn, hΦ⟩ := exists_shellExtension_of_pos hi h0
  have hn' : ∀ x, ‖Φ.symm x‖ = ‖x‖ := fun x => by rw [← hn (Φ.symm x), Φ.apply_symm_apply]
  have hcl : ∀ a : ℝ, Φ '' closedBall 0 a = closedBall 0 a ∧
      Φ.symm '' closedBall 0 a = closedBall 0 a := fun a => by
    constructor <;> refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx => ?_
    · simpa [mem_closedBall_zero_iff, hn] using hx
    · exact ⟨Φ.symm x, by simpa [mem_closedBall_zero_iff, hn'] using hx, Φ.apply_symm_apply x⟩
    · simpa [mem_closedBall_zero_iff, hn'] using hx
    · exact ⟨Φ x, by simpa [mem_closedBall_zero_iff, hn] using hx, Φ.symm_apply_apply x⟩
  have hbs : (E'.ball ()).sphereMap = fun q : sphere (0 : E4) 1 => r • (q : E4) :=
    funext fun q => hb q (sphere_subset_closedBall q.2)
  have himg : (E'.ball ()).image = closedBall 0 r := by
    rw [Ball.image, image_congr hb, image_smul, smul_closedBall r (0 : E4) zero_le_one]
    simp [abs_of_pos h0]
  have hinv : ∀ ρ, r ≤ ρ → ∀ q : sphere (0 : E4) 1,
      Φ.symm (ρ • (g q : E4)) = ρ • (q : E4) := fun ρ hρ q => by
    rw [← hΦ q ρ hρ, Φ.symm_apply_apply]
  have hcar : ∀ ρ, r ≤ ρ → Φ.symm '' ((fun q : sphere (0 : E4) 1 => ρ • (q : E4)) '' K'.carrier) =
      (fun q : sphere (0 : E4) 1 => ρ • (q : E4)) '' K.carrier := fun ρ hρ => by
    rw [OrientedFramedLink.carrier_eq_image hK, image_image, image_image]
    exact image_congr fun q _ => hinv ρ hρ q
  have hU : ∀ C : Set (sphere (0 : E4) 1),
      (⋃ u, (E'.ball u).sphereMap '' C) = (E'.ball ()).sphereMap '' C := fun C => by
    show (⋃ _ : Unit, (E'.ball ()).sphereMap '' C) = _
    exact iUnion_const _
  have hss : Ball.standard.sphereMap = fun q : sphere (0 : E4) 1 => (1 : ℝ) • (q : E4) :=
    funext fun q => (one_smul ℝ (q : E4)).symm
  let E : Diagram (fun _ : Unit => K) K :=
    { ball := E'.ball
      surface := E'.surface.push Φ.symm
      disjoint' := E'.disjoint'
      inter_image' := fun u => by
        show Φ.symm '' E'.surface.carrier ∩ (E'.ball ()).image = _
        rw [himg, ← (hcl r).2, ← image_inter (f := ⇑Φ.symm) Φ.symm.injective, ← himg,
          E'.inter_image' (), hbs]
        exact hcar r le_rfl
      crosses' := fun u =>
        (E'.crosses' ()).symm_push_sphere h0 (fun q => hΦ q r le_rfl) hn hb hK
      image_subset' := E'.image_subset'
      carrier_subset' := by
        rintro _ ⟨x, hx, rfl⟩
        simpa [mem_closedBall_zero_iff, hn'] using E'.carrier_subset' hx
      crosses_standard' := E'.crosses_standard'.symm_push_sphere one_pos
        (fun q => hΦ q 1 h1.le) hn (fun p _ => (one_smul ℝ p).symm) hK
      boundary_eq' := by
        show Φ.symm '' E'.surface.boundary = _
        rw [E'.boundary_eq', hU, hU, image_union, hbs, hss, hcar 1 h1.le, hcar r le_rfl] }
  refine ⟨E, Φ, ⟨r, h0, h1, hb, ?_⟩, hΦo, (hcl 1).1,
    fun p => by simpa using hΦ p 1 h1.le, ?_, ?_, ?_, fun u => ?_, fun u p => ?_,
    fun _ => preserves_of_isotopicRefl hi, fun _ => hK⟩
  · show Φ.symm '' E'.surface.carrier = _
    rw [hc]
    ext x
    constructor
    · rintro ⟨_, ⟨q, hq, t, ht, rfl⟩, rfl⟩
      rw [OrientedFramedLink.carrier_eq_image hK] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      exact ⟨q, hq, t, ht, hinv t ht.1 q⟩
    · rintro ⟨q, hq, t, ht, rfl⟩
      exact ⟨_, ⟨g q, OrientedFramedLink.carrier_eq_image hK ▸ mem_image_of_mem _ hq, t, ht, rfl⟩,
        hinv t ht.1 q⟩
  · show Φ '' (Φ.symm '' E'.surface.carrier) = _
    simp [image_image]
  · show Prod.map _ _ '' (Prod.map _ _ '' E'.surface.frames) = _
    rw [image_image]
    exact (image_congr fun p _ => Prod.ext (tangentMap_symm_tangentMap Φ.symm p.1)
      (tangentMap_symm_tangentMap Φ.symm p.2)).trans (image_id _)
  · show _ '' (_ '' E'.surface.normal) = _
    rw [image_image]
    exact (image_congr fun p _ => tangentMap_symm_tangentMap Φ.symm p).trans (image_id _)
  · show Φ '' (E'.ball ()).image = (E'.ball ()).image
    rw [himg]
    exact (hcl r).1
  · show Φ ((E'.ball ()).sphereMap p) = (E'.ball ()).sphereMap (g p)
    rw [hbs]
    exact hΦ p _ le_rfl

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N} {K K' : SphereLink}

/-- An algebra that ignores the framing of a link ignores that of its image under the end of an
isotopy of the sphere. -/
theorem IgnoresFraming.of_isMappedTo (h : A.IgnoresFraming K)
    (hi : Manifold.IsSmoothlyIsotopicRefl g) (hK : K.IsMappedTo g K') : A.IgnoresFraming K' := by
  intro E' hE' d z
  obtain ⟨E, Φ, hE, hΦo, hball, hΦ, hc⟩ := hE'.exists_carried hi hK
  have hg := preserves_of_isotopicRefl hi
  let τ := A.transport g hg K K' hK
  have key := A.evaluate_natural' E E' Φ (Equiv.refl Unit) (fun _ => g) g hc hΦo hball hΦ hg hK
    (fun _ => d) (fun _ => d) (fun _ => (τ d).symm z) (fun _ => z) fun _ => by simp [τ]
  rw [koszulSign_of_subsingleton, Units.val_one, one_smul] at key
  refine key.trans ?_
  have e := congrArg (DirectSum.map fun p => (τ p).toLinearMap.toAddMonoidHom)
    (h E hE d ((τ d).symm z))
  rw [DirectSum.map_of, DirectSum.map_of] at e
  exact e.trans (congrArg _ ((τ d).apply_symm_apply z))

/-- **Transport of ignored framings along an isotopy of the sphere.** -/
theorem ignoresFraming_iff_of_isMappedTo (hi : Manifold.IsSmoothlyIsotopicRefl g)
    (hK : K.IsMappedTo g K') : A.IgnoresFraming K ↔ A.IgnoresFraming K' := by
  refine ⟨fun h => h.of_isMappedTo hi hK, fun h => h.of_isMappedTo hi.symm ?_⟩
  constructor
  · rw [← hK.1, image_image]
    exact (image_congr fun v _ => tangentMap_symm_tangentMap g v).trans (image_id _)
  · rw [← hK.2, image_image]
    exact (image_congr fun v _ => tangentMap_symm_tangentMap g v).trans (image_id _)

end Theory

end Lasagna

end
