/-
Diagrams moved by diffeomorphisms which keep all norms.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidFrames
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.Transport.Pushforward

/-!
# Dotted annuli moved by norm-keeping diffeomorphisms

A diffeomorphism of `ℝ⁴` which keeps all norms and fixes the spheres of radius `1 / 2` and `1`
carries a diagram with one half ball and a dot ball to one with the same half ball and the moved
dot ball, and the value does not change.

## Main results

* `Lasagna.Diagram.exists_fixedPush`: **the moved diagram and its value**.
-/

open scoped Manifold ContDiff DirectSum RealInnerProductSpace
open Metric Set

noncomputable section

namespace Lasagna

universe v w

variable {K T : SphereLink} {f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)}

/-- The differential of a map which keeps all norms keeps the inner product with a fixed
point. -/
theorem inner_fderiv_of_norm_eq {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {p : EuclideanSpace ℝ (Fin 4)} (hf : DifferentiableAt ℝ f p) (hn : ∀ x, ‖f x‖ = ‖x‖)
    (hp : f p = p) (a : EuclideanSpace ℝ (Fin 4)) : ⟪p, fderiv ℝ f p a⟫ = ⟪p, a⟫ := by
  have hline : HasDerivAt (fun s : ℝ => p + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add p
  have h1 := (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).norm_sq
  have h2 := hline.norm_sq
  rw [show (fun s : ℝ => ‖(f ∘ fun s : ℝ => p + s • a) s‖ ^ 2) = fun s : ℝ => ‖p + s • a‖ ^ 2 from
    funext fun s => by rw [Function.comp_apply, hn]] at h1
  have e := h1.unique h2
  simp only [Function.comp_apply, zero_smul, add_zero, hp] at e
  linarith

/-- A crossing of a scaled sphere which a norm-keeping diffeomorphism fixes stays one. -/
theorem Surface.Crosses.push_of_fixed
    (hn : ∀ x, ‖f x‖ = ‖x‖) {c : ℝ} (hc : 0 < c) {φ : Ball (Manifold.Orientation.euclidean 4)}
    (hφ : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, φ.toFun p = c • p)
    (hφd : ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      fderiv ℝ φ.toFun p = c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))
    (hfix : ∀ x, ‖x‖ = c → f x = x) {S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (h : S.Crosses φ K) : (S.push f).Crosses φ K := by
  have hfs : f ∘ φ.sphereMap = φ.sphereMap := funext fun p => hfix _ (by
    rw [show φ.sphereMap p = c • (p : EuclideanSpace ℝ (Fin 4)) from
      hφ p (sphere_subset_closedBall p.2), norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hc.le])
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · have e : f '' range φ.sphereMap = range φ.sphereMap := by rw [← range_comp, hfs]
    show f '' S.carrier ∩ range φ.sphereMap = _
    rw [← e, ← image_inter (f := ⇑f) f.injective, h1, ← image_comp, hfs]
  · obtain ⟨a, ha, hm⟩ := h2 v hv
    set p : EuclideanSpace ℝ (Fin 4) := (v.proj : EuclideanSpace ℝ (Fin 4))
    have hp : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := v.proj.2
    have hd : DifferentiableAt ℝ f (c • p) :=
      (f.contMDiff.contDiff).differentiable (by simp) _
    have hcp : f (c • p) = c • p := hfix _ (by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hp, mul_one, Real.norm_of_nonneg hc.le])
    refine ⟨fderiv ℝ f (c • p) a, ?_, ⟨_, hm, ?_⟩⟩
    · have e := inner_fderiv_of_norm_eq hd hn hcp a
      rw [real_inner_smul_left, real_inner_smul_left] at e
      rw [real_inner_comm]
      rw [mul_left_cancel₀ hc.ne' e, real_inner_comm]
      exact ha
    · refine Prod.ext (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)) ?_
      · show f (φ.toFun p) = φ.toFun p
        rw [hφ p (sphere_subset_closedBall hp), hcp]
      · show mfderiv (𝓡 4) (𝓡 4) f (φ.toFun p) (mfderiv (𝓡 4) (𝓡 4) φ.toFun p a) =
          mfderiv (𝓡 4) (𝓡 4) φ.toFun p (fderiv ℝ f (c • p) a)
        rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, hφd p hp, hφ p (sphere_subset_closedBall hp)]
        show fderiv ℝ f (c • p) (c • a) = c • fderiv ℝ f (c • p) a
        exact map_smul _ _ _
      · show tangentMap (𝓡 4) (𝓡 4) f (tangentMap (𝓡 3) (𝓡 4) φ.sphereMap v) = _
        rw [← tangentMap_comp_at v (f.mdifferentiable (by simp) _)
          (φ.mdifferentiableAt_sphereMap v.proj), hfs]
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, h3 (mem_image_of_mem _ hv), ?_⟩
    rw [← tangentMap_comp_at v (f.mdifferentiable (by simp) _)
      (φ.mdifferentiableAt_sphereMap v.proj), hfs]

/-- **A diagram with a half ball and a dot ball, moved.**  Its value does not change. -/
theorem Diagram.exists_fixedPush {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) T)
    (hE : IsHalfBall (E.ball (some ())))
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hn : ∀ x, ‖f x‖ = ‖x‖) (hs : ∀ x, ‖x‖ = 1 / 2 ∨ ‖x‖ = 1 → f x = x) :
    ∃ E' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) T,
      E'.ball none = (E.ball none).push f hf ∧ E'.ball (some ()) = E.ball (some ()) ∧
      E'.surface = E.surface.push f ∧
      letI := optionOrder Unit
      ∀ (d : Option Unit → ℤ × ℤ)
        (lab : ∀ b : Option Unit, A.space (b.elim roundUnknot fun _ => K) (d b)),
        DirectSum.of (fun p => A.space T p) (E'.surface.degree N d) (A.evaluate E' d lab) =
          DirectSum.of (fun p => A.space T p) (E.surface.degree N d) (A.evaluate E d lab) := by
  have hB : ∀ {c : ℝ}, f '' closedBall 0 c = closedBall 0 c := fun {c} => by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx => ?_
    · rw [mem_preimage, mem_closedBall_zero_iff, hn]
      exact mem_closedBall_zero_iff.1 hx
    · obtain ⟨y, rfl⟩ := f.surjective x
      exact mem_image_of_mem f (mem_closedBall_zero_iff.2 (hn y ▸ mem_closedBall_zero_iff.1 hx))
  have himg : (E.ball (some ())).image = closedBall 0 (1 / 2) := by
    refine (image_congr hE).trans ?_
    rw [image_smul, _root_.smul_closedBall _ _ zero_le_one, smul_zero,
      Real.norm_of_nonneg (by norm_num), mul_one]
  have hsome : f '' (E.ball (some ())).image = (E.ball (some ())).image := by rw [himg, hB]
  have hstd : f ∘ Ball.standard.sphereMap = Ball.standard.sphereMap :=
    funext fun p => hs _ (Or.inr (norm_eq_of_mem_sphere p))
  have hhalf : f ∘ (E.ball (some ())).sphereMap = (E.ball (some ())).sphereMap := funext fun p =>
    hs _ (Or.inl (by
      rw [show (E.ball (some ())).sphereMap p = (1 / 2 : ℝ) • (p : EuclideanSpace ℝ (Fin 4)) from
        hE p (sphere_subset_closedBall p.2), norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (by norm_num)]))
  let β : Option Unit → Ball (Manifold.Orientation.euclidean 4) := fun b =>
    b.elim ((E.ball none).push f hf) fun _ => E.ball (some ())
  have hβi : ∀ b, (β b).image = f '' (E.ball b).image := fun b => match b with
    | none => Ball.image_push f hf _
    | some () => hsome.symm
  have hβs : ∀ b, (β b).sphereMap = f ∘ (E.ball b).sphereMap := fun b => match b with
    | none => rfl
    | some () => hhalf.symm
  let E' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) T :=
    { ball := β
      surface := E.surface.push f
      disjoint' := fun i j hij => by
        show Disjoint (β i).image (β j).image
        rw [hβi, hβi]
        exact disjoint_image_of_injective f.injective (E.disjoint' hij)
      inter_image' := fun i => by
        show f '' E.surface.carrier ∩ _ = _
        rw [hβi, ← image_inter (f := ⇑f) f.injective, E.inter_image', hβs, image_comp]
      crosses' := fun b => match b with
        | none => (E.crosses' none).push f hf
        | some () => (E.crosses' (some ())).push_of_fixed hn (by norm_num) hE
            (fun p hp => hE.fderiv_eq (mem_sphere_zero_iff_norm.1 hp).le)
            fun x hx => hs x (Or.inl hx)
      image_subset' := fun i => by
        rw [hβi]
        rintro _ ⟨x, hx, rfl⟩
        rw [mem_ball_zero_iff, hn]
        exact mem_ball_zero_iff.1 (E.image_subset' i hx)
      carrier_subset' := (image_mono E.carrier_subset').trans hB.subset
      crosses_standard' := E.crosses_standard'.push_of_fixed hn one_pos
        (fun p _ => (one_smul ℝ p).symm) (fun p _ => (fderiv_id).trans (one_smul ℝ _).symm)
        fun x hx => hs x (Or.inr hx)
      boundary_eq' := by
        show f '' E.surface.boundary = _
        rw [E.boundary_eq', image_union, image_iUnion, ← image_comp, hstd]
        simp only [hβs, image_comp] }
  refine ⟨E', rfl, rfl, rfl, fun d lab => ?_⟩
  let _ := optionOrder Unit
  exact (A.of_evaluate_eq_of_isCarriedTo E E' (f := f) (e := Equiv.refl _)
    (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨rfl, rfl, rfl, fun i => (hβi i).symm, fun i p => (congrFun (hβs i) p).symm,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
      fun i => (SphereLink.isMappedTo_refl _)⟩
    hf hB (fun p hp => hs p (Or.inr (mem_sphere_zero_iff_norm.1 hp)))
    (d := d) (v := lab) (d' := d) (v' := lab)
    fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm).trans
      (by rw [koszulSign_refl, Units.val_one, one_smul])

end Lasagna

end
