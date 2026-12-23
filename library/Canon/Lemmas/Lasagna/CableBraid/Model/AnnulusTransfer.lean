/-
Dotted annuli along isotopies of tubes.
-/
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer

/-!
# Dotted annuli along isotopies of tubes

The radial extension of the end of an isotopy of the sphere that carries one tube to another
carries the annuli born along the components to annuli born along the components, each with its
dot ball.  The dot ball moves with the extension and keeps its link.

## Main results

* `Lasagna.norm_bornArc_lt_one`: born arcs stay in the open disc.
* `Lasagna.Diagram.IsDottedAnnulus.exists_carried`: dotted annuli of carried tubes.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ}

/-- The places of copies are below `1`. -/
theorem copyRadius_lt_one (j : ℕ) : copyRadius j < 1 := by
  rw [copyRadius, div_lt_one (by positivity)]
  linarith

/-- Born arcs stay in the open disc. -/
theorem norm_bornArc_lt_one (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ‖bornArc k i s‖ < 1 := by
  rw [bornArc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (mul_nonneg (by linarith [hs.2]) (Strand.copyRadius_pos _).le)
      (mul_nonneg hs.1 (Strand.copyRadius_pos _).le))]
  rcases hs.1.eq_or_lt with h | h
  · simp [← h, copyRadius_lt_one]
  · have h1 : (1 - s) * copyRadius (k.1 i) ≤ (1 - s) * 1 :=
      mul_le_mul_of_nonneg_left (copyRadius_lt_one _).le (by linarith [hs.2])
    have h2 : s * copyRadius (k.2 i) < s * 1 := mul_lt_mul_of_pos_left (copyRadius_lt_one _) h
    linarith

/-- The radii of born arcs are at least `1/2`. -/
theorem half_le_bornRadius (s : ℝ) : 1 / 2 ≤ bornRadius s := by
  rw [bornRadius]
  linarith [Real.sin_le_one (Real.pi * s)]

variable {L L' : Knot.Link (𝓡 3) S3 m} {T : Knot.Tube L} {T' : Knot.Tube L'}
  {Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

/-- The maps of the boundary spheres along a carried dotted annulus: `Ξ` at the cable, none at
the dot. -/
def dottedCarry (Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) : Option Unit → (S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) :=
  fun b => b.elim (Diffeomorph.refl (𝓡 3) S3 ∞) fun _ => Ξ

/-- **Dotted annuli of carried tubes are carried.** -/
theorem Diagram.IsDottedAnnulus.exists_carried
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w))
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
    (hΦo : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ)
    (hΦ : ∀ (p : S3) (ρ : ℝ), 1 / 2 ≤ ρ → Φ (ρ • (p : E4)) = ρ • (Ξ p : E4))
    (hn : ∀ x, ‖Φ x‖ = ‖x‖)
    {E' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T' k)
      (cable T' (addPair k i))} (hE : E'.IsDottedAnnulus T' i) :
    ∃ E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i)), E.IsDottedAnnulus T i ∧
      IsCarriedTo Φ (Equiv.refl (Option Unit)) (dottedCarry Ξ) E.ball
        (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k) E.surface E'.ball
        (fun b : Option Unit => b.elim roundUnknot fun _ => cable T' k) E'.surface := by
  obtain ⟨hhalf, hdot, hsub, hcarr, hnor⟩ := hE
  have hK := isMappedTo_cable hT k
  have hK' := isMappedTo_cable hT (addPair k i)
  have hn' : ∀ x, ‖Φ.symm x‖ = ‖x‖ := fun x => by rw [← hn (Φ.symm x), Φ.apply_symm_apply]
  have hS := shellExtension_symm_smul hΦ
  -- the boundary spheres
  have hbs : (E'.ball (some ())).sphereMap = fun q : S3 => (1 / 2 : ℝ) • (q : E4) :=
    funext fun q => hhalf q (sphere_subset_closedBall q.2)
  have hss : Ball.standard.sphereMap = fun q : S3 => (1 : ℝ) • (q : E4) :=
    funext fun q => (one_smul ℝ (q : E4)).symm
  have himg : (E'.ball (some ())).image = closedBall 0 (1 / 2) := by
    rw [Ball.image, image_congr hhalf, image_smul,
      smul_closedBall (1 / 2 : ℝ) (0 : E4) zero_le_one]
    norm_num
  have himg' : Φ.symm '' (E'.ball (some ())).image = (E'.ball (some ())).image := by
    rw [himg]
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx => ⟨Φ x, ?_, by simp⟩
    · simpa [mem_closedBall_zero_iff, hn'] using hx
    · simpa [mem_closedBall_zero_iff, hn] using hx
  have hcar : ∀ (c : (Fin m → ℕ) × (Fin m → ℕ)) (ρ : ℝ), 1 / 2 ≤ ρ →
      Φ.symm '' ((fun q : S3 => ρ • (q : E4)) '' (cable T' c).carrier) =
        (fun q : S3 => ρ • (q : E4)) '' (cable T c).carrier := fun c ρ hρ => by
    rw [OrientedFramedLink.carrier_eq_image (isMappedTo_cable hT c), image_image, image_image]
    exact image_congr fun q _ => hS q hρ
  let b : Option Unit → Ball (Manifold.Orientation.euclidean 4) := fun j =>
    j.elim ((E'.ball none).push Φ.symm hΦo.diffeomorph_symm) fun _ => E'.ball (some ())
  have hbimg : ∀ j, (b j).image = Φ.symm '' (E'.ball j).image := fun j => match j with
    | none => Ball.image_push Φ.symm hΦo.diffeomorph_symm (E'.ball none)
    | some () => himg'.symm
  -- the pieces of the surface
  have hcyl : Φ.symm '' strandCylinders T' (fun (a : Strand k) _ => a.point) =
      strandCylinders T fun (a : Strand k) _ => a.point := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, t, ρ, hρ, rfl⟩, rfl⟩
      exact ⟨a, t, ρ, hρ,
        by rw [← hT _ _ _ (norm_strandPoint_lt_one a).le, hS _ hρ.1]⟩
    · rintro ⟨a, t, ρ, hρ, rfl⟩
      exact ⟨_, ⟨a, t, ρ, hρ, rfl⟩,
        by rw [← hT _ _ _ (norm_strandPoint_lt_one a).le, hS _ hρ.1]⟩
  have hann : Φ.symm '' {x : E4 | ∃ t : ℝ, ∃ s ∈ Icc (0 : ℝ) 1,
      x = bornRadius s • (T' i (t, bornArc k i s) : E4)} =
      {x : E4 | ∃ t : ℝ, ∃ s ∈ Icc (0 : ℝ) 1,
        x = bornRadius s • (T i (t, bornArc k i s) : E4)} := by
    ext x
    constructor
    · rintro ⟨_, ⟨t, s, hs, rfl⟩, rfl⟩
      exact ⟨t, s, hs,
        by rw [← hT _ _ _ (norm_bornArc_lt_one k i hs).le, hS _ (half_le_bornRadius s)]⟩
    · rintro ⟨t, s, hs, rfl⟩
      exact ⟨_, ⟨t, s, hs, rfl⟩,
        by rw [← hT _ _ _ (norm_bornArc_lt_one k i hs).le, hS _ (half_le_bornRadius s)]⟩
  have hnone : ∀ A : Set E4, Φ.symm '' ((E'.ball none).toFun '' A) = (b none).toFun '' A :=
    fun A => image_image _ _ _
  have hfield : ∀ {ρ : ℝ} {p : ℂ} (a : Fin m) (t : ℝ), 1 / 2 ≤ ρ → ‖p‖ < 1 →
      tangentMap (𝓡 4) (𝓡 4) Φ (radialField ρ (T.parallelField p Complex.I a t)) =
        radialField ρ (T'.parallelField p Complex.I a t) := fun a t hρ hp => by
    rw [tangentMap_radialField hΦ hρ, tangentMap_parallelField hT hp]
  let E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i)) :=
    { ball := b
      surface := E'.surface.push Φ.symm
      disjoint' := fun x y h => by
        show Disjoint (b x).image (b y).image
        rw [hbimg, hbimg]
        exact disjoint_image_of_injective Φ.symm.injective (E'.disjoint' h)
      inter_image' := fun j => by
        change Φ.symm '' E'.surface.carrier ∩ (b j).image = _
        rw [hbimg, ← image_inter (f := ⇑Φ.symm) Φ.symm.injective, E'.inter_image' j]
        rcases j with _ | ⟨⟩
        · exact image_image _ _ _
        · show Φ.symm '' ((E'.ball (some ())).sphereMap '' _) = (E'.ball (some ())).sphereMap '' _
          rw [hbs]
          exact hcar k _ le_rfl
      crosses' := fun j => match j with
        | none => (E'.crosses' none).push Φ.symm hΦo.diffeomorph_symm
        | some () => (E'.crosses' (some ())).symm_push hΦ hn le_rfl hhalf hK
      image_subset' := fun j => by
        show (b j).image ⊆ _
        rw [hbimg]
        rintro _ ⟨x, hx, rfl⟩
        simpa [mem_ball_zero_iff, hn'] using E'.image_subset' j hx
      carrier_subset' := by
        rintro _ ⟨x, hx, rfl⟩
        simpa [mem_closedBall_zero_iff, hn'] using E'.carrier_subset' hx
      crosses_standard' := E'.crosses_standard'.symm_push hΦ hn (ρ := 1) (by norm_num)
        (fun p _ => (one_smul ℝ p).symm) hK'
      boundary_eq' := by
        change Φ.symm '' E'.surface.boundary = _
        rw [E'.boundary_eq', image_union, image_iUnion, hss, hcar _ 1 (by norm_num)]
        refine congrArg _ (iUnion_congr fun j => ?_)
        rcases j with _ | ⟨⟩
        · exact image_image _ _ _
        · show Φ.symm '' ((E'.ball (some ())).sphereMap '' _) = (E'.ball (some ())).sphereMap '' _
          rw [hbs]
          exact hcar k _ le_rfl }
  have hcarried : IsCarriedTo Φ (Equiv.refl (Option Unit)) (dottedCarry Ξ) E.ball
      (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k) E.surface E'.ball
      (fun b : Option Unit => b.elim roundUnknot fun _ => cable T' k) E'.surface := by
    refine ⟨?_, ?_, ?_, fun j => ?_, fun j p => ?_, fun j => ?_, fun j => ?_⟩
    · change Φ '' (Φ.symm '' E'.surface.carrier) = _
      rw [image_image]
      simp
    · change Prod.map _ _ '' (Prod.map _ _ '' E'.surface.frames) = _
      rw [image_image]
      refine (image_congr fun p _ => ?_).trans (image_id _)
      exact Prod.ext (tangentMap_symm_tangentMap Φ.symm p.1)
        (tangentMap_symm_tangentMap Φ.symm p.2)
    · change _ '' (_ '' E'.surface.normal) = _
      rw [image_image]
      exact (image_congr fun p _ => tangentMap_symm_tangentMap Φ.symm p).trans (image_id _)
    · show Φ '' (b j).image = _
      rw [hbimg, image_image]
      simp
    · rcases j with _ | ⟨⟩
      · exact Φ.apply_symm_apply _
      · show Φ ((E'.ball (some ())).sphereMap p) = (E'.ball (some ())).sphereMap (Ξ p)
        rw [hbs]
        exact hΦ p _ le_rfl
    · rcases j with _ | ⟨⟩
      · exact Manifold.Orientation.Preserves.id _
      · exact hΞ
    · rcases j with _ | ⟨⟩
      · exact ⟨by simp [dottedCarry, tangentMap_id], by simp [dottedCarry, tangentMap_id]⟩
      · exact hK
  refine ⟨E, ⟨hhalf, ?_, ?_, ?_, ?_⟩, hcarried⟩
  · show (b none).toFun '' closedBall 0 1 ∩ _ = (b none).toFun '' flatDisc
    rw [← hnone, ← hnone, ← hcyl, ← hann, ← image_union, ← image_inter (f := ⇑Φ.symm)
      Φ.symm.injective, hdot]
  · show (b none).toFun '' flatDisc ⊆ _
    rw [← hnone, ← hann]
    exact image_mono hsub
  · show Φ.symm '' E'.surface.carrier = _ \ (b none).toFun '' Metric.ball 0 1
    rw [hcarr, ← hnone, image_sdiff (f := ⇑Φ.symm) Φ.symm.injective, image_union, hcyl, hann]
  · show tangentMap (𝓡 4) (𝓡 4) Φ.symm '' E'.surface.normal = _
    rw [hnor]
    have hproj : ∀ v : TangentBundle (𝓡 4) E4, v.proj ∈ (b none).toFun '' Metric.ball 0 1 ↔
        (tangentMap (𝓡 4) (𝓡 4) Φ v).proj ∈ (E'.ball none).toFun '' Metric.ball 0 1 := fun v => by
      rw [← hnone]
      refine ⟨?_, fun h => ⟨_, h, Φ.symm_apply_apply _⟩⟩
      rintro ⟨z, hz, e⟩
      show Φ v.proj ∈ _
      rw [← e, Φ.apply_symm_apply]
      exact hz
    refine ext fun v => ⟨?_, fun hv => ⟨tangentMap (𝓡 4) (𝓡 4) Φ v, ⟨?_, ?_⟩,
      tangentMap_symm_tangentMap Φ v⟩⟩
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      refine ⟨fun h => hw ?_, ?_⟩
      · have := (hproj _).1 h
        rwa [show (tangentMap (𝓡 4) (𝓡 4) Φ (tangentMap (𝓡 4) (𝓡 4) Φ.symm w)).proj = w.proj from
          Φ.apply_symm_apply w.proj] at this
      rcases hw' with ⟨a, t, ρ, hρ, rfl⟩ | ⟨t, s, hs, rfl⟩
      · refine .inl ⟨a, t, ρ, hρ, ?_⟩
        rw [← hfield _ _ hρ.1 (norm_strandPoint_lt_one a), tangentMap_symm_tangentMap]
      · refine .inr ⟨t, s, hs, ?_⟩
        rw [← hfield _ _ (half_le_bornRadius s) (norm_bornArc_lt_one k i hs),
          tangentMap_symm_tangentMap]
    · exact fun h => hv.1 ((hproj v).2 h)
    · rcases hv.2 with ⟨a, t, ρ, hρ, rfl⟩ | ⟨t, s, hs, rfl⟩
      · exact .inl ⟨a, t, ρ, hρ, hfield _ _ hρ.1 (norm_strandPoint_lt_one a)⟩
      · exact .inr ⟨t, s, hs, hfield _ _ (half_le_bornRadius s) (norm_bornArc_lt_one k i hs)⟩

end Lasagna

end
