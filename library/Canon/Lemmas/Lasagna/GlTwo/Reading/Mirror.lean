/-
The mirror of the 3-sphere: conjugated diffeomorphisms and mirrored parametrisations of links.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Lasagna.GlTwo.Natural.Image
import Canon.Lemmas.Lasagna.GlTwo.Reading.Transfer
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereCurve

/-!
# Mirrored links of the sphere

The reflection `x₂ ↦ -x₂` of the 3-sphere reverses its orientation and is the mirror of space in
stereographic coordinates.  A link given by its directions has a parametrisation, whose mirror is
a link of the kind that diffeomorphisms act on; such a link is determined, up to `IsImage`, by its
points and directions.

## Main definitions and results

* `Lasagna.GlTwo.mirrorSphere`, `Lasagna.GlTwo.mirrorConj`: the reflection and conjugation by it.
* `Lasagna.GlTwo.RoundLink.tangents`: the positive multiples of the velocities.
* `RoundLink.isImage_of_tangents`: a diffeomorphism that maps points onto points and directions
  to directions gives an image.
* `Lasagna.GlTwo.mirrorRound`: the mirror of a parametrisation, with `isImage_mirrorRound`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The reflection `x₂ ↦ -x₂` of `ℝ⁴`. -/
def mirrorIsometry : E4 ≃ₗᵢ[ℝ] E4 where
  toLinearEquiv := LinearEquiv.ofInvolutive
    { toFun := fun x => !₂[x 0, x 1, -x 2, x 3]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
    fun x => by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_four, LinearEquiv.ofInvolutive]

theorem mirrorIsometry_apply (x : E4) : mirrorIsometry x = !₂[x 0, x 1, -x 2, x 3] := rfl

/-- The reflection negates the determinants of frames. -/
theorem frameDet_mirrorIsometry (u w a b : E4) :
    frameDet (spaceTime (mirrorIsometry u)) (spaceTime (mirrorIsometry w))
        (spaceTime (mirrorIsometry a)) (spaceTime (mirrorIsometry b)) =
      -frameDet (spaceTime u) (spaceTime w) (spaceTime a) (spaceTime b) := by
  simp [frameDet, minor, stCoord_spaceTime, mirrorIsometry_apply]
  ring

theorem det_mirrorIsometry_neg :
    LinearMap.det (mirrorIsometry.toLinearEquiv : E4 →ₗ[ℝ] E4) < 0 := by
  have h1 := frameDet_spaceTime_map (mirrorIsometry.toContinuousLinearEquiv : E4 →L[ℝ] E4)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
    (EuclideanSpace.single 3 1)
  have h2 : frameDet (spaceTime (EuclideanSpace.single 0 1)) (spaceTime (EuclideanSpace.single 1 1))
      (spaceTime (EuclideanSpace.single 2 1)) (spaceTime (EuclideanSpace.single 3 1)) = 1 := by
    simp [frameDet, minor, stCoord_spaceTime]
  rw [h2, mul_one] at h1
  refine lt_of_eq_of_lt ?_ (neg_one_lt_zero (R := ℝ))
  rw [show (mirrorIsometry.toLinearEquiv : E4 →ₗ[ℝ] E4) =
    ((mirrorIsometry.toContinuousLinearEquiv : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4) from rfl, ← h1]
  simpa [h2] using frameDet_mirrorIsometry (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 2 1) (EuclideanSpace.single 3 1)

/-- The reflection of the sphere. -/
def mirrorSphere : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 where
  toEquiv := Manifold.sphereEquiv mirrorIsometry
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv mirrorIsometry).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv mirrorIsometry.symm).of_le le_top

theorem coe_mirrorSphere (x : S3) : (mirrorSphere x : E4) = mirrorIsometry x := rfl

@[simp] theorem mirrorSphere_mirrorSphere (x : S3) : mirrorSphere (mirrorSphere x) = x := by
  refine Subtype.ext ?_
  rw [coe_mirrorSphere, coe_mirrorSphere]
  ext i
  fin_cases i <;> simp [mirrorIsometry_apply]

/-- In space the reflection is the mirror. -/
theorem mirrorSphere_stereoInv (u : R3) :
    mirrorSphere (Knot.stereoInv u) = Knot.stereoInv (Knot.mirrorMap u) := by
  refine Subtype.ext ?_
  rw [coe_mirrorSphere, mirrorIsometry_apply, Knot.stereoInv_apply, Knot.stereoInv_apply,
    Knot.mirrorMap_apply]
  ext i
  fin_cases i <;> simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, neg_div]

theorem skyPoint_eq (u : R3) : skyPoint u = mirrorSphere (Knot.stereoInv u) :=
  (mirrorSphere_stereoInv u).symm

/-- The reflection fixes the pole. -/
@[simp] theorem mirrorSphere_pole : mirrorSphere Pole.pole = Pole.pole := by
  refine Subtype.ext ?_
  rw [coe_mirrorSphere, mirrorIsometry_apply]
  ext i
  fin_cases i <;> simp [Pole.pole]

/-- The reflection reverses the orientation. -/
theorem reverses_mirrorSphere :
    (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3) mirrorSphere :=
  (Manifold.reverses_sphereEquiv_iff 3 mirrorIsometry).2 det_mirrorIsometry_neg

/-- The conjugate of a diffeomorphism by the reflection. -/
def mirrorConj (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  mirrorSphere.trans (g.trans mirrorSphere)

@[simp] theorem mirrorConj_apply (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (x : S3) :
    mirrorConj g x = mirrorSphere (g (mirrorSphere x)) := rfl

/-- Conjugation by the reflection keeps the diffeomorphisms that keep the orientation. -/
theorem preserves_mirrorConj {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (mirrorConj g) := by
  have hd : ∀ f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, MDifferentiable (𝓡 3) (𝓡 3) f :=
    fun f => f.contMDiff.mdifferentiable (by simp)
  have hneg : -(-Manifold.sphereOrientation 3) = Manifold.sphereOrientation 3 :=
    show Manifold.Orientation.neg (Manifold.Orientation.neg _) = _ by
      simp only [Manifold.Orientation.neg]
      congr 1
      funext x
      exact _root_.neg_neg ((Manifold.sphereOrientation 3).toFun x)
  have hback : (-Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      mirrorSphere := by
    conv => arg 2; rw [← hneg]
    exact Manifold.Orientation.preserves_neg_neg_iff.2 reverses_mirrorSphere
  exact hback.comp
    ((Manifold.Orientation.preserves_neg_neg_iff.2 hg).comp reverses_mirrorSphere (hd g)
      (hd mirrorSphere)) (hd mirrorSphere) ((hd g).comp (hd mirrorSphere))

/-- Conjugation keeps smooth families smooth. -/
theorem contMDiff_mirrorConj {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => g q.1 q.2) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => mirrorConj (g q.1) q.2 :=
  mirrorSphere.contMDiff.comp
    (hg.comp (contMDiff_fst.prodMk (mirrorSphere.contMDiff.comp contMDiff_snd)))

/-- The velocity of a curve on the sphere in `ℝ⁴`. -/
theorem mfderiv_coe_apply_mfderiv {f : ℝ → S3} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) f t) (c : ℝ) :
    mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (f t)
        (c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ)) =
      c • deriv (fun s => (f s : E4)) t := by
  rw [map_smul, ← fderiv_apply_one_eq_deriv, Manifold.mfderiv_coe_sphere_comp hf]
  rfl

/-- A diffeomorphism maps velocities to velocities. -/
theorem tangentMap_velocity (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) {c : ℝ → S3} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c t) (a : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) g ⟨c t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)⟩ =
      ⟨g (c t), a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g ∘ c) t (1 : ℝ)⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) g (c t) (a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) = _
  rw [map_smul, mfderiv_comp t (g.contMDiff.mdifferentiableAt (by simp)) hc]
  rfl

namespace RoundLink

/-- The positive multiples of the velocities of a link. -/
def tangents (K : RoundLink) : Set (TangentBundle (𝓡 3) S3) :=
  {v | ∃ i t, ∃ a : ℝ, 0 < a ∧
    v = ⟨K.2 i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K.2 i) t (1 : ℝ)⟩}

theorem mem_tangents (K : RoundLink) (i : Fin K.1) (t : ℝ) :
    (⟨K.2 i t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K.2 i) t (1 : ℝ)⟩ : TangentBundle (𝓡 3) S3) ∈ K.tangents :=
  ⟨i, t, 1, one_pos, by rw [one_smul]⟩

theorem proj_image_tangents (K : RoundLink) :
    Bundle.TotalSpace.proj '' K.tangents = K.2.carrier := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, t, a, -, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨i, t, rfl⟩
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, K.mem_tangents i t, rfl⟩

/-- A diffeomorphism maps the directions of a link to those of its image. -/
theorem tangents_mapDiffeo {n : ℕ} (L : Knot.Link (𝓡 3) S3 n) (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) :
    tangents ⟨n, L.mapDiffeo g⟩ = tangentMap (𝓡 3) (𝓡 3) g '' tangents ⟨n, L⟩ := by
  have key : ∀ i t (a : ℝ), tangentMap (𝓡 3) (𝓡 3) g
      ⟨L i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)⟩ =
        ⟨L.mapDiffeo g i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.mapDiffeo g i) t (1 : ℝ)⟩ := fun i t a =>
    tangentMap_velocity g ((L.contMDiff i).mdifferentiableAt (by simp)) a
  ext v
  constructor
  · rintro ⟨i, t, a, ha, rfl⟩
    exact ⟨_, ⟨i, t, a, ha, rfl⟩, key i t a⟩
  · rintro ⟨_, ⟨i, t, a, ha, rfl⟩, rfl⟩
    exact ⟨i, t, a, ha, key i t a⟩

/-- **A diffeomorphism that maps the points of a link onto those of another and its directions to
directions makes the second an image of the first.** -/
theorem isImage_of_tangents {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {K K' : RoundLink}
    (hd : MapsTo (tangentMap (𝓡 3) (𝓡 3) g) K.tangents K'.tangents)
    (hs : K'.2.carrier ⊆ g '' K.2.carrier) : RoundLink.IsImage g K K' := by
  set γ : Fin K.1 → ℝ → S3 := fun i t => g (K.2 i t)
  have hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ i) := fun i => g.contMDiff.comp (K.2.contMDiff i)
  have hcoe : ∀ {f : ℝ → S3}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ f →
      ContDiff ℝ ∞ fun s => (f s : E4) := fun hf =>
    ((contMDiff_coe_sphere (n := 3)).comp hf).contDiff
  have hclosed : ∀ j, IsClosed (range (K'.2 j)) := fun j => by
    rw [← (K'.2.periodic j).image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image (K'.2.contMDiff j).continuous).isClosed
  have hd' : ∀ i t, ∃ j s, γ i t = K'.2 j s ∧ ∃ c : ℝ, 0 < c ∧
      deriv (fun r => (γ i r : E4)) t = c • deriv (fun r => (K'.2 j r : E4)) s := by
    intro i t
    obtain ⟨j, s, c, hc, he⟩ := hd (K.mem_tangents i t)
    have hp : γ i t = K'.2 j s := congrArg Bundle.TotalSpace.proj he
    refine ⟨j, s, hp, c, hc, ?_⟩
    have h := congrArg (fun v : TangentBundle (𝓡 3) S3 =>
      (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) v.proj v.2 : E4)) he
    simp only [tangentMap] at h
    rw [mfderiv_coe_apply_mfderiv ((K'.2.contMDiff j).mdifferentiableAt (by simp)) c] at h
    rw [← h, ← fderiv_apply_one_eq_deriv,
      Manifold.mfderiv_coe_sphere_comp ((hγ i).mdifferentiableAt (by simp)),
      show γ i = g ∘ K.2 i from rfl, mfderiv_comp t (g.contMDiff.mdifferentiableAt (by simp))
        ((K.2.contMDiff i).mdifferentiableAt (by simp))]
    rfl
  choose j₀ s₀ hp₀ c₀ hc₀ hv₀ using fun i => hd' i 0
  have hrange : ∀ i, range (γ i) ⊆ range (K'.2 (j₀ i)) := fun i => by
    set B := ⋃ j : {j // j ≠ j₀ i}, range (K'.2 j.1)
    have hsub : range (γ i) ⊆ range (K'.2 (j₀ i)) ∪ B := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨j, s, hj, -⟩ := hd' i t
      by_cases hji : j = j₀ i
      · exact Or.inl ⟨s, by rw [hj, hji]⟩
      · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, s, hj.symm⟩)
    have hdisj : range (K'.2 (j₀ i)) ∩ B = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨⟨s, rfl⟩, hxB⟩ := hx
      obtain ⟨⟨j, hj⟩, r, hr⟩ := mem_iUnion.1 hxB
      exact hj (K'.2.injective hr).1
    refine (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_range (hγ i).continuous) _ _ (hclosed _)
      (isClosed_iUnion_of_finite fun j => hclosed _) hsub (by rw [hdisj, inter_empty])).resolve_right
      fun h => ?_
    exact eq_empty_iff_forall_notMem.1 hdisj _ ⟨⟨s₀ i, (hp₀ i).symm⟩, h ⟨0, rfl⟩⟩
  have hex : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
        ∀ t, (γ i t : E4) = (K'.2 (j₀ i) (φ t) : E4) := fun i => by
    refine Knot.Link.exists_reparam_of_range_subset (hcoe (K'.2.contMDiff _))
      (fun t => congrArg Subtype.val (K'.2.periodic _ t))
      (fun t => Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
        ((K'.2.contMDiff _).mdifferentiableAt (by simp)) (K'.2.mfderiv_ne_zero _ t))
      (fun s t h => (K'.2.injective (Subtype.ext h)).2) (hcoe (hγ i))
      (fun t => congrArg (fun z : S3 => (g z : E4)) (K.2.periodic i t))
      (fun t => ?_) (fun s t h => (K.2.injective (g.injective (Subtype.ext h))).2)
      (by
        rintro _ ⟨t, rfl⟩
        obtain ⟨s, hs'⟩ := hrange i ⟨t, rfl⟩
        exact ⟨s, congrArg Subtype.val hs'⟩)
      ⟨0, s₀ i, congrArg Subtype.val (hp₀ i), c₀ i, hc₀ i, hv₀ i⟩
    obtain ⟨j, s, -, c, hc, hv⟩ := hd' i t
    rw [hv]
    exact smul_ne_zero hc.ne' (Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      ((K'.2.contMDiff j).mdifferentiableAt (by simp)) (K'.2.mfderiv_ne_zero j s))
  choose φ hφ hφp hφper hφγ using hex
  have hinj : Injective j₀ := fun i i' e => by
    obtain ⟨t, ht⟩ := surjective_of_add_two_pi (hφ i).continuous (hφper i) (φ i' 0)
    refine (K.2.injective (g.injective (show γ i t = γ i' 0 from Subtype.ext ?_))).1
    rw [hφγ i t, hφγ i' 0, ht, e]
  have hsurj : Surjective j₀ := fun j => by
    obtain ⟨x, hx, he⟩ := hs (mem_iUnion.2 ⟨j, 0, rfl⟩)
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    refine ⟨i, (K'.2.injective (show K'.2 j 0 = K'.2 (j₀ i) (φ i t) from Subtype.ext ?_)).1.symm⟩
    rw [← hφγ i t, ← he]
  exact ⟨Equiv.ofBijective j₀ ⟨hinj, hsurj⟩, φ,
    fun i => ⟨hφ i, hφp i, hφper i, fun t => Subtype.ext (hφγ i t)⟩⟩

end RoundLink

/-- A link given by its directions has a parametrisation. -/
theorem exists_parametrisation (K : SphereLink) :
    ∃ R : RoundLink, R.tangents = K.tangents := by
  obtain ⟨n, L, ν, -, -, -, -, hT, -⟩ := K.exists_parametrization'
  exact ⟨⟨n, L⟩, hT.symm⟩

/-- The mirror of a parametrisation of a link, framing forgotten. -/
def mirrorRound (K : SphereLink) : RoundLink :=
  ⟨(exists_parametrisation K).choose.1, (exists_parametrisation K).choose.2.mapDiffeo mirrorSphere⟩

theorem tangents_mirrorRound (K : SphereLink) :
    (mirrorRound K).tangents = tangentMap (𝓡 3) (𝓡 3) mirrorSphere '' K.tangents :=
  (RoundLink.tangents_mapDiffeo _ _).trans
    (congrArg _ (exists_parametrisation K).choose_spec)

theorem carrier_mirrorRound (K : SphereLink) :
    (mirrorRound K).2.carrier = mirrorSphere '' K.carrier := by
  rw [← RoundLink.proj_image_tangents, tangents_mirrorRound, OrientedFramedLink.carrier,
    image_image, image_image]
  rfl

/-- The tangent map of the reflection is an involution. -/
theorem tangentMap_mirrorSphere_twice (v : TangentBundle (𝓡 3) S3) :
    tangentMap (𝓡 3) (𝓡 3) mirrorSphere (tangentMap (𝓡 3) (𝓡 3) mirrorSphere v) = v := by
  have hd : MDifferentiable (𝓡 3) (𝓡 3) mirrorSphere :=
    mirrorSphere.contMDiff.mdifferentiable (by simp)
  rw [← Function.comp_apply (f := tangentMap (𝓡 3) (𝓡 3) mirrorSphere), ← tangentMap_comp hd hd,
    show (mirrorSphere ∘ mirrorSphere : S3 → S3) = id from funext mirrorSphere_mirrorSphere,
    tangentMap_id]
  rfl

/-- **The mirrors of a link and of its image are images under the conjugate.** -/
theorem isImage_mirrorRound {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {K K' : SphereLink}
    (h : K.IsMappedTo g K') :
    RoundLink.IsImage (mirrorConj g) (mirrorRound K) (mirrorRound K') := by
  have hd : ∀ f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, MDifferentiable (𝓡 3) (𝓡 3) f :=
    fun f => f.contMDiff.mdifferentiable (by simp)
  have hmap : ∀ v, tangentMap (𝓡 3) (𝓡 3) (mirrorConj g) v =
      tangentMap (𝓡 3) (𝓡 3) mirrorSphere (tangentMap (𝓡 3) (𝓡 3) g
        (tangentMap (𝓡 3) (𝓡 3) mirrorSphere v)) := fun v => by
    rw [show (mirrorConj g : S3 → S3) = mirrorSphere ∘ (g ∘ mirrorSphere) from rfl,
      tangentMap_comp (hd mirrorSphere) ((hd g).comp (hd mirrorSphere)), Function.comp_apply,
      tangentMap_comp (hd g) (hd mirrorSphere), Function.comp_apply]
  have him : tangentMap (𝓡 3) (𝓡 3) (mirrorConj g) '' (mirrorRound K).tangents =
      (mirrorRound K').tangents := by
    rw [tangents_mirrorRound, tangents_mirrorRound, ← h.1, image_image, image_image]
    exact image_congr' fun v => by rw [hmap, tangentMap_mirrorSphere_twice]
  refine RoundLink.isImage_of_tangents (fun v hv => him ▸ mem_image_of_mem _ hv) ?_
  rw [← RoundLink.proj_image_tangents, ← RoundLink.proj_image_tangents, ← him, image_image,
    image_image]
  rfl

end Lasagna.GlTwo

end
