/-
Mirror images of knots on the surface of a splitting.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.Setting
import Canon.Lemmas.Knot.DoublyPrimitiveMap
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Knot.PeripheralPairInvariance
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Manifold3.StabilisationImage

/-!
# Mirror images

A diffeomorphism of the sphere that reverses the orientation changes the sign of linking numbers,
so it carries a knot on the surface of a splitting with push-off `-p` to one with push-off `p`.
The surface tubes follow with the disc coordinate turned by `w ↦ -conj w`.

## Main results

* `FloerLinks.Greene.HasLinking.mapDiffeo_of_reverses`: linking numbers change sign.
* `FloerLinks.Greene.IsSurfaceKnot.mapDiffeo_of_reverses`: the facts of a surface knot are
  kept.
* `FloerLinks.Greene.IsSurfaceKnot.exists_of_neg`: the mirror image of a surface knot.
-/

open Metric Set
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerLinks.Greene

/-- Dilating the discs of a tube by a non-zero number keeps its orientation. -/
theorem scale_preservesOrientation {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) {c : ℝ} (hc : c ≠ 0) :
    (T.scale c hc).PreservesOrientation o := by
  refine (Knot.Tube.preservesOrientation_iff_forall_exists _ o).2 fun i => ⟨0, ?_⟩
  set A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ ℂ)
  have hfun : (fun p : ℝ × ℂ => (p.1, (c : ℂ) * p.2)) = A := by
    funext p
    exact Prod.ext rfl Complex.real_smul.symm
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, (c : ℂ) * p.2)) A 0 := hfun ▸ A.hasFDerivAt
  refine Manifold.Orientation.PreservesAt.comp (g := T i)
    (f := fun p : ℝ × ℂ => (p.1, (c : ℂ) * p.2)) (hT i _) ?_
    ((T.contMDiff_self i).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [hd.fderiv]
  change 0 < LinearMap.det
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (c • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)))
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul, LinearMap.det_id,
    mul_one, Complex.finrank_real_complex]
  exact (sq_pos_iff).2 hc

/-- Inverting the values of a closed curve on the circle changes the sign of the winding. -/
theorem HasWinding.inv {f g : ℝ → Circle} {d : ℤ} (h : HasWinding f d)
    (hg : ∀ t, g t = (f t)⁻¹) : HasWinding g (-d) := by
  obtain ⟨l, hl, hlf, hl2⟩ := h
  refine ⟨fun t => -l t, hl.neg, fun t => by rw [Circle.exp_neg, hlf, hg], ?_⟩
  push_cast
  linarith

/-- A periodic closed curve run backwards has the opposite winding. -/
theorem HasWinding.comp_neg {f : ℝ → Circle} {d : ℤ} (h : HasWinding f d)
    (hper : Function.Periodic f (2 * π)) : HasWinding (fun t => f (-t)) (-d) := by
  obtain ⟨l, hl, hlf, hl2⟩ := h
  refine ⟨fun t => l (2 * π - t), hl.comp (by fun_prop), fun t => ?_, ?_⟩
  · rw [hlf, sub_eq_neg_add, hper]
  · simp only [sub_self, sub_zero, hl2]
    push_cast
    ring

variable {H H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (R : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- A point is in the image of a set exactly when it comes from the set. -/
theorem apply_mem_image_iff {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    R x ∈ R '' H ↔ x ∈ H :=
  ⟨fun ⟨_, hy, e⟩ => R.injective e ▸ hy, mem_image_of_mem R⟩

/-- The disc coordinate of the image under `R` turned by `w ↦ -conj w` keeps surface tubes
positive and adapted. -/
theorem IsSurfaceTube.mapDiffeo_turn {U : Knot.Tube k} (h : IsSurfaceTube H₁ H₂ U) :
    IsSurfaceTube (R '' H₁) (R '' H₂)
      ((U.mapDiffeo R).conj.scale (-1) (neg_ne_zero.2 one_ne_zero)) := fun t w => by
  rw [Knot.Tube.scale_apply, Knot.Tube.conj_apply, Knot.Tube.mapDiffeo_apply,
    apply_mem_image_iff, apply_mem_image_iff]
  simpa using h t ((starRingEnd ℂ) (((-1 : ℝ) : ℂ) * w))

variable (hR : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) R)
include hR

/-- A positive tube of the image comes from a tube of the knot whose conjugate is positive. -/
theorem exists_tube_conj_of_reverses {U' : Knot.Tube (k.mapDiffeo R)}
    (hU' : U'.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ T : Knot.Tube k, (∀ i p, T i p = R.symm (U' i p)) ∧
      T.conj.PreservesOrientation (Manifold.sphereOrientation 3) := by
  obtain ⟨T, h1, -, h3⟩ := Knot.Tube.exists_tube_of_mapDiffeo R U'
  refine ⟨T, h1, fun j => ?_⟩
  have h0 : (-Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) R.symm :=
    Manifold.Orientation.Preserves.of_inverse hR R.apply_symm_apply (R.mdifferentiable (by simp))
      (R.symm.mdifferentiable (by simp))
  have h0' : (-Manifold.sphereOrientation 3).Preserves (-(-Manifold.sphereOrientation 3))
      R.symm := by
    rw [Manifold.Orientation.neg_neg]
    exact h0
  have h4 := Knot.Tube.conj_preserves_neg
    (h3 _ _ (Manifold.Orientation.preserves_neg_neg_iff.1 h0') hU' j)
  rwa [Manifold.Orientation.neg_neg] at h4

/-- The image of a positive tube with the disc coordinate turned is positive. -/
theorem mapDiffeo_turn_preservesOrientation {U : Knot.Tube k}
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ((U.mapDiffeo R).conj.scale (-1)
      (neg_ne_zero.2 one_ne_zero)).PreservesOrientation (Manifold.sphereOrientation 3) := by
  refine scale_preservesOrientation (fun j => ?_) _
  have h := Knot.Tube.conj_preserves_neg (hU.mapDiffeo hR j)
  rwa [Manifold.Orientation.neg_neg] at h

/-- **A mirror changes the sign of linking numbers.** -/
theorem HasLinking.mapDiffeo_of_reverses {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {d : ℤ} (h : HasLinking k γ d) :
    HasLinking (k.mapDiffeo R) (fun t => R (γ t)) (-d) := by
  intro U' hU' Θ hΘ γ' hγ'
  obtain ⟨T, hT, hTo⟩ := exists_tube_conj_of_reverses R hR hU'
  let c := k.mapDiffeoComplementHomeomorph R
  let Θ₀ : C(k.complement, Circle) := ⟨fun y => (Θ (c.symm y))⁻¹, by fun_prop⟩
  have h0 := h T.conj hTo Θ₀ (fun μ hμ => by
    let μ' : ℝ → (k.mapDiffeo R).complement := fun t =>
      ⟨U' 0 (0, Complex.exp ((t : ℂ) * Complex.I)),
        U'.mem_complement 0 0 (Complex.exp_ne_zero _)⟩
    have hper : Function.Periodic (fun t => Θ (μ' t)) (2 * π) := fun t => by
      refine congrArg Θ (Subtype.ext ?_)
      simp only [μ', Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
    have h1 := ((hΘ μ' fun _ => rfl).comp_neg hper).inv
      (g := fun t => Θ₀ (μ t)) fun t => ?_
    · simpa using h1
    · refine congrArg (fun z => (Θ z)⁻¹) (c.symm_apply_eq.2 (Subtype.ext ?_))
      rw [hμ, Knot.Tube.conj_apply, hT]
      show R.symm _ = R.symm _
      simp [μ', ← Complex.exp_conj, Complex.exp_neg]) (fun t => c (γ' t)) fun t => by
    show R.symm (γ' t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = γ t
    rw [hγ', R.symm_apply_apply]
  exact h0.inv fun t => by simp [Θ₀]

omit hR in
/-- The inclusion of the surface off the knot stays onto on fundamental groups in the image. -/
theorem surjective_image
    (h : ∃ (hsub : frontier H \ k.carrier ⊆ H) (x : ↥(frontier H \ k.carrier)),
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(↥(frontier H \ k.carrier), H)) x)) :
    ∃ (hsub : frontier (R '' H) \ (k.mapDiffeo R).carrier ⊆ R '' H)
      (x : ↥(frontier (R '' H) \ (k.mapDiffeo R).carrier)),
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
          C(↥(frontier (R '' H) \ (k.mapDiffeo R).carrier), (R '' H : Set _))) x) := by
  obtain ⟨hsub, x, hx⟩ := h
  have heq : R '' (frontier H \ k.carrier) = frontier (R '' H) \ (k.mapDiffeo R).carrier := by
    rw [Knot.Link.carrier_mapDiffeo]
    exact (image_sdiff R.toHomeomorph.injective _ _).trans
      (congrArg (· \ _) (R.toHomeomorph.image_frontier H))
  let eF : ↥(frontier H \ k.carrier) ≃ₜ ↥(frontier (R '' H) \ (k.mapDiffeo R).carrier) :=
    (R.toHomeomorph.image _).trans (Homeomorph.setCongr heq)
  let eH : H ≃ₜ (R '' H : Set _) := R.toHomeomorph.image H
  have hsub' : frontier (R '' H) \ (k.mapDiffeo R).carrier ⊆ R '' H :=
    heq ▸ image_mono hsub
  refine ⟨hsub', eF x, fun g => ?_⟩
  obtain ⟨g₁, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective eH (Set.inclusion hsub x)).2 g
  obtain ⟨g₀, rfl⟩ := hx g₁
  refine ⟨FundamentalGroup.map (⟨eF, eF.continuous⟩ : C(↥(frontier H \ k.carrier),
    ↥(frontier (R '' H) \ (k.mapDiffeo R).carrier))) x g₀, ?_⟩
  induction g₀ using Quotient.inductionOn with
  | _ γ => rfl

/-- **A mirror image of a surface knot is a surface knot**, with the opposite linkings. -/
theorem IsSurfaceKnot.mapDiffeo_of_reverses {p : ℕ} {w : ℤ} (h : IsSurfaceKnot H₁ H₂ k p w) :
    IsSurfaceKnot (R '' H₁) (R '' H₂) (k.mapDiffeo R) p (-w) where
  splitting := h.splitting.image R
  mem_frontier t :=
    (R.toHomeomorph.image_frontier H₁).subset (mem_image_of_mem R (h.mem_frontier t))
  primitive_fst := h.primitive_fst.mapDiffeo R
  primitive_snd := h.primitive_snd.mapDiffeo R
  surjective_fst := surjective_image R h.surjective_fst
  surjective_snd := surjective_image R h.surjective_snd
  framing U' hU' hs := by
    obtain ⟨T, hT, hTo⟩ := exists_tube_conj_of_reverses R hR hU'
    obtain ⟨m, hm, hlk⟩ := h.framing (T.conj.scale (-1) (neg_ne_zero.2 one_ne_zero))
      (scale_preservesOrientation hTo _) (fun t z => by
        have h' := hs t ((starRingEnd ℂ) (((-1 : ℝ) : ℂ) * z))
        rw [← R.apply_symm_apply (U' 0 _), apply_mem_image_iff, apply_mem_image_iff,
          ← hT] at h'
        simpa [Knot.Tube.scale_apply] using h')
    refine ⟨-m, by rw [Int.natAbs_neg, hm], ?_⟩
    have e : (fun t => R ((T.conj.scale (-1) (neg_ne_zero.2 one_ne_zero)) 0 (t, -Complex.I))) =
        fun t => U' 0 (t, -Complex.I) := funext fun t => by
      rw [Knot.Tube.scale_apply, Knot.Tube.conj_apply, hT, R.apply_symm_apply]
      congr 2
      simp
    exact e ▸ hlk.mapDiffeo_of_reverses R hR
  core := by
    obtain ⟨δ, hper, hmem, ⟨φ₁, φ₂, a, b, c, d, hdet, hκ, hδ⟩, hlk⟩ := h.core
    let eH : H₁ ≃ₜ (R '' H₁ : Set _) := R.toHomeomorph.image H₁
    have hval : ∀ x : (R '' H₁ : Set _),
        (eH.symm x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = R.symm x := fun x => by
      obtain ⟨y, rfl⟩ := eH.surjective x
      rw [eH.symm_apply_apply]
      exact (R.symm_apply_apply _).symm
    refine ⟨⟨fun t => R (δ t), R.continuous.comp δ.continuous⟩, congrArg R hper,
      fun t => ⟨mem_image_of_mem R (hmem t).1, ?_⟩,
      ⟨φ₁.comp (eH.symm : C(_, _)), φ₂.comp (eH.symm : C(_, _)), a, b, c, d, hdet,
        fun κ hκ' => ?_, fun δ' hδ' => ?_⟩, hlk.mapDiffeo_of_reverses R hR⟩
    · rw [Knot.Link.carrier_mapDiffeo]
      exact fun hc => (hmem t).2 ((apply_mem_image_iff R).1 hc)
    · exact hκ (fun t => eH.symm (κ t)) fun t => by
        rw [hval, hκ']
        exact R.symm_apply_apply _
    · exact hδ (fun t => eH.symm (δ' t)) fun t => by
        rw [hval, hδ']
        exact R.symm_apply_apply _

omit hR in
/-- **The mirror image with a positive push-off.** -/
theorem IsSurfaceKnot.exists_of_neg {p : ℕ} {w : ℤ} (h : IsSurfaceKnot H₁ H₂ k p w)
    {U : Knot.Tube k} (hUo : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hUs : IsSurfaceTube H₁ H₂ U)
    (hneg : HasLinking k (fun t => U 0 (t, -Complex.I)) (-(p : ℤ))) :
    ∃ (G₁ G₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (k' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (w' : ℤ),
      w'.natAbs = w.natAbs ∧ IsSurfaceKnot G₁ G₂ k' p w' ∧
      ∃ U' : Knot.Tube k', U'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        IsSurfaceTube G₁ G₂ U' ∧ HasLinking k' (fun t => U' 0 (t, -Complex.I)) (p : ℤ) := by
  refine ⟨_, _, _, -w, Int.natAbs_neg w,
    h.mapDiffeo_of_reverses _ Braid.reflectDiffeomorph_reverses, _,
    mapDiffeo_turn_preservesOrientation _ Braid.reflectDiffeomorph_reverses hUo,
    hUs.mapDiffeo_turn _, ?_⟩
  have h' := hneg.mapDiffeo_of_reverses _ Braid.reflectDiffeomorph_reverses
  rw [neg_neg] at h'
  have e : (fun t => Braid.reflectDiffeomorph (U 0 (t, -Complex.I))) = fun t =>
      (U.mapDiffeo Braid.reflectDiffeomorph).conj.scale (-1) (neg_ne_zero.2 one_ne_zero) 0
        (t, -Complex.I) := funext fun t => by
    rw [Knot.Tube.scale_apply, Knot.Tube.conj_apply, Knot.Tube.mapDiffeo_apply]
    congr 3
    simp
  exact e ▸ h'

end FloerLinks.Greene

end
