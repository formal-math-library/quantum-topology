/-
The squeezed saddles of the model cube of resolutions are smooth.
-/
import Canon.Lemmas.Knot.CubeOfResolutions.Square
import Canon.Lemmas.Knot.SaddleCobordism.SaddleSmooth

/-!
# The saddles of the model links

## Main definitions and results

* `Knot.saddleTurn`: the turn of the ball that takes the picture `2` to the picture `j`.
* `Knot.tetraSaddle`: the squeezed saddle from the picture `j` with the product of the shared arcs
  outside the ball.
* `Knot.isSlabSurface_tetraSaddle`: it is a smooth surface in the slab.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The turn of the ball that takes the picture `2` to the picture `j`. -/
def saddleTurn (j : ZMod 3) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  ![thirdTurn.trans thirdTurn, thirdTurn, LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))] j

/-- The model from the picture `j` is the turned model from the picture `2`. -/
theorem saddlePicture_eq_turn (j : ZMod 3) :
    saddlePicture j = Prod.map (saddleTurn j) id '' saddlePicture 2 := by
  rw [saddlePicture_two_eq]
  fin_cases j <;> rfl

/-- The picture `j` is the turned picture `2`. -/
theorem skeinPicture_eq_turn (j : ZMod 3) :
    skeinPicture j = saddleTurn j '' tetraEdgePair := by
  fin_cases j
  · exact image_image thirdTurn thirdTurn tetraEdgePair
  · rfl
  · exact (image_id _).symm

/-- Every picture is further than `1/2` from the origin. -/
theorem half_le_norm_of_mem_skeinPicture {j : ZMod 3} {y : EuclideanSpace ℝ (Fin 3)} (hy :
    y ∈ skeinPicture j) :
    1 / 2 ≤ ‖y‖ := by
  rw [skeinPicture_eq_turn] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [(saddleTurn j).norm_map]
  exact half_le_norm_of_mem_tetraEdgePair hz

/-- On the pictures the saddle squeeze is the ball squeeze. -/
theorem image_saddleSqueeze_skeinPicture (j : ZMod 3) :
    saddleSqueeze '' skeinPicture j = ballSqueeze '' skeinPicture j :=
  image_congr fun _ hy => saddleSqueeze_eq_ballSqueeze (half_le_norm_of_mem_skeinPicture hy)

/-- Where a closed curve of the model links crosses the sphere, its distance from the origin has
a non-zero derivative. -/
theorem deriv_norm_tetraCurve_ne_zero {w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hn : ∀ k, ‖w k‖ = 1)
    (hi : ∀ k, inner ℝ (w k) (w (k + 1)) = -(1 / 3 : ℝ)) {s : ℝ} (h : ‖tetraCurve w s‖ = 1) :
    deriv (fun u => ‖tetraCurve w u‖) s ≠ 0 := by
  have e : (fun u => ‖tetraCurve w u‖) = fun u => tetraRadius (Real.cos u) (Real.sin u) :=
    funext fun u => norm_tetraPoint hn hi (Real.cos_sq_add_sin_sq u)
  have hD := tetraDenom_pos (Real.cos_sq_add_sin_sq s)
  have h1 : tetraRadius (Real.cos s) (Real.sin s) = 1 := (congrFun e s).symm.trans h
  have h0 : Real.cos s * Real.sin s = 0 := by
    rw [tetraRadius, sub_eq_self, div_eq_zero_iff] at h1
    exact h1.resolve_right hD.ne'
  rw [e, (hasDerivAt_tetraRadius_of_mul_eq_zero h0).deriv, neg_ne_zero]
  refine div_ne_zero ?_ hD.ne'
  have hc := Real.cos_sq_add_sin_sq s
  intro h5
  rcases mul_eq_zero.1 h0 with hz | hz <;> rw [hz] at h5 hc <;> nlinarith

/-- The three model links cross the unit sphere with a non-zero derivative of the distance from
the origin. -/
theorem deriv_norm_ofTriple_tetra_ne_zero (j : ZMod 3) :
    ∀ i s, ‖Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j i s‖ = 1 →
      deriv (fun u => ‖Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j i u‖) s ≠ 0 := by
  have knot : ∀ (τ : Fin 4 → Fin 4) (hτ : Function.Injective τ) (i : Fin 1) (s : ℝ),
      ‖tetraKnot τ hτ i s‖ = 1 → deriv (fun u => ‖tetraKnot τ hτ i u‖) s ≠ 0 := fun τ hτ i s h =>
    deriv_norm_tetraCurve_ne_zero (norm_tetraFrame τ)
      (inner_tetraFrame fun k hk => absurd (hτ hk) ((by decide : ∀ k : Fin 4, k ≠ k + 1) k)) h
  refine forall_zmod_three (P := fun j => ∀ i s,
    ‖Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j i s‖ = 1 →
      deriv (fun u => ‖Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j i u‖) s ≠ 0)
    (fun i s h => knot ![0, 2, 3, 1] (by decide) i s h)
    (fun i s h => knot ![0, 3, 2, 1] (by decide) i s h) ?_ j
  intro i s h
  show deriv (fun u => ‖tetraCurve (tetraPairFrame i) (u / 2)‖) s ≠ 0
  have h' := deriv_norm_tetraCurve_ne_zero (norm_tetraPairFrame i) (inner_tetraPairFrame i)
    (s := s / 2) h
  have hd : DifferentiableAt ℝ (fun u => ‖tetraCurve (tetraPairFrame i) u‖) (s / 2) := by
    by_contra hd
    exact h' (deriv_zero_of_not_differentiableAt hd)
  have hh : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
  have hc : HasDerivAt (fun u : ℝ => ‖tetraCurve (tetraPairFrame i) (u / 2)‖)
      (deriv (fun u => ‖tetraCurve (tetraPairFrame i) u‖) (s / 2) * (1 / 2)) s :=
    HasDerivAt.comp (h₂ := fun u => ‖tetraCurve (tetraPairFrame i) u‖) s hd.hasDerivAt hh
  rw [hc.deriv]
  exact mul_ne_zero h' (by norm_num)

/-- The squeezed saddle from the picture `j` with the product of the two arcs that the model
links share outside the ball and the interval `[0, 1]`. -/
def tetraSaddle (j : ZMod 3) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  Prod.map saddleSqueeze id '' saddlePicture j ∪ tetraOutside ×ˢ Icc (0 : ℝ) 1

/-- The segments over the vertices are on the squeezed saddle. -/
theorem tetraVertex_mem_image_saddlePicture (j : ZMod 3) (k : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (tetraVertex k, t) ∈ Prod.map saddleSqueeze id '' saddlePicture j := by
  have perm : ∀ k, ∃ l, saddleTurn j (tetraVertex l) = tetraVertex k := by
    intro k
    fin_cases j
    · refine ⟨![0, 3, 1, 2] k, ?_⟩
      show thirdTurn (thirdTurn _) = _
      fin_cases k <;> simp [thirdTurn_tetraVertex_zero, thirdTurn_tetraVertex_one,
        thirdTurn_tetraVertex_two, thirdTurn_tetraVertex_three]
    · refine ⟨![0, 2, 3, 1] k, ?_⟩
      show thirdTurn _ = _
      fin_cases k <;> simp [thirdTurn_tetraVertex_zero, thirdTurn_tetraVertex_one,
        thirdTurn_tetraVertex_two, thirdTurn_tetraVertex_three]
    · exact ⟨k, rfl⟩
  obtain ⟨l, hl⟩ := perm k
  refine ⟨(tetraVertex k, t), ?_, Prod.ext ?_ rfl⟩
  · rw [saddlePicture_eq_turn, saddlePicture_two_eq]
    exact ⟨(tetraVertex l, t), Or.inr ⟨⟨l, rfl⟩, ht⟩, Prod.ext hl rfl⟩
  · exact saddleSqueeze_of_one_le_norm (norm_tetraVertex k).ge

/-- **The squeezed saddles of the model links are smooth surfaces in the slab.** -/
theorem isSlabSurface_tetraSaddle (j : ZMod 3) : IsSlabSurface (𝓡 3) (tetraSaddle j) := by
  set R := saddleTurn j with hR
  set L := Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j with hL
  have hsm : ∀ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3)), ContMDiff (𝓡 3)
      (𝓡 3) ∞ T := fun T =>
    T.toContinuousLinearEquiv.contDiff.contMDiff
  have him : ∀ (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (x :
      EuclideanSpace ℝ (Fin 3)), Function.Injective (mfderiv (𝓡 3) (𝓡 3) T x) := by
    intro T x a b hab
    have e : fderiv ℝ (T :
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x = (T.toContinuousLinearEquiv :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3))) :=
      T.toContinuousLinearEquiv.hasFDerivAt.fderiv
    rw [mfderiv_eq_fderiv] at hab
    exact T.injective (((congrArg (fun A :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) => A a) e).symm.trans hab).trans
      (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) => A b) e))
  let L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) _ := L.map R.symm (hsm _) R.symm.injective (him _)
  have hcar : L'.carrier = R.symm '' L.carrier := Link.carrier_map ..
  have hball : R.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 = closedBall 0 1 := by
    rw [R.symm.image_closedBall, map_zero]
  have hcomm : ∀ X : Set (EuclideanSpace ℝ (Fin 3)),
      R.symm '' (ballSqueeze '' X) = ballSqueeze '' (R.symm '' X) := by
    intro X
    rw [image_image, image_image]
    refine image_congr fun x _ => ?_
    rw [ballSqueeze_apply, ballSqueeze_apply, map_smul, R.symm.norm_map]
  have hK : L'.carrier ∩ closedBall 0 1 = ballSqueeze '' tetraEdgePair := by
    rw [hcar]
    conv_lhs => rw [← hball]
    rw [← image_inter R.symm.injective, hL, carrier_ofTriple_tetra_inter, hcomm,
      skeinPicture_eq_turn, ← hR, image_image R.symm R]
    simp only [LinearIsometryEquiv.symm_apply_apply, image_id']
  have hd : ∀ i s, ‖L' i s‖ = 1 → deriv (fun u => ‖L' i u‖) s ≠ 0 := by
    intro i s h
    have e : (fun u => ‖L' i u‖) = fun u => ‖L i u‖ := funext fun u => R.symm.norm_map _
    rw [e]
    exact deriv_norm_ofTriple_tetra_ne_zero j i s ((R.symm.norm_map _).symm.trans h)
  have h := (isSlabSurface_saddle hK hd).image (g := R) R.toHomeomorph.isOpenEmbedding (hsm R)
    (him R)
  have e : Prod.map R id '' squeezedSaddle L'.carrier = tetraSaddle j := by
    rw [squeezedSaddle, image_union, tetraSaddle, saddlePicture_eq_turn j, ← hR, image_image,
      image_image]
    have e1 : (fun x => Prod.map R id (Prod.map saddleSqueeze id x)) =
        fun x : EuclideanSpace ℝ (Fin 3) × ℝ => Prod.map saddleSqueeze id (Prod.map R id x) :=
      funext fun x => Prod.ext (saddleSqueeze_map R x.1).symm rfl
    rw [e1]
    ext ⟨x, t⟩
    constructor
    · rintro (hx | ⟨⟨y, t'⟩, ⟨⟨hy, hyB⟩, ht⟩, e'⟩)
      · exact Or.inl hx
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        rw [hcar] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        have hzB : z ∉ closedBall (0 :
            EuclideanSpace ℝ (Fin 3)) 1 := fun hc => hyB (hball ▸ mem_image_of_mem _ hc)
        refine Or.inr (mk_mem_prod ?_ ht)
        rw [R.apply_symm_apply]
        rw [hL] at hz
        have hz' : z ∈ tetraOutside \ closedBall 0 1 := by
          have := (Set.ext_iff.1 (carrier_ofTriple_tetra_diff j) z).1 ⟨hz, hzB⟩
          rwa [carrier_tetraLinkTwo,
            image_ballSqueeze_union_diff tetraEdgePair_subset_closedBall] at this
        exact hz'.1
    · rintro (hx | ⟨hx, ht⟩)
      · exact Or.inl hx
      · rcases exists_eq_tetraVertex_or_one_lt_norm hx with ⟨k, rfl⟩ | h1
        · have hk := tetraVertex_mem_image_saddlePicture j k ht
          rw [saddlePicture_eq_turn, image_image] at hk
          exact Or.inl hk
        · have hxB : x ∉ closedBall (0 :
            EuclideanSpace ℝ (Fin 3)) 1 := by rwa [mem_closedBall_zero_iff, not_le]
          have hxL : x ∈ L.carrier := by
            have : x ∈ tetraLinkTwo.carrier \ closedBall 0 1 := by
              rw [carrier_tetraLinkTwo]
              exact ⟨Or.inr hx, hxB⟩
            rw [← carrier_ofTriple_tetra_diff j] at this
            exact this.1
          refine Or.inr ⟨(R.symm x, t), ⟨⟨?_, fun hc => hxB ?_⟩, ht⟩,
            Prod.ext (R.apply_symm_apply x) rfl⟩
          · rw [hcar]
            exact mem_image_of_mem _ hxL
          · rwa [mem_closedBall_zero_iff, R.symm.norm_map, ← mem_closedBall_zero_iff] at hc
  rw [← e]
  exact h

/-! ### The square -/

/-- The translation `Knot.tetraShift` carries smooth surfaces in the slab to smooth surfaces in
the slab. -/
theorem IsSlabSurface.image_add_tetraShift {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (h :
    IsSlabSurface (𝓡 3) S) :
    IsSlabSurface (𝓡 3) (Prod.map (fun x => x + tetraShift) id '' S) :=
  h.image (Homeomorph.addRight tetraShift).isOpenEmbedding
    (contDiff_id.add contDiff_const).contMDiff fun x => by
      intro a b hab
      have e : fderiv ℝ (fun y :
          (EuclideanSpace ℝ (Fin 3)) => y + tetraShift) x = ContinuousLinearMap.id ℝ
              (EuclideanSpace ℝ (Fin 3)) :=
        ((hasFDerivAt_id x).add_const tetraShift).fderiv
      rw [mfderiv_eq_fderiv] at hab
      exact ((congrArg (fun A :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) => A a) e).symm.trans hab).trans
        (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) => A b) e)

end Knot
