/-
Equivalent cobordisms of linked balls have one class.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.RegionDiffeomorph
import Canon.Lemmas.FloerLinks.Ball.Coordinate
import Canon.Lemmas.KhovanovStudies.Ball.MovedBall
import Canon.Lemmas.FurtherNotions.LinkedBalls.Cylinders

/-!
# Cobordisms relative to both spheres

The relations of the category of linked balls identify cobordisms that are isotopic relative to both
boundary spheres.  They identify all equivalent cobordisms, where the inner ball may move, with or
without framings: an isotopy of the outer ball that fixes its sphere is one that is fixed near the
sphere, followed by one that is relative to both spheres, and the first changes no class, as
composites with cylinders show.

## Main results

* `FurtherNotions.LinkedBalls.exists_isCarriedTo_equivalent`: the two steps of an isotopy.
* `FurtherNotions.LinkedBalls.IsQuiverOfCobordisms.map_toPath_eq_of_equivalent`,
  `FurtherNotions.LinkedBalls.homMk_eq_of_equivalent`: equivalent cobordisms have one class.
* `FurtherNotions.LinkedBalls.IsRegionDiffeomorph.homMk_eq`: so have cobordisms with diffeomorphic
  regions.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Set Function Metric Manifold FoamCat AdditionalLemmas.LinkedBalls
open FloerLinks.LinkedBall

noncomputable section

namespace FurtherNotions.LinkedBalls

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {X Y : BallLink}

/-- **Isotopies moving a compact set.**  An isotopy of a linked ball that fixes its sphere moves a
compact set in the interior as one does that is fixed near the sphere, which has an inverse. -/
theorem exists_isotopy_eqOn_compact {ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space}
    (hψ : IsIsotopyFixing ((𝓡∂ 4).boundary Y.space) ψ) {K : Set Y.space} (hK : IsCompact K)
    (hKi : K ⊆ (𝓡∂ 4).interior Y.space) :
    ∃ (U : Set Y.space) (φ φ' : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space) (τ : ℝ → ℝ),
      IsOpen U ∧ (𝓡∂ 4).boundary Y.space ⊆ U ∧ IsIsotopyFixing U φ ∧ IsIsotopyFixing U φ' ∧
      (∀ t y, φ' t (φ t y) = y) ∧ ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      ∀ t, ∀ y ∈ K, φ t y = ψ (τ t) y := by
  obtain ⟨κ, r, hκ⟩ := exists_isCoordinate Y.exists_parametrization'
  obtain ⟨hs, h0, hfix⟩ := hψ
  have hint : ∀ t y, ‖κ y‖ < 1 → ‖κ (ψ t y)‖ < 1 := fun t y hy =>
    (hκ.norm_le _).lt_of_ne fun h => by
      have e : ψ t y = y := (ψ t).injective (hfix t _ ((hκ.norm_eq_one_iff _).1 h))
      exact hy.ne (e ▸ h)
  let f : ℝ → E4 → E4 := fun t x => κ (ψ t (r x))
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ ball 0 1) := contMDiffOn_iff_contDiffOn.1 <|
    hκ.contMDiff.comp_contMDiffOn (hs.comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk ((hκ.contMDiffOn.mono ball_subset_closedBall).comp
        contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)))
  have hKn : ∀ y ∈ K, ‖κ y‖ < 1 := fun y hy => (hκ.norm_le y).lt_of_ne fun h =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint y).1 (hKi hy) ((hκ.norm_eq_one_iff y).1 h)
  obtain ⟨Θ, τ, hΘ, -, hτ, hτ0, hτ1, -, hΘf⟩ := exists_supportedFamily_extending
    (hK.image hκ.contMDiff.continuous) isOpen_ball
    (image_subset_iff.2 fun y hy => mem_ball_zero_iff.2 (hKn y hy)) hf
    (fun x hx => by
      show κ (ψ 0 (r x)) = x
      rw [h0, hκ.right_inv x (ball_subset_closedBall hx)])
    (isOpen_ball (x := (0 : E4)) (ε := 1)) isOpen_empty (fun _ _ h => h.1.elim)
    (fun s _ => by
      rintro _ ⟨y, -, rfl⟩ _ ⟨z, -, rfl⟩ e
      have e' := (ψ s).injective (hκ.injective e)
      rwa [hκ.left_inv, hκ.left_inv, ← hκ.injective.eq_iff] at e')
    (fun s _ => by
      rintro _ ⟨y, hy, rfl⟩
      have hb : κ y ∈ ball (0 : E4) 1 := mem_ball_zero_iff.2 (hKn y hy)
      refine hκ.bijective_fderiv_of_eqOn (F := fun y => κ (ψ s y))
        (hκ.contMDiff.comp (ψ s).contMDiff) (fun x => ?_) (ball_subset_closedBall hb) ?_
        fun _ _ => rfl
      · rw [show (fun y => κ (ψ s y)) = κ ∘ ψ s from rfl,
          mfderiv_comp x ((hκ.contMDiff _).mdifferentiableAt (by simp))
            (((ψ s).contMDiff x).mdifferentiableAt (by simp))]
        exact (hκ.bijective_mfderiv _).comp
          ((ψ s).mfderivToContinuousLinearEquiv (by simp) x).bijective
      · exact ((hf.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds
          (x := (s, κ y)) ⟨mem_univ _, hb⟩)).comp (κ y)
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
    (fun s _ => by
      rintro _ ⟨y, hy, rfl⟩
      left
      rw [mem_ball_zero_iff]
      show ‖κ (ψ s (r (κ y)))‖ < 1
      rw [hκ.left_inv]
      exact hint s y (hKn y hy))
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨U, φ, hU, hbU, hφ, hφΘ⟩ := hκ.exists_isotopy hΘ
  obtain ⟨U', φ', hU', hbU', hφ', hφΘ'⟩ := hκ.exists_isotopy hΘ'
  refine ⟨U ∩ U', φ, φ', τ, hU.inter hU', subset_inter hbU hbU',
    isIsotopyFixing_mono hφ inter_subset_left, isIsotopyFixing_mono hφ' inter_subset_right,
    fun t y => hκ.injective ?_, hτ, hτ0, hτ1, fun t y hy => hκ.injective ?_⟩
  · rw [hφΘ', hφΘ, (hinv t _).1]
  · rw [hφΘ, hΘf.self_of_nhdsSet _ (mem_image_of_mem κ hy) t]
    show κ (ψ (τ t) (r (κ y))) = _
    rw [hκ.left_inv]

variable {framed : Bool}

/-- **An isotopy is a motion of the inner ball and an isotopy relative to both spheres.**  If two
cobordisms of linked balls are equivalent, an isotopy of the outer ball fixed near its sphere
carries the first to one with the inner ball of the second, and this one is equivalent to the second
by an isotopy that fixes both spheres. -/
theorem exists_isCarriedTo_equivalent {f g : BallCobordism X Y framed} (h : f.Equivalent g) :
    ∃ k, IsCarriedTo f k ∧ k.Equivalent g true := by
  obtain ⟨ψ, hψ, -, he, hc, hf, hn⟩ := h
  have hX : CompactSpace X.space :=
    let ⟨_, _, hκ⟩ := exists_isCoordinate X.exists_parametrization'
    hκ.compactSpace
  obtain ⟨U, φ, φ', τ, hU, hbU, hφ, hφ', hinv, hτ, hτ0, hτ1, hφψ⟩ := exists_isotopy_eqOn_compact hψ
    (isCompact_range f.contMDiff_embedding'.continuous) f.range_subset_interior'
  have hinv' : ∀ t y, φ t (φ' t y) = y := fun t y => (φ' t).injective (hinv t _)
  -- the rest of the isotopy, moved along with the inner ball
  let η : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space := fun t =>
    ((φ 1).symm.trans (ψ (τ t))).trans ((φ' t).trans (φ 1))
  have hη : ∀ t y, η t (φ 1 y) = φ 1 (φ' t (ψ (τ t) y)) := fun t y =>
    congrArg (fun z => φ 1 (φ' t (ψ (τ t) z))) ((φ 1).symm_apply_apply y)
  have hη1 : η 1 ∘ φ 1 = ψ 1 := funext fun y => (hη 1 y).trans (by rw [hτ1, hinv'])
  refine ⟨_, KhovanovStudies.Ball.isCarriedTo_moved f hU hbU hφ, η,
    ⟨?_, fun y => ?_, fun t y hy => ?_⟩, fun _ t x _ => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · exact (φ 1).contMDiff.comp (hφ'.1.comp (contMDiff_fst.prodMk (hψ.1.comp
      ((hτ.contMDiff.comp contMDiff_fst).prodMk ((φ 1).symm.contMDiff.comp contMDiff_snd)))))
  · obtain ⟨z, rfl⟩ : ∃ z, φ 1 z = y := (φ 1).surjective y
    rw [hη, hτ0, hψ.2.1, hφ'.2.1]
  · have e : φ 1 y = y := hφ.2.2 1 y (hbU hy)
    conv_lhs => rw [← e]
    rw [hη, hψ.2.2 _ y hy, hφ'.2.2 t y (hbU hy), e]
  · show η t (φ 1 (f.embedding x)) = φ 1 (f.embedding x)
    rw [hη, ← hφψ t _ (mem_range_self x), hinv]
  · exact (congrFun hη1 _).trans (he x hx)
  · show η 1 '' (φ 1 '' f.surface.carrier) = _
    rw [← image_comp, hη1, hc]
  · show Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (η 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (η 1)) ''
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ 1)) ''
        f.surface.frames) = _
    rw [image_frames_comp (η 1).contMDiff (φ 1).contMDiff, hη1, hf]
  · show tangentMap (𝓡∂ 4) (𝓡∂ 4) (η 1) '' (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ 1) '' f.framing) = _
    rw [image_framing_comp (η 1).contMDiff (φ 1).contMDiff, hη1, hn]

/-- **Equivalent cobordisms have one class**, with or without framings. -/
theorem IsQuiverOfCobordisms.map_toPath_eq_of_equivalent {V : Type 1} [Quiver V]
    {ball : V → BallLink} {N : ∀ A : V, Set (TangentBundle (𝓡∂ 4) (ball A).space)}
    {cob : ∀ {A B : V}, (A ⟶ B) → BallCobordism (ball A) (ball B) framed}
    (hV : IsQuiverOfCobordisms N cob) {A B : V} {a b : A ⟶ B} (h : (cob a).Equivalent (cob b)) :
    (Quotient.functor (BallRel cob)).map a.toPath =
      (Quotient.functor (BallRel cob)).map b.toPath := by
  obtain ⟨k, hk, hkb⟩ := exists_isCarriedTo_equivalent h
  have hN := hkb.framings_eq
  obtain ⟨c, rfl⟩ := hV.exists_eq k (hN.1.trans (hV.inner_eq b)) (hN.2.trans (hV.outer_eq b))
  exact (hV.map_toPath_eq_of_isCarriedTo hk).trans
    (CategoryTheory.Quotient.sound _ (BallRel.isotopic hkb))

/-- Equivalent cobordisms without framings have one class. -/
theorem homMk_eq_of_equivalent {f g : BallCobordism X Y} (h : f.Equivalent g) :
    BallCat.homMk f = BallCat.homMk g :=
  isQuiverOfCobordisms_ballLink.map_toPath_eq_of_equivalent h

/-- **Classes relative to both spheres.**  If a diffeomorphism of the regions of two cobordisms that
is the identity on both spheres carries one oriented surface to the other, they have one class. -/
theorem IsRegionDiffeomorph.homMk_eq {f g : BallCobordism X Y} {D : Y.space → Y.space}
    (h : IsRegionDiffeomorph f g D) : BallCat.homMk f = BallCat.homMk g :=
  homMk_eq_of_equivalent (equivalent_iff_exists_isRegionDiffeomorph.2 ⟨D, h, by simp⟩)

end FurtherNotions.LinkedBalls

end
