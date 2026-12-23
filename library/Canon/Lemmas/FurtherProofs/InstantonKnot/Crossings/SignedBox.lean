/-
Boxes at the positive and negative crossings of closed braids, with their orientation.
-/
import Canon.Lemmas.Braid.MirrorHom
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BraidSmoothing

/-!
# Boxes at crossings of both signs

A crossing of a closed braid has a box whose twist switches it.  At a positive crossing the box
reverses the orientation of space.  At a negative one the box is the mirror image of a box at a
positive crossing and keeps the orientation.

## Main results

* `InstantonKnot.exists_isBox_crossing_of_sign`: the box of a crossing of given sign.
-/

open scoped Manifold ContDiff
open Set Knot Braid Braid.ClosedBraid Braid.BraidGroup Kirby.CrossingCircle
open SeibergWitten.TorsionSide

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The reflection of space in the horizontal plane is an involution. -/
private theorem mirrorMap_mirrorMap (x : EuclideanSpace ℝ (Fin 3)) :
    mirrorMap (mirrorMap x) = x := by
  ext k
  fin_cases k <;> simp [mirrorMap_apply]

/-- The reflection of space in the horizontal plane reverses the orientation. -/
theorem reverses_mirrorMap :
    (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3) mirrorMap := by
  rw [Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, mirrorMap_apply]

/-- The mirror image of the box at a crossing keeps the orientation at its centre. -/
theorem preservesAt_mirrorMap_crossingBox_zero {n i j ℓ : ℕ} (hi : i + 2 ≤ n) (hℓ : 0 < ℓ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.euclidean 3) (mirrorMap ∘ crossingBox n i j ℓ) 0 := by
  have hr : 0 < (n : ℝ) - i - 1 / 2 := by
    have : (i : ℝ) + 2 ≤ n := by exact_mod_cast hi
    linarith
  have hs : ContDiff ℝ ∞ (mirrorMap ∘ crossingBox n i j ℓ) :=
    mirrorMap.contDiff.comp (contDiff_crossingBox n i j ℓ)
  -- the derivative of a coordinate in a direction
  have key : ∀ (v : ℝ × ℂ) (k : Fin 3) (d : ℝ),
      HasDerivAt (fun s : ℝ => mirrorMap (crossingBox n i j ℓ (s • v)) k) d 0 →
        fderiv ℝ (mirrorMap ∘ crossingBox n i j ℓ) 0 v k = d := fun v k d hd => by
    have h1 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 := (hs.differentiable (by simp) ((0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    rw [zero_smul] at h2
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).unique hd
  have hθ : HasDerivAt (fun s : ℝ => 2 * Real.pi * ((j : ℝ) + 1 / 2 - s / 64) / ℓ)
      (2 * Real.pi * -(1 / 64) / ℓ) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).div_const 64).const_sub _).const_mul _).div_const _
  set θ : ℝ := 2 * Real.pi * ((j : ℝ) + 1 / 2 - 0 / 64) / ℓ with hθdef
  have hlin : ∀ c e : ℝ, HasDerivAt (fun s : ℝ => c - s / 64 * e) (-(1 / 64) * e) 0 := fun c e => by
    simpa using (((hasDerivAt_id (0 : ℝ)).div_const 64).mul_const e).const_sub c
  have e00 := key (1, 0) 0 (-(1 / 64) * Real.cos θ) <| by
    refine (hlin (((n : ℝ) - i - 1 / 2) * Real.cos θ) (Real.cos θ)).congr_of_eventuallyEq
      (.of_forall fun s => ?_)
    simp [crossingBox, cyl, mirrorMap_apply, hθdef]
    ring
  have e10 := key (1, 0) 1 (-(1 / 64) * Real.sin θ) <| by
    refine (hlin (((n : ℝ) - i - 1 / 2) * Real.sin θ) (Real.sin θ)).congr_of_eventuallyEq
      (.of_forall fun s => ?_)
    simp [crossingBox, cyl, mirrorMap_apply, hθdef]
    ring
  have e20 := key (1, 0) 2 0 <| (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq <|
    .of_forall fun s => by simp [crossingBox, cyl, mirrorMap_apply]
  have e01 := key (0, 1) 0 0 <| (hasDerivAt_const (0 : ℝ)
    (((n : ℝ) - i - 1 / 2) * Real.cos θ)).congr_of_eventuallyEq <|
      .of_forall fun s => by simp [crossingBox, cyl, mirrorMap_apply, hθdef]
  have e11 := key (0, 1) 1 0 <| (hasDerivAt_const (0 : ℝ)
    (((n : ℝ) - i - 1 / 2) * Real.sin θ)).congr_of_eventuallyEq <|
      .of_forall fun s => by simp [crossingBox, cyl, mirrorMap_apply, hθdef]
  have e21 := key (0, 1) 2 (-(1 / 2)) <|
    (((hasDerivAt_id (0 : ℝ)).div_const 2).neg).congr_of_eventuallyEq <|
      .of_forall fun s => by simp [crossingBox, cyl, mirrorMap_apply]
  have e02 := key (0, Complex.I) 0 (((n : ℝ) - i - 1 / 2) *
    (-Real.sin θ * (2 * Real.pi * -(1 / 64) / ℓ))) <|
      (hθ.cos.const_mul _).congr_of_eventuallyEq <|
        .of_forall fun s => by simp [crossingBox, cyl, mirrorMap_apply]
  have e12 := key (0, Complex.I) 1 (((n : ℝ) - i - 1 / 2) *
    (Real.cos θ * (2 * Real.pi * -(1 / 64) / ℓ))) <|
      (hθ.sin.const_mul _).congr_of_eventuallyEq <|
        .of_forall fun s => by simp [crossingBox, cyl, mirrorMap_apply]
  have e22 := key (0, Complex.I) 2 0 <| (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq <|
    .of_forall fun s => by simp [crossingBox, cyl, mirrorMap_apply]
  have hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun k =>
      fderiv ℝ (mirrorMap ∘ crossingBox n i j ℓ) 0 (Manifold3.realComplexBasis k) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, e00, e10, e20, e01,
      e11, e21, e02, e12, e22]
    have h1 : (0 : ℝ) < ((n : ℝ) - i - 1 / 2) * (2 * Real.pi * (1 / 64) / ℓ) / 128 := by positivity
    refine h1.trans_eq ?_
    linear_combination (-((n : ℝ) - i - 1 / 2) * (2 * Real.pi * (1 / 64) / ℓ) / 128) *
      Real.cos_sq_add_sin_sq θ
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    Manifold3.finrank_real_prod_complex finrank_euclideanSpace_fin Manifold3.realComplexBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis Manifold3.stdOrientationRealComplex_eq
    (Module.Basis.orientation_reindex _ _).symm ?_
  rw [mfderiv_eq_fderiv]
  exact hdet

/-- The mirror image of the box at a crossing keeps the orientation. -/
theorem preservesAt_mirrorMap_crossingBox {n i j ℓ : ℕ} (hi : i + 2 ≤ n) (hj : j < ℓ) {p : ℝ × ℂ}
    (hp : p ∈ window) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.euclidean 3) (mirrorMap ∘ crossingBox n i j ℓ) p := by
  have hs : ContDiff ℝ ∞ (mirrorMap ∘ crossingBox n i j ℓ) :=
    mirrorMap.contDiff.comp (contDiff_crossingBox n i j ℓ)
  have hw : (window : Set (ℝ × ℂ)) = Ioo (-2) 2 ×ˢ Metric.ball 0 5 := by
    ext q
    simp [window, abs_lt]
  have hconn : IsPreconnected (window : Set (ℝ × ℂ)) :=
    hw ▸ isPreconnected_Ioo.prod (convex_ball (0 : ℂ) 5).isPreconnected
  refine Manifold.Orientation.PreservesAt.of_isPreconnected hconn
    (fun x _ => (hs.of_le (by simp)).contMDiff.contMDiffAt) (fun x hx => ?_) (x₀ := 0)
    (by simp [window]) (preservesAt_mirrorMap_crossingBox_zero hi (Nat.zero_lt_of_lt hj)) hp
  have hinj : Function.Injective (fderiv ℝ (mirrorMap ∘ crossingBox n i j ℓ) x) := by
    rw [mirrorMap.comp_fderiv]
    exact mirrorMap.injective.comp (crossingBox_fderiv_injective hi hj hx)
  rw [mfderiv_eq_fderiv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Manifold3.finrank_real_prod_complex.trans finrank_euclideanSpace_fin.symm)).1 hinj⟩

/-- The box at a positive crossing reverses the orientation. -/
theorem preservesAt_crossingBox {n i j ℓ : ℕ} (hi : i + 2 ≤ n) (hj : j < ℓ) {p : ℝ × ℂ}
    (hp : p ∈ window) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (-Manifold.Orientation.euclidean 3) (crossingBox n i j ℓ) p := by
  have h1 := (reverses_mirrorMap _).comp (preservesAt_mirrorMap_crossingBox hi hj hp)
    mirrorMap.differentiableAt.mdifferentiableAt ((mirrorMap.contDiff.comp
      (contDiff_crossingBox n i j ℓ)).differentiable (by simp) p).mdifferentiableAt
  rwa [show mirrorMap ∘ mirrorMap ∘ crossingBox n i j ℓ = crossingBox n i j ℓ from
    funext fun q => mirrorMap_mirrorMap _] at h1

/-- The mirror image of a closure of a braid is a closure of the mirror image. -/
theorem isClosure_mirror {n m : ℕ} {β : BraidGroup n}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : IsClosure β L) :
    IsClosure (BraidGroup.mirror n β) L.mirror := by
  obtain ⟨w, L', rfl, hL', hiso⟩ := h
  refine ⟨_, L'.mirror, ?_, hL'.mirror, hiso.map _ _ _ _⟩
  have key : ∀ w : List (Fin (n - 1) × Bool),
      BraidGroup.mk n (FreeGroup.mk (w.map fun a => (a.1, !a.2))) =
        BraidGroup.mirror n (BraidGroup.mk n (FreeGroup.mk w)) := fun w => by
    induction w with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons x w ih =>
      have hx : BraidGroup.mk n (FreeGroup.mk [(x.1, !x.2)]) =
          BraidGroup.mirror n (BraidGroup.mk n (FreeGroup.mk [x])) := by
        obtain ⟨i, _ | _⟩ := x
        · have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
          rw [h1, map_inv, map_inv, BraidGroup.mk_of, mirror_σ, inv_inv]
          exact BraidGroup.mk_of i
        · have h1 : FreeGroup.mk [(i, !true)] = (FreeGroup.of i)⁻¹ := rfl
          rw [h1, map_inv, BraidGroup.mk_of, ← mirror_σ, ← BraidGroup.mk_of]
          rfl
      rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, ← ih, ← hx, ← map_mul,
        FreeGroup.mul_mk, List.map_append, List.map_singleton]
  exact key w

/-- The mirror image of a box is a box of the mirror image. -/
theorem isBox_mirror {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {a b : Fin m}
    {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : IsBox L a b Φ) :
    IsBox L.mirror a b (mirrorMap ∘ Φ) where
  contMDiffOn := mirrorMap.contDiff.contMDiff.comp_contMDiffOn h.contMDiffOn
  injOn := mirrorMap.injective.comp_injOn h.injOn
  bijective p hp := by
    rw [mfderiv_comp p mirrorMap.differentiableAt.mdifferentiableAt
      ((h.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds hp)).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, mirrorMap.fderiv]
    exact mirrorMap.bijective.comp (h.bijective p hp)
  inter k t p hp e := h.inter k t p hp (mirrorMap.injective e)
  segment_one := by
    obtain ⟨s, r, hr, hs⟩ := h.segment_one
    exact ⟨s, r, hr, fun u hu => congrArg mirrorMap (hs u hu)⟩
  segment_neg_one := by
    obtain ⟨s, r, hr, hs⟩ := h.segment_neg_one
    exact ⟨s, r, hr, fun u hu => congrArg mirrorMap (hs u hu)⟩

/-- The twist of the mirror image of a box is the mirror image of the twist. -/
theorem twistMap_mirror {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {a b : Fin m}
    {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : IsBox L a b Φ) (x : EuclideanSpace ℝ (Fin 3)) :
    twistMap (mirrorMap ∘ Φ) (mirrorMap x) = mirrorMap (twistMap Φ x) := by
  by_cases hx : x ∈ Φ '' window
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [h.twistMap_apply hp]
    exact (isBox_mirror h).twistMap_apply hp
  · have hx' : mirrorMap x ∉ mirrorMap ∘ Φ '' window := by
      rwa [image_comp, mirrorMap.injective.mem_set_image]
    rw [twistMap, if_neg hx', twistMap, if_neg hx]

/-- The points of the mirror image of a link. -/
private theorem carrier_mirror {m : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    L.mirror.carrier = mirrorMap '' L.carrier :=
  L.carrier_map _ _ _ _

/-- The mirror image of an oriented smoothing is an oriented smoothing of the mirror image. -/
theorem isSmoothing_mirror {m m₀ : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m₀}
    (h : IsSmoothing L Φ L₀) : IsSmoothing L.mirror (mirrorMap ∘ Φ) L₀.mirror where
  inside p hp := by
    rw [carrier_mirror, Function.comp_apply, mirrorMap.injective.mem_set_image, h.inside p hp]
  outside := by
    rw [carrier_mirror, carrier_mirror, image_comp, ← image_sdiff mirrorMap.injective,
      ← image_sdiff mirrorMap.injective, h.outside]
  locally c t ht := by
    obtain ⟨k, s, r, hr, hev⟩ := h.locally c t fun e => ht (image_comp _ _ _ ▸
      mem_image_of_mem mirrorMap e)
    exact ⟨k, s, r, hr, hev.mono fun τ hτ => congrArg mirrorMap hτ⟩

/-- **At a positive crossing of a closed braid** there is a box which reverses the orientation. -/
private theorem exists_isBox_crossing {n : ℕ} (i : Fin (n - 1)) (α γ : BraidGroup n) :
    ∃ (m : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (a b : Fin m)
      (Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)), IsBox L a b Φ ∧ IsClosure (α * σ i * γ) L ∧
        (∀ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m, (∀ k t, L' k t = twistMap Φ (L k t)) →
          IsClosure (α * (σ i)⁻¹ * γ) L') ∧
        (∃ (m₀ : ℕ) (L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m₀),
          IsClosure (α * γ) L₀ ∧ IsSmoothing L Φ L₀) ∧
        ∀ p ∈ window, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
            Manifold3.stdOrientationRealComplex).PreservesAt
              (-Manifold.Orientation.euclidean 3) Φ p ∧
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
            Manifold3.stdOrientationRealComplex).PreservesAt
              (Manifold.Orientation.euclidean 3) (mirrorMap ∘ Φ) p := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n α
  obtain ⟨y, rfl⟩ := BraidGroup.mk_surjective n γ
  obtain ⟨u, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  obtain ⟨v, rfl⟩ : ∃ w, FreeGroup.mk w = y := Quot.exists_rep y
  obtain ⟨a, b, hbox, hcl, hcl'⟩ := exists_isBox_crossing_of_words i u v (cycleMin _)
    (existsUnique_sameCycle_cycleMin _)
  refine ⟨_, _, a, b, _, hbox, hcl, hcl', ⟨_,
    stepLink (u.map BraidStep.ofLetter ++ smoothedStep i :: v.map BraidStep.ofLetter) (cycleMin _)
      (existsUnique_sameCycle_cycleMin _), ?_, ?_⟩, fun p hp => ⟨?_, ?_⟩⟩
  · exact isClosure_stepLink_rest u i v (List.rel_append (List.forall₂_same.2 fun a _ => .refl a)
      (.cons (joined_smoothedStep i) (List.forall₂_same.2 fun a _ => .refl a))) _ _
  · have h := isSmoothing_stepLink (u.map BraidStep.ofLetter) i (v.map BraidStep.ofLetter)
      (cycleMin _) (existsUnique_sameCycle_cycleMin _) (cycleMin _)
      (existsUnique_sameCycle_cycleMin _)
    simpa using h
  · exact preservesAt_crossingBox (by omega) (by simp) hp
  · exact preservesAt_mirrorMap_crossingBox (by omega) (by simp) hp

/-- **At a crossing of sign `s` of a closed braid** there is a box whose twist switches the
crossing, with an oriented smoothing that closes the braid without the crossing.  The box reverses
the orientation if the crossing is positive, and keeps it if the crossing is negative. -/
theorem exists_isBox_crossing_of_sign {n : ℕ} (i : Fin (n - 1)) (α γ : BraidGroup n) (s : ℤˣ) :
    ∃ (m : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (a b : Fin m)
      (Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)), IsBox L a b Φ ∧
        IsClosure (α * σ i ^ (s : ℤ) * γ) L ∧
        (∀ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m, (∀ k t, L' k t = twistMap Φ (L k t)) →
          IsClosure (α * σ i ^ (-(s : ℤ)) * γ) L') ∧
        (∃ (m₀ : ℕ) (L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m₀),
          IsClosure (α * γ) L₀ ∧ IsSmoothing L Φ L₀) ∧
        ∀ p ∈ window, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt
            (if s = 1 then -Manifold.Orientation.euclidean 3 else Manifold.Orientation.euclidean 3)
            Φ p := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · obtain ⟨m, L, a, b, Φ, hbox, hcl, hcl', h₀, ho⟩ := exists_isBox_crossing i α γ
    exact ⟨m, L, a, b, Φ, hbox, by simpa using hcl, fun L' h => by simpa using hcl' L' h, h₀,
      fun p hp => by simpa using (ho p hp).1⟩
  · obtain ⟨m, L, a, b, Φ, hbox, hcl, hcl', ⟨m₀, L₀, h₀, hs⟩, ho⟩ :=
      exists_isBox_crossing i (BraidGroup.mirror n α) (BraidGroup.mirror n γ)
    refine ⟨m, L.mirror, a, b, mirrorMap ∘ Φ, isBox_mirror hbox, ?_, fun L' hL' => ?_,
      ⟨m₀, L₀.mirror, ?_, isSmoothing_mirror hs⟩, fun p hp => ?_⟩
    · simpa [mirror_mirror] using isClosure_mirror hcl
    · have h1 := isClosure_mirror <| hcl' L'.mirror fun k t => by
        rw [show L'.mirror k t = mirrorMap (L' k t) from rfl, hL',
          show L.mirror k t = mirrorMap (L k t) from rfl, twistMap_mirror hbox, mirrorMap_mirrorMap]
      have h2 : L'.mirror.mirror = L' := Link.ext fun k t => mirrorMap_mirrorMap _
      simpa [mirror_mirror, h2] using h1
    · simpa [mirror_mirror] using isClosure_mirror h₀
    · simpa using (ho p hp).2

end FurtherProofs.InstantonKnot
