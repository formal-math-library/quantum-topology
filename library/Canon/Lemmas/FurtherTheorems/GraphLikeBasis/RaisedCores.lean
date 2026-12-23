/-
The cores of the solid tori of the 3-sphere, raised to another level.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.SphereValue
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SphereBoost
import Canon.Lemmas.Skein.BandLift
import Canon.Lemmas.WRT.PointStateSpace.TorusPairs

/-!
# Raised cores

A boost along the last axis raises the band round the core of the solid torus `|z₂|² ≤ 1/2` of the
3-sphere from the level `Im z₂ = 0` to the level `Im z₂ = 5/13`, without changing the values of the
links that it makes with the band round the core of the other solid torus.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_raisedCores`: the two bands and their values.
-/

open scoped Manifold ContDiff
open BordismB Metric Set WRT WRT.Clifford WRT.TorusCores

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The last axis is a unit vector. -/
theorem norm_axis : ‖(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp

/-- The boost of rapidity `t` of the 3-sphere along the last axis. -/
def boost (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := Manifold.spherePull norm_axis t
  invFun := Manifold.spherePull norm_axis (-t)
  left_inv y := by rw [← Manifold.spherePull_add, neg_add_cancel, Manifold.spherePull_zero]
  right_inv y := by rw [← Manifold.spherePull_add, add_neg_cancel, Manifold.spherePull_zero]
  contMDiff_toFun := Manifold.contMDiff_sphereBoost_apply norm_axis (Real.cosh_sq_sub_sinh_sq t)
    (Real.cosh_pos t)
  contMDiff_invFun := Manifold.contMDiff_sphereBoost_apply norm_axis
    (Real.cosh_sq_sub_sinh_sq (-t)) (Real.cosh_pos (-t))

/-- Boosts preserve the orientation. -/
theorem preserves_boost (t : ℝ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (boost t) :=
  Manifold.Orientation.preserves_of_diffeomorph_family _ boost
    (Manifold.contMDiff_spherePull (n := 3) norm_axis)
    (Diffeomorph.ext (Manifold.spherePull_zero norm_axis)) t

/-- The boost that raises the equator to the level `5/13`. -/
def push : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := boost (Real.log (3 / 2))

/-- The coordinates of a raised point. -/
theorem coe_push (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (push y : EuclideanSpace ℝ (Fin 4)) =
    (13 + 5 * (y : EuclideanSpace ℝ (Fin 4)) 3)⁻¹ •
      !₂[12 * (y : EuclideanSpace ℝ (Fin 4)) 0, 12 * (y : EuclideanSpace ℝ (Fin 4)) 1,
        12 * (y : EuclideanSpace ℝ (Fin 4)) 2, 5 + 13 * (y : EuclideanSpace ℝ (Fin 4)) 3] := by
  have hs : Real.sinh (Real.log (3 / 2)) = 5 / 12 := by
    rw [Real.sinh_log (by norm_num)]; norm_num
  have hc : Real.cosh (Real.log (3 / 2)) = 13 / 12 := by
    rw [Real.cosh_log (by norm_num)]; norm_num
  have h : (push y : EuclideanSpace ℝ (Fin 4)) = Manifold.boostVec (EuclideanSpace.single 3 1)
    (Real.sinh (Real.log (3 / 2))) (Real.cosh (Real.log (3 / 2))) y := rfl
  have hd : (13 / 12 + 5 / 12 * (y : EuclideanSpace ℝ (Fin 4)) 3)⁻¹ =
      12 * (13 + 5 * (y : EuclideanSpace ℝ (Fin 4)) 3)⁻¹ := by
    rw [show 13 / 12 + 5 / 12 * (y : EuclideanSpace ℝ (Fin 4)) 3 =
      (13 + 5 * (y : EuclideanSpace ℝ (Fin 4)) 3) / 12 by ring, inv_div, div_eq_mul_inv]
  rw [h, hs, hc, Manifold.boostVec]
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_single_left, hd] <;> ring

/-- The width of the thin tube: a real number at the distance `t` across the band is carried to this
distance from the core. -/
def squash (t : ℝ) : ℝ := √2 * Real.sin (Real.arctan (1 / 2 * Real.sin (Real.arctan t)))

/-- The sine of the arc tangent increases. -/
theorem strictMono_sin_arctan : StrictMono fun t => Real.sin (Real.arctan t) := fun _ _ h =>
  Real.strictMonoOn_sin (Ioo_subset_Icc_self (Real.arctan_mem_Ioo _))
    (Ioo_subset_Icc_self (Real.arctan_mem_Ioo _)) (Real.arctan_strictMono h)

/-- The width increases. -/
theorem strictMono_squash : StrictMono squash := fun _ _ h =>
  mul_lt_mul_of_pos_left (strictMono_sin_arctan (mul_lt_mul_of_pos_left (strictMono_sin_arctan h)
    (by norm_num))) (by positivity)

/-- The width is continuous. -/
theorem continuous_squash : Continuous squash :=
  continuous_const.mul (Real.continuous_sin.comp (Real.continuous_arctan.comp
    (continuous_const.mul (Real.continuous_sin.comp Real.continuous_arctan))))

/-- The width is odd. -/
theorem squash_neg (t : ℝ) : squash (-t) = -squash t := by
  simp [squash, Real.arctan_neg]

/-- The width is zero at the core. -/
theorem squash_zero : squash 0 = 0 := by simp [squash]

/-- The band reaches all distances up to that of its edge. -/
theorem exists_squash_eq_iff (v : ℝ) : (∃ t, |t| ≤ 1 ∧ squash t = v) ↔ |v| ≤ squash 1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [abs_le] at ht ⊢
    rw [← squash_neg]
    exact ⟨strictMono_squash.monotone ht.1, strictMono_squash.monotone ht.2⟩
  · intro h
    rw [abs_le, ← squash_neg] at h
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      continuous_squash.continuousOn h
    exact ⟨t, abs_le.2 ht, rfl⟩

/-- The band is narrow. -/
theorem squash_sq_lt (t : ℝ) : squash t ^ 2 < 2 / 5 := by
  have h : ∀ x : ℝ, Real.sin (Real.arctan x) ^ 2 = x ^ 2 / (1 + x ^ 2) := fun x => by
    rw [Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity)]
  rw [squash, mul_pow, Real.sq_sqrt (by norm_num), h, mul_pow, h]
  have h1 : t ^ 2 / (1 + t ^ 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have h0 : 0 ≤ t ^ 2 / (1 + t ^ 2) := by positivity
  set x := t ^ 2 / (1 + t ^ 2)
  rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The reparametrisation of the plane by a disc, on real numbers. -/
theorem univBall_ofReal {r : ℝ} (hr : 0 < r) (t : ℝ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) r (t : ℂ) =
      ((r * Real.sin (Real.arctan t) : ℝ) : ℂ) := by
  rw [Kirby.univBall_zero_apply hr, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sin_arctan]
  push_cast
  ring

/-- The band round the first core. -/
theorem coe_thinTube_zero (θ t : ℝ) :
    (thinTube 0 (θ, (t : ℂ)) : EuclideanSpace ℝ (Fin 4)) =
      Knot.SphereTube.tubeFun 0 (θ, (squash t : ℂ)) := by
  show thinFun 0 (θ, (t : ℂ)) = _
  rw [thinFun, Kirby.hopfTubeFun_zero, univBall_ofReal (by norm_num), univBall_ofReal (by norm_num)]
  rfl

/-- The coordinates of the band round the first core. -/
theorem tubeFun_ofReal (θ v : ℝ) : Knot.SphereTube.tubeFun 0 (θ, (v : ℂ)) =
    (√(1 + v ^ 2))⁻¹ • !₂[Real.cos θ, Real.sin θ, v, 0] := by
  simp [Knot.SphereTube.tubeFun, Knot.SphereTube.rho, Knot.SphereTube.twist]

/-- The first band as a set. -/
theorem coe_band_zero {ι : Fin 1 ↪ Fin 2} (hι : ι 0 = 0) :
    (thinTube.band ι : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      FurtherTheory.TwistEigenvalue.coreBand 0 (squash 1) := by
  ext x
  constructor
  · rintro ⟨j, θ, t, ht, rfl⟩
    refine ⟨θ, squash t, (exists_squash_eq_iff _).1 ⟨t, ht, rfl⟩, Subtype.ext ?_⟩
    beta_reduce
    rw [Subsingleton.elim j 0, hι]
    exact (coe_thinTube_zero θ t).symm
  · rintro ⟨θ, v, hv, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (exists_squash_eq_iff v).2 hv
    refine ⟨0, θ, t, ht, Subtype.ext ?_⟩
    beta_reduce
    rw [hι]
    exact coe_thinTube_zero θ t

/-- The coordinates of the raised band. -/
theorem coe_push_thinTube (θ t : ℝ) :
    (push (thinTube 0 (θ, (t : ℂ))) : EuclideanSpace ℝ (Fin 4)) =
      (13 * √(1 + squash t ^ 2))⁻¹ • !₂[12 * Real.cos θ, 12 * Real.sin θ, 12 * squash t,
        5 * √(1 + squash t ^ 2)] := by
  have h := Real.sqrt_pos.2 (show 0 < 1 + squash t ^ 2 by positivity)
  rw [coe_push, coe_thinTube_zero, tubeFun_ofReal]
  ext i
  fin_cases i <;> simp <;> field_simp

/-- The raised band stays in the first solid torus. -/
theorem normSq₂_push_zero (θ t : ℝ) :
    normSq₂ (push (thinTube 0 (θ, (t : ℂ))) : EuclideanSpace ℝ (Fin 4)) < 1 / 2 := by
  have h0 : 0 < 1 + squash t ^ 2 := by positivity
  have h := Real.sqrt_pos.2 h0
  have h2 := Real.sq_sqrt h0.le
  have h3 := squash_sq_lt t
  have e : normSq₂ (push (thinTube 0 (θ, (t : ℂ))) : EuclideanSpace ℝ (Fin 4)) =
      (144 * squash t ^ 2 + 25 * (1 + squash t ^ 2)) / (169 * (1 + squash t ^ 2)) := by
    rw [coe_push_thinTube, normSq₂]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow, h2]
    simp [mul_pow, h2]
    field_simp
    ring
  rw [e, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The second band stays in the second solid torus. -/
theorem normSq₂_push_one (q : ℝ × ℂ) :
    1 / 2 < normSq₂ (push (thinTube 1 q) : EuclideanSpace ℝ (Fin 4)) := by
  have h1 : normSq₁ (thinTube 1 q : EuclideanSpace ℝ (Fin 4)) < 1 / 5 := by
    show normSq₁ (thinFun 1 q) < 1 / 5
    rw [thinFun, Kirby.hopfTubeFun_one, ← norm_coord₁_sq]
    show ‖Knot.SphereTube.zCoord _‖ ^ 2 < 1 / 5
    rw [Kirby.norm_zCoord_coTubeFun]
    set v := OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2)
      (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) q.2) with hv
    have hv2 : ‖v‖ < 1 / 2 := Kirby.norm_univBall_lt (by norm_num) _
    rw [mul_pow, inv_pow, Knot.SphereTube.rho, Real.sq_sqrt (by positivity),
      inv_mul_lt_iff₀ (by positivity)]
    show ‖v‖ ^ 2 < (1 + ‖v‖ ^ 2) * (1 / 5)
    nlinarith [norm_nonneg v]
  have h2 := normSq_add (thinTube 1 q)
  have h3 := normSq_add (push (thinTube 1 q))
  set y : EuclideanSpace ℝ (Fin 4) := (thinTube 1 q : EuclideanSpace ℝ (Fin 4))
  have h4 : -1 ≤ y 3 := by
    unfold normSq₁ normSq₂ at h2
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3 - 1)]
  have e : normSq₁ (push (thinTube 1 q) : EuclideanSpace ℝ (Fin 4)) =
      144 * normSq₁ y / (13 + 5 * y 3) ^ 2 := by
    rw [coe_push, normSq₁, normSq₁]
    simp [mul_pow]
    ring
  have h5 : normSq₁ (push (thinTube 1 q) : EuclideanSpace ℝ (Fin 4)) < 1 / 2 := by
    rw [e, div_lt_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  linarith

/-- A raised link has the value of the link. -/
theorem exists_isExtendedValue_push {p : ℕ} {A : ℂˣ}
    {Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {v : ℂ}
    (h : IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      Λ v) :
    ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier,
      (L : Set (BordismB.sphere 2).carrier) = CGP.UnitBall.s3Diffeo ∘ push '' Λ ∧
      IsExtendedValue p A (⟨BordismB.sphere 2, 0⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L v := by
  have hm := Skein.FramedLink.coe_map push.contMDiff push.injective (preserves_boost _) Λ
  obtain ⟨L, hL, hv⟩ := FurtherTheory.TwistEigenvalue.exists_isExtendedValue_sphere
    (h.of_homeomorph push.toHomeomorph push.contMDiff (preserves_boost _) hm) 0
  refine ⟨L, ?_, by simpa using hv⟩
  rw [hL, hm, image_comp]

variable {H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended}
  {N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty}
  {j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier}
  {j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier}

/-- **Raised cores.**  In two solid tori that glue to the 3-sphere there are a band `b` round the
first core at the level `5/13` and a framed link `K` round the second core, with the values of an
unknot of framing zero and, up to powers of the twist factor, of two unknots and of the Hopf
link. -/
theorem exists_raisedCores (p : ℕ) (A : ℂˣ)
    (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂)
    (hr : range j₁ =
      {x | normSq₂ (CGP.UnitBall.s3Diffeo.symm x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2})
    (hbd : ∀ w, w ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier ↔
      normSq₂ (CGP.UnitBall.s3Diffeo.symm (j₁ w) : EuclideanSpace ℝ (Fin 4)) = 1 / 2) :
    ∃ (b : ℝ × ℝ → H.toBordismB.carrier)
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
      (L₀ L₁ L₂ L₃ : Skein.FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier) (a c : ℤ),
      Skein.IsBandFamily (𝓡∂ (2 + 1)) (fun _ : Fin 1 => b) ∧
      (∀ q, CGP.UnitBall.s3Diffeo.symm (j₁ (b q)) =
        push (thinTube 0 (2 * Real.pi * q.1, (q.2 : ℂ)))) ∧
      (L₀ : Set (BordismB.sphere 2).carrier) = j₁ '' Skein.bandSet (fun _ : Fin 1 => b) ∧
      (L₁ : Set (BordismB.sphere 2).carrier) = j₁ '' Skein.bandSet (fun _ : Fin 1 => b) ∧
      (L₂ : Set (BordismB.sphere 2).carrier) = j₂ '' K ∧
      (L₃ : Set (BordismB.sphere 2).carrier) =
        j₁ '' Skein.bandSet (fun _ : Fin 1 => b) ∪ j₂ '' K ∧
      IsExtendedValue p A (⟨BordismB.sphere 2, 0⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L₀
        (eta p A * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ∧
      IsExtendedValue p A (⟨BordismB.sphere 2, 0⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L₁
        (eta p A * (((twistFactor A 1 ^ a : ℂˣ) : ℂ) *
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) ∧
      IsExtendedValue p A (⟨BordismB.sphere 2, 0⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L₂
        (eta p A * (((twistFactor A 1 ^ c : ℂˣ) : ℂ) *
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) ∧
      IsExtendedValue p A (⟨BordismB.sphere 2, 0⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L₃
        (eta p A * (((twistFactor A 1 ^ a : ℂˣ) : ℂ) * (-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) *
          (((twistFactor A 1 ^ c : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))) := by
  have hg : BordismB.IsGluing H.toBordismB N.toBordismB (BordismB.sphere 2) j₁ j₂ := hG.1
  let ι₀ : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  let ι₁ : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩
  let Ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → (BordismB.sphere 2).carrier :=
    CGP.UnitBall.s3Diffeo ∘ push
  have hΨ : ∀ x, CGP.UnitBall.s3Diffeo.symm (Ψ x) = push x := fun x =>
    CGP.UnitBall.s3Diffeo.symm_apply_apply _
  have hband : ∀ i : Fin 2, Skein.IsBandFamily (𝓡∂ (2 + 1)) fun (_ : Fin 1) (q : ℝ × ℝ) =>
      Ψ (thinTube i (2 * Real.pi * q.1, (q.2 : ℂ))) := fun i =>
    Skein.IsBandFamily.comp_of_preserves (o := Manifold.sphereOrientation (2 + 1))
      (o' := (BordismB.sphere 2).orientation)
      (Skein.IsBandFamily.comp_of_preserves (o := Manifold.sphereOrientation 3)
        (o' := Manifold.sphereOrientation 3)
        (thinTube.isBandFamily (ι := fun _ : Fin 1 => i) fun _ _ _ => Subsingleton.elim _ _)
        push.contMDiff push.injective (preserves_boost _))
      CGP.UnitBall.s3Diffeo.contMDiff CGP.UnitBall.s3Diffeo.injective
      (Manifold.ModelChange.preserves_equiv _ _ _)
  obtain ⟨b, hb, hjb⟩ := Skein.exists_isBandFamily_lift (BordismB.IsGluing.injective_left hg)
    (fun w hw => (hg.2.2.2.1 w fun h => hw (H.toBordismB.boundary_eq ▸ Or.inr h)).1)
    (hband 0) fun _ q => by
      have hlt := normSq₂_push_zero (2 * Real.pi * q.1) q.2
      obtain ⟨w, hw⟩ : Ψ (thinTube 0 (2 * Real.pi * q.1, (q.2 : ℂ))) ∈ range j₁ := by
        rw [hr, mem_ofPred_eq, hΨ]
        exact hlt.le
      refine ⟨w, fun h => ?_, hw⟩
      have h' := (hbd w).1 h
      rw [hw, hΨ] at h'
      exact hlt.ne h'
  obtain ⟨K, hK⟩ := exists_framedLink_preimage hg.2.1.2
    (fun w hw => (hg.2.2.2.2.1 w fun h => hw (N.toBordismB.boundary_eq ▸ Or.inl h)).1)
    (hband 1) fun _ q => by
      have hlt := normSq₂_push_one (2 * Real.pi * q.1, (q.2 : ℂ))
      obtain ⟨w, hw⟩ | ⟨w, hw⟩ := (eq_univ_iff_forall.1 hg.2.2.1.1)
        (Ψ (thinTube 1 (2 * Real.pi * q.1, (q.2 : ℂ))))
      · have hm := mem_range_self (f := j₁) w
        rw [hw, hr, mem_ofPred_eq, hΨ] at hm
        linarith
      · refine ⟨w, fun h => ?_, hw⟩
        rw [N.toBordismB.boundary_eq] at h
        rcases h with ⟨⟨t, y⟩, ht, rfl⟩ | ⟨⟨t, y⟩, -, -⟩
        · have ht' : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext
            (ht.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
          subst ht'
          have hj : j₁ (H.toBordismB.outCollar (Manifold.halfLineMk 0, y)) =
              j₂ (N.toBordismB.inCollar (Manifold.halfLineMk 0, y)) :=
            (hg.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩
          have hB : H.toBordismB.outCollar (Manifold.halfLineMk 0, y) ∈
              (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier := by
            rw [H.toBordismB.boundary_eq]
            exact Or.inr ⟨_, ht, rfl⟩
          have h' := (hbd _).1 hB
          rw [hj, hw, hΨ] at h'
          exact hlt.ne' h'
        · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
  have himage : ∀ (i : Fin 2) (ι : Fin 1 ↪ Fin 2), ι 0 = i →
      Skein.bandSet (fun (_ : Fin 1) (q : ℝ × ℝ) => Ψ (thinTube i (2 * Real.pi * q.1, (q.2 : ℂ)))) =
        Ψ '' (thinTube.band ι : Set _) := fun i ι hi => by
    show _ = Ψ '' Skein.bandSet (fun (j : Fin 1) (q : ℝ × ℝ) => thinTube (ι j) (q.1, (q.2 : ℂ)))
    rw [← thinTube.bandSet_rescale ι]
    ext x
    constructor
    · rintro ⟨j, s, t, ht, rfl⟩
      exact ⟨_, ⟨0, s, t, ht, rfl⟩, by beta_reduce; rw [hi]⟩
    · rintro ⟨_, ⟨j, s, t, ht, rfl⟩, rfl⟩
      exact ⟨0, s, t, ht, by beta_reduce; rw [Subsingleton.elim j 0, hi]⟩
  have hb0 : (fun _ : Fin 1 => b 0) = b := funext fun i => by rw [Subsingleton.elim i 0]
  have h₁ : Ψ '' (thinTube.band ι₀ : Set _) = j₁ '' Skein.bandSet b := by
    rw [← himage 0 ι₀ rfl, ← Skein.bandSet_comp]
    exact congrArg Skein.bandSet (funext fun i => funext fun q => (hjb i q).symm)
  have h₂ : Ψ '' (thinTube.band ι₁ : Set _) = j₂ '' K := (himage 1 ι₁ rfl).symm.trans hK.symm
  have h₃ : Ψ '' (thinTube.band (Function.Embedding.refl (Fin 2)) : Set _) =
      j₁ '' Skein.bandSet b ∪ j₂ '' K := by
    rw [← h₁, ← h₂, ← image_union]
    congr 1
    show Skein.bandSet (fun (j : Fin 2) (q : ℝ × ℝ) => thinTube j (q.1, (q.2 : ℂ))) =
      Skein.bandSet (fun (j : Fin 1) (q : ℝ × ℝ) => thinTube (ι₀ j) (q.1, (q.2 : ℂ))) ∪
        Skein.bandSet (fun (j : Fin 1) (q : ℝ × ℝ) => thinTube (ι₁ j) (q.1, (q.2 : ℂ)))
    ext x
    constructor
    · rintro ⟨j, s, t, ht, rfl⟩
      revert j
      exact Fin.forall_fin_two.2 ⟨Or.inl ⟨0, s, t, ht, rfl⟩, Or.inr ⟨0, s, t, ht, rfl⟩⟩
    · rintro (⟨j, s, t, ht, rfl⟩ | ⟨j, s, t, ht, rfl⟩)
      · exact ⟨0, s, t, ht, rfl⟩
      · exact ⟨1, s, t, ht, rfl⟩
  have hpos : 0 < squash 1 := squash_zero ▸ strictMono_squash one_pos
  obtain ⟨B, hB, hBv⟩ := FurtherTheory.TwistEigenvalue.exists_isPairValue_coreBand p A 0 hpos
  obtain rfl : B = thinTube.band ι₀ := Skein.FramedLink.ext (hB.trans (coe_band_zero rfl).symm)
  obtain ⟨L₀, e₀, v₀⟩ := exists_isExtendedValue_push hBv
  obtain ⟨L₁, e₁, v₁⟩ := exists_isExtendedValue_push (isPairValue_band_one p A ι₀)
  obtain ⟨L₂, e₂, v₂⟩ := exists_isExtendedValue_push (isPairValue_band_one p A ι₁)
  obtain ⟨L₃, e₃, v₃⟩ := exists_isExtendedValue_push (isPairValue_band_two p A)
  refine ⟨b 0, K, L₀, L₁, L₂, L₃, _, _, hb0 ▸ hb, fun q => ?_, ?_, ?_, e₂.trans h₂, ?_,
    by simpa using v₀, v₁, v₂, v₃⟩
  · rw [hjb, hΨ]
  · rw [hb0]; exact e₀.trans h₁
  · rw [hb0]; exact e₁.trans h₁
  · rw [hb0]; exact e₃.trans h₃

end FurtherTheorems.GraphLikeBasis
