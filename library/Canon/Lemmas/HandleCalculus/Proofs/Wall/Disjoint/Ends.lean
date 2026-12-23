/-
Two exchanges whose tubes are the ends of a punctured three-sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.Reparam
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.Slice
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.TwoBalls
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Mathlib.Analysis.Complex.Isometry

/-!
# Sphere tubes at the two ends of a punctured three-sphere

Suppose an embedded three-sphere less two points runs out into two sphere tubes along rays of
their normal planes.  The disc theorem makes it a product of a sphere and a line, and pushing
along the lines carries a slice of one tube to a slice of the other by an ambient isotopy.  So
the two surgeries give equivalent manifolds.

## Main results

* `HandleCalculus.Wall.equiv_of_levelEnds`: the equivalence.
-/

open Set Function Filter Topology Metric Module
open Manifold.CircleSurgery (circleVector retraction_smul)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev S2 := sphere (0 : R3) 1

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {Z Z' M : ClosedFour} {T : CircleModel → Z.carrier} {T' : CircleModel → Z'.carrier}
  {F F' : SphereModel → M.carrier} {h : Z.carrier → M.carrier} {h' : Z'.carrier → M.carrier}

/-- An exchange in coordinates of the plane turned to a given point of the circle. -/
private theorem exists_rotate (e : IsExchange Z M T F h) (c : Circle) :
    ∃ (T₁ : CircleModel → Z.carrier) (R : R2 ≃ₗᵢ[ℝ] R2),
      IsExchange Z M T₁ (F ∘ tubeSymmetry (LinearIsometryEquiv.refl ℝ R3) R) h ∧
        ∀ t : ℝ, R (EuclideanSpace.single 0 t) = t • circleVector c := by
  set b := Complex.orthonormalBasisOneI.repr
  set R : R2 ≃ₗᵢ[ℝ] R2 := b.symm.trans ((rotation c).trans b)
  let ρ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toFun := fun θ => c * θ
      invFun := fun θ => c⁻¹ * θ
      left_inv := fun θ => inv_mul_cancel_left c θ
      right_inv := fun θ => mul_inv_cancel_left c θ
      contMDiff_toFun := contMDiff_const.mul contMDiff_id
      contMDiff_invFun := contMDiff_const.mul contMDiff_id }
  have hρ : ∀ θ, circleVector (ρ θ) = R (circleVector θ) := fun θ => by
    show b ((c * θ : Circle) : ℂ) = b (rotation c (b.symm (b (θ : ℂ))))
    rw [b.symm_apply_apply, rotation_apply, Circle.coe_mul]
  have hdet : 0 < LinearMap.det (R.toLinearEquiv : R2 →ₗ[ℝ] R2) := by
    rw [show (R.toLinearEquiv : R2 →ₗ[ℝ] R2) = (b.toLinearEquiv : ℂ →ₗ[ℝ] R2) ∘ₗ
      ((rotation c).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ (b.toLinearEquiv.symm : R2 →ₗ[ℝ] ℂ) from rfl,
      LinearMap.det_conj, det_rotation]
    exact one_pos
  refine ⟨_, R, e.symmetry _ R ρ hρ (e.sphereTube.symmetry _ R (Or.inl ⟨by simp, hdet⟩)),
    fun t => ?_⟩
  have h1 : (EuclideanSpace.single 0 t : R2) = t • circleVector (1 : Circle) := by
    ext i
    fin_cases i <;> simp [circleVector, Complex.orthonormalBasisOneI_repr_apply]
  rw [h1, map_smul, ← hρ]
  exact congrArg (t • circleVector ·) (mul_one c)

/-- The radius moving from `δ + w` to `r / (δ - w)`. -/
private def radius (δ r s w : ℝ) : ℝ :=
  ((1 - s) * (δ + w) + s * r) / ((1 - s) + s * (δ - w))

/-- The inverse of the radius in the second variable. -/
private def radiusInv (δ r s t : ℝ) : ℝ :=
  (t * ((1 - s) + s * δ) - (1 - s) * δ - s * r) / ((1 - s) + s * t)

/-- The denominator of the radius. -/
private theorem radius_den {δ s w : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hw : w ∈ Ioo (-δ) δ) :
    0 < (1 - s) + s * (δ - w) := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · nlinarith [mul_pos h (by linarith [hw.2] : 0 < δ - w), hs.2]

/-- The numerator of the radius. -/
private theorem radius_num {δ r s w : ℝ} (hr : 0 < r) (hs : s ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Ioo (-δ) δ) : 0 < (1 - s) * (δ + w) + s * r := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]
    linarith [hw.1]
  · nlinarith [mul_pos h hr, hs.2, hw.1]

/-- The radius is inverted. -/
private theorem radiusInv_radius {δ r s w : ℝ} (hr : 0 < r) (hs : s ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Ioo (-δ) δ) : radiusInv δ r s (radius δ r s w) = w := by
  set n := (1 - s) * (δ + w) + s * r
  set d := (1 - s) + s * (δ - w)
  have hd : 0 < d := radius_den hs hw
  have ht : 0 < (1 - s) + s * (n / d) := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · nlinarith [mul_pos h (div_pos (radius_num hr hs hw) hd), hs.2]
  have e1 : n / d * d = n := div_mul_cancel₀ n hd.ne'
  show (n / d * ((1 - s) + s * δ) - (1 - s) * δ - s * r) / ((1 - s) + s * (n / d)) = w
  rw [div_eq_iff ht.ne']
  linear_combination e1

/-- The spheres swept out by the radius have injective differential and are disjoint. -/
private theorem radial_immersion {δ r s : ℝ} (hr : 0 < r) (hs : s ∈ Icc (0 : ℝ) 1) :
    InjOn (fun x : S2 × ℝ => radius δ r s x.2 • (x.1 : R3)) (univ ×ˢ Ioo (-δ) δ) ∧
      ∀ x ∈ (univ ×ˢ Ioo (-δ) δ : Set (S2 × ℝ)), Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
        (fun x : S2 × ℝ => radius δ r s x.2 • (x.1 : R3)) x) := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set m : S2 × ℝ → R3 := fun x => radius δ r s x.2 • (x.1 : R3)
  set g : R3 → S2 × ℝ := fun v => (Schoenflies.sphereRetraction 2 v, radiusInv δ r s ‖v‖)
  have hpos : ∀ x ∈ (univ ×ˢ Ioo (-δ) δ : Set (S2 × ℝ)), 0 < radius δ r s x.2 :=
    fun x hx => div_pos (radius_num hr hs hx.2) (radius_den hs hx.2)
  have hgm : ∀ x ∈ (univ ×ˢ Ioo (-δ) δ : Set (S2 × ℝ)), g (m x) = x := fun x hx => by
    refine Prod.ext ?_ ?_
    · show Schoenflies.sphereRetraction 2 (radius δ r s x.2 • (x.1 : R3)) = x.1
      rw [retraction_smul (hpos x hx) (ne_zero_of_mem_unit_sphere x.1),
        Schoenflies.sphereRetraction_coe]
    · show radiusInv δ r s ‖radius δ r s x.2 • (x.1 : R3)‖ = x.2
      rw [norm_smul, Real.norm_of_nonneg (hpos x hx).le, norm_eq_of_mem_sphere, mul_one,
        radiusInv_radius hr hs hx.2]
  refine ⟨fun x hx y hy hxy => by rw [← hgm x hx, ← hgm y hy]; exact congrArg g hxy,
    fun x hx => ?_⟩
  have hne : m x ≠ 0 := smul_ne_zero (hpos x hx).ne' (ne_zero_of_mem_unit_sphere x.1)
  have hn : ‖m x‖ = radius δ r s x.2 := by
    rw [norm_smul, Real.norm_of_nonneg (hpos x hx).le, norm_eq_of_mem_sphere, mul_one]
  have hden : (1 - s) + s * ‖m x‖ ≠ 0 := by
    rw [hn]
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · exact ne_of_gt (by nlinarith [mul_pos h (hpos x hx), hs.2])
  have hρ : ContDiffAt ℝ ∞ (fun v : R3 => radiusInv δ r s ‖v‖) (m x) :=
    ((((contDiffAt_norm ℝ hne).mul contDiffAt_const).sub contDiffAt_const).sub
      contDiffAt_const).div (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_norm ℝ hne)))
      hden
  have hg : MDifferentiableAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) g (m x) :=
    ((Manifold.contMDiffAt_sphereRetraction hne).mdifferentiableAt (by simp)).prodMk
      (hρ.contMDiffAt.mdifferentiableAt (by simp))
  have hm : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) m x := by
    have hrad : ContDiffAt ℝ ∞ (radius δ r s) x.2 :=
      ((contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).add contDiffAt_const).div
        (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)))
        (radius_den hs hx.2).ne'
    exact ((hrad.contMDiffAt.comp x contMDiffAt_snd).smul
      ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp x contMDiffAt_fst)).mdifferentiableAt
        (by simp)
  have hev : g ∘ m =ᶠ[𝓝 x] id :=
    eventuallyEq_of_mem ((isOpen_univ.prod isOpen_Ioo).mem_nhds hx) hgm
  have hc := mfderiv_comp x hg hm
  rw [hev.mfderiv_eq, mfderiv_id] at hc
  intro u u' huu
  exact ((DFunLike.congr_fun hc u).trans (congrArg (mfderiv (𝓡 3) _ g (m x)) huu)).trans
    (DFunLike.congr_fun hc u').symm

/-- **Sphere tubes at the two ends.**  If an embedded three-sphere less two points has the tubes
along two rays of the normal planes as its ends, the surgeries on them are equivalent. -/
theorem equiv_of_levelEnds (e : IsExchange Z M T F h) (e' : IsExchange Z' M T' F' h')
    {i₀ i₁ : R3 → S3} (hi₀ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₀)
    (hi₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₁) (j₀ : Injective i₀) (j₁ : Injective i₁)
    (hd : Disjoint (range i₀) (range i₁)) {J : S3 → M.carrier}
    (hJs : ∀ x, x ≠ i₀ 0 → x ≠ i₁ 0 → ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ J x)
    (hJd : ∀ x, x ≠ i₀ 0 → x ≠ i₁ 0 → Injective (mfderiv (𝓡 3) (𝓡∂ 4) J x))
    (hJi : InjOn J ({i₀ 0, i₁ 0} : Set S3)ᶜ) {c₀ c₁ : Circle}
    (hJ₀ : ∀ a : R3, a ≠ 0 →
      J (i₀ a) = F (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector c₀))
    (hJ₁ : ∀ a : R3, a ≠ 0 →
      J (i₁ a) = F' (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector c₁)) :
    Z.Equiv Z' := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  -- turn the planes
  obtain ⟨T₁, R₀, e₁, hR₀⟩ := exists_rotate e c₀
  obtain ⟨T₁', R₁, e₁', hR₁⟩ := exists_rotate e' c₁
  set A := F ∘ tubeSymmetry (LinearIsometryEquiv.refl ℝ R3) R₀
  set B := F' ∘ tubeSymmetry (LinearIsometryEquiv.refl ℝ R3) R₁
  have hA : ∀ (p : S2) (t : ℝ), 0 < t →
      A (p, EuclideanSpace.single 0 t) = J (i₀ (t • (p : R3))) := fun p t ht => by
    rw [hJ₀ _ (smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere p)), norm_smul,
      Real.norm_of_nonneg ht.le, norm_eq_of_mem_sphere, mul_one,
      retraction_smul ht (ne_zero_of_mem_unit_sphere p), Schoenflies.sphereRetraction_coe]
    exact congrArg F (Prod.ext (Subtype.ext rfl) (hR₀ t))
  have hB : ∀ (p : S2) (t : ℝ), 0 < t →
      B (p, EuclideanSpace.single 0 t) = J (i₁ (t • (p : R3))) := fun p t ht => by
    rw [hJ₁ _ (smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere p)), norm_smul,
      Real.norm_of_nonneg ht.le, norm_eq_of_mem_sphere, mul_one,
      retraction_smul ht (ne_zero_of_mem_unit_sphere p), Schoenflies.sphereRetraction_coe]
    exact congrArg F' (Prod.ext (Subtype.ext rfl) (hR₁ t))
  -- the three-sphere less two points as a product
  obtain ⟨G, σ, r, hσ, hr, hG, hGi, hGr, hG₀, hG₁⟩ := exists_radialChart hi₀ hi₁ j₀ j₁ hd
  have hG0 : G 0 = i₀ 0 := hG₀ 0 (by simpa using hr.le)
  have hGne : ∀ v : R3, v ≠ 0 → G v ≠ i₀ 0 ∧ G v ≠ i₁ 0 := fun v hv =>
    ⟨fun he => hv (hGi (he.trans hG0.symm)),
      fun he => (hGr.subset (mem_range_self v) : G v ∈ ({i₁ 0} : Set S3)ᶜ) he⟩
  set δ := min (r / 2) (1 / 2) with hδ_def
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδr : 2 * δ ≤ r := by linarith [min_le_left (r / 2) (1 / 2 : ℝ)]
  set f : ℝ × (S2 × ℝ) → M.carrier := fun x => J (G (radius δ r x.1 x.2.2 • (x.2.1 : R3)))
  set N : Set (S2 × ℝ) := univ ×ˢ Ioo (-δ) δ
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, radius δ r s x.2 • (x.1 : R3) ≠ 0 := fun s hs x hx =>
    smul_ne_zero (div_pos (radius_num hr hs hx.2) (radius_den hs hx.2)).ne'
      (ne_zero_of_mem_unit_sphere x.1)
  have hf : ContMDiffOn (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) (𝓡∂ 4) ∞ f (Icc (0 : ℝ) 1 ×ˢ N) := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    have hrad : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => radius δ r q.1 q.2) (s, x.2) :=
      (((contDiffAt_const.sub contDiffAt_fst).mul (contDiffAt_const.add contDiffAt_snd)).add
        (contDiffAt_fst.mul contDiffAt_const)).div ((contDiffAt_const.sub contDiffAt_fst).add
          (contDiffAt_fst.mul (contDiffAt_const.sub contDiffAt_snd))) (radius_den hs hx.2).ne'
    have hm : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) (𝓡 3) ∞
        (fun q : ℝ × (S2 × ℝ) => radius δ r q.1 q.2.2 • (q.2.1 : R3)) (s, x) :=
      (hrad.contMDiffAt.comp (s, x) (contMDiffAt_fst.prodMk_space
        (contMDiffAt_snd.comp (s, x) contMDiffAt_snd))).smul
        ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp (s, x)
          (contMDiffAt_fst.comp (s, x) contMDiffAt_snd))
    obtain ⟨h0, h1⟩ := hGne _ (hne s hs x hx)
    exact ((hJs _ h0 h1).comp (s, x) ((hG.contMDiff _).comp (s, x) hm)).contMDiffWithinAt
  have hKN : (univ ×ˢ Icc (-δ / 2) (δ / 2) : Set (S2 × ℝ)) ⊆ N := fun x hx =>
    ⟨trivial, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  obtain ⟨Φ, τ, hΦ, -, -, hτ, -, htrack⟩ := exists_ambientIsotopy_of_family
    (X := S2 × ℝ) (F := f) (isOpen_univ.prod isOpen_Ioo) hf
    (isCompact_univ.prod (isCompact_Icc (a := -δ / 2) (b := δ / 2))) hKN
    (fun s hs x hx y hy he => (radial_immersion hr hs).1 (hKN hx) (hKN hy)
      (hGi (hJi (by simpa using hGne _ (hne s hs x (hKN hx)))
        (by simpa using hGne _ (hne s hs y (hKN hy))) he)))
    (fun s hs x hx => by
      have hx' := hKN hx
      obtain ⟨h0, h1⟩ := hGne _ (hne s hs x hx')
      have hm : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
          (fun x : S2 × ℝ => radius δ r s x.2 • (x.1 : R3)) x := by
        have hrad : ContDiffAt ℝ ∞ (radius δ r s) x.2 :=
          ((contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).add contDiffAt_const).div
            (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)))
            (radius_den hs hx'.2).ne'
        exact ((hrad.contMDiffAt.comp x contMDiffAt_snd).smul
          ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp x contMDiffAt_fst)).mdifferentiableAt
            (by simp)
      have hGd := (hG (radius δ r s x.2 • (x.1 : R3))).mdifferentiableAt (by simp)
      rw [show (fun y => f (s, y)) = J ∘ G ∘ fun y : S2 × ℝ => radius δ r s y.2 • (y.1 : R3)
        from rfl, mfderiv_comp x ((hJs _ h0 h1).mdifferentiableAt (by simp)) (hGd.comp x hm),
        mfderiv_comp x hGd hm]
      exact (hJd _ h0 h1).comp (((hG _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
        ((radial_immersion hr hs).2 x hx')))
    isOpen_univ fun _ _ _ _ => mem_univ _
  -- translations along the fibres
  obtain ⟨φa, hφa, hφA⟩ := e₁.sphereTube.exists_translate (EuclideanSpace.single 0 δ) δ
  obtain ⟨φb, hφb, hφB⟩ := e₁'.sphereTube.exists_translate (EuclideanSpace.single 0 δ) δ
  set ψ := (φa.trans (Φ 1)).trans φb.symm
  have hψ : M.orientation.Preserves M.orientation ψ := fun y =>
    ((hφb.diffeomorph_symm _).comp
      (((hΦ.preserves 1) _).comp (hφa y) ((Φ 1).contMDiff.mdifferentiableAt (by simp))
        (φa.contMDiff.mdifferentiableAt (by simp)))
      (φb.symm.contMDiff.mdifferentiableAt (by simp))
      ((φa.trans (Φ 1)).contMDiff.mdifferentiableAt (by simp)))
  obtain ⟨T₂, S, R, e₂, hS, hR⟩ := exists_reparam e₁' hσ
  have hslice : ∀ (p : S2) (w : ℝ), |w| < δ / 2 →
      (B ∘ tubeSymmetry S R) (p, EuclideanSpace.single 0 w) =
        (ψ ∘ A) (p, EuclideanSpace.single 0 w) := fun p w hw => by
    obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
    have hwn : ‖(EuclideanSpace.single 0 w : R2)‖ ≤ δ := by
      rw [PiLp.norm_single, Real.norm_eq_abs]
      linarith
    have hwn' : ‖(EuclideanSpace.single 0 (-w) : R2)‖ ≤ δ := by
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_neg]
      linarith
    show B (Manifold.sphereEquiv S p, R (EuclideanSpace.single 0 w)) = φb.symm (Φ 1 (φa _))
    rw [hR, show φa (A (p, EuclideanSpace.single 0 w)) =
      A (p, EuclideanSpace.single 0 w + EuclideanSpace.single 0 δ) from hφA _ hwn,
      show (EuclideanSpace.single 0 w + EuclideanSpace.single 0 δ : R2) =
        EuclideanSpace.single 0 (w + δ) from (PiLp.single_add 2 0).symm]
    refine φb.injective ?_
    show φb _ = φb (φb.symm _)
    rw [φb.apply_symm_apply,
      show φb (B (Manifold.sphereEquiv S p, EuclideanSpace.single 0 (-w))) =
        B (Manifold.sphereEquiv S p, EuclideanSpace.single 0 (-w) + EuclideanSpace.single 0 δ)
        from hφB _ hwn',
      show (EuclideanSpace.single 0 (-w) + EuclideanSpace.single 0 δ : R2) =
        EuclideanSpace.single 0 (-w + δ) from (PiLp.single_add 2 0).symm,
      hA p (w + δ) (by linarith),
      hB _ _ (by linarith), Manifold.coe_sphereEquiv, hS]
    have ht := htrack 1 (p, w) ⟨mem_univ _, by linarith, by linarith⟩
    simp only [f, hτ, radius, sub_zero, zero_mul, add_zero, one_mul, div_one, sub_self, zero_add]
      at ht
    have hpn : ‖(p : R3)‖ = 1 := norm_eq_of_mem_sphere p
    rw [hG₀ _ (by rw [norm_smul, hpn, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith),
      hG₁ _ (by
        rw [norm_smul, hpn, mul_one, Real.norm_eq_abs, abs_of_pos (div_pos hr (by linarith)),
          le_div_iff₀ (by linarith)]
        linarith), norm_smul, hpn, mul_one, Real.norm_eq_abs, sq_abs, smul_smul] at ht
    have hcoef : σ * r / (r / (δ - w)) ^ 2 * (r / (δ - w)) = (-w + δ) * σ := by
      have : δ - w ≠ 0 := by linarith
      field_simp
      ring
    rw [hcoef, ← smul_smul] at ht
    rw [add_comm w δ]
    exact ht.symm
  -- make the tubes equal and thin
  have e₃ := e₁.map (Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞) Z.orientation.preservesAt_id ψ hψ
  obtain ⟨φ, hφ, ρ, hρ, hφe⟩ :=
    e₂.sphereTube.exists_diffeomorph_of_slice e₃.sphereTube (half_pos hδ) hslice
  have e₄ := (e₃.map (Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞) Z.orientation.preservesAt_id φ hφ).thin
    hρ
  have he : thinSphere ρ (φ ∘ ψ ∘ A) = thinSphere ρ (B ∘ tubeSymmetry S R) :=
    funext fun q => hφe (q.1, squash ρ q.2) (norm_squash_lt hρ q.2)
  rw [he] at e₄
  exact e₄.equiv_source (e₂.thin hρ)

end HandleCalculus.Wall

end
