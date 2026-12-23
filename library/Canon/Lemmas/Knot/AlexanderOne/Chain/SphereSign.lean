/-
Signs of intersection points of spheres given in angle and height.
-/
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Intersection signs of spheres in four-space

The unit sphere is parametrised by angle and height, `(t, z) ↦ sphereAngle z t`.  The sign of an
intersection point of two maps of the sphere to `ℝ⁴` is the sign of the determinant of their four
partial derivatives in these parameters, and a map of `ℝ⁴` multiplies intersection signs by the
sign of its Jacobian.

## Main definitions

* `Knot.AlexanderOne.Chain.sphereAngle`

## Main results

* `Manifold.intersectionSign_euclidean_eq_sign_det`
* `Manifold.intersectionSign_comp_euclidean`
* `Knot.AlexanderOne.Chain.intersectionSign_sphereAngle`
-/

open scoped Manifold Real
open Module Metric

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {n : ℕ} {oA : Orientation IA A} {oB : Orientation IB B}
  {f : A → EuclideanSpace ℝ (Fin n)} {g : B → EuclideanSpace ℝ (Fin n)} {a : A} {b : B}

/-- The sign of a pair of points in Euclidean space is the sign of the determinant of the images
of positive frames. -/
theorem intersectionSign_euclidean_eq_sign_det (hdim : finrank ℝ (EA × EB) = n)
    (bA : Basis (Fin (finrank ℝ EA)) ℝ EA) (bB : Basis (Fin (finrank ℝ EB)) ℝ EB)
    (hA : bA.orientation = oA.toFun a) (hB : bB.orientation = oB.toFun b) (h : f a = g b) :
    intersectionSign oA oB (Orientation.euclidean n) f g a b =
      SignType.sign ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det fun i =>
        sumDeriv IA IB (𝓡 n) f g a b
          ((bA.prod bB).reindex (_root_.Orientation.finSumFinrankEquiv ℝ EA EB)
            (Fin.cast hdim.symm i))) := by
  classical
  let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let P : Basis (Fin (finrank ℝ (EA × EB))) ℝ (EA × EB) :=
    (bA.prod bB).reindex (_root_.Orientation.finSumFinrankEquiv ℝ EA EB)
  let φ := sumDeriv IA IB (𝓡 n) f g a b
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => φ (P (Fin.cast hdim.symm i))
  change intersectionSign oA oB (Orientation.euclidean n) f g a b = SignType.sign (e₀.det v)
  have hrank : finrank ℝ (EA × EB) = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rw [hdim]; simp
  by_cases hd : e₀.det v = 0
  · rw [intersectionSign_of_not_bijective fun hb => ?_, hd]
    · simp
    let c := (P.map (LinearEquiv.ofBijective φ hb)).reindex (finCongr hdim)
    have hcv : ⇑c = v := funext fun i => by simp [c, v]
    exact (e₀.isUnit_det c).ne_zero (hcv ▸ hd)
  · have hsp : Submodule.span ℝ (Set.range v) = ⊤ :=
      ((Basis.is_basis_iff_det e₀).2 (isUnit_iff_ne_zero.2 hd)).2
    have hsurj : Function.Surjective φ := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp, Submodule.span_le]
      rintro x ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    have hb : Function.Bijective φ :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hsurj, hsurj⟩
    let L := LinearEquiv.ofBijective φ hb
    let e' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
      e₀.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
    let c' := (P.map L).reindex (finCongr L.finrank_eq)
    have hmap : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) (finCongr L.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ (EA × EB))) L
          (_root_.Orientation.prod bA.orientation bB.orientation)) = c'.orientation := by
      rw [_root_.Orientation.prod_basis_orientation, ← Basis.orientation_map,
        ← Basis.orientation_reindex]
    have heu : (Orientation.euclidean n).toFun (f a) = e'.orientation :=
      (Basis.orientation_reindex _ _).symm
    have hdet : e'.det c' = e₀.det v := by
      rw [Basis.det_reindex]
      exact congrArg e₀.det (funext fun i => by simp [c', v, L])
    have hiff : c'.orientation = e'.orientation ↔ 0 < e₀.det v := by
      rw [eq_comm, Basis.orientation_eq_iff_det_pos, hdet]
    unfold intersectionSign
    rw [dif_pos ⟨h, hb⟩]
    rw [hA, hB] at hmap
    erw [hmap, heu]
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · rw [if_neg (hiff.not.2 (not_lt.2 hneg.le)), sign_neg hneg]
      rfl
    · rw [if_pos (hiff.2 hpos), sign_pos hpos]
      rfl

open scoped Classical in
/-- A map of Euclidean space multiplies the signs of pairs of points by the sign of its
Jacobian. -/
theorem intersectionSign_comp_euclidean (hdim : finrank ℝ (EA × EB) = n)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh : DifferentiableAt ℝ h (f a))
    (hinj : h (f a) = h (g b) → f a = g b) (hf : MDifferentiableAt IA (𝓡 n) f a)
    (hg : MDifferentiableAt IB (𝓡 n) g b) :
    intersectionSign oA oB (Orientation.euclidean n) (h ∘ f) (h ∘ g) a b =
      SignType.sign (LinearMap.det (fderiv ℝ h (f a) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) *
        intersectionSign oA oB (Orientation.euclidean n) f g a b := by
  by_cases he : f a = g b
  swap
  · rw [intersectionSign_of_ne (f := h ∘ f) (g := h ∘ g) fun e => he (hinj e),
      intersectionSign_of_ne he, mul_zero]
  let D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (fderiv ℝ h (f a) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  let φ := sumDeriv IA IB (𝓡 n) f g a b
  have hcomp : sumDeriv IA IB (𝓡 n) (h ∘ f) (h ∘ g) a b = D.comp φ := by
    have h1 := mfderiv_comp a hh.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hf
    have h2 := mfderiv_comp b (g := h) (I' := 𝓡 n) (I'' := 𝓡 n)
      (by rw [← he]; exact hh.hasFDerivAt.hasMFDerivAt.mdifferentiableAt) hg
    rw [mfderiv_eq_fderiv] at h1 h2
    refine LinearMap.ext fun p => ?_
    change (show EuclideanSpace ℝ (Fin n) from mfderiv IA (𝓡 n) (h ∘ f) a p.1) +
        (show EuclideanSpace ℝ (Fin n) from mfderiv IB (𝓡 n) (h ∘ g) b p.2) =
      fderiv ℝ h (f a) ((show EuclideanSpace ℝ (Fin n) from mfderiv IA (𝓡 n) f a p.1) +
        (show EuclideanSpace ℝ (Fin n) from mfderiv IB (𝓡 n) g b p.2))
    rw [map_add, h1, h2]
    congr 1
    rw [he]
    rfl
  have hrank : finrank ℝ (EA × EB) = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rw [hdim]; simp
  by_cases hb : Function.Bijective φ
  swap
  · rw [intersectionSign_of_not_bijective hb, mul_zero, intersectionSign_of_not_bijective]
    rw [hcomp]
    intro hc
    have hi : Function.Injective (⇑D ∘ ⇑φ) := hc.1
    exact hb ⟨hi.of_comp,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hi.of_comp⟩
  by_cases hd : LinearMap.det D = 0
  · rw [hd, sign_zero, intersectionSign_of_not_bijective]
    · simp
    rw [hcomp]
    intro hc
    have hs : Function.Surjective (⇑D ∘ ⇑φ) := hc.2
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.1 hd
      (LinearMap.ker_eq_bot.2 (LinearMap.injective_iff_surjective.2 hs.of_comp))
  let L := LinearEquiv.ofBijective φ hb
  let M : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofBijective D (by
      have := LinearMap.ker_eq_bot.1 (not_not.1 fun hk => hd
        ((LinearMap.det_eq_zero_iff_ker_ne_bot).2 hk))
      exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩)
  have hb' : Function.Bijective (sumDeriv IA IB (𝓡 n) (h ∘ f) (h ∘ g) a b) := by
    rw [hcomp]
    exact M.bijective.comp hb
  have heq : LinearEquiv.ofBijective _ hb' = L.trans M :=
    LinearEquiv.toLinearMap_injective hcomp
  unfold intersectionSign
  rw [dif_pos ⟨congrArg h he, hb'⟩, dif_pos ⟨he, hb⟩]
  change (if _root_.Orientation.congr (LinearEquiv.ofBijective _ hb')
      (_root_.Orientation.prod _ _) = _ then (1 : ℤ) else -1) =
    _ * (if _root_.Orientation.congr L (_root_.Orientation.prod _ _) = _ then (1 : ℤ) else -1)
  rw [heq, _root_.Orientation.congr_trans_apply,
    show (Orientation.euclidean n).toFun ((h ∘ f) a) = (Orientation.euclidean n).toFun (f a)
      from rfl]
  set X := _root_.Orientation.congr L (_root_.Orientation.prod
    (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
    (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b))
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hX : _root_.Orientation.congr M X = -X := by
      rw [← (_root_.Orientation.map_eq_neg_iff_det_neg X M (by simp)).2 hneg]
      simp [_root_.Orientation.congr]
    rw [hX, sign_neg hneg]
    erw [ite_orientation_neg_left]
    simp only [SignType.coe_neg, SignType.coe_one, neg_mul, one_mul]
  · have hX : _root_.Orientation.congr M X = X := by
      conv_rhs => rw [← (_root_.Orientation.map_eq_iff_det_pos X M (by simp)).2 hpos]
      simp [_root_.Orientation.congr]
    rw [hX, sign_pos hpos]
    simp

end Manifold

namespace Knot.AlexanderOne.Chain

open Real

/-- The point of the unit sphere at height `z` and angle `t`. -/
def sphereAngle (z t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[√(1 - z ^ 2) * cos t, √(1 - z ^ 2) * sin t, z]

/-- A curve in space is differentiated entry by entry. -/
theorem hasDerivAt_vec3 {f g h : ℝ → ℝ} {a b c x : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) (hh : HasDerivAt h c x) :
    HasDerivAt (fun u => (!₂[f u, g u, h u] : EuclideanSpace ℝ (Fin 3))) !₂[a, b, c] x :=
  (PiLp.hasFDerivAt_toLp (E := fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 2
      ![f x, g x, h x]).comp_hasDerivAt (f := fun u => ![f u, g u, h u]) x
    (hasDerivAt_pi.2 fun i => by fin_cases i <;> assumption)

/-- The velocity in the angle. -/
theorem hasDerivAt_sphereAngle_angle (z t : ℝ) :
    HasDerivAt (sphereAngle z) !₂[-(√(1 - z ^ 2) * sin t), √(1 - z ^ 2) * cos t, 0] t :=
  hasDerivAt_vec3 (by simpa using (hasDerivAt_cos t).const_mul √(1 - z ^ 2))
    ((hasDerivAt_sin t).const_mul √(1 - z ^ 2)) (hasDerivAt_const t z)

/-- The velocity in the height. -/
theorem hasDerivAt_sphereAngle_height {z : ℝ} (hz : |z| < 1) (t : ℝ) :
    HasDerivAt (fun u => sphereAngle u t)
      !₂[-(z / √(1 - z ^ 2)) * cos t, -(z / √(1 - z ^ 2)) * sin t, 1] z := by
  have hp : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.1 hz]
  have hs : HasDerivAt (fun u : ℝ => √(1 - u ^ 2)) (-(z / √(1 - z ^ 2))) z := by
    convert ((hasDerivAt_pow 2 z).const_sub 1).sqrt hp.ne' using 1
    field_simp
    ring
  exact hasDerivAt_vec3 (hs.mul_const _) (hs.mul_const _) (hasDerivAt_id z)

/-- Angle and height form a positive frame of the sphere. -/
theorem exists_sphereAngle_basis {z : ℝ} (hz : |z| < 1) (t : ℝ)
    (a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (ha : (a : EuclideanSpace ℝ (Fin 3)) = sphereAngle z t) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) a),
      b.orientation = (Manifold.sphereOrientation 2).toFun a ∧ ∀ j : Fin 2,
        mvfderiv (𝓡 2) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) a (b (finCongr finrank_euclideanSpace_fin.symm j)) =
          ![deriv (sphereAngle z) t, deriv (fun u => sphereAngle u t) z] j := by
  have hp : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.1 hz]
  have hs : √(1 - z ^ 2) * √(1 - z ^ 2) = 1 - z ^ 2 := Real.mul_self_sqrt hp.le
  have hne : √(1 - z ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  rw [(hasDerivAt_sphereAngle_angle z t).deriv, (hasDerivAt_sphereAngle_height hz t).deriv]
  set w : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![!₂[-(√(1 - z ^ 2) * sin t), √(1 - z ^ 2) * cos t, 0],
      !₂[-(z / √(1 - z ^ 2)) * cos t, -(z / √(1 - z ^ 2)) * sin t, 1]] with hw
  have hdet : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (Fin.cons (a : EuclideanSpace ℝ (Fin 3)) w) = 1 := by
    rw [ha, Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, hw, sphereAngle]
    field_simp
    nlinarith [Real.cos_sq_add_sin_sq t]
  have hind : LinearIndependent ℝ w := (linearIndependent_finCons.1
    ((Basis.is_basis_iff_det _).2 (hdet ▸ isUnit_one)).1).1
  obtain ⟨b, hb⟩ := Manifold.exists_basis_tangentSpace_sphere 2 a w hind fun j => by
    rw [ha, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [hw, sphereAngle]
    all_goals field_simp
    all_goals first
      | linear_combination
      | linear_combination (-z) * Real.cos_sq_add_sin_sq t
  refine ⟨b, (Manifold.basis_orientation_eq_sphereOrientation_iff 2 a b).2 ?_, hb⟩
  rw [show (fun j : Fin 2 => mvfderiv (𝓡 2) (Subtype.val :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) a
        (b (finCongr finrank_euclideanSpace_fin.symm j))) = w from funext hb, hdet]
  exact one_pos

/-- **The sign of an intersection point of two spheres**: the sign of the determinant of the
partial derivatives in angle and height, those of the first sphere first. -/
theorem intersectionSign_sphereAngle
    {F F' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)} {z t z' t' : ℝ}
    (hz : |z| < 1) (hz' : |z'| < 1) (a a' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (ha : (a : EuclideanSpace ℝ (Fin 3)) = sphereAngle z t)
    (ha' : (a' : EuclideanSpace ℝ (Fin 3)) = sphereAngle z' t')
    (hF : DifferentiableAt ℝ F (sphereAngle z t))
    (hF' : DifferentiableAt ℝ F' (sphereAngle z' t'))
    (h : F (sphereAngle z t) = F' (sphereAngle z' t')) :
    Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
        (Manifold.Orientation.euclidean 4) (fun p => F p) (fun p => F' p) a a' =
      SignType.sign ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        ![deriv (fun s => F (sphereAngle z s)) t, deriv (fun u => F (sphereAngle u t)) z,
          deriv (fun s => F' (sphereAngle z' s)) t',
          deriv (fun u => F' (sphereAngle u t')) z']) := by
  obtain ⟨b, hb, hbv⟩ := exists_sphereAngle_basis hz t a ha
  obtain ⟨b', hb', hbv'⟩ := exists_sphereAngle_basis hz' t' a' ha'
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  let b₀' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := b'
  have push : ∀ (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)) (y s : ℝ),
      |y| < 1 → DifferentiableAt ℝ G (sphereAngle y s) →
      ∀ (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (c : EuclideanSpace ℝ (Fin 3)) = sphereAngle y s →
        ∀ (v : TangentSpace (𝓡 2) c) (j : Fin 2),
          mvfderiv (𝓡 2) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
              EuclideanSpace ℝ (Fin 3)) c v =
            ![deriv (sphereAngle y) s, deriv (fun u => sphereAngle u s) y] j →
          (mfderiv (𝓡 2) (𝓡 4) (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => G p) c v :
              EuclideanSpace ℝ (Fin 4)) =
            ![deriv (fun r => G (sphereAngle y r)) s,
              deriv (fun u => G (sphereAngle u s)) y] j := by
    intro G y s hy hG c hc v j hv
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
    have hG' := hG.hasFDerivAt
    rw [← hc] at hG
    have h1 := congrArg (fun L => L v) (mfderiv_comp c (I' := 𝓡 3) (g := G)
      hG.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      ((contMDiff_coe_sphere (m := 1) c).mdifferentiableAt one_ne_zero))
    rw [mfderiv_eq_fderiv] at h1
    refine h1.trans ?_
    show fderiv ℝ G c (mvfderiv (𝓡 2) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3)) c v) = _
    rw [hv, hc]
    fin_cases j
    · exact (hG'.comp_hasDerivAt s
        (hasDerivAt_sphereAngle_angle y s).differentiableAt.hasDerivAt).deriv.symm
    · exact (hG'.comp_hasDerivAt (f := fun u => sphereAngle u s) y
        (hasDerivAt_sphereAngle_height hy s).differentiableAt.hasDerivAt).deriv.symm
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 4 := by simp
  refine (Manifold.intersectionSign_euclidean_eq_sign_det hdim b₀ b₀' hb hb'
    (by rw [ha, ha']; exact h)).trans ?_
  congr 1
  congr 1
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
  let c : Fin 2 ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    finCongr finrank_euclideanSpace_fin.symm
  have hσ : (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).symm (Fin.cast hdim.symm (finSumFinEquiv j)) = j.map c c := by
    rw [Equiv.symm_apply_eq]
    rcases j with j | j <;> ext <;>
      simp [c, _root_.Orientation.finSumFinrankEquiv, finSumFinEquiv]
  rw [Basis.reindex_apply, hσ]
  rcases j with j | j
  · simp only [Sum.map_inl, Manifold.sumDeriv, Basis.prod_apply, Sum.elim_inl,
      Function.comp_apply, LinearMap.inl_apply]
    refine Eq.trans ?_ ((push F z t hz hF a ha _ j (hbv j)).trans ?_)
    · erw [LinearMap.coprod_apply, map_zero, add_zero]
      rfl
    · fin_cases j <;> rfl
  · simp only [Sum.map_inr, Manifold.sumDeriv, Basis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.inr_apply]
    refine Eq.trans ?_ ((push F' z' t' hz' hF' a' ha' _ j (hbv' j)).trans ?_)
    · erw [LinearMap.coprod_apply, map_zero, zero_add]
      rfl
    · fin_cases j <;> rfl

end Knot.AlexanderOne.Chain
