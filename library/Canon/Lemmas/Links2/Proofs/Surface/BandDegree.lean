/-
The degree of the dual map of a band along a loop, and intersection numbers with the core.
-/
import Canon.Lemmas.FurtherTheory.IntersectionNumber
import Canon.Lemmas.Skein.Shadow.Lift
import Canon.Lemmas.Surface.CircleIntersection
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandRelation
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Turns of the dual map of a band and intersection numbers

An annular band `b` in a surface has a dual map to the circle, which winds once across the band and
is constant off it, and `Canon.bandDegree` is the number of turns of the dual map along a loop.  In
an oriented surface this is the intersection number `Manifold.intersectionNumber` of the core of the
band with the loop, for every smooth loop that is transverse to the core.

## Main results

* `Published2.Links.BandDegree.bandDegree_eq_intersectionNumber`: the number of turns along a smooth
  loop transverse to the core is the intersection number of the core with the loop, if the band
  preserves the orientation.
* `Published2.Links.BandDegree.bandDegree_eq_neg_intersectionNumber`: it is the opposite number if
  the band reverses the orientation.
-/

open Set Function Filter Topology Module Canon
open scoped Real Manifold ContDiff

noncomputable section

namespace Published2.Links.BandDegree

/-! ### Passages of a function through the integers -/

/-- Away from the integers the integer part is locally constant. -/
theorem eventually_floor_eq {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) : ∀ᶠ y in 𝓝 x, ⌊y⌋ = ⌊x⌋ := by
  have h : Ioo (⌊x⌋ : ℝ) (⌊x⌋ + 1) ∈ 𝓝 x :=
    Ioo_mem_nhds (lt_of_le_of_ne (Int.floor_le x) (hx _).symm) (Int.lt_floor_add_one x)
  filter_upwards [h] with y hy
  exact Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩

/-- Near an integer `m` the integer part is `m` to the right and `m - 1` to the left. -/
theorem eventually_floor_eq_ite (m : ℤ) :
    ∀ᶠ y : ℝ in 𝓝 (m : ℝ), ⌊y⌋ = m - if SignType.sign (y - m) = -1 then 1 else 0 := by
  have h : Ioo (m - 1 : ℝ) (m + 1) ∈ 𝓝 (m : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [h] with y hy
  rw [Int.floor_eq_iff]
  by_cases hym : y < m
  · rw [if_pos (sign_eq_neg_one_iff.2 (sub_neg.2 hym))]
    push_cast
    exact ⟨hy.1.le, by linarith⟩
  · rw [if_neg fun h => hym (sub_neg.1 (sign_eq_neg_one_iff.1 h))]
    push_cast
    exact ⟨by linarith [not_lt.1 hym], by linarith [hy.2]⟩

/-- Near a point where the derivative is not zero, a function lies above and below its value there
according to the sign of the derivative. -/
theorem eventually_sign_sub_eq {f : ℝ → ℝ} {t : ℝ} (h : deriv f t ≠ 0) :
    ∀ᶠ t' in 𝓝 t, SignType.sign (f t' - f t) =
      SignType.sign (((SignType.sign (deriv f t) : ℤ) : ℝ) * (t' - t)) := by
  rcases h.lt_or_gt with h | h
  · filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun t' => f t' - f t)
      (by simpa using h) (sub_self _)] with t' ht'
    rw [ht', sign_neg h]
    simp
  · filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun t' => f t' - f t)
      (by simpa using h) (sub_self _)] with t' ht'
    rw [ht', sign_pos h]
    simp

/-- Let a continuous function of a real variable be larger by the integer `d` at `1` than at `0`,
and take integral values exactly at the translates by integers of finitely many times, crossing
them there.  Then `d` is the sum of the signs of these crossings. -/
theorem eq_sum_sign {ι : Type*} (s : Finset ι) (r : ι → ℝ) (ε : ι → ℤ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) {d : ℤ} (hd : φ 1 = φ 0 + d) (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1)
    (h : ∀ t (m : ℤ), φ t = m → ∃ i ∈ s, (∃ n : ℤ, t = r i + n) ∧
      (∀ᶠ t' in 𝓝 t, SignType.sign (φ t' - φ t) = SignType.sign (ε i * (t' - t))))
    (hinj : ∀ i ∈ s, ∀ j ∈ s, ∀ n : ℤ, r i = r j + n → i = j)
    (hs : ∀ i ∈ s, ∀ n : ℤ, ∃ m : ℤ, φ (r i + n) = m) : d = ∑ i ∈ s, ε i := by
  classical
  let F : ℝ → ℤ := fun t => ⌊φ t⌋ - ∑ i ∈ s, ⌊ε i * (t - r i)⌋
  have hloc : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_eventually_eq F).2 fun t => ?_
    -- the summands of the times that are not congruent to `t`
    have hoff : ∀ i ∈ s, (∀ n : ℤ, t ≠ r i + n) →
        ∀ᶠ t' in 𝓝 t, ⌊ε i * (t' - r i)⌋ = ⌊ε i * (t - r i)⌋ := fun i hi hn => by
      refine (Continuous.tendsto (f := fun t' : ℝ => ε i * (t' - r i)) (by fun_prop) t).eventually
        (eventually_floor_eq fun m hm => ?_)
      rcases hε i hi with h1 | h1 <;> rw [h1] at hm <;> push_cast at hm
      · exact hn m (by linarith)
      · exact hn (-m) (by push_cast; linarith)
    by_cases ht : ∃ m : ℤ, φ t = m
    · obtain ⟨m, hm⟩ := ht
      obtain ⟨i, hi, ⟨n, hn⟩, hsign⟩ := h t m hm
      have hrest : ∀ᶠ t' in 𝓝 t, ∀ j ∈ s.erase i, ⌊ε j * (t' - r j)⌋ = ⌊ε j * (t - r j)⌋ := by
        refine (Filter.eventually_all_finset _).2 fun j hj => ?_
        refine hoff j (Finset.mem_of_mem_erase hj) fun n' hn' => ?_
        exact Finset.ne_of_mem_erase hj
          (hinj j (Finset.mem_of_mem_erase hj) i hi (n - n') (by push_cast; linarith))
      have h1 := (hφ.tendsto t).eventually (hm ▸ eventually_floor_eq_ite m)
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (ε i * (t - r i) : ℝ) = k := ⟨ε i * n, by rw [hn]; push_cast; ring⟩
      have h2 := ((Continuous.tendsto (f := fun t' : ℝ => ε i * (t' - r i)) (by fun_prop)
        t).eventually (by rw [hk]; exact eventually_floor_eq_ite k))
      have hsum : ∀ t', ∑ j ∈ s, ⌊ε j * (t' - r j)⌋ =
          ⌊ε i * (t' - r i)⌋ + ∑ j ∈ s.erase i, ⌊ε j * (t' - r j)⌋ := fun t' =>
        (Finset.add_sum_erase s _ hi).symm
      filter_upwards [hrest, h1, h2, hsign] with t' a1 a2 a3 a4
      show ⌊φ t'⌋ - _ = ⌊φ t⌋ - _
      rw [hsum, hsum, Finset.sum_congr rfl a1, a2, a3, hm, hk, Int.floor_intCast, Int.floor_intCast]
      rw [hm] at a4
      have e : (ε i * (t' - r i) - k : ℝ) = ε i * (t' - t) := by rw [← hk]; ring
      rw [a4, e]
      ring
    · have hne : ∀ i ∈ s, ∀ n : ℤ, t ≠ r i + n := fun i hi n hn => ht (by
        rw [hn]; exact hs i hi n)
      have hall : ∀ᶠ t' in 𝓝 t, ∀ j ∈ s, ⌊ε j * (t' - r j)⌋ = ⌊ε j * (t - r j)⌋ :=
        (Filter.eventually_all_finset _).2 fun j hj => hoff j hj (hne j hj)
      filter_upwards [hall, (hφ.tendsto t).eventually
        (eventually_floor_eq fun m hm => ht ⟨m, hm⟩)] with t' a1 a2
      show ⌊φ t'⌋ - _ = ⌊φ t⌋ - _
      rw [a2, Finset.sum_congr rfl a1]
  have h01 : F 1 = F 0 := hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _)
    (mem_univ _)
  have hstep : ∀ i ∈ s, ⌊ε i * (1 - r i)⌋ = ⌊ε i * (0 - r i)⌋ + ε i := fun i _ => by
    rw [← Int.floor_add_intCast]
    exact congrArg Int.floor (by ring)
  simp only [F] at h01
  rw [hd, Int.floor_add_intCast, Finset.sum_congr rfl hstep, Finset.sum_add_distrib] at h01
  linarith

/-! ### Crossings of closed curves in a surface -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) 1 M]

/-- The sign of a crossing of two closed curves in an oriented surface is the sign of the
determinant of their velocities in a positive basis. -/
theorem intersectionSign_eq_sign_basis_det (o : Manifold.Orientation (𝓡 2) M) {f g : Circle → M}
    {z w : Circle} (h : f z = g w) (e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (he : (e.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
      o.toFun (f z)) :
    Manifold.intersectionSign Surface.circleOrientation Surface.circleOrientation o f g z w =
      SignType.sign (e.det ![(mfderiv (𝓡 1) (𝓡 2) f z (Surface.circleTangent z) :
        EuclideanSpace ℝ (Fin 2)), mfderiv (𝓡 1) (𝓡 2) g w (Surface.circleTangent w)]) := by
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1)) + finrank ℝ (EuclideanSpace ℝ (Fin 1)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by rw [h1, h2]
  rw [FurtherTheory.intersectionSign_eq_sign_det Surface.circleOrientation
    Surface.circleOrientation o hdim h
    (bA := (Surface.circleFrame z).reindex (finCongr h1.symm)) rfl
    (bB := (Surface.circleFrame w).reindex (finCongr h1.symm)) rfl he, ← Basis.det_apply,
    Basis.det_reindex]
  congr 3
  funext i
  show FurtherTheory.imageFamily (𝓡 1) (𝓡 1) (𝓡 2) hdim f g z w _ _ (i.cast h2.symm) = _
  unfold FurtherTheory.imageFamily
  fin_cases i
  · refine (congrArg _ (Fin.ext rfl : _ = Fin.castAdd _ (Fin.cast h1.symm 0))).trans
      ((Fin.append_left _ _ _).trans ?_)
    exact congrArg (mfderiv (𝓡 1) (𝓡 2) f z) ((Basis.reindex_apply _ _ _).trans
      (Surface.circleFrame_apply z _))
  · refine (congrArg _ (Fin.ext (by simp) : _ = Fin.natAdd _ (Fin.cast h1.symm 0))).trans
      ((Fin.append_right _ _ _).trans ?_)
    exact congrArg (mfderiv (𝓡 1) (𝓡 2) g w) ((Basis.reindex_apply _ _ _).trans
      (Surface.circleFrame_apply w _))

omit [IsManifold (𝓡 2) 1 M] in
/-- The velocity of a closed curve, in the parameter that runs around the circle in unit time. -/
theorem mfderiv_comp_exp {f : Circle → M} (hf : MDifferentiable (𝓡 1) (𝓡 2) f) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => f (Circle.exp (2 * π * t))) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = (2 * π) • (mfderiv (𝓡 1) (𝓡 2) f (Circle.exp (2 * π * t))
        (Surface.circleTangent (Circle.exp (2 * π * t))) : EuclideanSpace ℝ (Fin 2)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * π * t) t
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * π)) :=
    (((hasDerivAt_id t).const_mul (2 * π)).congr_deriv (mul_one _)).hasFDerivAt.hasMFDerivAt
  have h2 := (Manifold.mdifferentiableAt_circleExp (2 * π * t)).hasMFDerivAt.comp t h1
  have h3 := (hf (Circle.exp (2 * π * t))).hasMFDerivAt.comp t h2
  refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) h3.mfderiv).trans ?_
  let F : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 1) (𝓡 2) f (Circle.exp (2 * π * t))
  refine Eq.trans (b := F ((2 * π) • Surface.circleTangent (Circle.exp (2 * π * t)))) ?_
    (map_smul F _ _)
  refine congrArg F ?_
  rw [Surface.circleTangent_exp, one_smul]
  refine Eq.trans ?_ (Manifold.mfderiv_circleExp_apply (2 * π * t) (2 * π))
  exact congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * π * t))
    ((ContinuousLinearMap.toSpanSingleton_apply ℝ (2 * π) (1 : ℝ)).trans (one_smul ℝ _))

/-- The sign of a crossing in the parameters that run around the circle in unit time. -/
theorem intersectionSign_eq_sign_velocity (o : Manifold.Orientation (𝓡 2) M) {f g : Circle → M}
    (hf : MDifferentiable (𝓡 1) (𝓡 2) f) (hg : MDifferentiable (𝓡 1) (𝓡 2) g) {s t : ℝ}
    (h : f (Circle.exp (2 * π * s)) = g (Circle.exp (2 * π * t)))
    (e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (he : (e.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
      o.toFun (f (Circle.exp (2 * π * s)))) :
    Manifold.intersectionSign Surface.circleOrientation Surface.circleOrientation o f g
        (Circle.exp (2 * π * s)) (Circle.exp (2 * π * t)) =
      SignType.sign (e.det
        ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => f (Circle.exp (2 * π * t))) s (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2)),
          mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => g (Circle.exp (2 * π * t))) t (1 : ℝ)]) := by
  have h0 : (0 : ℝ) < 2 * π := by positivity
  have key : ∀ u v u' v' : EuclideanSpace ℝ (Fin 2), u' = (2 * π) • u → v' = (2 * π) • v →
      SignType.sign (e.det ![u, v]) = SignType.sign (e.det ![u', v']) := by
    rintro u v _ _ rfl rfl
    rw [show ![(2 * π) • u, (2 * π) • v] = fun i => (2 * π) • ![u, v] i by
      funext i; fin_cases i <;> rfl, e.det.map_smul_univ (fun _ => 2 * π) ![u, v]]
    simp [sign_mul, sign_pos (pow_pos h0 2)]
  exact (intersectionSign_eq_sign_basis_det o h e he).trans
    (congrArg _ (key _ _ _ _ (mfderiv_comp_exp hf s) (mfderiv_comp_exp hg t)))

/-- The sign of a crossing of the core of a band with a closed curve is the sign of the derivative
of a lift of the dual map of the band along the curve. -/
theorem intersectionSign_core_eq_sign_deriv (o : Manifold.Orientation (𝓡 2) M) {b : ℝ × ℝ → M}
    (hb : IsAnnularBand (𝓡 2) b)
    (hd : MDifferentiable (𝓡 2) 𝓘(ℝ, ℂ) fun x => (IsAnnularBand.dualMap b x : ℂ))
    (hor : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      ((Basis.finTwoProd ℝ).reindex (finCongr (by simp))).orientation).Preserves o b)
    {k c : Circle → M} (hk : ∀ t, k (Circle.exp (2 * π * t)) = b (t, 0))
    (hkd : MDifferentiable (𝓡 1) (𝓡 2) k) (hc : MDifferentiable (𝓡 1) (𝓡 2) c) {L : ℝ → ℝ}
    (hL : ∀ t, Circle.exp (L t) = IsAnnularBand.dualMap b (c (Circle.exp (2 * π * t)))) {s t : ℝ}
    (h : k (Circle.exp (2 * π * s)) = c (Circle.exp (2 * π * t))) (hLd : DifferentiableAt ℝ L t) :
    Manifold.intersectionSign Surface.circleOrientation Surface.circleOrientation o k c
      (Circle.exp (2 * π * s)) (Circle.exp (2 * π * t)) = SignType.sign (deriv L t) := by
  obtain ⟨A, hA, hAor⟩ := hor (s, 0)
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let A' : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have hA' : ∀ v, A' v = (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b (s, 0) v : EuclideanSpace ℝ (Fin 2)) := hA
  let e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := (Basis.finTwoProd ℝ).map A'
  have he : (e.reindex (finCongr h2.symm)).orientation = o.toFun (k (Circle.exp (2 * π * s))) := by
    rw [hk s, ← hAor]
    refine ((Manifold.reindex_map_orientation_eq_iff (show finrank ℝ (ℝ × ℝ) = 2 by simp) h2 _
      (Basis.finTwoProd ℝ) e A').2 ?_).symm
    rw [show (fun i => A' (Basis.finTwoProd ℝ i)) = e from funext fun i => rfl, e.det_self]
    exact one_pos
  have hbd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b := hb.contMDiff.mdifferentiable (by simp)
  have hk0 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => k (Circle.exp (2 * π * t))) s (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = e 0 := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((t, 0) : ℝ × ℝ)) s
        (ContinuousLinearMap.inl ℝ ℝ ℝ) := (hasFDerivAt_prodMk_left s (0 : ℝ)).hasMFDerivAt
    have h3 := (hbd (s, 0)).hasMFDerivAt.comp s h1
    rw [show (fun t => k (Circle.exp (2 * π * t))) = b ∘ fun t => (t, 0) from funext hk]
    refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) h3.mfderiv).trans ?_
    refine Eq.trans ?_ ((hA' (1, 0)).symm.trans ?_)
    · rfl
    · simp [e]
  set v : EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => c (Circle.exp (2 * π * t))) t (1 : ℝ) with hv
  have hdet : e.det ![e 0, v] = e.repr v 1 := by
    rw [e.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply]
  have hLv : deriv L t = 4 * π * e.repr v 1 := by
    have h' : c (Circle.exp (2 * π * t)) = b (s, 0) := h.symm.trans (hk s)
    let H : M → ℂ := fun x => IsAnnularBand.dualMap b x
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) H (b (s, 0))
    have hD : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) H (b (s, 0)) D := (hd _).hasMFDerivAt
    -- the differential of the dual map in the coordinates of the band
    have hDA : ∀ w : ℝ × ℝ, D (A' w) =
        w.2 • ((Band.phase 0 : ℂ) * ((4 * π : ℝ) * Complex.I)) := fun w => by
      have h1 := hD.comp (s, 0) (hbd (s, 0)).hasMFDerivAt
      have h3 : HasFDerivAt (fun q : ℝ × ℝ => (Band.phase q.2 : ℂ))
          ((ContinuousLinearMap.toSpanSingleton ℝ
            ((Band.phase 0 : ℂ) * ((4 * π : ℝ) * Complex.I))).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
          ((s, 0) : ℝ × ℝ) :=
        Band.hasDerivAt_phase_zero.hasFDerivAt.comp (f := (Prod.snd : ℝ × ℝ → ℝ)) ((s, 0) : ℝ × ℝ)
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((s, 0) : ℝ × ℝ)))
      have hfun : H ∘ b = fun q : ℝ × ℝ => (Band.phase q.2 : ℂ) :=
        funext fun q => congrArg (fun z : Circle => (z : ℂ)) (hb.dualMap_apply q)
      rw [hfun] at h1
      have h4 := congrArg (fun T : ℝ × ℝ →L[ℝ] ℂ => T w) (hasMFDerivAt_unique h1 h3.hasMFDerivAt)
      exact (congrArg D (hA' w)).trans h4
    -- the derivative of the dual map along the curve
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun t => c (Circle.exp (2 * π * t))) t :=
      (hc _).comp t ((Manifold.mdifferentiableAt_circleExp _).comp t
        (f := fun t : ℝ => 2 * π * t)
        ((differentiableAt_id.const_mul (2 * π)).mdifferentiableAt))
    have hcomp : HasDerivAt (fun t => H (c (Circle.exp (2 * π * t)))) (D v) t := by
      have hD' : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) H (c (Circle.exp (2 * π * t))) D := by
        rw [h']
        exact hD
      have h5 : HasFDerivAt (fun t => H (c (Circle.exp (2 * π * t))))
          (D.comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => c (Circle.exp (2 * π * t))) t :
            ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) t :=
        hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp (g := H)
          (f := fun t => c (Circle.exp (2 * π * t))) t hD' hcd.hasMFDerivAt)
      exact h5.hasDerivAt
    have hLH : (fun t => H (c (Circle.exp (2 * π * t)))) = fun t => Complex.exp (L t * Complex.I) :=
      funext fun t => by rw [← Circle.coe_exp, hL]
    have hexp : HasDerivAt (fun t => H (c (Circle.exp (2 * π * t))))
        (Complex.exp (L t * Complex.I) * (deriv L t * Complex.I)) t := by
      rw [hLH]
      exact ((hLd.hasDerivAt.ofReal_comp).mul_const Complex.I).cexp
    have hphase : Complex.exp (L t * Complex.I) = Band.phase 0 := by
      rw [← congrFun hLH t, h']
      exact congrArg (fun z : Circle => (z : ℂ)) (hb.dualMap_apply (s, 0))
    have hrepr : e.repr v 1 = (A'.symm v).2 := by simp [e]
    have hfin := hcomp.unique hexp
    rw [← A'.apply_symm_apply v, hDA, hphase, ← hrepr] at hfin
    have h6 : (Band.phase 0 : ℂ) * (((deriv L t : ℝ) : ℂ) * Complex.I) =
        (Band.phase 0 : ℂ) * (((4 * π * e.repr v 1 : ℝ) : ℂ) * Complex.I) := by
      rw [← hfin, Complex.real_smul]
      push_cast
      ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero
      (mul_left_cancel₀ (Circle.coe_ne_zero _) h6))
  refine (intersectionSign_eq_sign_velocity o hkd hc h e he).trans ?_
  refine congrArg _ ((congrArg (fun u => SignType.sign (e.det ![u, v])) hk0).trans ?_)
  show SignType.sign (e.det ![e 0, v]) = _
  rw [hdet, hLv, sign_mul, sign_pos (show 0 < 4 * π by positivity), one_mul]

/-- **Turns are intersections.**  In an oriented surface the number of turns of the dual map of a
band along a smooth loop transverse to the core is the intersection number of the core with the
loop, if the band preserves the orientation. -/
theorem bandDegree_eq_intersectionNumber [IsManifold (𝓡 2) ∞ M] [T2Space M]
    (o : Manifold.Orientation (𝓡 2) M) {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b)
    (hor : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      ((Basis.finTwoProd ℝ).reindex (finCongr (by simp))).orientation).Preserves o b)
    {k c : Circle → M} (hk : ∀ t, k (Circle.exp (2 * π * t)) = b (t, 0))
    (hc : ContMDiff (𝓡 1) (𝓡 2) ∞ c) (h : Manifold.Transverse (𝓡 1) (𝓡 1) (𝓡 2) k c)
    {x : M} (p : Path x x) (hp : ∀ s, p s = c (Circle.exp (2 * π * s))) :
    bandDegree hb x (FundamentalGroup.fromPath (.mk p)) =
      Manifold.intersectionNumber Surface.circleOrientation Surface.circleOrientation o k c := by
  have h0 : (0 : ℝ) < 2 * π := by positivity
  have hexp : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = z := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t / (2 * π), by rw [mul_div_cancel₀ _ h0.ne']⟩
  have hkc : ContMDiff (𝓡 1) (𝓡 2) ∞ k := fun z => by
    obtain ⟨t, rfl⟩ := hexp z
    refine (Manifold.isLocalDiffeomorph_circleExp_mul h0.ne' t).contMDiffAt_comp_iff_o.1 ?_
    rw [show k ∘ (fun t : ℝ => Circle.exp (2 * π * t)) = b ∘ fun t => (t, 0) from funext hk]
    exact (hb.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff).contMDiffAt
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1)) + finrank ℝ (EuclideanSpace ℝ (Fin 1)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by rw [h1, h2]
  have hfin : {q : Circle × Circle | k q.1 = c q.2}.Finite :=
    h.finite_setOf_eq (hkc.of_le (by simp)) (hc.of_le (by simp)) hdim
  -- a smooth lift of the dual map along the curve
  have hH : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (IsAnnularBand.dualMap b x : ℂ) :=
    hb.contMDiff_dualMap
  have hHt : ContDiff ℝ ∞ fun t : ℝ => (IsAnnularBand.dualMap b (c (Circle.exp (2 * π * t))) : ℂ) :=
    (hH.comp (hc.comp (contMDiff_circleExp.comp
      (contDiff_const.mul contDiff_id).contMDiff))).contDiff
  obtain ⟨L, hLc, hL⟩ : ∃ L : ℝ → ℝ, Continuous L ∧
      ∀ t, Circle.exp (L t) = IsAnnularBand.dualMap b (c (Circle.exp (2 * π * t))) := by
    let f : C(ℝ, Circle) := ⟨fun t => IsAnnularBand.dualMap b (c (Circle.exp (2 * π * t))),
      continuous_induced_rng.2 hHt.continuous⟩
    obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f 0)
    obtain ⟨F, ⟨-, hF⟩, -⟩ :=
      Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (0 : ℝ) e₀ he₀
    exact ⟨F, F.continuous, fun t => congrFun hF t⟩
  have hLs : ContDiff ℝ ∞ L :=
    Skein.contDiff_of_contDiff_coe_circleExp_comp hLc (by simpa only [hL] using hHt)
  obtain ⟨d, hd⟩ : ∃ d : ℤ, L 1 = L 0 + d * (2 * π) :=
    Circle.exp_eq_exp.1 (by rw [hL, hL]; simp)
  have hdeg : bandDegree hb x (FundamentalGroup.fromPath (.mk p)) = d := by
    refine congrArg Multiplicative.toAdd (circleDegreeHom_of_lift _
      ⟨fun s : unitInterval => L s, by fun_prop⟩ (fun s => ?_) ?_)
    · rw [hp]
      exact hL s
    · show L (1 : unitInterval) - L (0 : unitInterval) = _
      simp [hd]
      ring
  -- the times at which the curve is on the core
  have hcore : ∀ t (m : ℤ), (L t - π) / (2 * π) = m ↔ L t = π + m * (2 * π) := fun t m => by
    rw [div_eq_iff h0.ne']
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hcore' : ∀ t, (∃ m : ℤ, (L t - π) / (2 * π) = m) ↔
      ∃ s, b (s, 0) = c (Circle.exp (2 * π * t)) := fun t => by
    rw [← hb.dualMap_eq_exp_pi_iff, ← hL, Circle.exp_eq_exp]
    exact exists_congr (hcore t)
  choose r hr using hexp
  have hperiod : ∀ (t : ℝ) (n : ℤ), Circle.exp (2 * π * (t + n)) = Circle.exp (2 * π * t) :=
    fun t n => Circle.exp_eq_exp.2 ⟨n, by ring⟩
  rw [hdeg, Manifold.intersectionNumber_eq_sum _ _ o k c hfin.toFinset fun q hq =>
    Manifold.intersectionSign_of_ne fun he => hq (hfin.mem_toFinset.2 he)]
  refine eq_sum_sign hfin.toFinset (fun q => r q.2) _ (φ := fun t => (L t - π) / (2 * π))
    (by fun_prop) ?_ (fun q hq => ?_) (fun t m ht => ?_) (fun q hq q' hq' n hn => ?_)
    fun q hq n => ?_
  · show (L 1 - π) / (2 * π) = (L 0 - π) / (2 * π) + d
    rw [hd]
    field_simp
    ring
  · exact h.intersectionSign_eq_one_or _ _ o hdim (hfin.mem_toFinset.1 hq)
  · obtain ⟨s, hs⟩ := (hcore' t).1 ⟨m, ht⟩
    have hst : k (Circle.exp (2 * π * s)) = c (Circle.exp (2 * π * t)) := (hk s).trans hs
    refine ⟨(Circle.exp (2 * π * s), Circle.exp (2 * π * t)), hfin.mem_toFinset.2 hst, ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hr (Circle.exp (2 * π * t)))
      refine ⟨-n, mul_left_cancel₀ h0.ne' ?_⟩
      push_cast
      linarith
    · have hsign := intersectionSign_core_eq_sign_deriv o hb (hH.mdifferentiable (by simp)) hor hk
        (hkc.mdifferentiable (by simp)) (hc.mdifferentiable (by simp)) hL hst
        (hLs.differentiable (by simp) t)
      have hne : deriv L t ≠ 0 := fun h0 => by
        rw [h0, sign_zero] at hsign
        rcases h.intersectionSign_eq_one_or Surface.circleOrientation Surface.circleOrientation o
          hdim hst with h' | h' <;> rw [h'] at hsign <;> simp at hsign
      filter_upwards [eventually_sign_sub_eq hne] with t' ht'
      rw [hsign, ← ht', ← sub_div, sub_sub_sub_cancel_right, div_eq_mul_inv, sign_mul,
        sign_pos (inv_pos.2 h0), mul_one]
  · have h3 : q.2 = q'.2 := by rw [← hr q.2, hn, hperiod, hr]
    obtain ⟨-, m, hm⟩ := hb.injective_mod (r q.1, 0) (r q'.1, 0) (by
      rw [← hk, ← hk, hr, hr, hfin.mem_toFinset.1 hq, hfin.mem_toFinset.1 hq', h3])
    exact Prod.ext (by rw [← hr q.1, ← hr q'.1, show r q'.1 = r q.1 + m from hm, hperiod]) h3
  · refine (hcore' _).2 ⟨r q.1, ?_⟩
    rw [← hk, hr, hperiod, hr]
    exact hfin.mem_toFinset.1 hq

/-- If the band reverses the orientation, the number of turns is the opposite of the intersection
number. -/
theorem bandDegree_eq_neg_intersectionNumber [IsManifold (𝓡 2) ∞ M] [T2Space M]
    (o : Manifold.Orientation (𝓡 2) M) {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b)
    (hor : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      ((Basis.finTwoProd ℝ).reindex (finCongr (by simp))).orientation).Reverses o b)
    {k c : Circle → M} (hk : ∀ t, k (Circle.exp (2 * π * t)) = b (t, 0))
    (hc : ContMDiff (𝓡 1) (𝓡 2) ∞ c) (h : Manifold.Transverse (𝓡 1) (𝓡 1) (𝓡 2) k c)
    {x : M} (p : Path x x) (hp : ∀ s, p s = c (Circle.exp (2 * π * s))) :
    bandDegree hb x (FundamentalGroup.fromPath (.mk p)) =
      -Manifold.intersectionNumber Surface.circleOrientation Surface.circleOrientation o k c := by
  rw [← Manifold.intersectionNumber_neg_target]
  exact bandDegree_eq_intersectionNumber (-o) hb hor hk hc h p hp

end Published2.Links.BandDegree
