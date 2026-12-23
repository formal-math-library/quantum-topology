/-
The linear part, across a fixed circle, of a map of finite order, and a frame in which it is one
rotation.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.PeriodicMap.RotationChart
import Canon.Lemmas.Analysis.ThinTube
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Separation.Connected

/-!
# A frame along a fixed circle in which a map of finite order rotates

Let `g` be a smooth orientation-preserving map of exact order `p` of a 3-manifold whose fixed
set is a knot `K`, and let `T` be a tube of `K`.  Read in the disc coordinate of `T`, the
differentials of the powers of `g` at the points of `K` are the powers of one linear map of the
plane at each point, conjugate to a rotation by `2π k / p`.  The angle is the same along the knot
up to sign, so a linear form with values in `ℂ`, smooth along the knot, turns all of them into
the multiplication by one primitive root of unity.

## Main results

* `Knot.Tube.descend`: a periodic function on `ℝ × ℂ` as a function on the tube.
* `Knot.Tube.exists_rotation_frame`: the root of unity and the frame.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1} {Y : Type*}

/-- The function on a tube given by a periodic function of its two coordinates; its values off
the tube are arbitrary. -/
def descend (T : Tube K) (φ : ℝ × ℂ → Y) (x : M) : Y := φ (invFun (T 0) x)

/-- On the tube the descended function is the given one. -/
theorem descend_apply (T : Tube K) {φ : ℝ × ℂ → Y}
    (hφ : ∀ t w, φ (t + 2 * Real.pi, w) = φ (t, w)) (p : ℝ × ℂ) :
    T.descend φ (T 0 p) = φ p := by
  obtain ⟨s, w⟩ := p
  have h := invFun_eq (f := T 0) (b := T 0 (s, w)) ⟨(s, w), rfl⟩
  set q := invFun (T 0) (T 0 (s, w)) with hq
  obtain ⟨-, hw, k, hk⟩ := T.injective (s := q.1) (w := q.2) h
  show φ q = _
  rw [show q = (q.1, q.2) from rfl, hw, show q.1 = s + k * (2 * Real.pi) by linarith,
    ThinTube.apply_add_int_mul hφ]

/-- The descended function is smooth on the tube where the given one is. -/
theorem contMDiffAt_descend [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : Tube K)
    {φ : ℝ × ℂ → Y} (hφ : ∀ t w, φ (t + 2 * Real.pi, w) = φ (t, w)) {p : ℝ × ℂ}
    (hd : ContDiffAt ℝ ∞ φ p) : ContMDiffAt (𝓡 3) 𝓘(ℝ, Y) ∞ (T.descend φ) (T 0 p) :=
  Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (T.contMDiff_self 0 p)
    (T.mfderiv_self_bijective 0 p) hd.contMDiffAt
    (Eventually.of_forall (T.descend_apply hφ))

/-- The points of the core are the points of the knot. -/
theorem mem_carrier_iff_snd_eq_zero (T : Tube K) (q : ℝ × ℂ) :
    T 0 q ∈ K.carrier ↔ q.2 = 0 := by
  constructor
  · intro h
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    rw [← T.core, Subsingleton.elim i 0] at hs
    exact (T.injective (s := s) (w := 0) (t := q.1) (w' := q.2) hs).2.1.symm
  · intro h
    refine mem_iUnion.2 ⟨0, q.1, ?_⟩
    rw [← T.core, ← h]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [PreconnectedSpace M] {g : M → M} {p : ℕ}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [PreconnectedSpace M] in
/-- The iterates of a smooth map are smooth. -/
theorem contMDiff_iterate (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (j : ℕ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ g^[j] := by
  induction j with
  | zero => exact contMDiff_id
  | succ j ih => rw [iterate_succ']; exact hg.comp ih

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [PreconnectedSpace M] in
/-- The disc coordinate of a tube, read along an iterate of a map that fixes the knot, is smooth
near the core. -/
theorem contDiffAt_disc_iterate (T : Tube K) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
    (hfix : ∀ x ∈ K.carrier, g x = x) (j : ℕ) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun q => T.descend Prod.snd (g^[j] (T 0 q))) (t, 0) := by
  rw [← contMDiffAt_iff_contDiffAt]
  have hx : g^[j] (T 0 (t, 0)) = T 0 (t, 0) :=
    iterate_fixed (hfix _ ((T.mem_carrier_iff_snd_eq_zero _).2 rfl)) j
  have h : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (T.descend Prod.snd) (g^[j] (T 0 (t, 0))) := by
    rw [hx]
    exact T.contMDiffAt_descend (fun _ _ => rfl) contDiff_snd.contDiffAt
  exact h.comp (t, (0 : ℂ)) (f := fun q => g^[j] (T 0 q))
    ((contMDiff_iterate hg j).comp (T.contMDiff_self 0) (t, 0))

/-- At each point of the knot the differentials, across the knot, of the iterates of the map are
the powers of a rotation in suitable linear coordinates. -/
theorem exists_semiconj_rotation (T : Tube K) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (hp : 1 < p)
    (hper : g^[p] = id) (hmin : ∀ j, 0 < j → j < p → g^[j] ≠ id)
    (hdet : ∀ y, g y = y → ∀ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, A v = mfderiv (𝓡 3) (𝓡 3) g y v) → 0 < LinearMap.det A.toLinearMap)
    (hfix : fixedPoints g = K.carrier) (t : ℝ) :
    ∃ (S : ℂ →ₗ[ℝ] ℂ) (ζ : ℂ), Bijective S ∧ IsPrimitiveRoot ζ p ∧ ∀ j a v,
      S (fderiv ℝ (fun q => T.descend Prod.snd (g^[j] (T 0 q))) (t, 0) (a, v)) = ζ ^ j * S v := by
  set x := T 0 (t, 0) with hx
  have hxK : x ∈ K.carrier := (T.mem_carrier_iff_snd_eq_zero _).2 rfl
  have hgx : g x = x := hfix.ge hxK
  obtain ⟨Φ, k, hk0, hkp, hxΦ, hΦx, hΦs, hΦi, hmaps, hrot, haxis⟩ :=
    Manifold.PeriodicMap.exists_rotation_chart hg (Nat.ne_zero_of_lt hp) hper (hmin 1 one_pos hp)
      hdet hgx
  set ζ := Complex.exp (2 * Real.pi * Complex.I * (k / p)) with hζ
  -- the iterate in the chart
  have hj : ∀ j, ∀ y ∈ Φ.source, g^[j] y ∈ Φ.source ∧
      Φ (g^[j] y) = ((Φ y).1, ζ ^ j * (Φ y).2) := by
    intro j y hy
    induction j with
    | zero => exact ⟨hy, by simp⟩
    | succ j ih =>
      rw [iterate_succ_apply']
      refine ⟨hmaps ih.1, ?_⟩
      rw [hrot _ ih.1, ih.2, ← mul_assoc, ← pow_succ']
  have hζp : IsPrimitiveRoot ζ p := by
    refine IsPrimitiveRoot.mk_of_lt ζ (by omega) ?_ fun j hj0 hjp h1 => hmin j hj0 hjp ?_
    · rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      have : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hp)
      exact ⟨k, by push_cast; field_simp⟩
    · -- an iterate that does not turn the chart is the identity near the point
      refine Manifold.PeriodicMap.eq_id_of_mfderiv_eq_id (contMDiff_iterate hg j)
        (Nat.ne_zero_of_lt hp) (by rw [← iterate_mul, mul_comm, iterate_mul, hper, iterate_id])
        (iterate_fixed hgx j) fun v => ?_
      have h2 : g^[j] =ᶠ[𝓝 x] id := by
        filter_upwards [Φ.open_source.mem_nhds hxΦ] with y hy
        refine Φ.injOn (hj j y hy).1 hy ?_
        rw [(hj j y hy).2, h1, one_mul, id]
      rw [h2.mfderiv_eq, mfderiv_id]
      rfl
  -- the tube read in the rotation chart
  set F : ℝ × ℂ → ℝ × ℂ := fun q => Φ (T 0 q) with hF
  have hTev : ∀ᶠ q in 𝓝 (t, (0 : ℂ)), T 0 q ∈ Φ.source :=
    (T.continuous 0).continuousAt.eventually_mem (Φ.open_source.mem_nhds hxΦ)
  have hFd : ContDiffAt ℝ ∞ F (t, 0) := contMDiffAt_iff_contDiffAt.1
    ((hΦs.contMDiffAt (Φ.open_source.mem_nhds hxΦ)).comp _ (T.contMDiff_self 0 (t, 0)))
  have hF0 : F (t, 0) = 0 := hΦx
  set e := fderiv ℝ F (t, 0) with he
  have hei : Injective e := by
    have h1 : T 0 =ᶠ[𝓝 (t, (0 : ℂ))] Φ.symm ∘ F := by
      filter_upwards [hTev] with q hq using (Φ.left_inv hq).symm
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ.symm (F (t, 0)) :=
      (hΦi.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hxΦ))).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) F (t, 0) :=
      (hFd.differentiableAt (by simp)).mdifferentiableAt
    intro u v huv
    apply T.mfderiv_self_injective 0 (t, 0)
    rw [h1.mfderiv_eq]
    refine (mfderiv_comp_apply _ h2 h3 u).trans (.trans ?_ (mfderiv_comp_apply _ h2 h3 v).symm)
    rw [mfderiv_eq_fderiv]
    exact congrArg _ huv
  -- the disc coordinate read in the rotation chart
  set W : ℝ × ℂ → ℂ := fun u => T.descend Prod.snd (Φ.symm u) with hW
  have hWd : DifferentiableAt ℝ W 0 := by
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ.symm (0 : ℝ × ℂ) :=
      hΦi.contMDiffAt (Φ.open_target.mem_nhds (hΦx ▸ Φ.map_source hxΦ))
    have h3 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (T.descend Prod.snd) (Φ.symm 0) := by
      rw [← hΦx, Φ.left_inv hxΦ]
      exact T.contMDiffAt_descend (fun _ _ => rfl) contDiff_snd.contDiffAt
    exact (contMDiffAt_iff_contDiffAt.1 (h3.comp (0 : ℝ × ℂ) h2)).differentiableAt (by simp)
  have hWe : ∀ u, fderiv ℝ W 0 (e u) = u.2 := by
    intro u
    have h1 : (fun q => W (F q)) =ᶠ[𝓝 (t, (0 : ℂ))] Prod.snd := by
      filter_upwards [hTev] with q hq
      show T.descend Prod.snd (Φ.symm (Φ (T 0 q))) = q.2
      rw [Φ.left_inv hq, T.descend_apply (fun _ _ => rfl)]
    have h2 : HasFDerivAt (fun q => W (F q)) ((fderiv ℝ W 0).comp e) (t, 0) := by
      refine HasFDerivAt.comp (g := W) (f := F) _ ?_ (hFd.differentiableAt (by simp)).hasFDerivAt
      rw [hF0]; exact hWd.hasFDerivAt
    have h3 := h2.fderiv
    rw [h1.fderiv_eq, fderiv_snd] at h3
    exact (ContinuousLinearMap.ext_iff.1 h3.symm) u
  -- the direction of the knot goes to the axis
  have hax : (e (1, 0)).2 = 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (s, (0 : ℂ))) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
    have h2 : HasDerivAt (fun s : ℝ => (F (s, 0)).2) (e (1, 0)).2 t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt).comp_hasDerivAt (f := fun s : ℝ => F (s, 0)) t
        ((hFd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          (f := fun s : ℝ => (s, (0 : ℂ))) t h1)
    have h3 : (fun s : ℝ => (F (s, 0)).2) =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hTev]
        with s hs
      exact (haxis _ hs).1 (hfix.ge ((T.mem_carrier_iff_snd_eq_zero _).2 rfl))
    exact h2.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h3)
  have ha : (e (1, 0)).1 ≠ 0 := fun h => by
    have := hei (a₁ := (1, 0)) (a₂ := 0) (by rw [map_zero]; exact Prod.ext h hax)
    simp at this
  have hea : ∀ a : ℝ, e (a, 0) = (a * (e (1, 0)).1, 0) := fun a => by
    rw [show ((a, 0) : ℝ × ℂ) = a • ((1, 0) : ℝ × ℂ) by simp, map_smul]
    exact Prod.ext rfl (by simp [hax])
  let S : ℂ →ₗ[ℝ] ℂ := (LinearMap.snd ℝ ℝ ℂ).comp (e.toLinearMap.comp (LinearMap.inr ℝ ℝ ℂ))
  have hSi : Injective S := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have := hei (a₁ := (0, v)) (a₂ := ((e (0, v)).1 / (e (1, 0)).1, 0)) (by
      rw [hea, div_mul_cancel₀ _ ha]
      exact Prod.ext rfl hv)
    exact congrArg Prod.snd this
  have hSb : Bijective S := ⟨hSi, LinearMap.injective_iff_surjective.1 hSi⟩
  have hes : ∀ a v, (e (a, v)).2 = S v := fun a v => by
    rw [show ((a, v) : ℝ × ℂ) = (a, 0) + (0, v) by simp, map_add, hea]
    simp [S]
  refine ⟨S, ζ, hSb, hζp, fun j a v => ?_⟩
  let ρ : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((ContinuousLinearMap.mul ℝ ℂ (ζ ^ j)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hρ : ∀ u, ρ u = (u.1, ζ ^ j * u.2) := fun u => rfl
  have h1 : (fun q => T.descend Prod.snd (g^[j] (T 0 q))) =ᶠ[𝓝 (t, (0 : ℂ))]
      fun q => W (ρ (F q)) := by
    filter_upwards [hTev] with q hq
    show T.descend Prod.snd _ = T.descend Prod.snd (Φ.symm (ρ (Φ (T 0 q))))
    rw [hρ, ← (hj j _ hq).2, Φ.left_inv (hj j _ hq).1]
  have h2 : HasFDerivAt (fun q => W (ρ (F q))) ((fderiv ℝ W 0).comp (ρ.comp e)) (t, 0) := by
    refine HasFDerivAt.comp (g := W) (f := fun q => ρ (F q)) _ ?_
      (ρ.hasFDerivAt.comp _ (hFd.differentiableAt (by simp)).hasFDerivAt)
    show HasFDerivAt W _ (ρ (F (t, 0)))
    rw [hF0, map_zero]
    exact hWd.hasFDerivAt
  rw [h1.fderiv_eq, h2.fderiv]
  obtain ⟨v', hv'⟩ := hSb.2 (ζ ^ j * S v)
  have h4 : ρ (e (a, v)) = e (((e (a, v)).1 - (e (0, v')).1) / (e (1, 0)).1, v') := by
    rw [hρ, hes]
    refine Prod.ext ?_ (by rw [hes, hv'])
    rw [show ((((e (a, v)).1 - (e (0, v')).1) / (e (1, 0)).1, v') : ℝ × ℂ) =
      (((e (a, v)).1 - (e (0, v')).1) / (e (1, 0)).1, 0) + (0, v') by simp, map_add, hea,
      Prod.fst_add, div_mul_cancel₀ _ ha, sub_add_cancel]
  show S (fderiv ℝ W 0 (ρ (e (a, v)))) = _
  rw [h4, hWe, hv']

/-- A non-real number of modulus one is not a real eigenvalue, so the plane coordinate read
against it is a linear isomorphism that turns the map into the multiplication by it. -/
theorem injective_of_semiconj {R : ℂ →ₗ[ℝ] ℂ} {S : ℂ →ₗ[ℝ] ℂ} {ζ : ℂ} (hS : Injective S)
    (hRS : ∀ v, S (R v) = ζ * S v) (hζ : ‖ζ‖ = 1) (him : ζ.im ≠ 0) :
    Injective (fun v => ((R v).re : ℂ) - conj ζ * (v.re : ℂ)) ∧
      ∀ v, (((R (R v)).re : ℂ) - conj ζ * ((R v).re : ℂ)) =
        ζ * (((R v).re : ℂ) - conj ζ * (v.re : ℂ)) := by
  have h1 : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; simp
  have hsq : ∀ v, R (R v) = (2 * ζ.re) • R v - v := fun v => hS (by
    rw [map_sub, map_smul, hRS, hRS, Complex.real_smul]
    have : ((2 * ζ.re : ℝ) : ℂ) = ζ + conj ζ := by
      rw [Complex.add_conj]
    rw [this]
    linear_combination -(S v) * h1)
  refine ⟨?_, fun v => ?_⟩
  · intro a b hab
    have hlin : ((R (a - b)).re : ℂ) - conj ζ * ((a - b).re : ℂ) = 0 := by
      simp only [map_sub, Complex.sub_re, Complex.ofReal_sub]
      linear_combination hab
    set v := a - b with hv
    have hvre : v.re = 0 := by
      have h := congrArg Complex.im hlin
      simp at h
      exact h.resolve_left him
    have hRre : (R v).re = 0 := by
      have h := congrArg Complex.re hlin
      simpa [hvre] using h
    rw [← sub_eq_zero, ← hv]
    by_contra hv0
    have hvim : v.im ≠ 0 := fun h => hv0 (Complex.ext hvre h)
    have heig : R v = ((R v).im / v.im) • v := Complex.ext (by simp [hRre, hvre])
      (by simp [div_mul_cancel₀ _ hvim])
    have h2 := hRS v
    rw [heig, map_smul, Complex.real_smul] at h2
    have h3 : S v ≠ 0 := fun h => hv0 (hS (by rw [h, map_zero]))
    have h4 := mul_right_cancel₀ h3 h2
    exact him (by rw [← h4, Complex.ofReal_im])
  · have h2 : ((2 * ζ.re : ℝ) : ℂ) = ζ + conj ζ := by
      rw [Complex.add_conj]
    rw [hsq]
    simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
    have h2' : (2 : ℂ) * (ζ.re : ℂ) = ζ + conj ζ := by exact_mod_cast h2
    push_cast
    linear_combination ((R v).re : ℂ) * h2' + ((v.re : ℝ) : ℂ) * h1

/-- **A rotation frame along the fixed knot.**  A complex-valued linear form on the discs of a
tube, periodic and smooth along the knot, in which the differential of the map across the knot is
the multiplication by one primitive root of unity. -/
theorem exists_rotation_frame (T : Tube K) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (hp : 1 < p)
    (hper : g^[p] = id) (hmin : ∀ j, 0 < j → j < p → g^[j] ≠ id)
    (hdet : ∀ y, g y = y → ∀ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, A v = mfderiv (𝓡 3) (𝓡 3) g y v) → 0 < LinearMap.det A.toLinearMap)
    (hfix : fixedPoints g = K.carrier) :
    ∃ (ζ : ℂ) (Λ : ℝ × ℂ → ℂ), IsPrimitiveRoot ζ p ∧
      (∀ t w, Λ (t + 2 * Real.pi, w) = Λ (t, w)) ∧ ContDiff ℝ ∞ Λ ∧
      (∀ t, Λ (t, 0) = 0) ∧ ∀ t, ∃ L : ℂ →L[ℝ] ℂ, Injective L ∧ (∀ v, Λ (t, v) = L v) ∧
        ∀ j a v, L (fderiv ℝ (fun q => T.descend Prod.snd (g^[j] (T 0 q))) (t, 0) (a, v)) =
          ζ ^ j * L v := by
  choose S ζ hS hζ hSj using T.exists_semiconj_rotation hg hp hper hmin hdet hfix
  set f : ℝ × ℂ → ℂ := fun q => T.descend Prod.snd (g^[1] (T 0 q)) with hf
  set D : ℕ → ℝ → ℂ →L[ℝ] ℂ := fun j t =>
    (fderiv ℝ (fun q => T.descend Prod.snd (g^[j] (T 0 q))) (t, 0)).comp
      (ContinuousLinearMap.inr ℝ ℝ ℂ) with hD
  have hD1 : ∀ t v, S t (D 1 t v) = ζ t * S t v := fun t v => by
    simpa [hD] using hSj t 1 0 v
  have hDj : ∀ j t a v,
      fderiv ℝ (fun q => T.descend Prod.snd (g^[j] (T 0 q))) (t, 0) (a, v) =
        (D 1 t)^[j] v := by
    intro j t a v
    apply (hS t).1
    rw [hSj]
    clear a
    induction j with
    | zero => simp
    | succ j ih => rw [iterate_succ_apply', hD1, ← ih, pow_succ', mul_assoc]
  have hnorm : ∀ t, ‖ζ t‖ = 1 := fun t => (hζ t).norm'_eq_one (Nat.ne_zero_of_lt hp)
  have hper1 : ∀ t, D 1 (t + 2 * Real.pi) = D 1 t := fun t => by
    have h := ThinTube.fderiv_add_int_mul (Φ := f) (fun s w => by
      simp only [hf, T.periodic]) t 1 (0 : ℂ)
    simp only [Int.cast_one, one_mul] at h
    simp only [hD]
    rw [hf] at h
    rw [h]
  have hDd : ∀ q : ℝ × ℂ, ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => D 1 q.1 q.2) q := by
    intro q
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ f) (q.1, 0) :=
      (T.contDiffAt_disc_iterate hg (fun x hx => hfix.ge hx) 1 q.1).fderiv_right (by simp)
    have h2 : ContDiffAt ℝ ∞ (fun r : ℝ × ℂ => fderiv ℝ f (r.1, 0)) q :=
      h1.comp q (f := fun r : ℝ × ℂ => (r.1, (0 : ℂ)))
        (contDiffAt_fst.prodMk contDiffAt_const)
    exact h2.clm_apply (contDiffAt_const.prodMk contDiffAt_snd)
  -- the real part of the root is constant along the knot
  set τ : ℝ → ℝ := fun t =>
    ((D 1 t (D 1 t 1) + 1) * conj (D 1 t 1)).re / Complex.normSq (D 1 t 1) with hτ
  have hD10 : ∀ t, D 1 t 1 ≠ 0 := fun t h => by
    have h1 := hD1 t 1
    rw [h, map_zero] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · exact (hζ t).ne_zero (Nat.ne_zero_of_lt hp) h2
    · exact one_ne_zero ((hS t).1 (h2.trans (map_zero _).symm))
  have hτeq : ∀ t, τ t = 2 * (ζ t).re := by
    intro t
    have h1 : ζ t * conj (ζ t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
    have h2 : D 1 t (D 1 t 1) + 1 = (2 * (ζ t).re) • D 1 t 1 := (hS t).1 (by
      rw [map_add, map_smul, hD1, hD1, Complex.real_smul, ← Complex.add_conj]
      linear_combination -(S t 1) * h1)
    simp only [hτ]
    rw [h2, Complex.real_smul, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_div_assoc, div_self (by simpa using hD10 t), mul_one]
  have hτc : Continuous τ := by
    have hc : ∀ v : ℂ, Continuous fun t => D 1 t v := fun v => continuous_iff_continuousAt.2
      fun t => (hDd (t, v)).continuousAt.comp (f := fun t : ℝ => (t, v)) (by fun_prop)
    have hc2 : Continuous fun t => D 1 t (D 1 t 1) := continuous_iff_continuousAt.2
      fun t => (hDd (t, D 1 t 1)).continuousAt.comp
        (f := fun t : ℝ => (t, D 1 t 1)) (continuousAt_id.prodMk (hc 1).continuousAt)
    exact (Complex.continuous_re.comp ((hc2.add continuous_const).mul
      (Complex.continuous_conj.comp (hc 1)))).div (Complex.continuous_normSq.comp (hc 1))
        fun t => by simpa using hD10 t
  have hre : ∀ t, (ζ t).re = (ζ 0).re := by
    intro t
    by_contra hne'
    have hfin : (range τ).Finite := by
      refine ((finite_range fun i : Fin p => 2 * ((ζ 0) ^ (i : ℕ)).re)).subset ?_
      rintro _ ⟨s, rfl⟩
      have : NeZero p := ⟨(Nat.ne_zero_of_lt hp)⟩
      obtain ⟨i, hi, hi'⟩ := (hζ 0).eq_pow_of_pow_eq_one (hζ s).pow_eq_one
      exact ⟨⟨i, hi⟩, by rw [hτeq, ← hi']⟩
    refine (isPreconnected_range hτc).infinite_of_nontrivial ⟨τ t, mem_range_self t, τ 0,
      mem_range_self 0, ?_⟩ hfin
    rw [hτeq, hτeq]
    intro h
    exact hne' (by linarith)
  have hsame : ∀ t, ∃ S' : ℂ →ₗ[ℝ] ℂ, Injective S' ∧ ∀ v, S' (D 1 t v) = ζ 0 * S' v := by
    intro t
    have h1 : (ζ t).im = (ζ 0).im ∨ (ζ t).im = -(ζ 0).im := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg]
      have a1 : (ζ t).re * (ζ t).re + (ζ t).im * (ζ t).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
      have a2 : (ζ 0).re * (ζ 0).re + (ζ 0).im * (ζ 0).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
      rw [hre t] at a1
      linarith [sq (ζ t).im, sq (ζ 0).im]
    rcases h1 with h1 | h1
    · exact ⟨S t, (hS t).1, fun v => by rw [hD1, Complex.ext (hre t) h1]⟩
    · refine ⟨Complex.conjCLE.toLinearEquiv.toLinearMap.comp (S t),
        Complex.conjCLE.injective.comp (hS t).1, fun v => ?_⟩
      show conj (S t (D 1 t v)) = ζ 0 * conj (S t v)
      rw [hD1, map_mul, Complex.ext (z := conj (ζ t)) (w := ζ 0) (by simp [hre t]) (by simp [h1])]
  -- the frame
  by_cases him : (ζ 0).im = 0
  · -- the half turn
    have hm1 : ζ 0 = -1 := by
      have a2 : (ζ 0).re * (ζ 0).re + (ζ 0).im * (ζ 0).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
      rw [him, mul_zero, add_zero, mul_self_eq_one_iff] at a2
      rcases a2 with a | a
      · exact absurd (Complex.ext a him) (hζ 0 |>.ne_one hp)
      · exact Complex.ext (by simp [a]) (by simp [him])
    refine ⟨ζ 0, Prod.snd, hζ 0, fun _ _ => rfl, contDiff_snd, fun _ => rfl, fun t =>
      ⟨ContinuousLinearMap.id ℝ ℂ, fun _ _ h => h, fun _ => rfl, fun j a v => ?_⟩⟩
    show fderiv ℝ (fun q => T.descend Prod.snd (g^[j] (T 0 q))) (t, 0) (a, v) = ζ 0 ^ j * v
    rw [hDj]
    clear a
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply', ih]
      obtain ⟨S', hS', h⟩ := hsame t
      have hneg : ∀ u, D 1 t u = -u := fun u => hS' (by rw [h, hm1, map_neg, neg_one_mul])
      rw [hneg, hm1, pow_succ']
      ring
  · refine ⟨ζ 0, fun q => ((D 1 q.1 q.2).re : ℂ) - conj (ζ 0) * (q.2.re : ℂ), hζ 0,
      fun t w => by simp only [hper1], contDiff_iff_contDiffAt.2 fun q => ?_, fun t => by simp,
      fun t => ?_⟩
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        (Complex.reCLM.contDiff.contDiffAt.comp _ (hDd q))).sub
          (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
            (Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd)))
    · obtain ⟨S', hS', h⟩ := hsame t
      obtain ⟨hinj, hcomm⟩ := injective_of_semiconj (R := (D 1 t).toLinearMap) hS' h (hnorm 0) him
      refine ⟨(Complex.ofRealCLM.comp (Complex.reCLM.comp (D 1 t))) -
        (ContinuousLinearMap.mul ℝ ℂ (conj (ζ 0))).comp (Complex.ofRealCLM.comp Complex.reCLM),
        hinj, fun v => rfl, fun j a v => ?_⟩
      rw [hDj]
      clear a
      show ((D 1 t ((D 1 t)^[j] v)).re : ℂ) - conj (ζ 0) * (((D 1 t)^[j] v).re : ℂ) =
        ζ 0 ^ j * (((D 1 t v).re : ℂ) - conj (ζ 0) * (v.re : ℂ))
      induction j with
      | zero => simp
      | succ j ih =>
        rw [iterate_succ_apply']
        refine (hcomm _).trans ?_
        rw [pow_succ', mul_assoc]
        exact congrArg (ζ 0 * ·) ih

end Knot.Tube

end
