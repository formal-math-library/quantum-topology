/-
From a periodic map of the 3-sphere to one of prime period with the same fixed circle.
-/
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Knot.PeriodicFixedCircle
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Manifold.Orientation.Sphere
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Periodic maps of prime period

An orientation-preserving diffeomorphism of the 3-sphere of finite order, other than the identity,
that fixes a knot pointwise has a power of prime order whose fixed set is exactly that knot: the
fixed set of the power is one circle, and a circle inside a circle fills it.

## Main results

* `Circle.surjective_of_injective`: an injective continuous self-map of the circle is onto.
* `Knot.Link.carrier_eq_of_subset`: a knot inside a knot fills it.
* `Knot.exists_prime_period`: the power of prime order.
* `Knot.fixedPoints_iterate_eq`: its powers other than the identity fix only the knot.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

/-- An injective continuous self-map of the circle is surjective. -/
theorem Circle.surjective_of_injective {f : Circle → Circle} (hf : Continuous f)
    (hinj : Injective f) : Surjective f := by
  by_contra hs
  obtain ⟨p, hp⟩ := not_forall.1 hs
  have hslit : ∀ z : Circle, ((f z * p⁻¹ : Circle) : ℂ) * (-1) ∈ Complex.slitPlane := by
    intro z
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h => hp ⟨z, ?_⟩, mul_ne_zero (Circle.coe_ne_zero _) (by norm_num)⟩
    rw [mul_neg_one, Complex.arg_eq_pi_iff] at h
    have hn := Circle.norm_coe (f z * p⁻¹)
    have h1 : ((f z * p⁻¹ : Circle) : ℂ) = 1 := by
      have him : ((f z * p⁻¹ : Circle) : ℂ).im = 0 := by
        have := h.2; rwa [Complex.neg_im, neg_eq_zero] at this
      have hre : 0 < ((f z * p⁻¹ : Circle) : ℂ).re := by
        have := h.1; rwa [Complex.neg_re, neg_lt_zero] at this
      apply Complex.ext
      · rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero,
          Real.sqrt_mul_self hre.le] at hn
        simpa using hn
      · simpa using him
    exact mul_inv_eq_one.1 (Circle.ext h1)
  set u : ℝ → ℝ := fun s => (((f (Circle.exp s) * p⁻¹ : Circle) : ℂ) * (-1)).arg with hu
  have huc : Continuous u := continuous_iff_continuousAt.2 fun s =>
    ContinuousAt.comp (g := Complex.arg) (f := fun s : ℝ =>
      ((f (Circle.exp s) * p⁻¹ : Circle) : ℂ) * (-1))
      (Complex.continuousAt_arg (hslit _))
      (by fun_prop)
  set d : ℝ → ℝ := fun s => u (s + Real.pi) - u s with hd
  have hd1 : d (0 + Real.pi) = -d 0 := by
    have h2 : u (0 + Real.pi + Real.pi) = u 0 := by
      simp only [hu]
      rw [show (0 : ℝ) + Real.pi + Real.pi = 0 + 2 * Real.pi by ring,
        Circle.periodic_exp 0]
    simp only [hd, h2]
    ring
  obtain ⟨s, -, hs0⟩ := intermediate_value_uIcc
    (show ContinuousOn d (uIcc 0 (0 + Real.pi)) from
      ((huc.comp (by fun_prop)).sub huc).continuousOn)
    (show (0 : ℝ) ∈ uIcc (d 0) (d (0 + Real.pi)) by
      rw [hd1, mem_uIcc]
      rcases le_total 0 (d 0) with h | h
      · exact Or.inr ⟨by linarith, h⟩
      · exact Or.inl ⟨h, by linarith⟩)
  have harg : u (s + Real.pi) = u s := sub_eq_zero.1 hs0
  have hnorm : ∀ z : Circle, ‖((f z * p⁻¹ : Circle) : ℂ) * (-1)‖ = 1 := fun z => by
    rw [norm_mul, Circle.norm_coe]; simp
  have h3 : ((f (Circle.exp (s + Real.pi)) * p⁻¹ : Circle) : ℂ) * (-1) =
      ((f (Circle.exp s) * p⁻¹ : Circle) : ℂ) * (-1) :=
    Complex.ext_norm_arg (by rw [hnorm, hnorm]) harg
  have h4 : Circle.exp (s + Real.pi) = Circle.exp s := hinj (mul_right_cancel
    (Circle.ext (mul_right_cancel₀ (by norm_num) h3)))
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h4
  have hpi := Real.pi_pos
  have hm' : (2 * (m : ℝ) - 1) * Real.pi = 0 := by linarith
  have : (2 * (m : ℝ) - 1) = 0 := by
    rcases mul_eq_zero.1 hm' with h | h
    · exact h
    · exact absurd h hpi.ne'
  have : (2 * m : ℤ) = 1 := by exact_mod_cast sub_eq_zero.1 this
  omega

namespace Knot

/-- A knot contained in a knot is the whole of it. -/
theorem Link.carrier_eq_of_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {K K' : Link 𝓘(ℝ, E) M 1}
    (h : K.carrier ⊆ K'.carrier) : K.carrier = K'.carrier := by
  have hK : K.carrier = range (K.toCircle 0) := by
    rw [K.range_toCircle]; exact ciSup_unique
  have hK' : K'.carrier = range (K'.toCircle 0) := by
    rw [K'.range_toCircle]; exact ciSup_unique
  rw [hK, hK'] at h ⊢
  have he := (K.isSmoothEmbedding_toCircle 0).isEmbedding
  have he' := (K'.isSmoothEmbedding_toCircle 0).isEmbedding
  choose f hf using fun z => h (mem_range_self z)
  have hfc : Continuous f := by
    rw [he'.continuous_iff, show K'.toCircle 0 ∘ f = K.toCircle 0 from funext hf]
    exact he.continuous
  have hfi : Injective f := fun a b hab => he.injective (by rw [← hf a, ← hf b, hab])
  refine h.antisymm ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨a, rfl⟩ := Circle.surjective_of_injective hfc hfi z
  exact ⟨a, (hf a).symm⟩

/-- The differential of an orientation-preserving self-map of the 3-sphere at a fixed point has
positive determinant. -/
theorem det_pos_of_preserves_of_fixed
    {h : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    {y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hy : h y = y)
    {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ v, A v = mfderiv (𝓡 3) (𝓡 3) h y v) : 0 < LinearMap.det A.toLinearMap := by
  obtain ⟨B, hB, hmap⟩ := hor y
  have key : ∀ z, z = y → ∀ (B : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr B.finrank_eq)
        (_root_.Orientation.map _ B ((Manifold.sphereOrientation 3).toFun y)) =
          (Manifold.sphereOrientation 3).toFun z →
      0 < LinearMap.det (B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rintro z rfl B hB
    exact (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff B B.finrank_eq _).1 hB
  have := key (h y) hy B hmap
  convert this using 2
  exact LinearMap.ext fun v => (hA v).trans (hB v).symm

/-- The iterates of a smooth orientation-preserving self-map of the 3-sphere preserve the
orientation and are smooth. -/
theorem preserves_iterate
    {h : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h) (m : ℕ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ h^[m] ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h^[m] := by
  induction m with
  | zero => exact ⟨contMDiff_id, Manifold.Orientation.Preserves.id _⟩
  | succ m ih =>
    rw [iterate_succ']
    exact ⟨hs.comp ih.1, hor.comp ih.2 (hs.mdifferentiable (by simp))
      (ih.1.mdifferentiable (by simp))⟩

/-- **Reduction to prime period.**  If an orientation-preserving diffeomorphism of the 3-sphere of
finite order, other than the identity, fixes a knot pointwise, then a power of it has prime order
and fixes exactly that knot. -/
theorem exists_prime_period
    (h : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (n : ℕ) (hn : n ≠ 0) (hper : (⇑h)^[n] = id) (hne : ⇑h ≠ id)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hK : ∀ x ∈ K.carrier, h x = x) :
    ∃ (p : ℕ) (g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), p.Prime ∧ (⇑g)^[p] = id ∧ ⇑g ≠ id ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
      fixedPoints g = K.carrier := by
  classical
  have hex : ∃ m, 0 < m ∧ (⇑h)^[m] = id := ⟨n, Nat.pos_of_ne_zero hn, hper⟩
  set m := Nat.find hex with hm
  obtain ⟨hm0, hmper⟩ := Nat.find_spec hex
  have hm1 : m ≠ 1 := fun h1 => hne (by rw [← hm, h1, iterate_one] at hmper; exact hmper)
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨a, ha⟩ := hpm
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, mul_zero] at ha; omega
    · exact h0
  have ham : a < m := by
    have := hp.two_le
    nlinarith
  have hg1 : (⇑h)^[a] ≠ id := fun hid => Nat.find_min hex ham ⟨ha0, hid⟩
  have hgp : ((⇑h)^[a])^[p] = id := by
    rw [← iterate_mul, mul_comm, ← ha]; exact hmper
  obtain ⟨hgs, hgo⟩ := preserves_iterate h.contMDiff hor a
  have hinv : ∀ x, (⇑h)^[a] (((⇑h)^[a])^[p - 1] x) = x := fun x => by
    rw [← iterate_succ_apply' ((⇑h)^[a]), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hp.one_lt.le, hgp, id]
  have hinv' : ∀ x, ((⇑h)^[a])^[p - 1] ((⇑h)^[a] x) = x := fun x => by
    rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_lt.le, hgp, id]
  let g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    { toFun := (⇑h)^[a]
      invFun := ((⇑h)^[a])^[p - 1]
      left_inv := hinv'
      right_inv := hinv
      contMDiff_toFun := hgs
      contMDiff_invFun := by
        show ContMDiff (𝓡 3) (𝓡 3) ∞ (((⇑h)^[a])^[p - 1])
        rw [← iterate_mul]
        exact (preserves_iterate h.contMDiff hor _).1 }
  have hgK : ∀ x ∈ K.carrier, g x = x := fun x hx => iterate_fixed (hK x hx) a
  obtain ⟨x₀, hx₀⟩ : K.carrier.Nonempty := ⟨K 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  obtain ⟨K', hK'⟩ := exists_knot_carrier_eq_fixedPoints (h := ⇑g) g.contMDiff hp.ne_zero hgp hg1
    (fun y hy A hA => det_pos_of_preserves_of_fixed hgo hy hA) ⟨x₀, hgK x₀ hx₀⟩
  refine ⟨p, g, hp, hgp, hg1, hgo, ?_⟩
  rw [K.carrier_eq_of_subset (K' := K') (fun x hx => by rw [hK']; exact hgK x hx), hK']
  rfl

/-- The powers of a map of prime order, other than the identity, have the same fixed points. -/
theorem fixedPoints_iterate_eq {X : Type*} {g : X → X} {p : ℕ} (hp : p.Prime)
    (hper : g^[p] = id) {j : ℕ} (hj : ¬ p ∣ j) : fixedPoints g^[j] = fixedPoints g := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => hx.iterate j
  have h2 : IsPeriodicPt g p x := congr_fun hper x
  have h1 : IsPeriodicPt g j x := hx
  have h3 := h1.gcd h2
  rwa [Nat.Coprime.gcd_eq_one ((hp.coprime_iff_not_dvd.2 hj).symm)] at h3

end Knot

end
