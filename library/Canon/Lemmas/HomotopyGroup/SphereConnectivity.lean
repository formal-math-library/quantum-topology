/-
The homotopy groups `π_a (S^b)` of spheres vanish for `0 < a < b`.
-/
import Canon.Lemmas.HomotopyGroup.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Spheres are highly connected

A generalized loop `I^a → S^b` with `0 < a < b` is homotopic to the constant loop relative to the
boundary of the cube, so that `π_a (S^b)` is trivial.

The proof is the general position argument.  By the Stone–Weierstrass theorem the loop `f` is
uniformly close to the restriction of a continuously differentiable map `G : ℝ^a → ℝ^(b+1)`.  With
a cut-off that vanishes where `f` is close to its base point `N` and is `1` on the hemisphere
opposite to `N`, the loop is deformed, relative to the boundary, to a loop that agrees with the
radial projection of `G` on that hemisphere and stays away from it elsewhere.  The cone over the
range of `G` has Hausdorff dimension at most `a + 1 < b + 1`, so it misses a point `p` of the
sphere near the antipode of `N`; the deformed loop misses `p`, and the sphere without `p` contracts
onto the antipode of `p` along great circles.

## Main results

* `SphereConnectivity.exists_contDiff_approx`: continuous maps of a cube into a Euclidean space
  are uniform limits of restrictions of continuously differentiable maps.
* `SphereConnectivity.exists_mem_sphere_forall_smul_ne`: the cone over the range of a
  continuously differentiable map from a space of smaller dimension misses points of the sphere
  near any given point.
* `SphereConnectivity.homotopic_const_of_forall_ne`: a generalized loop in a unit sphere that
  misses a point is homotopic to the constant loop.
* `SphereConnectivity.homotopic_const_of_lt`,
  `EuclideanSpace.subsingleton_homotopyGroup_sphere_of_lt`: `π_a (S^b)` is trivial for
  `0 < a < b`.
-/

open Set Metric Module
open scoped unitInterval Topology Topology.Homotopy

namespace SphereConnectivity

/-- The continuous real functions on the cube `I^a` that are restrictions of continuously
differentiable functions on `ℝ^a`, as a subalgebra of the continuous functions. -/
def smoothSubalgebra (a : ℕ) : Subalgebra ℝ C(Fin a → I, ℝ) where
  carrier := {g | ∃ P : (Fin a → ℝ) → ℝ, ContDiff ℝ 1 P ∧ ∀ x : Fin a → I, g x = P fun i => x i}
  mul_mem' := by
    rintro f g ⟨P, hP, hfP⟩ ⟨Q, hQ, hgQ⟩
    exact ⟨fun v => P v * Q v, hP.mul hQ, fun x => by
      rw [ContinuousMap.mul_apply, hfP, hgQ]⟩
  add_mem' := by
    rintro f g ⟨P, hP, hfP⟩ ⟨Q, hQ, hgQ⟩
    exact ⟨fun v => P v + Q v, hP.add hQ, fun x => by
      rw [ContinuousMap.add_apply, hfP, hgQ]⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiff_const, fun _ => rfl⟩

/-- The restrictions of continuously differentiable functions separate the points of the cube. -/
theorem smoothSubalgebra_separatesPoints (a : ℕ) : (smoothSubalgebra a).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  refine ⟨fun z => (z i : ℝ), ⟨⟨fun z => (z i : ℝ), by fun_prop⟩,
    ⟨fun v => v i, contDiff_apply ℝ ℝ i, fun _ => rfl⟩, rfl⟩, ?_⟩
  exact fun h => hi (Subtype.ext h)

/-- A continuous real function on the cube `I^a` is within `ε` of the restriction of a
continuously differentiable function on `ℝ^a`. -/
theorem exists_contDiff_approx_real {a : ℕ} (f : C(Fin a → I, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : (Fin a → ℝ) → ℝ, ContDiff ℝ 1 P ∧ ∀ x : Fin a → I, |P (fun i => x i) - f x| < ε := by
  obtain ⟨⟨g, P, hP, hgP⟩, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (smoothSubalgebra a) (smoothSubalgebra_separatesPoints a) f ε hε
  refine ⟨P, hP, fun x => ?_⟩
  have h := (ContinuousMap.norm_lt_iff _ hε).1 hg x
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at h
  rw [← hgP x]
  exact h

/-- A continuous map from the cube `I^a` to a Euclidean space is within `ε` of the restriction
of a continuously differentiable map on `ℝ^a`. -/
theorem exists_contDiff_approx {a m : ℕ} (f : C(Fin a → I, EuclideanSpace ℝ (Fin m))) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ G : (Fin a → ℝ) → EuclideanSpace ℝ (Fin m), ContDiff ℝ 1 G ∧
      ∀ x : Fin a → I, ‖G (fun i => x i) - f x‖ < ε := by
  have hδ : 0 < ε / (m + 1) := by positivity
  choose P hP hPf using fun j : Fin m =>
    exists_contDiff_approx_real ⟨fun x => f x j, by fun_prop⟩ hδ
  refine ⟨fun v => WithLp.toLp 2 fun j => P j v, ?_, fun x => ?_⟩
  · rw [contDiff_euclidean]
    exact fun j => hP j
  · have hv : ∀ j, ‖((WithLp.toLp 2 fun j => P j fun i => (x i : ℝ)) - f x) j‖ < ε / (m + 1) :=
      fun j => hPf j x
    have h2 : ∑ j, ‖((WithLp.toLp 2 fun j => P j fun i => (x i : ℝ)) - f x) j‖ ^ 2 < ε ^ 2 := by
      calc ∑ j, ‖((WithLp.toLp 2 fun j => P j fun i => (x i : ℝ)) - f x) j‖ ^ 2
          ≤ ∑ _j : Fin m, (ε / (m + 1)) ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hv j).le 2
        _ = m * (ε / (m + 1)) ^ 2 := by simp
        _ < ε ^ 2 := by
          have e : (m : ℝ) * (ε / (m + 1)) ^ 2 = ε ^ 2 * (m / (m + 1) ^ 2) := by field_simp
          have h3 : (m : ℝ) / (m + 1) ^ 2 < 1 := by
            rw [div_lt_one (by positivity)]
            nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
          rw [e]
          nlinarith [sq_pos_of_pos hε]
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hε]
    exact h2

/-- **General position.** The cone over the range of a continuously differentiable map from a
space of dimension at most `dim E - 2` misses points of the unit sphere of `E` arbitrarily close
to any given point of the sphere. -/
theorem exists_mem_sphere_forall_smul_ne {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : F → E} (hG : ContDiff ℝ 1 G) (hdim : finrank ℝ F + 1 < finrank ℝ E) {x : E}
    (hx : ‖x‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : E, ‖p‖ = 1 ∧ dist p x < δ ∧ ∀ (r : ℝ) (y : F), r • G y ≠ p := by
  have hcone : ContDiff ℝ 1 fun q : ℝ × F => q.1 • G q.2 := contDiff_fst.smul (hG.comp contDiff_snd)
  have hdense : Dense (range fun q : ℝ × F => q.1 • G q.2)ᶜ :=
    hcone.dense_compl_range_of_finrank_lt_finrank (by
      rw [Module.finrank_prod, Module.finrank_self, add_comm]
      exact hdim)
  set ε : ℝ := min (δ / 2) (1 / 2) with hε
  have hεpos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  obtain ⟨z, hz, hzx⟩ := hdense.exists_mem_open isOpen_ball
    (⟨x, mem_ball_self hεpos⟩ : (ball x ε).Nonempty)
  have hzx' : ‖z - x‖ < ε := by simpa [dist_eq_norm] using hzx
  have hnorm : |‖z‖ - 1| ≤ ‖z - x‖ := by
    have := abs_norm_sub_norm_le z x
    rwa [hx] at this
  have hzpos : 0 < ‖z‖ := by
    have h1 : ε ≤ 1 / 2 := min_le_right _ _
    have := abs_le.1 hnorm
    linarith
  refine ⟨‖z‖⁻¹ • z, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzpos.ne']
  · have h2 : ‖‖z‖⁻¹ • z - z‖ = |‖z‖ - 1| := by
      have : ‖z‖⁻¹ • z - z = (‖z‖⁻¹ - 1) • z := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs]
      have h3 : ‖z‖⁻¹ - 1 = (1 - ‖z‖) / ‖z‖ := by field_simp
      rw [h3, abs_div, abs_of_pos (a := ‖z‖) hzpos, div_mul_cancel₀ _ hzpos.ne', abs_sub_comm]
    calc dist (‖z‖⁻¹ • z) x ≤ dist (‖z‖⁻¹ • z) z + dist z x := dist_triangle _ _ _
      _ = |‖z‖ - 1| + ‖z - x‖ := by rw [dist_eq_norm, dist_eq_norm, h2]
      _ ≤ ‖z - x‖ + ‖z - x‖ := by gcongr
      _ < ε + ε := by gcongr
      _ ≤ δ / 2 + δ / 2 := by gcongr <;> exact min_le_left _ _
      _ = δ := by ring
  · intro r y hy
    apply hz
    refine ⟨(‖z‖ * r, y), ?_⟩
    simp only
    rw [mul_smul, hy, smul_smul, mul_inv_cancel₀ hzpos.ne', one_smul]

section Normalize

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point of the unit sphere on the ray through a vector that is not zero. -/
noncomputable def normalize (v : E) (hv : v ≠ 0) : sphere (0 : E) 1 :=
  ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩

/-- As a vector, `normalize v` is `‖v‖⁻¹ • v`. -/
theorem coe_normalize (v : E) (hv : v ≠ 0) : (normalize v hv : E) = ‖v‖⁻¹ • v := rfl

/-- The normalisation of a vector of norm one is the vector itself. -/
theorem normalize_of_norm_eq_one (v : E) (hv : v ≠ 0) (h : ‖v‖ = 1) :
    (normalize v hv : E) = v := by
  rw [coe_normalize, h, inv_one, one_smul]

/-- The normalisation of a continuous family of vectors none of which is zero is continuous. -/
theorem continuous_normalize {α : Type*} [TopologicalSpace α] {w : α → E} (hw : Continuous w)
    (h : ∀ q, w q ≠ 0) : Continuous fun q => normalize (w q) (h q) :=
  Continuous.subtype_mk (((continuous_norm.comp hw).inv₀ fun q => norm_ne_zero_iff.2 (h q)).smul
    hw) _

/-- A generalized loop in the unit sphere that misses a point is homotopic to the constant loop:
the sphere without the point `p` contracts onto the antipode of `p` along great circles. -/
theorem homotopic_const_of_forall_ne {N : Type*} [Fintype N] [Nonempty N] {x₀ : sphere (0 : E) 1}
    (g : Ω^ N (sphere (0 : E) 1) x₀) (p : sphere (0 : E) 1) (hp : ∀ y, g y ≠ p) :
    GenLoop.Homotopic g GenLoop.const := by
  have hpn : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have hgn : ∀ y, ‖(g y : E)‖ = 1 := fun y => mem_sphere_zero_iff_norm.1 (g y).2
  have hw : ∀ q : I × (N → I),
      (1 - (q.1 : ℝ)) • (g q.2 : E) - (q.1 : ℝ) • (p : E) ≠ 0 := by
    intro q h0
    have h1 : (1 - (q.1 : ℝ)) • (g q.2 : E) = (q.1 : ℝ) • (p : E) := sub_eq_zero.1 h0
    have h2 := congrArg norm h1
    rw [norm_smul, norm_smul, hgn, hpn, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 q.1.2.2), abs_of_nonneg q.1.2.1] at h2
    have h3 : (q.1 : ℝ) = 1 / 2 := by linarith
    rw [h3] at h1
    have h4 : (g q.2 : E) = p := by
      have h5 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h5] at h1
      exact smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0) h1
    exact hp q.2 (Subtype.ext h4)
  have hcw : Continuous fun q : I × (N → I) =>
      (1 - (q.1 : ℝ)) • (g q.2 : E) - (q.1 : ℝ) • (p : E) := by
    have h1 : Continuous fun q : I × (N → I) => (g q.2 : E) :=
      continuous_subtype_val.comp (g.1.continuous.comp continuous_snd)
    have h2 : Continuous fun q : I × (N → I) => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h2).smul h1).sub (h2.smul continuous_const)
  have hnp : (-(p : E)) ≠ 0 := by
    intro h
    rw [neg_eq_zero] at h
    rw [h, norm_zero] at hpn
    exact zero_ne_one hpn
  let K : ContinuousMap.Homotopy g.1 (ContinuousMap.const _ (normalize (-(p : E)) hnp)) :=
    { toFun := fun q => normalize _ (hw q)
      continuous_toFun := continuous_normalize hcw hw
      map_zero_left := fun y => Subtype.ext (by
        have e : (1 - ((0 : I) : ℝ)) • (g y : E) - ((0 : I) : ℝ) • (p : E) = g y := by
          simp
        rw [coe_normalize]
        change ‖(1 - ((0 : I) : ℝ)) • (g y : E) - ((0 : I) : ℝ) • (p : E)‖⁻¹ •
          ((1 - ((0 : I) : ℝ)) • (g y : E) - ((0 : I) : ℝ) • (p : E)) = g y
        rw [e, hgn, inv_one, one_smul])
      map_one_left := fun y => Subtype.ext (by
        have e : (1 - ((1 : I) : ℝ)) • (g y : E) - ((1 : I) : ℝ) • (p : E) = -(p : E) := by
          simp
        change ‖(1 - ((1 : I) : ℝ)) • (g y : E) - ((1 : I) : ℝ) • (p : E)‖⁻¹ •
          ((1 - ((1 : I) : ℝ)) • (g y : E) - ((1 : I) : ℝ) • (p : E)) = ‖-(p : E)‖⁻¹ • -(p : E)
        rw [e]) }
  refine GenLoop.homotopic_const_of_homotopy g K fun s t ht t' ht' => ?_
  change normalize _ (hw (s, t)) = normalize _ (hw (s, t'))
  have e : g t = g t' := (g.2 t ht).trans (g.2 t' ht').symm
  exact Subtype.ext (by simp only [coe_normalize, e])

end Normalize

/-- **Maps of a cube into a sphere of larger dimension.** A generalized loop `I^a → S^b` with
`0 < a < b` is homotopic to the constant loop relative to the boundary of the cube.  The loop is
replaced, away from a neighbourhood of its base point `N`, by a continuously differentiable
approximation, whose cone misses a point `p` near the antipode of `N`; the deformed loop misses
`p`, and the sphere without `p` is contractible. -/
theorem homotopic_const_of_lt {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {N : sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1}
    (f : Ω^ (Fin a) (sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1) N) :
    GenLoop.Homotopic f GenLoop.const := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  -- the loop as a map into the Euclidean space
  let fE : C(Fin a → I, EuclideanSpace ℝ (Fin (b + 1))) :=
    ⟨fun x => (f x : EuclideanSpace ℝ (Fin (b + 1))), continuous_subtype_val.comp f.1.continuous⟩
  have hfn : ∀ x, ‖fE x‖ = 1 := fun x => mem_sphere_zero_iff_norm.1 (f x).2
  have hNn : ‖(N : EuclideanSpace ℝ (Fin (b + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 N.2
  obtain ⟨G, hG, hGf⟩ := exists_contDiff_approx fE (by norm_num : (0 : ℝ) < 1 / 4)
  -- the cut-off: `0` where the loop is close to `N`, `1` on the far hemisphere
  let φ : (Fin a → I) → ℝ := fun x =>
    max 0 (min 1 (1 - 2 * inner ℝ (fE x) (N : EuclideanSpace ℝ (Fin (b + 1)))))
  have hφc : Continuous φ := by
    have h1 : Continuous fun x => inner ℝ (fE x) (N : EuclideanSpace ℝ (Fin (b + 1))) :=
      fE.continuous.inner continuous_const
    exact continuous_const.max
      (continuous_const.min (continuous_const.sub (continuous_const.mul h1)))
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => le_max_left _ _
  have hφ1 : ∀ x, φ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hφN : ∀ x, f x = N → φ x = 0 := by
    intro x hx
    have h1 : inner ℝ (fE x) (N : EuclideanSpace ℝ (Fin (b + 1))) = 1 := by
      change inner ℝ (f x : EuclideanSpace ℝ (Fin (b + 1))) (N : EuclideanSpace ℝ (Fin (b + 1))) = 1
      rw [hx, real_inner_self_eq_norm_sq, hNn]
      norm_num
    change max 0 (min 1 (1 - 2 * inner ℝ (fE x) (N : EuclideanSpace ℝ (Fin (b + 1))))) = 0
    rw [h1]
    norm_num
  have hφlt : ∀ x, φ x < 1 → 0 < inner ℝ (fE x) (N : EuclideanSpace ℝ (Fin (b + 1))) := by
    intro x hx
    by_contra hc
    rw [not_lt] at hc
    have h1 : φ x = 1 := by
      change max 0 (min 1 (1 - 2 * inner ℝ (fE x) (N : EuclideanSpace ℝ (Fin (b + 1))))) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    linarith
  -- the deformation, before it is pushed back to the sphere
  let w : I × (Fin a → I) → EuclideanSpace ℝ (Fin (b + 1)) := fun q =>
    fE q.2 + ((q.1 : ℝ) * φ q.2) • (G (fun i => (q.2 i : ℝ)) - fE q.2)
  have hwc : Continuous w := by
    have h1 : Continuous fun q : I × (Fin a → I) => fE q.2 := fE.continuous.comp continuous_snd
    have h2 : Continuous fun q : I × (Fin a → I) => (q.1 : ℝ) * φ q.2 :=
      (continuous_subtype_val.comp continuous_fst).mul (hφc.comp continuous_snd)
    have h3 : Continuous fun q : I × (Fin a → I) => G (fun i => (q.2 i : ℝ)) :=
      hG.continuous.comp (continuous_pi fun i =>
        continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
    exact h1.add (h2.smul (h3.sub h1))
  have hwf : ∀ q, ‖w q - fE q.2‖ ≤ 1 / 4 := by
    intro q
    have e : w q - fE q.2 = ((q.1 : ℝ) * φ q.2) • (G (fun i => (q.2 i : ℝ)) - fE q.2) :=
      add_sub_cancel_left _ _
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg q.1.2.1 (hφ0 _))]
    calc (q.1 : ℝ) * φ q.2 * ‖G (fun i => (q.2 i : ℝ)) - fE q.2‖ ≤ 1 * (1 / 4) :=
          mul_le_mul (mul_le_one₀ q.1.2.2 (hφ0 _) (hφ1 _)) (hGf q.2).le (norm_nonneg _)
            zero_le_one
      _ = 1 / 4 := by norm_num
  have hwn : ∀ q, 3 / 4 ≤ ‖w q‖ := by
    intro q
    have h1 := norm_sub_norm_le (fE q.2) (w q)
    rw [hfn, norm_sub_rev] at h1
    linarith [hwf q]
  have hw0 : ∀ q, w q ≠ 0 := fun q h => by
    have h1 := hwn q
    rw [h, norm_zero] at h1
    norm_num at h1
  have hwN : ∀ (t : I) (x : Fin a → I), f x = N → normalize (w (t, x)) (hw0 _) = N := by
    intro t x hx
    have e : w (t, x) = (N : EuclideanSpace ℝ (Fin (b + 1))) := by
      change fE x + ((t : ℝ) * φ x) • (G (fun i => (x i : ℝ)) - fE x) = N
      rw [hφN x hx, mul_zero, zero_smul, add_zero]
      exact congrArg Subtype.val hx
    exact Subtype.ext ((congrArg (fun v => ‖v‖⁻¹ • v) e).trans (by rw [hNn, inv_one, one_smul]))
  -- the deformed loop
  let h : Ω^ (Fin a) (sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1) N :=
    ⟨⟨fun x => normalize (w (1, x)) (hw0 _),
      continuous_normalize (hwc.comp (continuous_const.prodMk continuous_id)) _⟩,
      fun x hx => hwN 1 x (f.2 x hx)⟩
  have H₁ : GenLoop.Homotopic f h :=
    ⟨{ toFun := fun q => normalize (w q) (hw0 q)
       continuous_toFun := continuous_normalize hwc hw0
       map_zero_left := fun x => by
         have e : w (0, x) = fE x := by
           change fE x + (((0 : I) : ℝ) * φ x) • (G (fun i => (x i : ℝ)) - fE x) = fE x
           rw [Set.Icc.coe_zero, zero_mul, zero_smul, add_zero]
         exact Subtype.ext ((congrArg (fun v => ‖v‖⁻¹ • v) e).trans
           (by rw [hfn, inv_one, one_smul]; rfl))
       map_one_left := fun x => rfl
       prop' := fun t x hx => (hwN t x (f.2 x hx)).trans (f.2 x hx).symm }⟩
  -- a point near the antipode of `N` off the cone over the approximation
  have hdim : finrank ℝ (Fin a → ℝ) + 1 < finrank ℝ (EuclideanSpace ℝ (Fin (b + 1))) := by
    rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin]
    exact Nat.succ_lt_succ hab
  obtain ⟨p, hp1, hpd, hpG⟩ := exists_mem_sphere_forall_smul_ne hG hdim
    (x := -(N : EuclideanSpace ℝ (Fin (b + 1)))) (by rw [norm_neg]; exact hNn)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hpN : inner ℝ p (N : EuclideanSpace ℝ (Fin (b + 1))) < -(1 / 2) := by
    have e : p = -(N : EuclideanSpace ℝ (Fin (b + 1))) +
        (p - -(N : EuclideanSpace ℝ (Fin (b + 1)))) := by abel
    have h1 : inner ℝ (p - -(N : EuclideanSpace ℝ (Fin (b + 1))))
        (N : EuclideanSpace ℝ (Fin (b + 1))) ≤ ‖p - -(N : EuclideanSpace ℝ (Fin (b + 1)))‖ * 1 := by
      have := real_inner_le_norm (p - -(N : EuclideanSpace ℝ (Fin (b + 1))))
        (N : EuclideanSpace ℝ (Fin (b + 1)))
      rwa [hNn] at this
    have h2 : ‖p - -(N : EuclideanSpace ℝ (Fin (b + 1)))‖ < 1 / 2 := by
      rwa [dist_eq_norm] at hpd
    rw [e, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq, hNn]
    linarith
  -- the deformed loop misses that point
  have hmiss : ∀ x, h x ≠ ⟨p, mem_sphere_zero_iff_norm.2 hp1⟩ := by
    intro x hx
    have hx' : ‖w (1, x)‖⁻¹ • w (1, x) = p := congrArg Subtype.val hx
    rcases (hφ1 x).lt_or_eq with hlt | heq
    · have h1 := hφlt x hlt
      have h2 : |inner ℝ (w (1, x) - fE x) (N : EuclideanSpace ℝ (Fin (b + 1)))| ≤ 1 / 4 := by
        have := abs_real_inner_le_norm (w (1, x) - fE x) (N : EuclideanSpace ℝ (Fin (b + 1)))
        rw [hNn, mul_one] at this
        exact this.trans (hwf (1, x))
      have h3 : -(1 / 4) ≤ inner ℝ (w (1, x)) (N : EuclideanSpace ℝ (Fin (b + 1))) := by
        have e : w (1, x) = fE x + (w (1, x) - fE x) := by abel
        rw [e, inner_add_left]
        linarith [(abs_le.1 h2).1]
      have h4 : 0 < ‖w (1, x)‖ := lt_of_lt_of_le (by norm_num) (hwn (1, x))
      have h5 : ‖w (1, x)‖⁻¹ ≤ 4 / 3 := by
        rw [inv_le_comm₀ h4 (by norm_num)]
        have := hwn (1, x)
        norm_num
        linarith
      have h6 : inner ℝ p (N : EuclideanSpace ℝ (Fin (b + 1))) =
          ‖w (1, x)‖⁻¹ * inner ℝ (w (1, x)) (N : EuclideanSpace ℝ (Fin (b + 1))) := by
        rw [← hx', real_inner_smul_left]
      have h7 : 0 ≤ ‖w (1, x)‖⁻¹ := inv_nonneg.2 h4.le
      nlinarith
    · have e : w (1, x) = G (fun i => (x i : ℝ)) := by
        change fE x + (((1 : I) : ℝ) * φ x) • (G (fun i => (x i : ℝ)) - fE x) = _
        rw [heq, Set.Icc.coe_one, one_mul, one_smul]
        abel
      rw [e] at hx'
      exact hpG _ _ hx'
  exact H₁.trans (homotopic_const_of_forall_ne h _ hmiss)

/-- **The spheres are highly connected**: the homotopy group `π_a (S^b)` of the unit sphere of
`ℝ^(b+1)` is trivial for `0 < a < b`, at every base point. -/
theorem _root_.EuclideanSpace.subsingleton_homotopyGroup_sphere_of_lt {a b : ℕ} (ha : 0 < a)
    (hab : a < b) (N : sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1) :
    Subsingleton (HomotopyGroup (Fin a) (sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1) N) :=
  HomotopyGroup.subsingleton_iff.2 fun f => homotopic_const_of_lt ha hab f

end SphereConnectivity
