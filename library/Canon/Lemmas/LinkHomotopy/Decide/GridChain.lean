/-
Certificates of link homotopy of polygons with natural coordinates.
-/
import Canon.Lemmas.LinkHomotopy.Decide.GridStep
import Canon.Lemmas.LinkHomotopy.Decide.Relation
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Data.List.GetD

/-!
# Chains of grid steps

A certificate consists of a common number of vertices, an integral change of scale and origin, a
bound for the grids and a list of intermediate families.  It certifies that two families of
polygons are link-homotopic when every step passes the grid test.  Every link homotopy has such a
certificate whose intermediate vertices are the rounded samples of the homotopy.

## Main results

* `LinkHomotopy.Certifies.linkHomotopic`: soundness.
* `LinkHomotopy.exists_certifies`: completeness.
-/

open Set AffineMap Real Filter

noncomputable section

namespace LinkHomotopy

/-- The vertices multiplied by `D` and translated by `(S, S, S)`. -/
def scalePoly (D S : ℕ) (c : List Vertex) : List Vertex :=
  c.map fun v => (D * v.1 + S, D * v.2.1 + S, D * v.2.2 + S)

/-- The point at the time `r / K` on the polygon `c`, multiplied by `K`. -/
def resampleVertex (K : ℕ) (c : List Vertex) (r : ℕ) : Vertex :=
  ((K - r * c.length % K) * (c.getD (r * c.length / K % c.length) 0).1 +
      r * c.length % K * (c.getD ((r * c.length / K + 1) % c.length) 0).1,
    (K - r * c.length % K) * (c.getD (r * c.length / K % c.length) 0).2.1 +
      r * c.length % K * (c.getD ((r * c.length / K + 1) % c.length) 0).2.1,
    (K - r * c.length % K) * (c.getD (r * c.length / K % c.length) 0).2.2 +
      r * c.length % K * (c.getD ((r * c.length / K + 1) % c.length) 0).2.2)

/-- The polygon with `K` vertices that is `c` magnified `K` times. -/
def resample (K : ℕ) (c : List Vertex) : List Vertex :=
  (List.range K).map (resampleVertex K c)

/-- The polygons on `K` vertices each in the scale of the certificate. -/
def fit (K D S : ℕ) (C : List (List Vertex)) : List (List Vertex) :=
  C.map fun c => scalePoly D S (resample K c)

/-- The change of scale and origin of a certificate. -/
def fitPoint (K D S : ℕ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((D * K : ℕ) : ℝ) • x + ((S : ℝ), (S : ℝ), (S : ℝ))

/-- The vertex below a point. -/
def roundVertex (x : ℝ × ℝ × ℝ) : Vertex := (⌊x.1⌋₊, ⌊x.2.1⌋₊, ⌊x.2.2⌋₊)

/-- A certificate: the number of vertices, the scale, the shift, the bound for the grids and the
intermediate families. -/
abbrev Certificate : Type := (ℕ × ℕ × ℕ × ℕ) × List (List (List Vertex))

/-- The families of a certificate for `C` and `C'`, in order. -/
def Certificate.stages (z : Certificate) (C C' : List (List Vertex)) : List (List (List Vertex)) :=
  fit z.1.1 z.1.2.1 z.1.2.2.1 C :: (z.2 ++ [fit z.1.1 z.1.2.1 z.1.2.2.1 C'])

/-- The certificate shows that `C` and `C'` are link-homotopic. -/
def Certifies (z : Certificate) (C C' : List (List Vertex)) : Prop :=
  z.1.1 ≠ 0 ∧ z.1.2.1 ≠ 0 ∧ C.length = C'.length ∧
  (∀ c ∈ C ++ C', c.length ≠ 0 ∧ z.1.1 % c.length = 0) ∧
  ∀ r < z.2.length + 1, ∃ N < z.1.2.2.2 + 1, ∃ M < z.1.2.2.2 + 1,
    StepOK N M ((z.stages C C').getD r []) ((z.stages C C').getD (r + 1) [])

/-- The magnified resampled polygon. -/
theorem gridCurve_resample {K : ℕ} {c : List Vertex} (hc : c.length ≠ 0) (hK : K ≠ 0)
    (hdvd : c.length ∣ K) (θ : ℝ) : gridCurve (resample K c) θ = (K : ℝ) • gridCurve c θ := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : q ≠ 0 := right_ne_zero_of_mul hK
  set f : (ℝ × ℝ × ℝ) →ᵃ[ℝ] ℝ × ℝ × ℝ :=
    (((c.length * q : ℕ) : ℝ) • LinearMap.id : _ →ₗ[ℝ] ℝ × ℝ × ℝ).toAffineMap
  have hf : ∀ x, f x = ((c.length * q : ℕ) : ℝ) • x := fun x => rfl
  rw [gridCurve, gridCurve, ← closedPoly_refine _ hc hq θ, ← hf, ← closedPoly_map]
  simp only [resample, List.length_map, List.length_range]
  refine closedPoly_congr _ hK (fun r hr => ?_) θ
  rw [List.getD_eq_getElem _ _ (by simpa using hr)]
  simp only [List.getElem_map, List.getElem_range, hf, lineMap_apply_module, resampleVertex]
  have hlen : 0 < c.length := Nat.pos_of_ne_zero hc
  have e1 : r * c.length / (c.length * q) = r / q := by
    rw [mul_comm r, Nat.mul_div_mul_left _ _ hlen]
  have e2 : r * c.length % (c.length * q) = c.length * (r % q) := by
    rw [mul_comm r, Nat.mul_mod_mul_left]
  rw [e1, e2]
  set a := c.getD (r / q % c.length) 0
  set b := c.getD ((r / q + 1) % c.length) 0
  have h : ∀ x y : ℕ, (((c.length * q - c.length * (r % q)) * x + c.length * (r % q) * y : ℕ) : ℝ) =
      ((c.length * q : ℕ) : ℝ) *
        ((1 - ((r % q : ℕ) : ℝ) / q) * x + ((r % q : ℕ) : ℝ) / q * y) := fun x y => by
    rw [← Nat.mul_sub]
    push_cast [Nat.cast_sub (Nat.mod_lt r (Nat.pos_of_ne_zero hq)).le]
    field_simp
  simp only [vec, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, h]

/-- A polygon in the scale of a certificate. -/
theorem gridCurve_scalePoly {D S : ℕ} {c : List Vertex} (hc : c.length ≠ 0) (θ : ℝ) :
    gridCurve (scalePoly D S c) θ = (D : ℝ) • gridCurve c θ + ((S : ℝ), (S : ℝ), (S : ℝ)) := by
  set f : (ℝ × ℝ × ℝ) →ᵃ[ℝ] ℝ × ℝ × ℝ := ((D : ℝ) • LinearMap.id : _ →ₗ[ℝ] ℝ × ℝ × ℝ).toAffineMap +
    AffineMap.const ℝ _ ((S : ℝ), (S : ℝ), (S : ℝ))
  have hf : ∀ x, f x = (D : ℝ) • x + ((S : ℝ), (S : ℝ), (S : ℝ)) := fun x => rfl
  rw [gridCurve, gridCurve, ← hf, ← closedPoly_map]
  simp only [scalePoly, List.length_map]
  refine closedPoly_congr _ hc (fun r hr => ?_) θ
  rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getD_eq_getElem _ _ hr, hf]
  simp [vec]

/-- A component of the fitted family. -/
theorem getD_fit {K D S i : ℕ} {C : List (List Vertex)} (hi : i < C.length) :
    (fit K D S C).getD i [] = scalePoly D S (resample K (C.getD i [])) := by
  rw [List.getD_eq_getElem _ _ (by simpa [fit] using hi), List.getD_eq_getElem _ _ hi]
  simp [fit]

/-- The fitted family is the family in the scale of the certificate. -/
theorem gridCurve_fit {K D S i : ℕ} {C : List (List Vertex)} (hi : i < C.length) (hK : K ≠ 0)
    (hc : (C.getD i []).length ≠ 0) (hdvd : (C.getD i []).length ∣ K) (θ : ℝ) :
    gridCurve ((fit K D S C).getD i []) θ = fitPoint K D S (gridCurve (C.getD i []) θ) := by
  rw [getD_fit hi, gridCurve_scalePoly (by simp [resample, hK]), gridCurve_resample hc hK hdvd,
    fitPoint, smul_smul, ← Nat.cast_mul]

/-- The components of a fitted family all have `K` vertices. -/
theorem length_getD_fit {K D S i : ℕ} {C : List (List Vertex)} (hi : i < C.length) :
    ((fit K D S C).getD i []).length = K := by
  rw [getD_fit hi]
  simp [scalePoly, resample]

/-- **Soundness of certificates.** -/
theorem Certifies.linkHomotopic {z : Certificate} {C C' : List (List Vertex)}
    (h : Certifies z C C') {n : ℕ} (hn : C.length = n) :
    Knot.LinkHomotopic (gridComponents n C) (gridComponents n C') := by
  obtain ⟨hK, hD, hCC, hdvd, hsteps⟩ := h
  set K := z.1.1
  set D := z.1.2.1
  set S := z.1.2.2.1
  set l := z.stages C C' with hl
  have hfirst : l.getD 0 [] = fit K D S C := rfl
  have hlast : l.getD (z.2.length + 1) [] = fit K D S C' := by
    simp [hl, Certificate.stages, List.getD_eq_getElem?_getD, K, D, S]
  have inv : ∀ r ≤ z.2.length + 1, (l.getD r []).length = n ∧
      (∀ i < n, ((l.getD r []).getD i []).length ≠ 0) ∧
      (0 < r → Knot.LinkHomotopic (gridComponents n (fit K D S C))
        (gridComponents n (l.getD r []))) := by
    intro r
    induction r with
    | zero =>
      refine fun _ => ⟨by rw [hfirst]; simp [fit, hn], fun i hi => ?_, fun h => absurd h (lt_irrefl 0)⟩
      rw [hfirst, length_getD_fit (hn ▸ hi)]
      exact hK
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨N, -, M, -, hs⟩ := hsteps r (Nat.lt_of_succ_le hr)
      refine ⟨hs.2.1 ▸ h1, fun i hi => ?_, fun _ => ?_⟩
      · rw [← (hs.2.2.1 i (h1 ▸ hi)).1]; exact h2 i hi
      · have hstep := hs.linkHomotopic h1 h2
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · rwa [hfirst] at hstep
        · exact (h3 hr0).trans hstep
  have hfinal := (inv _ le_rfl).2.2 (Nat.succ_pos _)
  rw [hlast] at hfinal
  have hDK : ((D * K : ℕ) : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero hD hK
  have hcomp : ∀ (E : List (List Vertex)), E.length = n → (∀ c ∈ E, c.length ≠ 0 ∧ K % c.length = 0) →
      gridComponents n E = fun i θ => ((D * K : ℕ) : ℝ)⁻¹ •
        (gridComponents n (fit K D S E) i θ - ((S : ℝ), (S : ℝ), (S : ℝ))) := fun E hE hdv => by
    funext i θ
    have hi : (i : ℕ) < E.length := hE ▸ i.2
    obtain ⟨h1, h2⟩ := hdv (E.getD i []) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    rw [gridComponents, gridComponents, gridCurve_fit hi hK h1 (Nat.dvd_of_mod_eq_zero h2),
      fitPoint, add_sub_cancel_right, inv_smul_smul₀ hDK]
  rw [hcomp C hn fun c hc => hdvd c (List.mem_append_left _ hc),
    hcomp C' (hCC ▸ hn) fun c hc => hdvd c (List.mem_append_right _ hc)]
  exact hfinal.map (f := fun x => ((D * K : ℕ) : ℝ)⁻¹ • (x - ((S : ℝ), (S : ℝ), (S : ℝ))))
    (by fun_prop) fun x y e => sub_left_injective ((smul_right_injective _ (inv_ne_zero hDK)) e)

/-- The rounded vertex is close to a point with nonnegative coordinates. -/
theorem dist_roundVertex_le {x : ℝ × ℝ × ℝ} (hx : 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2) :
    dist (vec (roundVertex x)) x ≤ 1 := by
  have key : ∀ y : ℝ, 0 ≤ y → dist (⌊y⌋₊ : ℝ) y ≤ 1 := fun y hy => by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [Nat.lt_floor_add_one y], by linarith [Nat.floor_le hy]⟩
  simp only [vec, roundVertex, Prod.dist_eq, max_le_iff]
  exact ⟨key _ hx.1, key _ hx.2.1, key _ hx.2.2⟩

/-- Vertices are their own rounding. -/
theorem roundVertex_vec (v : Vertex) : roundVertex (vec v) = v := by
  simp [roundVertex, vec]

/-- The change of scale stretches all distances by the same factor. -/
theorem dist_fitPoint (K D S : ℕ) (x y : ℝ × ℝ × ℝ) :
    dist (fitPoint K D S x) (fitPoint K D S y) = ((D * K : ℕ) : ℝ) * dist x y := by
  rw [fitPoint, fitPoint, dist_add_right, dist_smul₀, Real.norm_natCast]

/-- A continuous periodic family moves little in short times. -/
theorem eventually_dist_le {X : Type*} [MetricSpace X] {F : ℝ × ℝ → X} (hF : Continuous F)
    (hper : ∀ u, Function.Periodic (fun t => F (u, t)) (2 * π)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ s t : ℝ,
      |u - u'| ≤ 2 * π / Q → |s - t| ≤ 2 * π / Q → dist (F (u, s)) (F (u', t)) ≤ ε := by
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod (isCompact_Icc (a := -(2 * π)) (b := 4 * π))).uniformContinuousOn_of_continuous
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (-(2 * π)) (4 * π)) hF.continuousOn) ε hε
  filter_upwards [eventually_gt_atTop ⌈2 * π / η⌉₊, eventually_ge_atTop 1] with Q hQ hQ1
    u hu u' hu' s t hus hst
  have hQ' : 2 * π / η < Q := Nat.lt_of_ceil_lt hQ
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hlt : 2 * π / Q < η := by rw [div_lt_iff₀ hη] at hQ'; rw [div_lt_iff₀ hQ0]; linarith
  have h2π : 0 < 2 * π := by positivity
  have hle : 2 * π / Q ≤ 2 * π := div_le_self h2π.le (by exact_mod_cast hQ1)
  set k := ⌊s / (2 * π)⌋
  have e : ∀ w x, F (w, x) = F (w, x - k * (2 * π)) := fun w x => (((hper w).int_mul k).sub_eq x).symm
  rw [e u s, e u' t]
  have h1 := Int.floor_le (s / (2 * π))
  have h2 := Int.lt_floor_add_one (s / (2 * π))
  rw [le_div_iff₀ h2π] at h1
  rw [div_lt_iff₀ h2π] at h2
  obtain ⟨hst1, hst2⟩ := abs_le.1 hst
  refine (hη' (u, s - k * (2 * π)) ⟨hu, by linarith, by linarith⟩
    (u', t - k * (2 * π)) ⟨hu', by linarith, by linarith⟩ ?_).le
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, sub_sub_sub_cancel_right]
  exact ⟨hus.trans_lt hlt, hst.trans_lt hlt⟩

/-- **Completeness of certificates.**  A link homotopy of families of polygons has a certificate
whose intermediate vertices are the rounded samples of the homotopy. -/
theorem exists_certifies {n : ℕ} {C C' : List (List Vertex)} (hn : C.length = n)
    (hn' : C'.length = n) (h0 : ∀ c ∈ C ++ C', c.length ≠ 0) {F : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hF : ∀ i, Continuous (F i)) (hper : ∀ i u, Function.Periodic (fun t => F i (u, t)) (2 * π))
    (hF0 : ∀ i t, F i (0, t) = gridComponents n C i t)
    (hF1 : ∀ i t, F i (1, t) = gridComponents n C' i t)
    (hdisj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ s t, F i (u, s) ≠ F j (u, t)) :
    ∃ z : Certificate, Certifies z C C' ∧ Even z.1.1 ∧ ∀ E ∈ z.2, E.length = n ∧
      ∃ u ∈ Icc (0 : ℝ) 1, ∀ i : Fin n, (E.getD i []).length = z.1.1 ∧ ∀ k < z.1.1,
        (E.getD i []).getD k 0 =
          roundVertex (fitPoint z.1.1 z.1.2.1 z.1.2.2.1 (F i (u, k / z.1.1 * (2 * π)))) := by
  classical
  -- separation and modulus of continuity
  have hsep : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ s t,
      δ ≤ dist (F i (u, s)) (F j (u, t)) := by
    have h : ∀ i j, ∃ δ > 0, i ≠ j → ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) (2 * π),
        ∀ t ∈ Icc (0 : ℝ) (2 * π), δ ≤ dist (F i (u, s)) (F j (u, t)) := fun i j => by
      by_cases hij : i = j
      · exact ⟨1, one_pos, fun h => absurd hij h⟩
      · obtain ⟨δ, hδ, hle⟩ := exists_pos_forall_le_dist (f := fun u t => F i (u, t))
          (g := fun u t => F j (u, t)) (hF i) (hF j) fun u hu => hdisj u hu i j hij
        exact ⟨δ, hδ, fun _ => hle⟩
    choose δ hδ hle using h
    have hev : ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), ∀ i j, e ≤ δ i j := by
      simp only [eventually_all]
      exact fun i j => nhdsWithin_le_nhds (eventually_le_nhds (hδ i j))
    obtain ⟨e, he, he0⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨e, he0, fun u hu i j hij s t => (he i j).trans ?_⟩
    have h2π : 0 < 2 * π := by positivity
    have er : ∀ l x, F l (u, x) = F l (u, x - ⌊x / (2 * π)⌋ * (2 * π)) :=
      fun l x => (((hper l u).int_mul _).sub_eq x).symm
    have hmem : ∀ x, x - ⌊x / (2 * π)⌋ * (2 * π) ∈ Icc (0 : ℝ) (2 * π) := fun x => by
      have h1 := Int.floor_le (x / (2 * π))
      have h2 := Int.lt_floor_add_one (x / (2 * π))
      rw [le_div_iff₀ h2π] at h1
      rw [div_lt_iff₀ h2π] at h2
      exact ⟨by linarith, by linarith⟩
    rw [er i s, er j t]
    exact hle i j hij u hu _ (hmem s) _ (hmem t)
  obtain ⟨δ, hδ, hsep⟩ := hsep
  obtain ⟨Q, hQ, hQ1⟩ := ((eventually_all.2 fun i => eventually_dist_le (hF i) (hper i)
    (show 0 < δ / 16 by positivity)).and (eventually_ge_atTop 1)).exists
  -- the parameters of the certificate
  let L : ℕ := ((C ++ C').map List.length).prod
  have hdvd : ∀ c ∈ C ++ C', c.length ∣ L := fun c hc => List.dvd_prod (List.mem_map_of_mem hc)
  have hL : L ≠ 0 := List.prod_ne_zero fun h => by
    obtain ⟨c, hc, e⟩ := List.mem_map.1 h
    exact h0 c hc e
  let K := 2 * Q * L
  have hK : K ≠ 0 := by simp [K, hL]; omega
  have hQK : (Q : ℝ) ≤ K := by
    exact_mod_cast (show Q ≤ K from le_mul_of_le_of_one_le (by omega) (Nat.one_le_iff_ne_zero.2 hL))
  obtain ⟨D, hD⟩ := exists_nat_gt (8 / δ)
  have hD0 : D ≠ 0 := fun e => by
    rw [e, Nat.cast_zero] at hD; exact absurd hD (not_lt.2 (by positivity))
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ i u t, u ∈ Icc (0 : ℝ) 1 → ‖F i (u, t)‖ ≤ R := by
    have h : ∀ i, ∃ R, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π), ‖F i w‖ ≤ R := fun i => by
      obtain ⟨R, hR⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (hF i).continuousOn).isBounded.exists_norm_le
      exact ⟨R, fun w hw => hR _ ⟨w, hw, rfl⟩⟩
    choose R hR using h
    refine ⟨∑ i, |R i|, fun i u t hu => ?_⟩
    have h2π : 0 < 2 * π := by positivity
    rw [← ((hper i u).int_mul ⌊t / (2 * π)⌋).sub_eq t]
    refine (hR i _ ⟨hu, ?_⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |R i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
    have h1 := Int.floor_le (t / (2 * π))
    have h2 := Int.lt_floor_add_one (t / (2 * π))
    rw [le_div_iff₀ h2π] at h1
    rw [div_lt_iff₀ h2π] at h2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨S, hS⟩ := exists_nat_gt (((D * K : ℕ) : ℝ) * R)
  have hnonneg : ∀ i u t, u ∈ Icc (0 : ℝ) 1 → 0 ≤ (fitPoint K D S (F i (u, t))).1 ∧
      0 ≤ (fitPoint K D S (F i (u, t))).2.1 ∧ 0 ≤ (fitPoint K D S (F i (u, t))).2.2 := by
    intro i u t hu
    have hb : ((D * K : ℕ) : ℝ) * ‖F i (u, t)‖ ≤ S :=
      (mul_le_mul_of_nonneg_left (hR i u t hu) (Nat.cast_nonneg _)).trans hS.le
    have e : ∀ x : ℝ, ‖x‖ ≤ ‖F i (u, t)‖ → 0 ≤ ((D * K : ℕ) : ℝ) * x + S := fun x hx => by
      rw [Real.norm_eq_abs] at hx
      have := mul_le_mul_of_nonneg_left (neg_le.1 ((neg_le_abs x).trans hx))
        (Nat.cast_nonneg (α := ℝ) (D * K))
      linarith
    have hn2 := norm_snd_le (F i (u, t))
    exact ⟨e _ (norm_fst_le _), e _ ((norm_fst_le _).trans hn2),
      e _ ((norm_snd_le _).trans hn2)⟩
  -- the intermediate families
  let stage : ℕ → List (List Vertex) := fun r => (List.finRange n).map fun i =>
    (List.range K).map fun k : ℕ => roundVertex (fitPoint K D S (F i ((r : ℝ) / Q, k / K * (2 * π))))
  have hstage : ∀ r (i : Fin n), ((stage r).getD i []).length = K ∧ ∀ k < K,
      ((stage r).getD i []).getD k 0 =
        roundVertex (fitPoint K D S (F i ((r : ℝ) / Q, k / K * (2 * π)))) := fun r i => by
    have e : (stage r).getD i [] = (List.range K).map fun k : ℕ =>
        roundVertex (fitPoint K D S (F i ((r : ℝ) / Q, k / K * (2 * π)))) := by
      rw [List.getD_eq_getElem _ _ (by simp [stage])]
      simp [stage]
    exact ⟨by rw [e]; simp, fun k hk => by
      rw [e, List.getD_eq_getElem _ _ (by simpa using hk)]; simp⟩
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hrmem : ∀ r ≤ Q, (r : ℝ) / Q ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨by positivity, (div_le_one hQ0).2 (by exact_mod_cast hr)⟩
  -- the given families are the first and the last stage
  have hends : ∀ (E : List (List Vertex)) (r : ℕ), E.length = n → (∀ c ∈ E, c ∈ C ++ C') →
      (∀ i t, F i ((r : ℝ) / Q, t) = gridComponents n E i t) → fit K D S E = stage r := by
    intro E r hE hmem hFE
    refine List.ext_getElem (by simp [fit, stage, hE]) fun i hi hi' => ?_
    have hiE : i < E.length := by simpa [fit] using hi
    have hiN : i < n := hE ▸ hiE
    rw [← List.getD_eq_getElem _ [] hi, ← List.getD_eq_getElem _ [] hi']
    refine List.ext_getElem ((length_getD_fit hiE).trans (hstage r ⟨i, hiN⟩).1.symm)
      fun k hk hk' => ?_
    have hkK : k < K := by rwa [length_getD_fit hiE] at hk
    rw [← List.getD_eq_getElem _ 0 hk, ← List.getD_eq_getElem _ 0 hk',
      (hstage r ⟨i, hiN⟩).2 k hkK, hFE]
    have hc : E.getD i [] ∈ C ++ C' :=
      hmem _ (by rw [List.getD_eq_getElem _ _ hiE]; exact List.getElem_mem hiE)
    rw [gridComponents, ← gridCurve_fit hiE hK (h0 _ hc) ((hdvd _ hc).mul_left _),
      gridCurve, length_getD_fit hiE, closedPoly_vertex _ hK hkK.le, Nat.mod_eq_of_lt hkK,
      roundVertex_vec]
  have hfirst : fit K D S C = stage 0 :=
    hends C 0 hn (fun c hc => List.mem_append_left _ hc) fun i t => by simp [hF0]
  have hlast : fit K D S C' = stage Q :=
    hends C' Q hn' (fun c hc => List.mem_append_right _ hc) fun i t => by
      rw [div_self hQ0.ne', hF1]
  -- consecutive stages pass the test
  have hclose : ∀ r ≤ Q, ∀ i : Fin n, ∀ θ, dist (gridCurve ((stage r).getD i []) θ)
      (fitPoint K D S (F i ((r : ℝ) / Q, θ))) ≤ ((D * K : ℕ) : ℝ) * (δ / 16) + 1 := by
    intro r hr i θ
    rw [gridCurve, (hstage r i).1]
    refine dist_closedPoly_le_of_near _ hK (g := fun t => fitPoint K D S (F i ((r : ℝ) / Q, t)))
      ((hper i _).comp (fitPoint K D S)) (fun s t hst => ?_) (fun k hk => ?_) θ
    · rw [dist_fitPoint]
      refine mul_le_mul_of_nonneg_left (hQ i _ (hrmem r hr) _ (hrmem r hr) _ _
        (by rw [sub_self, abs_zero]; positivity)
        (hst.trans (div_le_div_of_nonneg_left (by positivity) hQ0 hQK))) (Nat.cast_nonneg _)
    · rw [(hstage r i).2 k hk]
      exact dist_roundVertex_le (hnonneg i _ _ (hrmem r hr))
  have hlenstage : ∀ r, (stage r).length = n := fun r => by simp [stage]
  have hstep : ∀ r < Q, ∃ N M, StepOK N M (stage r) (stage (r + 1)) := by
    intro r hr
    refine exists_stepOK ((hlenstage r).trans (hlenstage _).symm) (fun i hi => ?_)
      fun i hi j hj hij u hu s t => ?_
    · rw [hlenstage] at hi
      exact (hstage r ⟨i, hi⟩).1.trans (hstage (r + 1) ⟨i, hi⟩).1.symm
    rw [hlenstage] at hi hj
    have hDK : (0 : ℝ) < ((D * K : ℕ) : ℝ) := by positivity
    have hnear : ∀ l : Fin n, ∀ x, lineMap (gridCurve ((stage r).getD l []) x)
        (gridCurve ((stage (r + 1)).getD l []) x) u ∈
        Metric.closedBall (fitPoint K D S (F l ((r : ℝ) / Q, x)))
          (((D * K : ℕ) : ℝ) * (δ / 8) + 1) := fun l x => by
      refine (convex_closedBall _ _).lineMap_mem ?_ ?_ hu
      · refine Metric.mem_closedBall.2 ((hclose r hr.le l x).trans ?_)
        nlinarith
      · refine Metric.mem_closedBall.2 ((dist_triangle _ _ _).trans
          ((add_le_add (hclose (r + 1) hr l x) (?_ : _ ≤ ((D * K : ℕ) : ℝ) * (δ / 16))).trans
            (le_of_eq (by ring))))
        rw [dist_fitPoint]
        refine mul_le_mul_of_nonneg_left (hQ l _ (hrmem _ hr) _ (hrmem r hr.le) _ _ ?_
          (by rw [sub_self, abs_zero]; positivity)) hDK.le
        rw [← sub_div, show ((r + 1 : ℕ) : ℝ) - r = 1 by push_cast; ring,
          abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_right (by linarith [Real.two_le_pi]) hQ0.le
    intro e
    have h1 := Metric.mem_closedBall.1 (hnear ⟨i, hi⟩ s)
    have h2 := Metric.mem_closedBall.1 (hnear ⟨j, hj⟩ t)
    simp only at h1 h2
    rw [e] at h1
    have h3 := mul_le_mul_of_nonneg_left
      (hsep _ (hrmem r hr.le) ⟨i, hi⟩ ⟨j, hj⟩ (by simpa [Fin.ext_iff] using hij) s t) hDK.le
    rw [← dist_fitPoint K D S] at h3
    have h4 : 8 < ((D * K : ℕ) : ℝ) * δ := by
      rw [div_lt_iff₀ hδ] at hD
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hK
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) D]
    linarith [dist_triangle_left (fitPoint K D S (F ⟨i, hi⟩ ((r : ℝ) / Q, s)))
      (fitPoint K D S (F ⟨j, hj⟩ ((r : ℝ) / Q, t)))
      (lineMap (gridCurve ((stage r).getD j []) t) (gridCurve ((stage (r + 1)).getD j []) t) u)]
  choose! N M hNM using hstep
  refine ⟨((K, D, S, ∑ r ∈ Finset.range Q, (N r + M r)),
    (List.range (Q - 1)).map fun r => stage (r + 1)),
    ⟨hK, hD0, hn.trans hn'.symm,
      fun c hc => ⟨h0 c hc, Nat.mod_eq_zero_of_dvd ((hdvd c hc).mul_left _)⟩, fun r hr => ?_⟩,
    ⟨Q * L, by simp only [K]; ring⟩, fun E hE => ?_⟩
  · have hrQ : r < Q := by
      simp only [List.length_map, List.length_range] at hr
      omega
    have hget : ∀ r ≤ Q, (Certificate.stages ((K, D, S, ∑ r ∈ Finset.range Q, (N r + M r)),
        (List.range (Q - 1)).map fun r => stage (r + 1)) C C').getD r [] = stage r := by
      intro r hr
      simp only [Certificate.stages]
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · exact hfirst
      obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [List.getD_cons_succ]
      rcases Nat.lt_or_ge r (Q - 1) with h | h
      · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h)]
        simp
      · rw [List.getD_append_right _ _ _ _ (by simpa using h)]
        simp [show r - (Q - 1) = 0 by omega, hlast, show r + 1 = Q by omega]
    have hb := Finset.single_le_sum (f := fun r => N r + M r) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hrQ)
    refine ⟨N r, ?_, M r, ?_, ?_⟩
    · simp only at hb ⊢; omega
    · simp only at hb ⊢; omega
    · rw [hget r hrQ.le, hget (r + 1) hrQ]
      exact hNM r hrQ
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hE
    rw [List.mem_range] at hr
    exact ⟨hlenstage _, _, hrmem (r + 1) (by omega), hstage (r + 1)⟩

end LinkHomotopy

end
