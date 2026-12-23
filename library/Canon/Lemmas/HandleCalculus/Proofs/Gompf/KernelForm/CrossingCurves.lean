/-
The parallels of the first curve of a handle do not bound off the torus about the second one.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleTubes
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Potential
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.WallCocycle

/-!
# The two crossing curves of a handle, with twisted coefficients

A torus about the second circle of a handle bounds a solid torus, which is a wall that the parallels
of the first circle pass once.  So they do not bound off this torus, with coefficients in any twist
that has no holonomy near the second circle.

## Main results

* `HandleCalculus.Gompf.exists_wall`: the wall.
* `HandleCalculus.Gompf.boundary_ne_smul_parallel`: the parallels do not bound.
-/

open Set Function Filter Topology Metric Canon Canon.EdgeTwist Finsupp
open HandleCalculus.Wall
open scoped Manifold ContDiff

namespace HandleCalculus.Gompf

variable {M : ClosedFour} {e : HandleModel → M.carrier} (he : ∀ p ∈ wedge,
    IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞ e (p, 0))
  (hi : InjOn (fun p => e (p, 0)) wedge)
include he hi

/-- The thin tubes about the second circle of a handle are embedded. -/
theorem eventually_isOpenEmbedding_secondTube :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsOpenEmbedding (thinCircle r (secondTube e)) := by
  obtain ⟨O, hO, hi, hm, h⟩ := exists_isOpen_of_wedge he hi
  obtain ⟨ε, hε, hεO⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with r hr
  have hr0 := hr.1
  let c : CircleModel → HandleModel := secondTube id ∘ Prod.map (squash r) id
  have hc : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) ∞ c := fun p =>
    IsLocalDiffeomorphAt.comp _ _ ((isLocalDiffeomorph_squash hr0 p.1).prodMap
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2)) (isPositive_secondModel.1 _)
  have hcO : ∀ p, c p ∈ O := fun p => by
    refine (hεO (y := (squash r p.1 2, !₂[squash r p.1 0, squash r p.1 1])) ?_ p.2).1
    have h1 := norm_squash_lt hr0 p.1
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    refine ⟨(PiLp.norm_apply_le _ 2).trans_lt (h1.trans (hr.2.trans_le (min_le_left _ _))),
      lt_of_le_of_lt ?_ (h1.trans (hr.2.trans_le (min_le_left _ _)))⟩
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_three]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hci : Injective c := fun p p' hp => by
    have h1 : ∀ p, Complex.arg (c p).1.1 = squash r p.1 2 := fun p => by
      have h2 := abs_lt.1 ((PiLp.norm_apply_le (squash r p.1) 2).trans_lt
        ((norm_squash_lt hr0 p.1).trans (hr.2.trans_le (min_le_right _ _))))
      have h3 := Real.pi_gt_three
      exact Circle.arg_exp (x := squash r p.1 2) (by linarith [h2.1]) (by linarith [h2.2])
    refine Prod.ext (injective_squash hr0 ?_) (congrArg (fun p : HandleModel => p.1.2) hp)
    ext i
    fin_cases i
    · exact congrArg (fun p : HandleModel => p.2 0) hp
    · exact congrArg (fun p : HandleModel => p.2 1) hp
    · exact (h1 p).symm.trans
        ((congrArg (fun p : HandleModel => Complex.arg p.1.1) hp).trans (h1 p'))
  have h1 : ∀ p, map (e ∘ c) (𝓝 p) = 𝓝 (e (c p)) := fun p => by
    rw [← Filter.map_map, IsLocalDiffeomorphAt.map_nhds_eq' (hc p), hm _ (hcO p)]
  exact .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun p => (h1 p).le)
    (fun p p' hp => hci (hi (hcO p) (hcO p') hp)) (IsOpenMap.of_nhds_le fun p => (h1 p).ge)

omit he hi in
/-- The points of the torus about the second circle of a handle. -/
theorem mem_crossTorus_iff {r : ℝ} (hr : 0 < r) {x : M.carrier} : x ∈ crossTorus r e ↔
    ∃ (θ : Circle) (v : EuclideanSpace ℝ (Fin 2)), ‖v‖ = r / √(1 + 2 ^ 2) * 2 ∧
      e ((1, θ), v) = x := by
  let ρ : ℝ := r / √(1 + 2 ^ 2) * 2
  have hρ : 0 < ρ := by positivity
  have h1 : ∀ z θ, thinCircle r (secondTube e) ((2 : ℝ) • turnVector z, θ) =
      e ((1, θ), !₂[ρ * (z : ℂ).re, ρ * (z : ℂ).im]) := fun z θ => by
    have h : squash r ((2 : ℝ) • turnVector z) = ρ • turnVector z := by
      rw [squash, norm_smul, norm_turnVector, smul_smul]
      norm_num [ρ]
    rw [thinCircle, secondTube, h]
    simp [turnVector]
  constructor
  · rintro ⟨⟨z, θ⟩, rfl⟩
    refine ⟨θ, _, ?_, (h1 z θ).symm⟩
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (by positivity) hρ.le]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (ρ * (z : ℂ).re) ^ 2 + (ρ * (z : ℂ).im) ^ 2 = ρ ^ 2
    linear_combination ρ ^ 2 * h
  · rintro ⟨θ, v, hv, rfl⟩
    have hw : ‖(⟨v 0, v 1⟩ : ℂ)‖ = ρ := by
      refine Eq.trans ?_ hv
      rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
      simp [Fin.sum_univ_two]
    have h := Complex.norm_mul_exp_arg_mul_I ⟨v 0, v 1⟩
    rw [hw, ← Circle.coe_exp] at h
    refine ⟨(Circle.exp (Complex.arg ⟨v 0, v 1⟩), θ), (h1 _ _).trans (congrArg _ (Prod.ext rfl ?_))⟩
    ext i
    fin_cases i
    · simpa using congrArg Complex.re h
    · simpa using congrArg Complex.im h

omit he hi in
/-- The parallels of the first circle of a handle. -/
theorem thinCircle_firstTube_turnVector (r δ : ℝ) (θ : Circle) :
    thinCircle r (firstTube e) (δ • turnVector 1, θ) =
      e ((θ, 1), !₂[r / √(1 + δ ^ 2) * δ, 0]) := by
  have h : squash r (δ • turnVector 1) = (r / √(1 + δ ^ 2) * δ) • turnVector 1 := by
    rw [squash, norm_smul, norm_turnVector, smul_smul, mul_one, Real.norm_eq_abs, sq_abs]
  rw [thinCircle, firstTube, h]
  simp [turnVector]

omit he hi in
/-- The points of the thin tubes about the second circle of a handle. -/
theorem mem_range_thinCircle_secondTube {r : ℝ} (hr : 0 < r) {s : ℝ} {θ : Circle}
    {v : EuclideanSpace ℝ (Fin 2)} (h : |s| + ‖v‖ < r) :
    e ((Circle.exp s, θ), v) ∈ range (thinCircle r (secondTube e)) := by
  have h1 : ‖(!₂[v 0, v 1, s] : EuclideanSpace ℝ (Fin 3))‖ < r := by
    have h2 : ‖(!₂[v 0, v 1, s] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖v‖ ^ 2 + |s| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_two]
      simp
    refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
    nlinarith [norm_nonneg v, abs_nonneg s]
  obtain ⟨a, ha⟩ := exists_squash_eq hr h1
  refine ⟨(a, θ), ?_⟩
  rw [thinCircle, ha]
  refine congrArg e (Prod.ext rfl ?_)
  ext i
  fin_cases i <;> rfl

/-- **The wall** in the torus about the second circle of a handle, given by a map to the circle that
is zero away from it.  The parallels of the first circle pass it once. -/
theorem exists_wall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ (q : M.carrier → UnitAddCircle) (C : Set M.carrier),
    (∀ x ∉ crossTorus r e, ContinuousAt q x) ∧ IsClosed C ∧
      C ⊆ range (thinCircle r (secondTube e)) ∧ (∀ x ∉ C, q x = 0) ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ (g : C(ℝ, ℝ)) (s : ℝ), 0 ≤ s ∧ s ≤ Real.pi ∧ ⌊g (-s)⌋ = ⌊g 0⌋ ∧ ⌊g s⌋ = ⌊g 0⌋ + 1 ∧
          ∀ t, thinCircle r (firstTube e) (δ • turnVector 1, Circle.exp t) ∉ crossTorus r e ∧
            (|t| ≤ s → thinCircle r (firstTube e) (δ • turnVector 1, Circle.exp t) ∈
              range (thinCircle r (secondTube e)) ∧ (g t : UnitAddCircle) =
                q (thinCircle r (firstTube e) (δ • turnVector 1, Circle.exp t))) ∧
            (s ≤ t → t ≤ 2 * Real.pi - s →
              thinCircle r (firstTube e) (δ • turnVector 1, Circle.exp t) ∉ C) := by
  obtain ⟨O, hO, hiO, hm, h⟩ := exists_isOpen_of_wedge he hi
  obtain ⟨ε, hε, hεO⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with r hr
  have hr0 := hr.1
  have hr1 := hr.2.trans_le (min_le_right _ _)
  -- the radius of the torus
  let ρ : ℝ := r / √(1 + 2 ^ 2) * 2
  have hρr : ρ < r := by
    rw [show ρ = r * 2 / √(1 + 2 ^ 2) from div_mul_eq_mul_div _ _ _,
      div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    exact mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt (by norm_num)) hr0
  have hO1 : ∀ (s : ℝ) (θ : Circle) (v : EuclideanSpace ℝ (Fin 2)), 2 * |s| ≤ ρ - ‖v‖ →
      ((Circle.exp s, θ), v) ∈ O := fun s θ v h => (hεO (y := (s, v)) (by
        rw [dist_zero_right, Prod.norm_def, max_lt_iff]
        have := hr.2.trans_le (min_le_left _ _)
        exact ⟨by rw [Real.norm_eq_abs]; linarith [abs_nonneg s, norm_nonneg v],
          by linarith [abs_nonneg s]⟩) θ).1
  obtain ⟨q, hq, hqc, C, hC, hqC, hCe⟩ :=
    exists_circleStep hO hiO hm (by linarith [Real.pi_gt_three]) hO1
  refine ⟨q, C, fun x hx => hqc x fun θ v hv h => hx ((mem_crossTorus_iff hr0).2 ⟨θ, v, hv, h⟩),
    hC, ?_, hqC, fun δ hδ hδ' => ?_⟩
  · intro x hx
    obtain ⟨s, θ, v, h, rfl⟩ := hCe x hx
    exact mem_range_thinCircle_secondTube hr0 (by linarith [abs_nonneg s])
  -- the tube of the parallel
  let d : ℝ := r / √(1 + δ ^ 2) * δ
  have hd0 : 0 < d := by positivity
  have hdρ : d < ρ := by
    rw [show d = r * δ / √(1 + δ ^ 2) from div_mul_eq_mul_div _ _ _,
      show ρ = r * 2 / √(1 + 2 ^ 2) from div_mul_eq_mul_div _ _ _,
      div_lt_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by norm_num)), mul_assoc,
      mul_assoc]
    refine mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_) hr0
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    nlinarith
  have hd : ‖(!₂[d, 0] : EuclideanSpace ℝ (Fin 2))‖ = d := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq hd0.le]
  have hO2 : ∀ θ, ((θ, 1), !₂[d, 0]) ∈ O := fun θ => (hεO (y := (0, !₂[d, 0])) (by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff, norm_zero, hd]
    exact ⟨hε, by linarith [hr.2.trans_le (min_le_left _ _)]⟩) θ).2
  have hs : 0 < ρ - d := sub_pos.2 hdρ
  have hπ := Real.pi_gt_three
  let g : C(ℝ, ℝ) := ⟨fun t => max 0 (min (ρ - d) (t + (ρ - d) / 2)) / (ρ - d), by fun_prop⟩
  have h0 : g 0 = 1 / 2 := by
    show max 0 (min (ρ - d) (0 + (ρ - d) / 2)) / (ρ - d) = 1 / 2
    rw [zero_add, min_eq_right (by linarith), max_eq_right (by linarith), div_right_comm,
      div_self hs.ne']
  have h1 : g (-(ρ - d)) = 0 := by
    show max 0 (min (ρ - d) (-(ρ - d) + (ρ - d) / 2)) / (ρ - d) = 0
    rw [min_eq_right (by linarith), max_eq_left (by linarith), zero_div]
  have h2 : g (ρ - d) = 1 := by
    show max 0 (min (ρ - d) (ρ - d + (ρ - d) / 2)) / (ρ - d) = 1
    rw [min_eq_left (by linarith), max_eq_right hs.le, div_self hs.ne']
  refine ⟨g, ρ - d, hs.le, by linarith, by rw [h0, h1]; norm_num, by rw [h0, h2]; norm_num,
    fun t => ?_⟩
  rw [thinCircle_firstTube_turnVector]
  refine ⟨fun h => ?_, fun ht => ⟨mem_range_thinCircle_secondTube hr0 ?_, ?_⟩, fun ht ht' h => ?_⟩
  · obtain ⟨θ, v, hv, h⟩ := (mem_crossTorus_iff hr0).1 h
    have h3 := hO1 0 θ v (by simp [hv, ρ])
    rw [Circle.exp_zero] at h3
    exact hdρ.ne' (hv.symm.trans ((congrArg (fun p : HandleModel => ‖p.2‖)
      (hiO h3 (hO2 _) h)).trans hd))
  · rw [show ‖_‖ = d from hd]
    linarith
  · have ht' := abs_le.1 ht
    rw [hq _ (hO2 _), hd, Circle.arg_exp (by linarith) (by linarith)]
    rfl
  · obtain ⟨s, θ, v, hs', h⟩ := hCe _ h
    have h1 := hiO (hO1 s θ v hs') (hO2 _) h
    have h2 : ‖v‖ = d := (congrArg (fun p : HandleModel => ‖p.2‖) h1).trans hd
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg (fun p : HandleModel => p.1.1) h1)
    rw [h2] at hs'
    have h3 := abs_le.1 (show |s| ≤ (ρ - d) / 2 by linarith)
    have h4 : (0 : ℝ) < -n := by nlinarith
    have h5 : (-n : ℝ) < 1 := by nlinarith
    have h6 : 0 < -n := by exact_mod_cast h4
    have h7 : -n < 1 := by exact_mod_cast h5
    omega

/-- **The parallels of the first curve** of a handle do not bound off the torus about the second
one, with coefficients in a twist without holonomy near the second curve. -/
theorem boundary_ne_smul_parallel : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (k : Type) [CommRing k]
      (U : Set M.carrier) (θ : EdgeTwist U k) (K : C(unitInterval × Circle, U)) (γ : C(Circle, U))
      (δ : ℝ) (c : k) (y : TwistedChains U k 2),
      (∀ p : CircleModel, thinCircle r (secondTube e) p ∈ U ↔ turnPart p.1 ≠ 0) →
      (∀ q, (K q : M.carrier) =
        thinCircle r (secondTube e) (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2)) →
      θ.val (trackSimplex K 1) = 1 → θ.val ((K.curry 0).comp circleEdge) = 1 → 0 < δ → δ ≤ 1 →
      (∀ s, (γ s : M.carrier) = thinCircle r (firstTube e) (δ • turnVector 1, s)) → c ≠ 0 →
      y ∈ twistedWithin k (Subtype.val ⁻¹' (crossTorus r e)ᶜ) 2 →
        θ.boundary 1 y ≠ c • pushTwisted k γ 1 (single circleEdge 1) := by
  filter_upwards [exists_wall he hi, eventually_isOpenEmbedding_secondTube he hi]
    with r ⟨q, C, hq, hC, hCT, hqC, hw⟩ hT k _ U θ K γ δ c y hU hK h₁ h₂ hδ hδ' hγ hc hy hb
  obtain ⟨w, hwθ⟩ := exists_potential hT hU hK h₁ h₂
  obtain ⟨g, s, hs, hs', hg, hg', hP⟩ := hw δ hδ hδ'
  let X : Set U := Subtype.val ⁻¹' (crossTorus r e)ᶜ
  obtain ⟨y, rfl⟩ := exists_pushTwisted_eq hy
  have hγX : ∀ z, γ z ∈ X := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    show (γ (Circle.exp t) : M.carrier) ∉ crossTorus r e
    rw [hγ]
    exact (hP t).1
  let γ' : C(Circle, X) := ⟨fun z => ⟨γ z, hγX z⟩, γ.continuous.subtype_mk _⟩
  have hb' : (θ.comap (subtypeInclusion X)).boundary 1 y =
      c • pushTwisted k γ' 1 (single circleEdge 1) :=
    pushTwisted_injective (f := subtypeInclusion X) Subtype.val_injective (by
      rw [boundary_pushTwisted, hb, map_smul, pushTwisted_single, pushTwisted_single,
        pushTwisted_single]
      rfl)
  let j : X → M.carrier := fun x => (x : U)
  have hj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  have hjγ : ∀ t, j (γ' (Circle.exp t)) =
      thinCircle r (firstTube e) (δ • turnVector 1, Circle.exp t) := fun t => hγ _
  refine boundary_ne_smul_of_wall (q := ⟨q ∘ j, continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := q) (f := j) (hq _ x.2) hj.continuousAt⟩)
    (hT.isOpen_range.preimage hj) (hC.isOpen_compl.preimage hj)
    (eq_univ_of_forall fun x => (em (j x ∈ C)).imp (fun h => hCT h) id) (fun x hx => hqC _ hx)
    (w := w ∘ j) (fun σ hσ => hwθ ((subtypeInclusion X).comp σ) fun t => hσ ⟨t, rfl⟩) (g := g) hs
    hs' (fun t ht => ?_) (fun t ht ht' => ?_) (fun t ht => ?_) hg hg' hc y hb'
  · rw [mem_preimage, hjγ]
    exact ((hP t).2.1 ht).1
  · rw [mem_preimage, hjγ]
    exact (hP t).2.2 ht ht'
  · exact ((hP t).2.1 ht).2.trans (congrArg q (hjγ t).symm)

end HandleCalculus.Gompf
