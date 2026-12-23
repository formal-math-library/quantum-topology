import Canon.FactorizationHomology.CollarGluing
import Canon.Lemmas.FactorizationHomology.PuncturedSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The sphere as a collar-gluing of two disks

The first coordinate is a collar-gluing of the sphere `S^(n+1)`.  Its two pieces are the complements
of the poles, which are disks, and its collar is the product of the equator `S^n` with the line.  If
`n` is positive, this product is no disjoint union of disks, since it has two ends.

* `FurtherTheory.isFinitaryManifold_sphere`: spheres are finitary manifolds.
* `FurtherTheory.isCollarGluing_sphereHeight`, `FurtherTheory.exists_sphereHeight_preimage_eq`: the
  collar-gluing, its equator and its two pieces.
* `FurtherTheory.not_nonempty_homeomorph_prod_real`: the product of a non-empty compact space with
  the line is no disjoint union of disks of dimension at least `2`.
-/

namespace FurtherTheory

universe u

open FactorizationHomology Set Topology TopologicalSpace Metric

/-- A function on a manifold of dimension `n` with values in `[-1, 1]` is a collar-gluing if its
restriction over the open interval is the projection of a product with a manifold of dimension
`n - 1`. -/
theorem isCollarGluing_of_homeomorph_prod {n : ℕ} {M F : Type*} [TopologicalSpace M]
    [TopologicalSpace F] (f : C(M, ℝ)) (hM : IsCollarGluing.IsManifold n M)
    (h : ∀ x, f x ∈ Icc (-1 : ℝ) 1)
    (hF : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) F))
    (τ : (f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Ioo (-1 : ℝ) 1 × F) (hτ : ∀ x, ((τ x).1 : ℝ) = f x) :
    IsCollarGluing n f := by
  have h₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  let φ : F ≃ₜ (f ⁻¹' {(0 : ℝ)}) :=
    { toFun := fun y => ⟨(τ.symm (⟨0, h₀⟩, y)).1, (hτ _).symm.trans (by simp)⟩
      invFun := fun x => (τ ⟨x.1, by rw [mem_preimage, x.2]; exact h₀⟩).2
      left_inv := fun y => by simp
      right_inv := fun x => by
        have hx : τ ⟨x.1, by rw [mem_preimage, x.2]; exact h₀⟩ = (⟨0, h₀⟩,
            (τ ⟨x.1, by rw [mem_preimage, x.2]; exact h₀⟩).2) :=
          Prod.ext (Subtype.ext ((hτ _).trans x.2)) rfl
        simp [← hx]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨hF⟩ := hF
  have := hM.1
  have := hM.2.1
  let σ := τ.trans ((Homeomorph.refl _).prodCongr φ)
  exact ⟨hM, h, ⟨inferInstance, inferInstance, ⟨φ.chartedSpace⟩⟩, fun t =>
    ⟨{ toOpenPartialHomeomorph := σ.toOpenPartialHomeomorph
       baseSet := univ
       open_baseSet := isOpen_univ
       source_eq := rfl
       target_eq := by simp
       proj_toFun := fun x _ => Subtype.ext (hτ x) }, mem_univ _⟩⟩

/-- The complement of a ball in a space of dimension at least `2` is connected. -/
theorem isPreconnected_setOf_lt_norm {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected {v : EuclideanSpace ℝ (Fin n) | R < ‖v‖} := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  have hS := isConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin n)) zero_le_one
  have h := (hS.isPreconnected.prod (isPreconnected_Ioi (a := R))).image (fun p => p.2 • p.1)
    (by fun_prop)
  convert h using 1
  ext v
  constructor
  · intro hv
    have hv0 : ‖v‖ ≠ 0 := (hR.trans_lt hv).ne'
    exact ⟨(‖v‖⁻¹ • v, ‖v‖), ⟨by simp [norm_smul, hv0], hv⟩, by simp [smul_smul, hv0]⟩
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have hs' : ‖s‖ = 1 := by simpa using hs
    have ht' : R < t := ht
    simpa [norm_smul, hs', abs_of_nonneg (hR.trans ht'.le)] using ht'

/-- The product of a non-empty compact space with the line is not a disjoint union of disks of
dimension at least `2`: it has two ends in each component. -/
theorem not_nonempty_homeomorph_prod_real {F : Type*} [TopologicalSpace F] [CompactSpace F]
    [Nonempty F] {m n : ℕ} (hn : 2 ≤ n) :
    ¬ Nonempty (F × ℝ ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) := by
  rintro ⟨e⟩
  obtain ⟨x⟩ := ‹Nonempty F›
  have hconst : ∀ (y : F) (s t : ℝ), (e (y, s)).1 = (e (y, t)).1 := fun y s t =>
    (isPreconnected_range (f := fun r => (e (y, r)).1) (by fun_prop)).subsingleton ⟨s, rfl⟩ ⟨t, rfl⟩
  let i := (e (x, 0)).1
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun v => (e.symm (i, v)).2
  have hh : Continuous h := by fun_prop
  -- the level set of `h` over `0` is compact
  have hK : IsCompact {v | h v = 0} := by
    have hG : IsCompact {y : F | (e (y, 0)).1 = i} :=
      (isClosed_discrete {i} |>.preimage (by fun_prop : Continuous fun y => (e (y, 0)).1)).isCompact
    refine (hG.image (f := fun y => (e (y, 0)).2) (by fun_prop)).of_isClosed_subset
      (isClosed_eq hh continuous_const) fun v hv => ?_
    have hv' : e.symm (i, v) = ((e.symm (i, v)).1, 0) := Prod.ext rfl hv
    exact ⟨(e.symm (i, v)).1, by simp [← hv'], by simp [← hv']⟩
  obtain ⟨R, hR, hRK⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ v, h v = 0 → ‖v‖ ≤ R := by
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun v hv => (hR v hv).trans (le_max_left _ _)⟩
  -- the value of `h` along the line through `x`
  have hx : ∀ t, h (e (x, t)).2 = t := fun t => by
    have : ((i, (e (x, t)).2) : Fin m × EuclideanSpace ℝ (Fin n)) = e (x, t) :=
      Prod.ext (hconst x 0 t) rfl
    simp [h, this]
  have hB := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).image hh
  have hmem : ∀ t, ‖(e (x, t)).2‖ ≤ R → t ∈ h '' closedBall 0 R := fun t ht =>
    ⟨(e (x, t)).2, by simpa using ht, hx t⟩
  -- outside the ball `h` has one sign
  by_cases hpos : ∀ v, R < ‖v‖ → 0 < h v
  · obtain ⟨b, hb⟩ := hB.bddBelow
    have := hb (hmem (min 0 (b - 1)) (by
      by_contra! hlt
      have := hpos _ hlt
      rw [hx] at this
      exact absurd this (not_lt.2 (min_le_left _ _))))
    linarith [min_le_right 0 (b - 1)]
  · push Not at hpos
    obtain ⟨v, hv, hv0⟩ := hpos
    obtain ⟨b, hb⟩ := hB.bddAbove
    have := hb (hmem (max 0 (b + 1)) (by
      by_contra! hlt
      obtain ⟨w, hw, hw0⟩ := (isPreconnected_setOf_lt_norm hn hR).intermediate_value hv hlt
        hh.continuousOn ⟨hv0, by rw [hx]; exact le_max_left _ _⟩
      exact absurd (hRK w hw0) (not_le.2 hw)))
    linarith [le_max_right 0 (b + 1)]

/-- A compact space that is a disjoint union of disks of positive dimension is empty. -/
theorem isEmpty_of_homeomorph_of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {m n : ℕ} (hn : 0 < n) (e : X ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) : IsEmpty X := by
  refine ⟨fun x => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := e.compactSpace
  have h := (isCompact_univ (X := Fin m × EuclideanSpace ℝ (Fin n))).image continuous_snd
  rw [image_univ, range_eq_univ.2 fun v => ⟨((e x).1, v), rfl⟩] at h
  exact (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin n))).noncompact_univ h

/-- The open hemisphere of points of the unit sphere of `ℝ^(n+1)` whose coordinate `a.1` is
positive, if `a.2 = 0`, or negative, if `a.2 = 1`. -/
def hemisphere {n : ℕ} (a : Fin (n + 1) × Fin 2) :
    Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨{x | if a.2 = 0 then 0 < x.1 a.1 else x.1 a.1 < 0}, by
    split_ifs
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt (by fun_prop) continuous_const⟩

/-- The sphere `S^n` is a finitary manifold: the intersections of its open hemispheres are empty
or homeomorphic to `ℝ^n`, by central projection. -/
theorem isFinitaryManifold_sphere (n : ℕ) :
    IsFinitaryManifold n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let e : Fin ((n + 1) * 2) ≃ Fin (n + 1) × Fin 2 := finProdFinEquiv.symm
  refine ⟨inferInstance, (n + 1) * 2, fun k => hemisphere (e k), ?_, fun s hs hne => ?_⟩
  · refine top_unique fun x _ => Opens.mem_iSup.2 ?_
    obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ 0 := by
      by_contra! h
      exact Metric.ne_of_mem_sphere x.2 one_ne_zero (PiLp.ext h)
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨e.symm (i, 1), by simpa [hemisphere] using h⟩
    · exact ⟨e.symm (i, 0), by simpa [hemisphere] using h⟩
  · let P : Fin (n + 1) → Prop := fun i => ∃ k ∈ s, e k = (i, 0)
    let Q : Fin (n + 1) → Prop := fun i => ∃ k ∈ s, e k = (i, 1)
    let A : Fin (n + 1) → Set ℝ := fun i => {t | (P i → 0 < t) ∧ (Q i → t < 0)}
    have hmem : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        v ∈ ⋂ k ∈ s, (hemisphere (e k) : Set _) ↔ ∀ i, v.1 i ∈ A i := by
      intro v
      rw [mem_iInter₂]
      refine ⟨fun h i => ⟨?_, ?_⟩, fun h k hk => ?_⟩
      · rintro ⟨k, hk, he⟩
        simpa [hemisphere, he] using h k hk
      · rintro ⟨k, hk, he⟩
        simpa [hemisphere, he] using h k hk
      · change if (e k).2 = 0 then 0 < v.1 (e k).1 else v.1 (e k).1 < 0
        rcases Fin.exists_fin_two.1 ⟨(e k).2, rfl⟩ with he | he
        · rw [if_pos he]
          exact (h (e k).1).1 ⟨k, hk, Prod.ext rfl he⟩
        · rw [if_neg (by rw [he]; decide)]
          exact (h (e k).1).2 ⟨k, hk, Prod.ext rfl he⟩
    have hscale : ∀ i (c t : ℝ), 0 < c → t ∈ A i → c * t ∈ A i := fun i c t hc ht =>
      ⟨fun hP => mul_pos hc (ht.1 hP), fun hQ => mul_neg_of_pos_of_neg hc (ht.2 hQ)⟩
    obtain ⟨x, hx⟩ := hne
    have hxA := (hmem x).1 hx
    obtain ⟨k₀, hk₀⟩ := hs
    let i₀ := (e k₀).1
    -- the sign of the coordinate `i₀`
    obtain ⟨ε, hε, hεA, hεu⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ε ∈ A i₀ ∧ ∀ t ∈ A i₀, t = |t| * ε := by
      rcases Fin.exists_fin_two.1 ⟨(e k₀).2, rfl⟩ with he | he
      · have hP : P i₀ := ⟨k₀, hk₀, Prod.ext rfl he⟩
        have hQ : ¬ Q i₀ := fun h => by
          have h1 := (hxA i₀).1 hP
          have h2 := (hxA i₀).2 h
          linarith
        exact ⟨1, abs_one, ⟨fun _ => one_pos, fun h => (hQ h).elim⟩, fun t ht => by
          rw [abs_of_pos (ht.1 hP), mul_one]⟩
      · have hQ : Q i₀ := ⟨k₀, hk₀, Prod.ext rfl he⟩
        have hP : ¬ P i₀ := fun h => by
          have h1 := (hxA i₀).1 h
          have h2 := (hxA i₀).2 hQ
          linarith
        exact ⟨-1, by simp, ⟨fun h => (hP h).elim, fun _ => by norm_num⟩, fun t ht => by
          rw [abs_of_neg (ht.2 hQ)]
          ring⟩
    have hne0 : ∀ t ∈ A i₀, t ≠ 0 := fun t ht h0 => by
      have h := hεu ε hεA
      rcases Fin.exists_fin_two.1 ⟨(e k₀).2, rfl⟩ with he | he
      · exact absurd (ht.1 ⟨k₀, hk₀, Prod.ext rfl he⟩) (by rw [h0]; exact lt_irrefl _)
      · exact absurd (ht.2 ⟨k₀, hk₀, Prod.ext rfl he⟩) (by rw [h0]; exact lt_irrefl _)
    have hA : ∀ i, Nonempty (A i ≃ₜ ℝ) := fun i =>
      nonempty_homeomorph_sign_conditions (P i) (Q i) (fun _ => Iff.rfl) ⟨_, hxA i⟩
    let φ : ∀ j : Fin n, A (i₀.succAbove j) ≃ₜ ℝ := fun j => (hA _).some
    -- the point of the affine hyperplane with the coordinates `y`
    let w : (∀ j : Fin n, A (i₀.succAbove j)) → EuclideanSpace ℝ (Fin (n + 1)) := fun y =>
      WithLp.toLp 2 (i₀.insertNth ε fun j => (y j : ℝ))
    have hw₀ : ∀ y, w y i₀ = ε := fun y => by simp [w]
    have hw₁ : ∀ y j, w y (i₀.succAbove j) = y j := fun y j => by simp [w]
    have hwA : ∀ y i, w y i ∈ A i := fun y i => by
      induction i using i₀.succAboveCases with
      | x => rw [hw₀]; exact hεA
      | p j => rw [hw₁]; exact (y j).2
    have hwn : ∀ y, w y ≠ 0 := fun y h => by
      have := hw₀ y
      rw [h] at this
      simp only [PiLp.zero_apply] at this
      rw [← this] at hε
      simp at hε
    have hwc : Continuous w := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      induction i using i₀.succAboveCases with
      | x => simpa using continuous_const
      | p j =>
        simp only [Fin.insertNth_apply_succAbove]
        exact continuous_subtype_val.comp (continuous_apply j)
    let ψ : (⋂ k ∈ s, (hemisphere (e k) : Set _) :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ≃ₜ
        (∀ j : Fin n, A (i₀.succAbove j)) :=
      { toFun := fun z j => ⟨|z.1.1 i₀|⁻¹ * z.1.1 (i₀.succAbove j),
          hscale _ _ _ (inv_pos.2 (abs_pos.2 (hne0 _ ((hmem z.1).1 z.2 i₀))))
            ((hmem z.1).1 z.2 _)⟩
        invFun := fun y => ⟨⟨‖w y‖⁻¹ • w y, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.2 (hwn y))]⟩,
          (hmem _).2 fun i => hscale _ _ _ (inv_pos.2 (norm_pos_iff.2 (hwn y))) (hwA y i)⟩
        left_inv := fun z => by
          have hz₀ := hne0 _ ((hmem z.1).1 z.2 i₀)
          have hz : ∀ y : ∀ j : Fin n, A (i₀.succAbove j),
              (∀ j, (y j : ℝ) = |z.1.1 i₀|⁻¹ * z.1.1 (i₀.succAbove j)) →
                w y = |z.1.1 i₀|⁻¹ • z.1.1 := fun y hy => PiLp.ext fun i => by
            induction i using i₀.succAboveCases with
            | x =>
              rw [hw₀, PiLp.smul_apply, smul_eq_mul]
              conv_rhs => rw [hεu _ ((hmem z.1).1 z.2 i₀), abs_mul, hε, mul_one, abs_abs]
              rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hz₀), one_mul]
            | p j => rw [hw₁, hy, PiLp.smul_apply, smul_eq_mul]
          refine Subtype.ext (Subtype.ext ?_)
          dsimp only
          rw [hz _ fun _ => rfl, norm_smul, norm_inv, norm_eq_of_mem_sphere z.1, mul_one,
            inv_inv, Real.norm_eq_abs, abs_abs, smul_smul, mul_inv_cancel₀ (abs_ne_zero.2 hz₀),
            one_smul]
        right_inv := fun y => funext fun j => Subtype.ext <| by
          dsimp only
          rw [PiLp.smul_apply, PiLp.smul_apply, hw₀, hw₁, smul_eq_mul, smul_eq_mul, abs_mul, hε,
            mul_one, abs_inv, abs_norm, inv_inv, ← mul_assoc,
            mul_inv_cancel₀ (norm_ne_zero_iff.2 (hwn y)), one_mul]
        continuous_toFun := continuous_pi fun j => Continuous.subtype_mk
          (((by fun_prop : Continuous fun z : (⋂ k ∈ s, (hemisphere (e k) : Set _) :
            Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) => |z.1.1 i₀|).inv₀
              fun z => abs_ne_zero.2 (hne0 _ ((hmem z.1).1 z.2 i₀))).mul (by fun_prop)) _
        continuous_invFun := continuous_induced_rng.2 (continuous_induced_rng.2
          ((hwc.norm.inv₀ fun y => norm_ne_zero_iff.2 (hwn y)).smul hwc)) }
    exact ⟨ψ.trans ((Homeomorph.piCongrRight φ).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph)⟩

/-- The height function of the sphere `S^(n+1)`, its first coordinate. -/
def sphereHeight (n : ℕ) : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, ℝ) :=
  ⟨fun x => x.1 0, by fun_prop⟩

/-- The coordinates of a point of `ℝ^(n+1)` other than the first. -/
def coordTail {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => x i.succ

theorem continuous_coordTail {n : ℕ} : Continuous (coordTail (n := n)) := by
  unfold coordTail
  fun_prop

theorem norm_sq_eq_add_coordTail {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖x‖ ^ 2 = x 0 ^ 2 + ‖coordTail x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, coordTail]

/-- The height function is a collar-gluing of the sphere `S^(n+1)` along its equator `S^n`. -/
theorem isCollarGluing_sphereHeight (n : ℕ) : IsCollarGluing (n + 1) (sphereHeight n) ∧
    Nonempty ((sphereHeight n ⁻¹' {(0 : ℝ)}) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have hx : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      ‖coordTail x.1‖ ^ 2 = 1 - sphereHeight n x ^ 2 := fun x => by
    have h := norm_sq_eq_add_coordTail x.1
    rw [norm_eq_of_mem_sphere x, one_pow] at h
    exact (sub_eq_of_eq_add' h).symm
  have hn : ∀ x : sphereHeight n ⁻¹' Ioo (-1 : ℝ) 1, ‖coordTail x.1.1‖ ≠ 0 := fun x h => by
    have h1 := hx x.1
    rw [h] at h1
    nlinarith [x.2.1, x.2.2]
  let c : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 2)) := fun t v =>
    WithLp.toLp 2 (Fin.cons t v : Fin (n + 2) → ℝ)
  have hc₀ : ∀ t v, c t v 0 = t := fun t v => rfl
  have hc₁ : ∀ t v, coordTail (c t v) = v := fun t v => rfl
  have hcc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => c p.1 p.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    induction i using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => p.2 i)
  have hs : ∀ (t : Ioo (-1 : ℝ) 1) (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      c t (√(1 - t.1 ^ 2) • y.1) ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := fun t y => by
    have h : 0 ≤ 1 - t.1 ^ 2 := by nlinarith [t.2.1, t.2.2]
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_sq_eq_add_coordTail, hc₀, hc₁, norm_smul, norm_eq_of_mem_sphere y, mul_one,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt h]
    ring
  let τ : (sphereHeight n ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ
      Ioo (-1 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    { toFun := fun x => (⟨sphereHeight n x.1, x.2⟩, ⟨‖coordTail x.1.1‖⁻¹ • coordTail x.1.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn x)]⟩)
      invFun := fun y => ⟨⟨c y.1 (√(1 - y.1.1 ^ 2) • y.2.1), hs y.1 y.2⟩, y.1.2⟩
      left_inv := fun x => by
        refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
        induction i using Fin.cases with
        | zero => rfl
        | succ i =>
          change √(1 - sphereHeight n x.1 ^ 2) * (‖coordTail x.1.1‖⁻¹ * x.1.1 i.succ) = _
          rw [← hx, Real.sqrt_sq (norm_nonneg _), ← mul_assoc, mul_inv_cancel₀ (hn x), one_mul]
      right_inv := fun y => by
        have h : 0 < 1 - y.1.1 ^ 2 := by nlinarith [y.1.2.1, y.1.2.2]
        refine Prod.ext rfl (Subtype.ext ?_)
        dsimp only
        rw [hc₁, norm_smul, norm_eq_of_mem_sphere y.2, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), smul_smul,
          inv_mul_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]
      continuous_toFun := by
        have h : Continuous fun x : sphereHeight n ⁻¹' Ioo (-1 : ℝ) 1 => coordTail x.1.1 :=
          continuous_coordTail.comp (by fun_prop)
        exact (Continuous.subtype_mk (by fun_prop) _).prodMk
          (continuous_induced_rng.2 ((h.norm.inv₀ hn).smul h))
      continuous_invFun := continuous_induced_rng.2 (continuous_induced_rng.2
        (hcc.comp (by fun_prop : Continuous fun y : Ioo (-1 : ℝ) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            ((y.1.1, √(1 - y.1.1 ^ 2) • y.2.1) : ℝ × EuclideanSpace ℝ (Fin (n + 1)))))) }
  have hrank : ∀ m : ℕ, Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    fun m => ⟨by simp⟩
  have := hrank n
  have := hrank (n + 1)
  have hcol : IsCollarGluing (n + 1) (sphereHeight n) :=
    isCollarGluing_of_homeomorph_prod _
      ⟨inferInstance, inferInstance, ⟨EuclideanSpace.instChartedSpaceSphere⟩⟩
      (fun x => by
        have h := hx x
        have h1 := sq_nonneg ‖coordTail x.1‖
        exact abs_le.1 (abs_le_of_sq_le_sq (by nlinarith) zero_le_one))
      ⟨EuclideanSpace.instChartedSpaceSphere (n := n)⟩ τ fun _ => rfl
  have hs₀ : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      c 0 y.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := fun y => by
    simpa using hs ⟨0, by norm_num, by norm_num⟩ y
  exact ⟨hcol, ⟨
    { toFun := fun x => ⟨coordTail x.1.1, by
        have h := hx x.1
        rw [show sphereHeight n x.1 = 0 from x.2] at h
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, h]
        norm_num⟩
      invFun := fun y => ⟨⟨c 0 y.1, hs₀ y⟩, rfl⟩
      left_inv := fun x => by
        refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
        induction i using Fin.cases with
        | zero => exact x.2.symm
        | succ i => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_induced_rng.2 (continuous_coordTail.comp
        (continuous_subtype_val.comp continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.2 (continuous_induced_rng.2
        (hcc.comp (continuous_const.prodMk continuous_subtype_val))) }⟩⟩

/-- The sphere without a point is homeomorphic to Euclidean space. -/
theorem nonempty_homeomorph_sphere_compl_singleton (n : ℕ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Nonempty (({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ≃ₜ
      EuclideanSpace ℝ (Fin n)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have e := (stereographic' n p).toHomeomorphSourceTarget
  rw [stereographic'_source, stereographic'_target] at e
  exact ⟨e.trans (Homeomorph.Set.univ _)⟩

/-- The two pieces of the height function of the sphere are the complements of the poles. -/
theorem exists_sphereHeight_preimage_eq (n : ℕ) :
    (∃ p, sphereHeight n ⁻¹' Ico (-1 : ℝ) 1 = {p}ᶜ) ∧
      ∃ q, sphereHeight n ⁻¹' Ioc (-1 : ℝ) 1 = {q}ᶜ := by
  have hf := (isCollarGluing_sphereHeight n).1.2.1
  have key : ∀ r : ℝ, |r| = 1 → ∃ p, ∀ x, sphereHeight n x = r ↔ x = p := fun r hr => by
    have hp : EuclideanSpace.single 0 r ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := by
      simpa using hr
    refine ⟨⟨_, hp⟩, fun x => ⟨fun h => ?_, fun h => by rw [h]; simp [sphereHeight]⟩⟩
    have h1 := norm_sq_eq_add_coordTail x.1
    rw [norm_eq_of_mem_sphere x, show x.1 0 = r from h, ← sq_abs r, hr, left_eq_add,
      sq_eq_zero_iff, norm_eq_zero] at h1
    refine Subtype.ext (PiLp.ext fun i => ?_)
    induction i using Fin.cases with
    | zero => simpa [sphereHeight] using h
    | succ i => simpa [coordTail] using congrFun (congrArg WithLp.ofLp h1) i
  obtain ⟨p, hp⟩ := key 1 abs_one
  obtain ⟨q, hq⟩ := key (-1) (by simp)
  refine ⟨⟨p, ?_⟩, q, ?_⟩ <;> ext x
  · rw [mem_compl_singleton_iff, ne_eq, ← hp]
    exact ⟨fun h => h.2.ne, fun h => ⟨(hf x).1, lt_of_le_of_ne (hf x).2 h⟩⟩
  · rw [mem_compl_singleton_iff, ne_eq, ← hq]
    exact ⟨fun h => h.1.ne', fun h => ⟨lt_of_le_of_ne (hf x).1 (Ne.symm h), (hf x).2⟩⟩

end FurtherTheory
