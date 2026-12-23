/-
The vertex model of a bifold: space over the quotient by the Klein four-group.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.Bifold
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# The vertex of a web as a bifold

The Klein four-group of even sign changes of three axes has three invariants, `x₀² - x₁²`,
`x₁² - x₂²` and `x₀ x₁ x₂`.  They identify the orbit space with `ℝ³`, and carry the points with a
non-trivial stabiliser, the three axes, onto three coplanar rays from the origin.  So space with
such a tripod is a bifold with one chart.

## Main definitions

* `InstantonWeb.VertexModel.tripod`: the three rays.
* `InstantonWeb.VertexModel.vertexAtlas`: the bifold.
-/

noncomputable section

namespace InstantonWeb.VertexModel

open scoped Manifold ContDiff Topology
open Set Filter FlatModel

/-- The three invariants of the even sign changes. -/
def invariants (x : Coord 3) : Coord 3 :=
  pt (x 0 ^ 2 - x 1 ^ 2) (x 1 ^ 2 - x 2 ^ 2) (x 0 * x 1 * x 2)

/-- Three coplanar rays from the origin. -/
def tripod : Set (Coord 3) :=
  {p | p 2 = 0 ∧ ((p 1 = 0 ∧ 0 ≤ p 0) ∨ (p 0 = 0 ∧ p 1 ≤ 0) ∨ (p 0 + p 1 = 0 ∧ 0 ≤ p 1))}

/-- The half turn about the axis `k`. -/
def halfTurnAt (k : Fin 3) : Fin 3 → ℤˣ := fun l => if l = k then 1 else -1

theorem mem_signGroup_iff {s : Fin 3 → ℤˣ} :
    s ∈ signGroup (Finset.univ : Finset (Fin 3)) ↔ ∏ k, s k = 1 :=
  ⟨fun h => h.2, fun h => ⟨fun k hk => absurd (Finset.mem_univ k) hk, h⟩⟩

theorem halfTurnAt_mem (k : Fin 3) :
    halfTurnAt k ∈ signGroup (Finset.univ : Finset (Fin 3)) := by
  rw [mem_signGroup_iff]
  revert k
  decide

theorem mem_signGroup_cases {s : Fin 3 → ℤˣ}
    (h : s ∈ signGroup (Finset.univ : Finset (Fin 3))) : s = 1 ∨ ∃ k, s = halfTurnAt k := by
  rw [mem_signGroup_iff] at h
  revert s
  decide

/-- The free points have at most one coordinate zero. -/
theorem isFree_iff (x : Coord 3) :
    IsFree (Finset.univ : Finset (Fin 3)) x ↔
      ¬ ((x 1 = 0 ∧ x 2 = 0) ∨ (x 0 = 0 ∧ x 2 = 0) ∨ (x 0 = 0 ∧ x 1 = 0)) := by
  constructor
  · intro h h'
    have key : ∀ k, (∀ l, l ≠ k → x l = 0) → False := fun k hk => by
      have e := congrFun (h _ (halfTurnAt_mem k) (coord_ext fun l => by
        by_cases hl : l = k
        · simp [halfTurnAt, hl]
        · simp [halfTurnAt, hl, hk l hl])) (k + 1)
      revert e
      clear hk
      revert k
      decide
    rcases h' with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact key 0 fun l hl => by fin_cases l <;> first | exact absurd rfl hl | exact a | exact b
    · exact key 1 fun l hl => by fin_cases l <;> first | exact absurd rfl hl | exact a | exact b
    · exact key 2 fun l hl => by fin_cases l <;> first | exact absurd rfl hl | exact a | exact b
  · intro h s hs he
    rcases mem_signGroup_cases hs with rfl | ⟨k, rfl⟩
    · rfl
    · have hz : ∀ l, l ≠ k → x l = 0 := fun l hl => by
        have := congrArg (fun y : Coord 3 => y l) he
        simp [halfTurnAt, hl] at this
        linarith
      refine absurd ?_ h
      fin_cases k
      · exact Or.inl ⟨hz 1 (by decide), hz 2 (by decide)⟩
      · exact Or.inr (Or.inl ⟨hz 0 (by decide), hz 2 (by decide)⟩)
      · exact Or.inr (Or.inr ⟨hz 0 (by decide), hz 1 (by decide)⟩)

theorem sum_sq_pos {x : Coord 3} (h : IsFree (Finset.univ : Finset (Fin 3)) x) :
    0 < (x 0 * x 1) ^ 2 + (x 1 * x 2) ^ 2 + (x 0 * x 2) ^ 2 := by
  by_contra hn
  refine (isFree_iff x).1 h ?_
  have h01 : x 0 * x 1 = 0 := by nlinarith [sq_nonneg (x 1 * x 2), sq_nonneg (x 0 * x 2)]
  have h12 : x 1 * x 2 = 0 := by nlinarith [sq_nonneg (x 0 * x 1), sq_nonneg (x 0 * x 2)]
  have h02 : x 0 * x 2 = 0 := by nlinarith [sq_nonneg (x 1 * x 2), sq_nonneg (x 0 * x 1)]
  rcases mul_eq_zero.1 h01 with a | a <;> rcases mul_eq_zero.1 h12 with b | b <;>
    rcases mul_eq_zero.1 h02 with c | c <;> simp_all

theorem invariants_mem_tripod (x : Coord 3) :
    invariants x ∈ tripod ↔ ¬ IsFree (Finset.univ : Finset (Fin 3)) x := by
  rw [isFree_iff, not_not]
  simp only [tripod, mem_ofPred_eq, invariants, pt_zero, pt_one, pt_two]
  constructor
  · rintro ⟨h2, h⟩
    rcases mul_eq_zero.1 h2 with h01 | h2
    · rcases mul_eq_zero.1 h01 with a | a <;> simp only [a] at h ⊢
      · rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
        · right; right; exact ⟨trivial, by nlinarith⟩
        · right; right; exact ⟨trivial, by nlinarith⟩
        · right; left; exact ⟨trivial, by nlinarith⟩
      · rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
        · left; exact ⟨trivial, by nlinarith⟩
        · right; right; exact ⟨by nlinarith, trivial⟩
        · left; exact ⟨trivial, by nlinarith⟩
    · simp only [h2] at h ⊢
      rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
      · left; exact ⟨by nlinarith, trivial⟩
      · left; exact ⟨by nlinarith, trivial⟩
      · right; left; exact ⟨by nlinarith, trivial⟩
  · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;> refine ⟨by simp [a, b], ?_⟩
    · exact Or.inl ⟨by simp [a, b], by nlinarith [sq_nonneg (x 0)]⟩
    · exact Or.inr (Or.inr ⟨by simp [a, b], by nlinarith [sq_nonneg (x 1)]⟩)
    · exact Or.inr (Or.inl ⟨by simp [a, b], by nlinarith [sq_nonneg (x 2)]⟩)

/-- The orbits are the fibres of the invariants. -/
theorem invariants_eq_iff (x y : Coord 3) :
    invariants x = invariants y ↔
      ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), y = signAct s x := by
  constructor
  · intro h
    have ha : x 0 ^ 2 - x 1 ^ 2 = y 0 ^ 2 - y 1 ^ 2 := congrArg (fun p : Coord 3 => p 0) h
    have hb : x 1 ^ 2 - x 2 ^ 2 = y 1 ^ 2 - y 2 ^ 2 := congrArg (fun p : Coord 3 => p 1) h
    have hc : x 0 * x 1 * x 2 = y 0 * y 1 * y 2 := congrArg (fun p : Coord 3 => p 2) h
    have mono : ∀ u v w u' v' w' : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w → u < u' → v < v' → w < w' →
        u * v * w < u' * v' * w' := fun u v w u' v' w' hu hv hw h1 h2 h3 =>
      mul_lt_mul'' (mul_lt_mul'' h1 h2 hu hv) h3 (mul_nonneg hu hv) hw
    have e1 : x 1 ^ 2 = y 1 ^ 2 := by
      have hp : x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 = y 0 ^ 2 * y 1 ^ 2 * y 2 ^ 2 := by
        rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, hc]
      rcases lt_trichotomy (x 1 ^ 2) (y 1 ^ 2) with hlt | he | hlt
      · exact absurd hp (mono _ _ _ _ _ _ (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
          (by linarith) hlt (by linarith)).ne
      · exact he
      · exact absurd hp (mono _ _ _ _ _ _ (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
          (by linarith) hlt (by linarith)).ne'
    have hsq : ∀ k, y k ^ 2 = x k ^ 2 := fun k => by fin_cases k <;> simp <;> linarith
    have hσ : ∀ k, ∃ e : ℤˣ, y k = ((e : ℤ) : ℝ) * x k := fun k => by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq k) with e | e
      · exact ⟨1, by simp [e]⟩
      · exact ⟨-1, by simp [e]⟩
    choose σ hσ using hσ
    rcases Int.units_eq_one_or (∏ k, σ k) with hp | hp
    · exact ⟨σ, mem_signGroup_iff.2 hp, coord_ext hσ⟩
    · have hR : (((σ 0 : ℤ) : ℝ) * (σ 1 : ℤ)) * (σ 2 : ℤ) = -1 := by
        rw [Fin.prod_univ_three] at hp
        have h' : ((σ 0 : ℤ) * (σ 1 : ℤ)) * (σ 2 : ℤ) = -1 := by
          rw [← Units.val_mul, ← Units.val_mul, hp]
          rfl
        exact_mod_cast h'
      obtain ⟨k, hk⟩ : ∃ k, x k = 0 := by
        have h0 : x 0 * x 1 * x 2 = 0 := by
          have : y 0 * y 1 * y 2 = -(x 0 * x 1 * x 2) := by
            rw [hσ 0, hσ 1, hσ 2]
            linear_combination (x 0 * x 1 * x 2) * hR
          linarith
        rcases mul_eq_zero.1 h0 with h01 | h2
        · exact (mul_eq_zero.1 h01).elim (fun e => ⟨0, e⟩) fun e => ⟨1, e⟩
        · exact ⟨2, h2⟩
      refine ⟨Function.update σ k (-σ k), mem_signGroup_iff.2 ?_, coord_ext fun l => ?_⟩
      · rw [Fin.prod_univ_three] at hp ⊢
        fin_cases k <;> simp [hp]
      · rcases eq_or_ne l k with rfl | hl
        · simp [hσ l, hk]
        · simp [hσ l, hl]
  · rintro ⟨s, hs, rfl⟩
    rcases mem_signGroup_cases hs with rfl | ⟨k, rfl⟩
    · simp
    · refine coord_ext fun l => ?_
      fin_cases l <;> fin_cases k <;> simp [invariants, halfTurnAt]

/-- Every point is a value of the invariants. -/
theorem invariants_surjective : Function.Surjective invariants := fun p => by
  set m := max 0 (max (-p 0) (p 1)) with hm
  let f : ℝ → ℝ := fun u => u * (u + p 0) * (u - p 1)
  have h0 : 0 ≤ m := le_max_left _ _
  have h1 : -p 0 ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : p 1 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hfm : f m = 0 := by
    rcases max_choice 0 (max (-p 0) (p 1)) with e | e
    · have hm0 : m = 0 := hm.trans e
      simp [f, hm0]
    · rcases max_choice (-p 0) (p 1) with e' | e'
      · have hm0 : m = -p 0 := hm.trans (e.trans e')
        simp [f, hm0]
      · have hm0 : m = p 1 := hm.trans (e.trans e')
        simp [f, hm0]
  set c := |p 2| with hc
  have hge : p 2 ^ 2 ≤ f (m + c + 1) := by
    have hc0 : 0 ≤ c := abs_nonneg _
    calc p 2 ^ 2 = c ^ 2 := (sq_abs _).symm
      _ ≤ (c + 1) * (c + 1) * (c + 1) := by nlinarith [sq_nonneg c]
      _ ≤ f (m + c + 1) := by
        simp only [f]
        apply mul_le_mul _ (by linarith) (by positivity) (by nlinarith)
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc (f := f) (a := m) (b := m + c + 1)
    (by linarith [abs_nonneg (p 2)]) (by fun_prop)
    (show p 2 ^ 2 ∈ Icc (f m) (f (m + c + 1)) from ⟨hfm ▸ sq_nonneg _, hge⟩)
  have ua : 0 ≤ u + p 0 := by linarith [hu.1]
  have ub : 0 ≤ u - p 1 := by linarith [hu.1]
  have u0 : 0 ≤ u := h0.trans hu.1
  let z := Real.sqrt (u - p 1)
  have hprod : (Real.sqrt (u + p 0) * Real.sqrt u * z) ^ 2 = p 2 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ua, Real.sq_sqrt u0, Real.sq_sqrt ub, ← hfu]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hprod with e | e
  · exact ⟨pt (Real.sqrt (u + p 0)) (Real.sqrt u) z, coord_ext fun k => by
      fin_cases k <;> simp [invariants, z, Real.sq_sqrt ua, Real.sq_sqrt u0, Real.sq_sqrt ub] <;>
        linarith⟩
  · exact ⟨pt (Real.sqrt (u + p 0)) (Real.sqrt u) (-z), coord_ext fun k => by
      fin_cases k <;> simp [invariants, z, Real.sq_sqrt ua, Real.sq_sqrt u0, Real.sq_sqrt ub] <;>
        linarith⟩

theorem contDiff_coord (k : Fin 3) : ContDiff ℝ ∞ fun x : Coord 3 => x k :=
  contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)

theorem contDiff_invariants : ContDiff ℝ ∞ invariants := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact ((contDiff_coord 0).pow 2).sub ((contDiff_coord 1).pow 2)
  · exact ((contDiff_coord 1).pow 2).sub ((contDiff_coord 2).pow 2)
  · exact ((contDiff_coord 0).mul (contDiff_coord 1)).mul (contDiff_coord 2)

/-- A bounded set of values comes from a bounded set. -/
theorem isProperMap_invariants : IsProperMap invariants := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨contDiff_invariants.continuous, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine Metric.isCompact_of_isClosed_isBounded
    (hK.isClosed.preimage contDiff_invariants.continuous) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Coord 3)) (r := 11 * |R| + 5)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  have hb : ∀ k, |invariants x k| ≤ |R| := fun k =>
    ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ k)).trans
      ((mem_closedBall_zero_iff.1 (hR hx)).trans (le_abs_self R))
  obtain ⟨a1, a2⟩ := abs_le.1 (hb 0)
  obtain ⟨b1, b2⟩ := abs_le.1 (hb 1)
  obtain ⟨c1, c2⟩ := abs_le.1 (hb 2)
  simp only [invariants, pt_zero, pt_one, pt_two] at a1 a2 b1 b2 c1 c2
  have hR0 := abs_nonneg R
  have key : x 1 ^ 2 ≤ 2 * |R| + 1 := by
    by_contra hgt
    have e : (x 0 * x 1 * x 2) ^ 2 = x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 := by ring
    have big : (|R| + 1) * (|R| + 1) * 1 < x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 :=
      mul_lt_mul'' (mul_lt_mul'' (by nlinarith) (by nlinarith) (by linarith) (by linarith))
        (by nlinarith) (by positivity) one_pos.le
    nlinarith
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith

theorem isOpen_image_invariants {U : Set (Coord 3)} (hU : IsOpen U) :
    IsOpen (invariants '' U) := by
  have hV : IsOpen (invariants ⁻¹' (invariants '' U)) := by
    have e : invariants ⁻¹' (invariants '' U) =
        ⋃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), signAct s ⁻¹' U := by
      ext x
      simp only [mem_preimage, mem_image, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨u, hu, he⟩
        obtain ⟨s, hs, rfl⟩ := (invariants_eq_iff x u).1 he.symm
        exact ⟨s, hs, hu⟩
      · rintro ⟨s, hs, hu⟩
        exact ⟨_, hu, ((invariants_eq_iff x _).2 ⟨s, hs, rfl⟩).symm⟩
    rw [e]
    exact isOpen_biUnion fun s _ => hU.preimage
      ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k => continuous_const.mul (PiLp.continuous_apply 2 _ k)))
  have hc : IsClosed (invariants '' (invariants ⁻¹' (invariants '' U)ᶜ)) :=
    isProperMap_invariants.isClosedMap _ (by simpa using hV.isClosed_compl)
  rw [image_preimage_eq _ invariants_surjective] at hc
  exact isClosed_compl_iff.1 hc

theorem fderiv_invariants (x v : Coord 3) :
    fderiv ℝ invariants x v =
      pt (2 * x 0 * v 0 - 2 * x 1 * v 1) (2 * x 1 * v 1 - 2 * x 2 * v 2)
        (x 1 * x 2 * v 0 + x 0 * x 2 * v 1 + x 0 * x 1 * v 2) := by
  have c : ∀ k : Fin 3, HasFDerivAt (fun x : Coord 3 => x k)
      (EuclideanSpace.proj k : Coord 3 →L[ℝ] ℝ) x := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hd := (contDiff_invariants.differentiable (by simp) x).hasFDerivAt
  have key : ∀ k, fderiv ℝ (fun y => invariants y k) x v = fderiv ℝ invariants x v k := fun k =>
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hd).fderiv) v
  refine coord_ext fun k => ?_
  rw [← key k]
  fin_cases k
  · have e : HasFDerivAt (fun y => invariants y 0) _ x := ((c 0).pow 2).sub ((c 1).pow 2)
    simp [e.fderiv]
  · have e : HasFDerivAt (fun y => invariants y 1) _ x := ((c 1).pow 2).sub ((c 2).pow 2)
    simp [e.fderiv]
  · have e : HasFDerivAt (fun y => invariants y 2) _ x := ((c 0).mul (c 1)).mul (c 2)
    simp [e.fderiv]
    ring

/-- Space with a tripod is a bifold, through the invariants of the Klein four-group. -/
def vertexAtlas : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) tripod where
  Index := Unit
  axes _ := Finset.univ
  card_axes _ := by simp
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart _ := invariants
  continuousOn_chart _ := contDiff_invariants.continuous.continuousOn
  isOpen_image _ _ hU _ := isOpen_image_invariants hU
  chart_eq_iff _ x _ y _ := invariants_eq_iff x y
  chart_mem_iff _ x _ := invariants_mem_tripod x
  exists_chart p := (invariants_surjective p).elim fun x hx => ⟨(), x, mem_univ _, hx⟩
  contMDiffAt_chart _ _ _ _ := contMDiffAt_iff_contDiffAt.2 contDiff_invariants.contDiffAt
  bijective_mfderiv _ x _ hx := by
    rw [mfderiv_eq_fderiv]
    change Function.Bijective (fderiv ℝ invariants x)
    have inj : Function.Injective (fderiv ℝ invariants x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [fderiv_invariants] at hv
      have e0 := congrArg (fun y : Coord 3 => y 0) hv
      have e1 := congrArg (fun y : Coord 3 => y 1) hv
      have e2 := congrArg (fun y : Coord 3 => y 2) hv
      simp at e0 e1 e2
      have hD := sum_sq_pos hx
      have f0 : ((x 0 * x 1) ^ 2 + (x 1 * x 2) ^ 2 + (x 0 * x 2) ^ 2) * v 0 = 0 := by
        linear_combination (x 1 * x 2) * e2 + (x 0 * x 2 ^ 2 / 2 + x 0 * x 1 ^ 2 / 2) * e0 +
          (x 0 * x 1 ^ 2 / 2) * e1
      have f1 : ((x 0 * x 1) ^ 2 + (x 1 * x 2) ^ 2 + (x 0 * x 2) ^ 2) * v 1 = 0 := by
        linear_combination (x 0 * x 2) * e2 - (x 1 * x 2 ^ 2 / 2) * e0 +
          (x 0 ^ 2 * x 1 / 2) * e1
      have f2 : ((x 0 * x 1) ^ 2 + (x 1 * x 2) ^ 2 + (x 0 * x 2) ^ 2) * v 2 = 0 := by
        linear_combination (x 0 * x 1) * e2 - (x 1 ^ 2 * x 2 / 2) * e0 -
          (x 2 * x 1 ^ 2 / 2 + x 2 * x 0 ^ 2 / 2) * e1
      refine coord_ext fun k => ?_
      fin_cases k
      · simpa using (mul_eq_zero.1 f0).resolve_left hD.ne'
      · simpa using (mul_eq_zero.1 f1).resolve_left hD.ne'
      · simpa using (mul_eq_zero.1 f2).resolve_left hD.ne'
    exact ⟨inj, (fderiv ℝ invariants x).toLinearMap.injective_iff_surjective.1 inj⟩
  exists_lift _ _ x _ y _ h := by
    obtain ⟨s, hs, e⟩ := (invariants_eq_iff x y).1 h
    refine ⟨univ, signAct s, isOpen_univ, mem_univ _, subset_rfl, e.symm, fun _ _ => mem_univ _,
      ?_, fun r _ => ((invariants_eq_iff r _).2 ⟨s, hs, rfl⟩).symm⟩
    exact contDiffOn_euclidean.2 fun k => contDiffOn_const.mul (contDiff_coord k).contDiffOn

end InstantonWeb.VertexModel
