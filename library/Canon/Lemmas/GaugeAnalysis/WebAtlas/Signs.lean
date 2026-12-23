/-
Sign changes of three coordinates: free points, their density, and signs of functions on them.
-/
import Canon.InstantonFloer.Webs.Bifold
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.GaugeAnalysis.WebAtlas.LocalDiffeo
import Canon.Lemmas.GaugeAnalysis.BifoldSigns

/-!
# Free points of the local groups of a bifold

A point is free for the even sign changes of the axes in `S` exactly when at most one of these
coordinates vanishes.  Free points are dense, and in a convex set which every single sign change
of an axis in `S` preserves they are connected enough: a continuous function without zeros on
them has a constant sign.

## Main results

* `GaugeAnalysis.WebAtlas.isFree_iff`: the free points.
* `GaugeAnalysis.WebAtlas.pos_of_pos`: signs on the free points of a symmetric convex set.
-/

open scoped ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis.WebAtlas

theorem sign_cast (u : ℤˣ) : ((u : ℤ) : ℝ) = 1 ∨ ((u : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem sign_mul_self' (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases sign_cast u with h | h <;> simp [h]

/-- The free points: at most one coordinate among the axes vanishes. -/
theorem isFree_iff {n : ℕ} {S : Finset (Fin n)} {x : Coord n} :
    IsFree S x ↔ ∀ i ∈ S, ∀ j ∈ S, x i = 0 → x j = 0 → i = j := by
  classical
  constructor
  · intro h i hi j hj xi xj
    by_contra hne
    have hs : Pi.mulSingle i (-1) * Pi.mulSingle j (-1) ∈ signGroup S := by
      refine ⟨fun k hk => ?_, by simp [Finset.prod_mul_distrib]⟩
      have hki : k ≠ i := fun e => hk (e ▸ hi)
      have hkj : k ≠ j := fun e => hk (e ▸ hj)
      simp [hki, hkj]
    have hfix := h _ hs (PiLp.ext fun k => by
      by_cases e : k = i
      · subst e; simp [signAct, xi]
      · by_cases e' : k = j
        · subst e'; simp [signAct, xj]
        · simp [signAct, e, e'])
    have := congrFun hfix i
    simp [hne] at this
  · intro h s hs hx
    have hz : ∀ k, s k = -1 → x k = 0 ∧ k ∈ S := by
      intro k hk
      refine ⟨?_, by_contra fun hkS => by simp [hs.1 k hkS] at hk⟩
      have := congrArg (fun y : Coord n => y k) hx
      simp [signAct, hk] at this
      linarith
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hi' : s i = -1 := (Int.units_eq_one_or _).resolve_left hi
    have hp : ∏ k, s k = s i := Finset.prod_eq_single i (fun k _ hki => by
      rcases Int.units_eq_one_or (s k) with e | e
      · exact e
      · exact absurd (h i (hz i hi').2 k (hz k e).2 (hz i hi').1 (hz k e).1).symm hki)
      (fun hi0 => absurd (Finset.mem_univ i) hi0)
    exact hi (hp.symm.trans hs.2)

theorem isFree_of_ne_zero {S : Finset (Fin 3)} {x : E3} (h : ∀ k, x k ≠ 0) : IsFree S x :=
  isFree_iff.2 fun i _ _ _ e => absurd e (h i)

/-- Sign changes keep the free points free. -/
theorem isFree_signAct {S : Finset (Fin 3)} (s : Fin 3 → ℤˣ) {x : E3} :
    IsFree S (signAct s x) ↔ IsFree S x := by
  simp [isFree_iff]

theorem signAct_signAct (s t : Fin 3 → ℤˣ) (x : E3) :
    signAct s (signAct t x) = signAct (s * t) x :=
  coord_ext fun k => by simp [mul_assoc]

theorem signAct_self (s : Fin 3 → ℤˣ) (x : E3) : signAct s (signAct s x) = x :=
  coord_ext fun k => by simp [← mul_assoc, sign_mul_self']

theorem signGroup_mul {S : Finset (Fin 3)} {s t : Fin 3 → ℤˣ} (hs : s ∈ signGroup S)
    (ht : t ∈ signGroup S) : s * t ∈ signGroup S :=
  ⟨fun k hk => by simp [hs.1 k hk, ht.1 k hk],
    by rw [show (∏ k, (s * t) k) = (∏ k, s k) * ∏ k, t k from Finset.prod_mul_distrib, hs.2, ht.2,
      one_mul]⟩

/-- A sign change as a linear automorphism of three-space. -/
def signEquiv (s : Fin 3 → ℤˣ) : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := signAct s
      invFun := signAct s
      left_inv := signAct_self s
      right_inv := signAct_self s
      map_add' := fun x y => coord_ext fun k => by simp [mul_add]
      map_smul' := fun c x => coord_ext fun k => by simp [mul_left_comm] }

@[simp] theorem signEquiv_apply (s : Fin 3 → ℤˣ) (x : E3) : signEquiv s x = signAct s x := rfl

theorem fderiv_signAct (s : Fin 3 → ℤˣ) (x : E3) :
    fderiv ℝ (signAct s : E3 → E3) x = (signEquiv s : E3 →L[ℝ] E3) :=
  (signEquiv s).fderiv

theorem isDiffeoAt_signAct (s : Fin 3 → ℤˣ) (x : E3) :
    IsDiffeoAt (signAct s : E3 → E3) x :=
  IsDiffeoAt.of_linear (signEquiv s)

theorem jacobian_signAct_orth (s : Fin 3 → ℤˣ) (x : E3) :
    (jacobian (signAct s) x)ᵀ * jacobian (signAct s) x = 1 := by
  simp [jacobian_signAct, Matrix.diagonal_mul_diagonal, sign_mul_self']

theorem det_jacobian_signAct {S : Finset (Fin 3)} {s : Fin 3 → ℤˣ} (hs : s ∈ signGroup S)
    (x : E3) : (jacobian (signAct s) x).det = 1 := by
  rw [jacobian_signAct, Matrix.det_diagonal]
  have := hs.2
  have e : ((∏ k, s k : ℤˣ) : ℤ) = 1 := by rw [this]; rfl
  rw [Units.coe_prod] at e
  exact_mod_cast e

/-- Points with no zero coordinate are dense. -/
theorem dense_ne_zero : Dense {x : E3 | ∀ k, x k ≠ 0} := by
  refine dense_iff_inter_open.2 fun V hV ⟨x, hx⟩ => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV x hx
  have hc : Continuous fun d : ℝ =>
      (WithLp.toLp 2 (fun k => if x k = 0 then d else x k) : E3) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    split_ifs
    · exact continuous_id
    · exact continuous_const
  have h0 : (WithLp.toLp 2 (fun k => if x k = 0 then (0 : ℝ) else x k) : E3) = x :=
    coord_ext fun k => by by_cases h : x k = 0 <;> simp [h]
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 (hc.tendsto 0 (hV.mem_nhds (h0.symm ▸ hx)))
  refine ⟨_, hδV (show δ / 2 ∈ Metric.ball (0 : ℝ) δ by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    rw [abs_of_pos (by positivity)]
    linarith), fun k => ?_⟩
  by_cases hk : x k = 0 <;> simp [hk]
  positivity

theorem dense_isFree (S : Finset (Fin 3)) : Dense {x : E3 | IsFree S x} :=
  dense_ne_zero.mono fun _ h => isFree_of_ne_zero h

/-- Two continuous functions that agree at the free points of an open set agree on the set. -/
theorem eqOn_of_free {X : Type*} [TopologicalSpace X] [T2Space X] {S : Finset (Fin 3)}
    {U : Set E3} (hU : IsOpen U) {f g : E3 → X} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ q ∈ U, IsFree S q → f q = g q) : EqOn f g U :=
  Set.EqOn.of_subset_closure (s := U ∩ {x : E3 | IsFree S x}) (fun q hq => h q hq.1 hq.2) hf hg
    inter_subset_left (hU.inter_closure.trans' (by rw [(dense_isFree S).closure_eq]; simp))

/-- The sign change of the single coordinate `k`. -/
def flip (k : Fin 3) : Fin 3 → ℤˣ := Pi.mulSingle k (-1)

@[simp] theorem signAct_flip_self (k : Fin 3) (x : E3) : signAct (flip k) x k = -x k := by
  simp [flip]

theorem signAct_flip_ne {k l : Fin 3} (h : l ≠ k) (x : E3) : signAct (flip k) x l = x l := by
  simp [flip, h]

/-- The points of a segment have their coordinates in the interval of those of its ends. -/
theorem segment_apply {x y z : E3} (hz : z ∈ segment ℝ x y) (k : Fin 3) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ z k = a * x k + b * y k := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  exact ⟨a, b, ha, hb, hab, by simp⟩

/-- A continuous function without zeros on the free points of a convex set that is preserved by
the sign changes of each axis in `S` has the same sign at all these points. -/
theorem pos_of_pos {S : Finset (Fin 3)} {D : Set E3} (hD : IsOpen D) (hconv : Convex ℝ D)
    (hflip : ∀ k ∈ S, MapsTo (signAct (flip k)) D D) {f : E3 → ℝ}
    (hf : ContinuousOn f (D ∩ {x | IsFree S x})) (hne : ∀ x ∈ D, IsFree S x → f x ≠ 0)
    {x y : E3} (hx : x ∈ D) (hxf : IsFree S x) (hy : y ∈ D) (hyf : IsFree S y) (hpos : 0 < f x) :
    0 < f y := by
  classical
  -- the sign along a segment of free points
  have seg : ∀ a b : E3, a ∈ D → b ∈ D → (∀ z ∈ segment ℝ a b, IsFree S z) → 0 < f a → 0 < f b := by
    intro a b ha hb hfree hfa
    by_contra hfb
    have hsub : segment ℝ a b ⊆ D ∩ {x | IsFree S x} := fun z hz =>
      ⟨hconv.segment_subset ha hb hz, hfree z hz⟩
    obtain ⟨z, hz, h0⟩ := (convex_segment a b).isPreconnected.intermediate_value
      (right_mem_segment ℝ a b) (left_mem_segment ℝ a b) (hf.mono hsub)
      (show (0 : ℝ) ∈ Icc (f b) (f a) from ⟨le_of_not_gt hfb, hfa.le⟩)
    exact hne z (hsub hz).1 (hsub hz).2 h0
  -- points with no zero coordinate near a free point, with the same sign
  have gen : ∀ a ∈ D, IsFree S a → ∀ P : ℝ → Prop, IsOpen {t | P t} → P (f a) →
      ∃ b ∈ D, (∀ k, b k ≠ 0) ∧ P (f b) := by
    intro a ha haf P hP hPa
    have ho : IsOpen (D ∩ {x | IsFree S x} ∩ f ⁻¹' {t | P t}) :=
      hf.isOpen_inter_preimage (hD.inter (isOpen_setOf_isFree S)) hP
    obtain ⟨b, hb, hbne⟩ := dense_iff_inter_open.1 dense_ne_zero _ ho ⟨a, ⟨ha, haf⟩, hPa⟩
    exact ⟨b, hb.1.1, hbne, hb.2⟩
  obtain ⟨a, ha, hane, hfa⟩ := gen x hx hxf (fun t => 0 < t) (isOpen_lt continuous_const continuous_id) hpos
  by_contra hfy
  obtain ⟨b, hb, hbne, hfb⟩ := gen y hy hyf (fun t => t < 0) (isOpen_lt continuous_id continuous_const)
    (lt_of_le_of_ne (le_of_not_gt hfy) (hne y hy hyf))
  -- change one sign at a time
  have key : ∀ T : Finset (Fin 3), T ⊆ S → ∀ a, a ∈ D → (∀ k, a k ≠ 0) →
      (∀ k ∈ S, k ∉ T → 0 < a k * b k) → 0 < f a → 0 < f b := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ a ha hane hs hfa
      refine seg a b ha hb (fun z hz => isFree_iff.2 fun i hi _ _ hzi _ => ?_) hfa
      obtain ⟨p, q, hp, hq, hpq, e⟩ := segment_apply hz i
      exfalso
      rw [hzi] at e
      have hs' := hs i hi (Finset.notMem_empty i)
      have h0 : p * a i ^ 2 + q * (a i * b i) = 0 := by linear_combination (-(a i)) * e
      rcases eq_or_lt_of_le hp with rfl | hp'
      · simp only [zero_add] at hpq
        subst hpq
        linarith
      · nlinarith [mul_pos hp' (pow_two_pos_of_ne_zero (hane i)), mul_nonneg hq hs'.le]
    | insert k T hkT ih =>
      intro hTS a ha hane hs hfa
      have hkS : k ∈ S := hTS (Finset.mem_insert_self k T)
      have hTS' : T ⊆ S := (Finset.subset_insert k T).trans hTS
      rcases lt_or_gt_of_ne (mul_ne_zero (hane k) (hbne k)) with hneg | hposk
      · have hrest : ∀ l, l ≠ k → ∀ z ∈ segment ℝ a (signAct (flip k) a), z l = a l := by
          intro l hl z hz
          obtain ⟨p, q, -, -, hpq, e⟩ := segment_apply hz l
          rw [e, signAct_flip_ne hl, ← add_mul, hpq, one_mul]
        refine ih hTS' _ (hflip k hkS ha) (fun l => ?_) (fun l hl hlT => ?_)
          (seg a _ ha (hflip k hkS ha) (fun z hz => isFree_iff.2 fun i _ j _ hi hj => ?_) hfa)
        · by_cases e : l = k
          · subst e; simpa using hane l
          · rw [signAct_flip_ne e]; exact hane l
        · by_cases e : l = k
          · subst e; rw [signAct_flip_self]; linarith
          · rw [signAct_flip_ne e]; exact hs l hl (by simp [e, hlT])
        · by_cases ei : i = k
          · by_cases ej : j = k
            · rw [ei, ej]
            · exact absurd (hrest j ej z hz ▸ hj) (hane j)
          · exact absurd (hrest i ei z hz ▸ hi) (hane i)
      · exact ih hTS' a ha hane (fun l hl hlT => by
          by_cases e : l = k
          · subst e; exact hposk
          · exact hs l hl (by simp [e, hlT])) hfa
  exact absurd (key S subset_rfl a ha hane (fun k hk hk' => absurd hk hk') hfa) (not_lt.2 hfb.le)

end GaugeAnalysis.WebAtlas

end
