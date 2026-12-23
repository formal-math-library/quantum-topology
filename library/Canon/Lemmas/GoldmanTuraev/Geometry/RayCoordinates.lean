/-
The free group on the rays as coordinates on the fundamental group of a planar surface.
-/
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Lemmas.GoldmanTuraev.Geometry.HoleRetraction
import Canon.Lemmas.GoldmanTuraev.Geometry.RayFree
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ray coordinates of a planar surface

With one foot in every hole, at the height of its centre and of an abscissa in a small interval,
the plane without the feet retracts onto the surface.  The resulting surjection from the free
group on the rays does not depend on the abscissas and is an isomorphism, as the loops crossing
the rays are free and the retraction is homotopic to the identity off the feet; it sends a letter
to the class of its hole and the product of all letters to the outer circle.

## Main results

* `GoldmanTuraev.exists_rayCoordinates`: the coordinates.
-/

open Set Filter Topology
open scoped Real unitInterval

noncomputable section

namespace GoldmanTuraev

namespace PlanarSurface

variable {n : ℕ} (P : PlanarSurface n)

/-- The lowest point of the outer circle. -/
def bottom : P.carrier :=
  ⟨circlePoint P.centre P.radius (-(π / 2)), P.circlePoint_mem_carrier _⟩

theorem bottom_apply_one : P.bottom.1 1 = P.centre 1 - P.radius := by
  simp [bottom, circlePoint, sub_eq_add_neg]

theorem abs_holeCentre_sub_centre (i : Fin n) (j : Fin 2) :
    |P.holeCentre i j - P.centre j| < P.radius := by
  have h := Metric.mem_ball.1 (P.subset_ball i
    (Metric.mem_closedBall_self (P.holeRadius_pos i).le))
  rw [dist_eq_norm] at h
  simpa using (PiLp.norm_apply_le (P.holeCentre i - P.centre) j).trans_lt h

/-- The rays at increasing abscissas, the foot `k` in the hole `τ k` at the height of its centre,
with the base point at the bottom of the outer circle. -/
def rays (τ : Fin n ≃ Fin n) (x : Fin n → ℝ) (hx : StrictMono x) : Rays n where
  foot k := !₂[x k, P.holeCentre (τ k) 1]
  base := P.bottom.1
  strictMono := by simpa using hx
  below k := by
    have := abs_lt.1 (P.abs_holeCentre_sub_centre (τ k) 1)
    rw [P.bottom_apply_one]
    simp
    linarith

variable {P} {τ : Fin n ≃ Fin n} {x : Fin n → ℝ} (hx : StrictMono x)
  (hin : ∀ k, |x k - P.holeCentre (τ k) 0| < P.holeRadius (τ k))

include hin in
theorem carrier_subset_space : P.carrier ⊆ (P.rays τ x hx).space := by
  rintro p hp ⟨k, rfl⟩
  have h : (P.rays τ x hx).foot k = P.footPoint (x ∘ τ.symm) (τ k) := by
    simp [rays, footPoint]
  rw [h] at hp
  exact P.footPoint_notMem_carrier (by simpa using hin k) hp

/-- The abscissas in the order of the holes, and a point off the feet. -/
def toFootDomain : C((P.rays τ x hx).space, P.footDomain) where
  toFun p := ⟨(x ∘ τ.symm, p.1), fun i => by simpa using hin (τ.symm i), fun i h =>
    p.2 ⟨τ.symm i, by simp only at h; simp [rays, h, footPoint]⟩⟩
  continuous_toFun := by fun_prop

variable (P)

/-- The arc of the outer circle from the base point to the bottom. -/
def toBottom : Path P.basePoint P.bottom where
  toFun t := ⟨circlePoint P.centre P.radius ((1 - t) * P.baseAngle + t * (-(π / 2))),
    P.circlePoint_mem_carrier _⟩
  continuous_toFun := by unfold circlePoint; fun_prop
  source' := by simp [basePoint]
  target' := by simp [bottom]

/-- The circle map of the outer circle run clockwise from the angle `b`. -/
def outerMap : C(ℝ × Circle, P.carrier) where
  toFun p := ⟨P.centre + P.radius •
      (!₂[Real.cos p.1 * (p.2 : ℂ).re + Real.sin p.1 * (p.2 : ℂ).im,
        Real.sin p.1 * (p.2 : ℂ).re - Real.cos p.1 * (p.2 : ℂ).im] :
          EuclideanSpace ℝ (Fin 2)), by
    obtain ⟨b, z⟩ := p
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨(z : ℂ).arg, Circle.exp_arg z⟩
    have h := P.circlePoint_mem_carrier (b - a)
    simpa [circlePoint, Real.cos_sub, Real.sin_sub, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] using h⟩
  continuous_toFun := by fun_prop

theorem classOf_outerLoop :
    P.classOf P.outerLoop = Goldman.FreeLoopClass.mk
      (P.outerMap.comp ((ContinuousMap.const Circle (-(π / 2))).prodMk (ContinuousMap.id _))) := by
  refine ((Goldman.mk_eq_freeClassOf _ (P.outerMap.comp
    ((ContinuousMap.const Circle P.baseAngle).prodMk (ContinuousMap.id _))) fun t => ?_).symm).trans
    (Quotient.sound ⟨?_⟩)
  · refine Subtype.ext ?_
    obtain ⟨h1, h2⟩ : (Circle.exp (2 * π * t) : ℂ).re = Real.cos (2 * π * t) ∧
        (Circle.exp (2 * π * t) : ℂ).im = Real.sin (2 * π * t) := by
      rw [Circle.coe_exp]
      exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩
    show P.centre + P.radius • _ = circlePoint _ _ (P.baseAngle - 2 * π * t)
    ext i
    fin_cases i <;> simp [circlePoint, h1, h2, Real.cos_sub, Real.sin_sub, -Circle.coe_exp]
  · exact
      { toFun := fun q => P.outerMap ((1 - q.1) * P.baseAngle + q.1 * (-(π / 2)), q.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by simp
        map_one_left := fun z => by simp }

/-- Feet of different abscissas inside the holes, with room around them. -/
theorem exists_feet :
    ∃ (τ : Fin n ≃ Fin n) (x : Fin n → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ k, |x k - P.holeCentre (τ k) 0| + δ < P.holeRadius (τ k)) ∧
      ∀ k l, k < l → x k + 4 * δ < x l := by
  obtain ⟨ε, hin, hne⟩ : ∃ ε : ℝ, (∀ i : Fin n, |ε * i| < P.holeRadius i) ∧
      ∀ i j : Fin n, i ≠ j → P.holeCentre i 0 + ε * i ≠ P.holeCentre j 0 + ε * j := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i : Fin n, |ε * i| < P.holeRadius i :=
      eventually_all.2 fun i => Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Continuous.continuousAt (by fun_prop) |>.eventually_lt continuousAt_const
          (by simpa using P.holeRadius_pos i))
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j : Fin n, i ≠ j →
        P.holeCentre i 0 + ε * i ≠ P.holeCentre j 0 + ε * j := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      rcases eq_or_ne (P.holeCentre i 0) (P.holeCentre j 0) with hc | hc
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) hij h
        rw [hc, add_right_inj, mul_right_inj' hε.ne', Nat.cast_inj] at h
        exact hij (Fin.ext h)
      · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        have h := (Continuous.continuousAt (f := fun ε : ℝ =>
          P.holeCentre i 0 + ε * i - (P.holeCentre j 0 + ε * j)) (x := 0)
          (by fun_prop)).eventually_ne (y := (0 : ℝ)) (by simpa [sub_ne_zero] using hc)
        exact h.mono fun ε hε _ h => hε (sub_eq_zero.2 h)
    exact (h1.and h2).exists
  set ξ : Fin n → ℝ := fun i => P.holeCentre i 0 + ε * i
  set τ := Tuple.sort ξ
  have hmono : StrictMono (ξ ∘ τ) := (Tuple.monotone_sort ξ).strictMono_of_injective
    (Function.Injective.comp (fun i j h => by_contra fun hij => hne i j hij h) τ.injective)
  obtain ⟨δ, hδ, hδr, hδs⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ i : Fin n, |ε * i| + δ < P.holeRadius i) ∧
      ∀ k l, k < l → ξ (τ k) + 4 * δ < ξ (τ l) := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i : Fin n, |ε * i| + δ < P.holeRadius i :=
      eventually_all.2 fun i => Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Continuous.continuousAt (by fun_prop) |>.eventually_lt continuousAt_const
          (by simpa using hin i))
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k l, k < l → ξ (τ k) + 4 * δ < ξ (τ l) :=
      eventually_all.2 fun k => eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hkl =>
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Continuous.continuousAt (by fun_prop) |>.eventually_lt continuousAt_const
            (by simpa using hmono hkl))
    exact ((eventually_nhdsWithin_of_forall fun δ (h : δ ∈ Ioi (0 : ℝ)) => h).and
      (h1.and h2)).exists
  exact ⟨τ, ξ ∘ τ, δ, hδ, fun k => by simpa [ξ] using hδr (τ k), hδs⟩

theorem hol_outerCircle {τ : Fin n ≃ Fin n} {x : Fin n → ℝ} (hx : StrictMono x)
    (hin : ∀ k, |x k - P.holeCentre (τ k) 0| < P.holeRadius (τ k))
    (f : C(ℝ, (P.rays τ x hx).space))
    (hf : ∀ t, (f t).1 = circlePoint P.centre P.radius (-(π / 2) - t)) :
    (P.rays τ x hx).hol f 0 (2 * π) =
      (P.rays τ x hx).toPi (List.ofFn FreeGroup.of).prod := by
  classical
  have hR := P.radius_pos
  have hpi := Real.pi_pos
  have hfx : ∀ t, (f t).1 0 = P.centre 0 + P.radius * Real.sin (t - π) := fun t => by
    simp [hf, circlePoint, Real.sin_sub_pi, Real.cos_sub, Real.cos_neg, Real.sin_neg]
  have hfy : ∀ t, (f t).1 1 = P.centre 1 + P.radius * Real.cos (t - π) := fun t => by
    simp [hf, circlePoint, Real.cos_sub_pi, Real.sin_sub, Real.cos_neg, Real.sin_neg]
  have hfoot : ∀ k, (P.rays τ x hx).foot k 0 = x k ∧
      (P.rays τ x hx).foot k 1 = P.holeCentre (τ k) 1 := fun k => by
    simp [rays]
  have hball : ∀ k, ((P.rays τ x hx).foot k 0 - P.centre 0) ^ 2 +
      ((P.rays τ x hx).foot k 1 - P.centre 1) ^ 2 <
      P.radius ^ 2 := fun k => by
    have h := Metric.mem_ball.1 (P.subset_ball (τ k) (Metric.ball_subset_closedBall
      (P.footPoint_mem_ball (x := x ∘ τ.symm) (i := τ k) (by simpa using hin k))))
    rw [dist_eq_norm] at h
    have h2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [footPoint, hfoot] using h2
  set q : Fin n → ℝ := fun k => ((P.rays τ x hx).foot k 0 - P.centre 0) / P.radius
  have hq : ∀ k, q k ∈ Ioo (-1 : ℝ) 1 := fun k => by
    have h : |(P.rays τ x hx).foot k 0 - P.centre 0| < P.radius := abs_lt_of_sq_lt_sq
      (by nlinarith [hball k, sq_nonneg ((P.rays τ x hx).foot k 1 - P.centre 1)]) hR.le
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    exact ⟨by rw [lt_div_iff₀ hR]; linarith, by rw [div_lt_iff₀ hR]; linarith⟩
  set T : Fin n → ℝ := fun k => π + Real.arcsin (q k)
  have hT : ∀ k, T k - π ∈ Ioo (-(π / 2)) (π / 2) := fun k => by
    simp only [T, add_sub_cancel_left]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.2 (hq k).1, Real.arcsin_lt_pi_div_two.2 (hq k).2⟩
  have hsinT : ∀ k, P.radius * Real.sin (T k - π) = (P.rays τ x hx).foot k 0 - P.centre 0 :=
    fun k => by
    simp only [T, add_sub_cancel_left]
    rw [Real.sin_arcsin (hq k).1.le (hq k).2.le, mul_div_cancel₀ _ hR.ne']
  have hTmono : StrictMono T := fun k l hkl => by
    refine add_lt_add_right (Real.strictMonoOn_arcsin ⟨(hq k).1.le, (hq k).2.le⟩
      ⟨(hq l).1.le, (hq l).2.le⟩ (div_lt_div_of_pos_right ?_ hR)) _
    rw [(hfoot k).1, (hfoot l).1]
    linarith [hx hkl]
  rcases isEmpty_or_nonempty (Fin n) with he | he
  · rw [(P.rays τ x hx).hol_eq_one f fun t _ i => isEmptyElim i]
    obtain rfl : n = 0 := n.eq_zero_or_pos.resolve_right fun h => he.false ⟨0, h⟩
    simp
  have hword : (P.rays τ x hx).toPi (List.ofFn FreeGroup.of).prod =
      (P.rays τ x hx).toPi
        (FreeGroup.mk ((List.ofFn T).map fun t => (Function.invFun T t, true))) := by
    have h : ∀ l : List (Fin n), (l.map FreeGroup.of).prod =
        FreeGroup.mk (l.map fun a => (a, true)) := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, List.prod_cons, ih]; rfl
    rw [List.ofFn_eq_map, h, List.ofFn_eq_map, List.map_map]
    refine congrArg (P.rays τ x hx).toPi (congrArg _ (List.map_congr_left fun a _ => ?_))
    simp [Function.leftInverse_invFun hTmono.injective a]
  rw [hword]
  refine (P.rays τ x hx).hol_eq_toPi f _ _ _ _ (by positivity)
    (List.pairwise_ofFn.2 fun k l h => hTmono h)
    (fun t ht => ?_) fun t ht hnot => ?_
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ht
    obtain ⟨h1, h2⟩ := hT k
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [Function.leftInverse_invFun hTmono.injective k]
    refine ⟨by simp only [hfx, hsinT k]; ring, ?_, ?_⟩
    · have hc := Real.cos_pos_of_mem_Ioo (hT k)
      have he : (P.radius * Real.cos (T k - π)) ^ 2 =
          P.radius ^ 2 - ((P.rays τ x hx).foot k 0 - P.centre 0) ^ 2 := by
        rw [← hsinT k]
        linear_combination P.radius ^ 2 * Real.sin_sq_add_cos_sq (T k - π)
      have := abs_lt_of_sq_lt_sq (a := (P.rays τ x hx).foot k 1 - P.centre 1)
        (b := P.radius * Real.cos (T k - π)) (by nlinarith [hball k]) (by positivity)
      simp only [hfy]
      linarith [le_abs_self ((P.rays τ x hx).foot k 1 - P.centre 1)]
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((eventually_lt_nhds (show T k < π + π / 2 by linarith)).and
          (eventually_gt_nhds (show π - π / 2 < T k by linarith))),
        self_mem_nhdsWithin] with τ' hτ' hne
      simp only [if_true, hfx]
      have hmem : τ' - π ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
      have hTk : T k - π ∈ Icc (-(π / 2)) (π / 2) := ⟨h1.le, h2.le⟩
      rcases lt_or_gt_of_ne (show τ' ≠ T k from hne) with h | h
      · have := Real.strictMonoOn_sin hmem hTk (sub_lt_sub_right h π)
        nlinarith [mul_lt_mul_of_pos_left this hR, hsinT k]
      · have := Real.strictMonoOn_sin hTk hmem (sub_lt_sub_right h π)
        nlinarith [mul_lt_mul_of_pos_left this hR, hsinT k]
  · intro i hi
    rw [hfx] at hi
    have he : (P.radius * Real.cos (t - π)) ^ 2 =
        P.radius ^ 2 - ((P.rays τ x hx).foot i 0 - P.centre 0) ^ 2 := by
      rw [← hi]
      linear_combination P.radius ^ 2 * Real.sin_sq_add_cos_sq (t - π)
    rcases lt_or_ge (Real.cos (t - π)) 0 with hc | hc
    · rw [hfy]
      have hneg := mul_neg_of_pos_of_neg hR hc
      have := abs_lt_of_sq_lt_sq (a := (P.rays τ x hx).foot i 1 - P.centre 1)
        (b := -(P.radius * Real.cos (t - π))) (by nlinarith [hball i]) (by linarith)
      linarith [neg_abs_le ((P.rays τ x hx).foot i 1 - P.centre 1)]
    · have hmem : t - π ∈ Icc (-(π / 2)) (π / 2) := by
        constructor <;> by_contra! h
        · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -(t - π)) (by linarith)
            (by linarith [ht.1])
          rw [Real.cos_neg] at this
          linarith
        · have := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith [ht.2])
          linarith
      refine absurd (List.mem_ofFn.2 ⟨i, ?_⟩) hnot
      have := Real.injOn_sin ⟨(hT i).1.le, (hT i).2.le⟩ hmem
        (mul_left_cancel₀ hR.ne' (by rw [hsinT i, ← hi, add_sub_cancel_left]))
      linarith

end PlanarSurface

open PlanarSurface

variable {n : ℕ}

/-- **Coordinates by rays.**  A loop of the surface and the same loop in the plane without the
feet. -/
theorem exists_rayCoordinates (P : PlanarSurface n) :
    ∃ (rank : Fin n ≃ Fin n) (e : P.Pi ≃* FreeGroup (Fin n)) (lo hi : Fin n → ℝ),
      (∀ i, P.classOf (e.symm (FreeGroup.of (rank i))) = P.holeClass i) ∧
      P.classOf (e.symm (List.ofFn FreeGroup.of).prod) = P.classOf P.outerLoop ∧
      (∀ k, lo k < hi k) ∧
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ Ioo (lo k) (hi k)) →
        ∃ (R : Rays n) (φ : R.Pi →* P.Pi), (∀ k, R.foot k 0 = x k) ∧
          P.carrier ⊆ R.space ∧
          (∀ z, φ (R.toPi z) = e.symm z) ∧
          ∀ (p : P.carrier) (c : Path p p) (q : R.space) (c' : Path q q),
            (∀ t, (c' t).1 = (c t).1) →
              P.classOf (φ (R.holOf (.mk c'))) = Goldman.freeClassOf (.mk c) := by
  obtain ⟨τ, x₀, δ, hδ, hroom, hsep⟩ := P.exists_feet
  obtain ⟨ρ, m, hρ, hseg⟩ := P.exists_retraction
  let Box : (Fin n → ℝ) → Prop := fun x => ∀ k, x k ∈ Ioo (x₀ k - δ) (x₀ k + δ)
  have hbox₀ : Box x₀ := fun k => ⟨by linarith, by linarith⟩
  have hmono : ∀ {x}, Box x → StrictMono x := fun {x} hx k l hkl => by
    linarith [(hx k).2, (hx l).1, hsep k l hkl]
  have hin : ∀ {x}, Box x → ∀ k, |x k - P.holeCentre (τ k) 0| < P.holeRadius (τ k) :=
    fun {x} hx k => by
      have := abs_sub_le (x k) (x₀ k) (P.holeCentre (τ k) 0)
      have : |x k - x₀ k| < δ := abs_lt.2 ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩
      linarith [hroom k]
  let r : ∀ {x} (hx : Box x), C((P.rays τ x (hmono hx)).space, P.carrier) := fun hx =>
    ρ.comp (toFootDomain (hmono hx) (hin hx))
  have hr : ∀ {x} (hx : Box x) (p : (P.rays τ x (hmono hx)).space) (q : P.carrier),
      p.1 = q.1 → r hx p = q := fun hx p q h =>
    Subtype.ext ((hρ (toFootDomain (hmono hx) (hin hx) p) (h.symm ▸ q.2 :)).2.trans h)
  have hb : ∀ {x} (hx : Box x), r hx (P.rays τ x (hmono hx)).basePoint = P.bottom :=
    fun hx => hr hx _ _ rfl
  let s : Path.Homotopic.Quotient P.basePoint P.bottom := .mk P.toBottom
  let φ : ∀ {x} (hx : Box x), (P.rays τ x (hmono hx)).Pi →* P.Pi := fun hx =>
    (P.rays τ _ (hmono hx)).push (r hx) (hb hx) s
  -- independence of the abscissas
  let H := P.centre 1 + P.radius
  have hH : ∀ {x} (hx : Box x) i, (P.rays τ x (hmono hx)).foot i 1 < H := fun {x} hx i => by
    have := abs_lt.1 (P.abs_holeCentre_sub_centre (τ i) 1)
    simp [rays, H]
    linarith
  have hloop : ∀ {x} (hx : Box x) k, x₀ k - 2 * δ < (P.rays τ x (hmono hx)).foot k 0 ∧
      (P.rays τ x (hmono hx)).foot k 0 < x₀ k + 2 * δ ∧
      ∀ i, i ≠ k → (P.rays τ x (hmono hx)).foot i 0 ∉ Icc (x₀ k - 2 * δ) (x₀ k + 2 * δ) :=
    fun {x} hx k => by
      refine ⟨by simp [rays]; linarith [(hx k).1], by simp [rays]; linarith [(hx k).2],
        fun i hik h => ?_⟩
      simp [rays] at h
      rcases lt_or_gt_of_ne hik with hlt | hlt
      · linarith [hsep i k hlt, (hx i).2, h.1]
      · linarith [hsep k i hlt, (hx i).1, h.2]
  have hmem : ∀ {x} (hx : Box x) k t, rayLoop P.bottom.1 (x₀ k - 2 * δ) (x₀ k + 2 * δ) H t ∈
      (P.rays τ x (hmono hx)).space := fun hx k =>
    (P.rays τ _ (hmono hx)).rayLoop_mem_space k (hloop hx k).1 (hloop hx k).2.1 (hH hx)
      (hloop hx k).2.2
  have hindep : ∀ {x} (hx : Box x) z, φ hx ((P.rays τ x (hmono hx)).toPi z) =
      φ hbox₀ ((P.rays τ x₀ (hmono hbox₀)).toPi z) := by
    intro x hx z
    refine DFunLike.congr_fun (FreeGroup.ext_hom (f := (φ hx).comp
      (P.rays τ x (hmono hx)).toPi) (g := (φ hbox₀).comp (P.rays τ x₀ (hmono hbox₀)).toPi)
      fun k => ?_) z
    have hgen : ∀ {y} (hy : Box y),
        ((φ hy).comp (P.rays τ y (hmono hy)).toPi) (FreeGroup.of k) =
          .op (FundamentalGroup.fromPath ((s.trans (.mk
            ((((P.rays τ y (hmono hy)).liftPath (rayLoop P.bottom.1 (x₀ k - 2 * δ)
              (x₀ k + 2 * δ) H) (hmem hy k)).map (r hy).continuous).cast (hb hy).symm
                (hb hy).symm))).trans s.symm)) := fun {y} hy => by
      rw [MonoidHom.comp_apply, Rays.toPi, FreeGroup.lift_apply_of,
        ← (P.rays τ y (hmono hy)).holOf_rayLoop k (hloop hy k).1 (hloop hy k).2.1 (hH hy)
          (hloop hy k).2.2 (hmem hy k)]
      exact (P.rays τ y (hmono hy)).push_holOf_basePoint _ _ _ _
    rw [hgen hx, hgen hbox₀]
    refine congrArg (fun c => MulOpposite.op (FundamentalGroup.fromPath
      ((s.trans c).trans s.symm))) (Quotient.sound ⟨?_⟩)
    have hu : ∀ u : I, Box fun l => (1 - (u : ℝ)) * x l + u * x₀ l := fun u l =>
      (convex_Ioo _ _) (hx l) (hbox₀ l) (by linarith [u.2.2]) u.2.1 (by ring)
    exact
      { toFun := fun q => ρ ⟨((fun l => (1 - (q.1 : ℝ)) * x l + q.1 * x₀ l) ∘ τ.symm,
            rayLoop P.bottom.1 (x₀ k - 2 * δ) (x₀ k + 2 * δ) H q.2),
          (toFootDomain (hmono (hu q.1)) (hin (hu q.1)) ⟨_, hmem (hu q.1) k q.2⟩).2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun t => congrArg ρ
          (Subtype.ext (Prod.ext (by ext l; simp [toFootDomain]) rfl))
        map_one_left := fun t => congrArg ρ
          (Subtype.ext (Prod.ext (by ext l; simp [toFootDomain]) rfl))
        prop' := fun u t ht => by
          have hval : rayLoop P.bottom.1 (x₀ k - 2 * δ) (x₀ k + 2 * δ) H t = P.bottom.1 := by
            rcases ht with rfl | rfl <;> simp
          exact (hr (hu u) ⟨_, hmem (hu u) k t⟩ P.bottom hval).trans
            (hr hx ⟨_, hmem hx k t⟩ P.bottom hval).symm }
  -- the isomorphism
  have hsurj : Function.Surjective ((φ hbox₀).comp (P.rays τ x₀ (hmono hbox₀)).toPi) := by
    refine Function.Surjective.comp (g := φ hbox₀) (fun y => ?_) (Rays.toPi_surjective _)
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective
      ((s.symm.trans (FundamentalGroup.toPath y.unop)).trans s)
    let L : Path (P.rays τ x₀ (hmono hbox₀)).basePoint (P.rays τ x₀ (hmono hbox₀)).basePoint :=
      { toFun := fun t => ⟨(l t).1, carrier_subset_space _ (hin hbox₀) (l t).2⟩
        source' := Subtype.ext (show (l 0).1 = P.bottom.1 by rw [l.source])
        target' := Subtype.ext (show (l 1).1 = P.bottom.1 by rw [l.target]) }
    refine ⟨(P.rays τ x₀ (hmono hbox₀)).holOf (.mk L), ?_⟩
    show (P.rays τ x₀ (hmono hbox₀)).push _ _ s _ = y
    rw [Rays.push_holOf_basePoint,
      show (L.map (r hbox₀).continuous).cast (hb hbox₀).symm (hb hbox₀).symm = l from
        Path.ext (funext fun t => hr hbox₀ _ _ rfl), hl]
    refine MulOpposite.unop_injective (show _ = FundamentalGroup.toPath y.unop from ?_)
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
    rfl
  have hbij : Function.Bijective ((φ hbox₀).comp (P.rays τ x₀ (hmono hbox₀)).toPi) := by
    refine ⟨?_, hsurj⟩
    set R := P.rays τ x₀ (hmono hbox₀)
    let F := toFootDomain (hmono hbox₀) (hin hbox₀)
    let j : C(P.carrier, R.space) := ⟨Set.inclusion (carrier_subset_space _ (hin hbox₀)),
      continuous_inclusion _⟩
    have hfoot : ∀ p k, R.foot k = P.footPoint (F p).1.1 (τ k) := fun p k => by
      show !₂[x₀ k, P.holeCentre (τ k) 1] = P.footPoint (x₀ ∘ τ.symm) (τ k)
      simp [footPoint]
    have hstay : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap (F p).1.2 (m (F p)) u ∈ R.space ∧
          AffineMap.lineMap (m (F p)) (ρ (F p)).1 u ∈ R.space := fun p u hu => by
      constructor <;> rintro ⟨k, hk⟩
      exacts [(hseg (F p) (τ k) u hu).1 (hk.symm.trans (hfoot p k)),
        (hseg (F p) (τ k) u hu).2 (hk.symm.trans (hfoot p k))]
    have hbase : m (F R.basePoint) = P.bottom.1 ∧ (ρ (F R.basePoint)).1 = P.bottom.1 :=
      hρ _ P.bottom.2
    refine Function.Injective.comp (g := φ hbox₀) (Rays.push_injective R (r hbox₀) (hb hbox₀) s j
      (Subtype.ext rfl) fun L => ?_) (Rays.toPi_injective R)
    let M : Path R.basePoint R.basePoint :=
      { toFun := fun t => ⟨m (F (L t)), by simpa using (hstay (L t) 1 ⟨zero_le_one, le_rfl⟩).1⟩
        source' := Subtype.ext (show m (F (L 0)) = P.bottom.1 by rw [L.source]; exact hbase.1)
        target' := Subtype.ext (show m (F (L 1)) = P.bottom.1 by rw [L.target]; exact hbase.1) }
    refine Path.Homotopic.trans (p₁ := M) ⟨?_⟩ ⟨?_⟩
    · exact
        { toFun := fun q => ⟨AffineMap.lineMap (F (L q.2)).1.2 (m (F (L q.2))) (q.1 : ℝ),
            (hstay _ _ q.1.2).1⟩
          continuous_toFun := by
            simp only [AffineMap.lineMap_apply_module]
            fun_prop
          map_zero_left := fun t => Subtype.ext (AffineMap.lineMap_apply_zero _ _)
          map_one_left := fun t => Subtype.ext (AffineMap.lineMap_apply_one _ _)
          prop' := fun u t ht => by
            have hL : L t = R.basePoint := by rcases ht with rfl | rfl <;> simp
            refine Subtype.ext ?_
            show AffineMap.lineMap (F (L t)).1.2 (m (F (L t))) (u : ℝ) = (L t).1
            rw [hL, hbase.1]
            exact AffineMap.lineMap_same_apply _ _ }
    · exact
        { toFun := fun q => ⟨AffineMap.lineMap (m (F (L q.2))) (ρ (F (L q.2))).1 (q.1 : ℝ),
            (hstay _ _ q.1.2).2⟩
          continuous_toFun := by
            simp only [AffineMap.lineMap_apply_module]
            fun_prop
          map_zero_left := fun t => Subtype.ext (AffineMap.lineMap_apply_zero _ _)
          map_one_left := fun t => Subtype.ext (AffineMap.lineMap_apply_one _ _)
          prop' := fun u t ht => by
            have hL : L t = R.basePoint := by rcases ht with rfl | rfl <;> simp
            refine Subtype.ext ?_
            show AffineMap.lineMap (m (F (L t))) (ρ (F (L t))).1 (u : ℝ) = m (F (L t))
            rw [hL, hbase.1, hbase.2]
            exact AffineMap.lineMap_same_apply _ _ }
  refine ⟨τ.symm, (MulEquiv.ofBijective _ hbij).symm, fun k => x₀ k - δ, fun k => x₀ k + δ,
    fun i => ?_, ?_, fun k => by linarith, fun x hx => ⟨P.rays τ x (hmono hx), φ hx,
      fun k => by simp [rays], carrier_subset_space _ (hin hx), hindep hx,
      fun p c q c' hc => ?_⟩⟩
  · -- the holes
    set R := P.rays τ x₀ (hmono hbox₀)
    obtain ⟨k, rfl⟩ := τ.surjective i
    rw [τ.symm_apply_apply]
    set a := R.foot k
    set c := P.holeCentre (τ k)
    set rk := P.holeRadius (τ k)
    have hac : ‖a - c‖ < rk := by
      have h : a = P.footPoint (x₀ ∘ τ.symm) (τ k) := by simp [a, R, rays, footPoint]
      rw [h, P.norm_footPoint_sub_holeCentre]
      simpa using hin hbox₀ k
    set η := min (R.gap / 2) (rk - ‖a - c‖)
    have hη : 0 < η := lt_min (half_pos R.gap_pos) (sub_pos.2 hac)
    have hηg : η < R.gap := (min_le_left _ _).trans_lt (half_lt_self R.gap_pos)
    have hηr : η ≤ rk - ‖a - c‖ := min_le_right _ _
    let e : Circle → EuclideanSpace ℝ (Fin 2) := fun z => !₂[(z : ℂ).re, -(z : ℂ).im]
    have he : ∀ z, ‖e z‖ = 1 := fun z => by
      obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨(z : ℂ).arg, Circle.exp_arg z⟩
      simp [e, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Real.cos_sq_add_sin_sq]
    let G : I × Circle → EuclideanSpace ℝ (Fin 2) := fun q =>
      c + (q.1 : ℝ) • (a - c) + ((1 - (q.1 : ℝ)) * rk + q.1 * η) • e q.2
    have hG : ∀ q, G q ∈ R.space := by
      rintro ⟨u, z⟩ ⟨j, hj⟩
      have hpos : 0 < (1 - (u : ℝ)) * rk + u * η := by
        rcases u.2.1.eq_or_lt with h | h
        · rw [← h]; simpa using P.holeRadius_pos (τ k)
        · nlinarith [mul_nonneg (sub_nonneg.2 u.2.2) (P.holeRadius_pos (τ k)).le]
      rcases eq_or_ne j k with rfl | hjk
      · have h : (1 - (u : ℝ)) • (a - c) = ((1 - (u : ℝ)) * rk + u * η) • e z := by
          have h' : a = c + (u : ℝ) • (a - c) + ((1 - (u : ℝ)) * rk + u * η) • e z := hj
          linear_combination (norm := module) h'
        have h' := congrArg norm h
        rw [norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 u.2.2), abs_of_pos hpos] at h'
        rcases u.2.1.eq_or_lt with h0 | h0
        · rw [← h0] at h'; linarith
        · nlinarith [mul_le_mul_of_nonneg_left hac.le (sub_nonneg.2 u.2.2), mul_pos h0 hη]
      · have h1 : dist (R.foot j) c ≤ rk := by
          rw [hj, dist_eq_norm, show G (u, z) - c =
            (u : ℝ) • (a - c) + ((1 - (u : ℝ)) * rk + u * η) • e z by simp [G]; abel]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg u.2.1, abs_of_pos hpos]
          nlinarith [mul_le_mul_of_nonneg_left hηr u.2.1]
        have h2 : R.foot j = P.footPoint (x₀ ∘ τ.symm) (τ j) := by simp [R, rays, footPoint]
        exact Set.disjoint_left.1 (P.disjoint (τ.injective.ne hjk))
          (Metric.ball_subset_closedBall (h2 ▸ P.footPoint_mem_ball (by simpa using hin hbox₀ j)))
          (Metric.mem_closedBall.2 h1)
    let g : C(I × Circle, R.space) := ⟨fun q => ⟨G q, hG q⟩, by fun_prop⟩
    let f : C(ℝ, R.space) := ⟨fun t => g (1, Circle.exp t), by fun_prop⟩
    have hhol : R.hol f 0 (2 * π) = R.gen k := R.hol_smallCircle k hη hηg f fun t => by
      simp [f, g, G, e, a, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    show P.classOf (φ hbox₀ (R.toPi (FreeGroup.of k))) = _
    rw [Rays.toPi, FreeGroup.lift_apply_of, ← hhol]
    refine (R.freeClassOf_push_circle _ (hb hbox₀) s
      (g.comp ((ContinuousMap.const Circle (1 : I)).prodMk (ContinuousMap.id _))) f
      fun t => rfl).trans (Quotient.sound ⟨?_⟩)
    exact
      { toFun := fun q => r hbox₀ (g (unitInterval.symm q.1, q.2))
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by simp
        map_one_left := fun z => by
          refine hr hbox₀ _ _ ?_
          simp [g, G, e, rk, c] }
  · -- the outer circle
    set R := P.rays τ x₀ (hmono hbox₀)
    let g : C(Circle, R.space) := ⟨fun z => ⟨(P.outerMap (-(π / 2), z)).1,
      carrier_subset_space _ (hin hbox₀) (P.outerMap (-(π / 2), z)).2⟩, by fun_prop⟩
    let f : C(ℝ, R.space) := ⟨fun t => g (Circle.exp t), by fun_prop⟩
    have hhol := P.hol_outerCircle (hmono hbox₀) (hin hbox₀) f fun t => by
      simp [f, g, outerMap, circlePoint, Real.cos_sub, Real.sin_sub,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    show P.classOf (φ hbox₀ (R.toPi _)) = _
    rw [← hhol, P.classOf_outerLoop]
    refine (R.freeClassOf_push_circle _ (hb hbox₀) s g f fun t => rfl).trans ?_
    congr 1
    ext z : 1
    exact hr hbox₀ _ _ rfl
  · exact (Rays.freeClassOf_push_holOf _ _ (hb hx) s c').trans
      (Rays.freeClassOf_mk_congr _ _ fun t => hr hx _ _ (hc t))

end GoldmanTuraev

end
