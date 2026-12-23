/-
Deformations of ribbon diagrams over a surface do not change a morphism of the skein category,
after Cooke, Excision of skein categories and factorisation homology, Definitions 1.4 and 1.9.
-/
import Canon.Lemmas.FurtherNotions.RibbonGraph.CouponCube.Family
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.FreeEnds
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Perturb
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.RibbonMotion
import Canon.Lemmas.RibbonGraph.Surface.Skein
import Canon.RibbonGraph.Skein

/-!
# Deformations do not change a morphism of the skein category

Let a ribbon diagram over a surface be deformed through ribbon diagrams on one coloured graph, with
its ends on the bottom and the top fixed. On the way the ribbons may slide along the bases of the
coupons, and the coupons may change their parameters, so that no motion of space need follow the
deformation. Nevertheless every value of diagrams that motions of space and cube relations keep does
not change, for example the morphism of the skein category that the diagram gives: for a short time
the coupons can be moved one after the other, each inside a cube, and what remains moves the ribbons
away from their ends, which is a motion of space.

## Main results

* `FurtherNotions.SurfaceDeformation.value_eq_of_isDeformationStep`,
  `FurtherNotions.SurfaceDeformation.value_eq_of_isomorphic`: isotopies keep every value that motions of
  space and cube relations keep.
* `FurtherNotions.SurfaceDeformation.homMk_eq_of_isDeformationStep`: a deformation through ribbon
  diagrams keeps the morphism of the skein category.
-/

open FurtherNotions
open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace RibbonGraphB
open RibbonGraphB.SurfaceDiagram
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace FurtherNotions.SurfaceDeformation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {Γ : RibbonGraphB} {x : Γ.Colouring C}
  {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ} {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
  {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ}

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-! ### Time functions -/

/-- A smooth function of the distance to `0` that is `1` for `|s| ≤ w` and `0` for `2 w ≤ |s|`. -/
def bump (w s : ℝ) : ℝ :=
  Real.smoothTransition (2 - (s / w) ^ 2)

/-- The bump function is smooth. -/
theorem contDiff_bump (w : ℝ) : ContDiff ℝ ∞ (bump w) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The values of the bump function lie between `0` and `1`. -/
theorem bump_mem (w s : ℝ) : bump w s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Near `0` the bump function is `1`. -/
theorem bump_eq_one {w s : ℝ} (hw : 0 < w) (hs : |s| ≤ w) : bump w s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h : (s / w) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hw]
    exact (div_le_one hw).2 hs
  linarith

/-- Away from `0` the bump function is `0`. -/
theorem bump_eq_zero {w s : ℝ} (hw : 0 < w) (hs : 2 * w ≤ |s|) : bump w s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h : 2 ≤ |s / w| := by
    rw [abs_div, abs_of_pos hw]
    exact (le_div_iff₀ hw).2 hs
  have h' : 2 ^ 2 ≤ (s / w) ^ 2 := by
    rw [← sq_abs (s / w)]
    gcongr
  linarith

/-- Near one end of a ribbon the function of the distance to the other end vanishes. -/
theorem bump_other {w s : ℝ} (hw : 0 < w) {e e' : Bool} (he : e' ≠ e)
    (hs : |s - level e| ≤ 1 - 2 * w) : bump w (s - level e') = 0 := by
  refine bump_eq_zero hw ?_
  have h1 : |level e - level e'| = 1 := by
    cases e <;> cases e' <;> first | exact absurd rfl he | norm_num [level]
  have h2 := abs_sub_abs_le_abs_sub (level e - level e') (level e - s)
  rw [show level e - level e' - (level e - s) = s - level e' by ring, h1, abs_sub_comm] at h2
  linarith

/-- How near the coupons of the set `I` a point of the ribbon `r` is, as a smooth function of the
parameter: `1` near an end attached to one of them and `0` away from these ends. -/
def nearness (Γ : RibbonGraphB) (w : ℝ) (I : Finset (Fin Γ.coupons)) (r : Fin Γ.ribbons)
    (s : ℝ) : ℝ :=
  ∑ e : Bool, if ∃ c ∈ I, ∃ top, (r, e) ∈ Γ.legs c top then bump w (s - level e) else 0

/-- The nearness is a smooth function of the parameter. -/
theorem contDiff_nearness (w : ℝ) (I : Finset (Fin Γ.coupons)) (r : Fin Γ.ribbons) :
    ContDiff ℝ ∞ (nearness Γ w I r) := by
  unfold nearness
  refine ContDiff.sum fun e _ => ?_
  split_ifs
  · exact (contDiff_bump w).comp (contDiff_id.sub contDiff_const)
  · exact contDiff_const

/-- An annulus is near no coupon. -/
theorem nearness_of_annular (w : ℝ) (I : Finset (Fin Γ.coupons)) {r : Fin Γ.ribbons}
    (hr : Γ.annular r = true) (s : ℝ) : nearness Γ w I r s = 0 :=
  Finset.sum_eq_zero fun e _ => if_neg fun ⟨c, _, top, h⟩ => Γ.annular_not_leg r e c top hr h

/-- Near one end of a ribbon the other end does not count. -/
theorem nearness_eq {w : ℝ} (hw : 0 < w) (I : Finset (Fin Γ.coupons)) {b : Fin Γ.ribbons × Bool}
    {s : ℝ} (hs : |s - level b.2| ≤ 1 - 2 * w) :
    nearness Γ w I b.1 s =
      if ∃ c ∈ I, ∃ top, b ∈ Γ.legs c top then bump w (s - level b.2) else 0 := by
  refine Finset.sum_eq_single_of_mem b.2 (Finset.mem_univ _) fun e _ he => ?_
  rw [bump_other hw he hs, ite_self]

/-- A ribbon is near no coupon at its free ends. -/
theorem nearness_of_isFree {w : ℝ} (hw : 0 < w) (I : Finset (Fin Γ.coupons))
    {b : Fin Γ.ribbons × Bool} (hb : Γ.IsFree b) {s : ℝ} (hs : |s - level b.2| ≤ 1 - 2 * w) :
    nearness Γ w I b.1 s = 0 := by
  rw [nearness_eq hw I hs, if_neg fun ⟨c, _, top, h⟩ => hb.2 c top h]

/-- An end of a ribbon is attached to one coupon only. -/
theorem exists_legs_iff (I : Finset (Fin Γ.coupons)) {c : Fin Γ.coupons} {top : Bool}
    {b : Fin Γ.ribbons × Bool} (hb : b ∈ Γ.legs c top) :
    (∃ c' ∈ I, ∃ top', b ∈ Γ.legs c' top') ↔ c ∈ I := by
  refine ⟨fun ⟨c', hc', top', h⟩ => ?_, fun h => ⟨c, h, top, hb⟩⟩
  by_contra hcI
  refine Γ.legs_disjoint c top c' top' (fun h' => hcI ?_) hb h
  have hcc : c = c' := (Prod.ext_iff.1 h').1
  exact hcc ▸ hc'

/-- Near a coupon the nearness is `1` or `0`, as the coupon is in the set or not. -/
theorem nearness_of_mem {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 4) (I : Finset (Fin Γ.coupons))
    {c : Fin Γ.coupons} {top : Bool} {b : Fin Γ.ribbons × Bool} (hb : b ∈ Γ.legs c top) {s : ℝ}
    (hs : |s - level b.2| ≤ w) : nearness Γ w I b.1 s = if c ∈ I then 1 else 0 := by
  rw [nearness_eq hw I (by linarith), if_congr (exists_legs_iff I hb) (bump_eq_one hw hs) rfl]

/-- Near a coupon that is not in the set, and somewhat beyond, the nearness is `0`. -/
theorem nearness_of_notMem {w : ℝ} (hw : 0 < w) {I : Finset (Fin Γ.coupons)} {c : Fin Γ.coupons}
    (hc : c ∉ I) {top : Bool} {b : Fin Γ.ribbons × Bool} (hb : b ∈ Γ.legs c top) {s : ℝ}
    (hs : |s - level b.2| ≤ 1 - 2 * w) : nearness Γ w I b.1 s = 0 := by
  rw [nearness_eq hw I hs, if_neg fun h => hc ((exists_legs_iff I hb).1 h)]

/-- A further coupon changes the nearness only near this coupon. -/
theorem nearness_insert {w : ℝ} (hw : 0 < w) (I : Finset (Fin Γ.coupons)) (c : Fin Γ.coupons)
    {r : Fin Γ.ribbons} {s : ℝ}
    (hs : ∀ e top, (r, e) ∈ Γ.legs c top → 2 * w ≤ |s - level e|) :
    nearness Γ w (insert c I) r s = nearness Γ w I r s := by
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : ∃ top, (r, e) ∈ Γ.legs c top
  · obtain ⟨top, h⟩ := h
    rw [bump_eq_zero hw (hs e top h), ite_self, ite_self]
  · refine if_congr ⟨fun ⟨c', hc', h'⟩ => ?_, fun ⟨c', hc', h'⟩ =>
      ⟨c', Finset.mem_insert_of_mem hc', h'⟩⟩ rfl rfl
    obtain rfl | hc' := Finset.mem_insert.1 hc'
    · exact (h h').elim
    · exact ⟨c', hc', h'⟩

/-- The nearness functions of a ribbon graph are bounded, with their derivatives. -/
theorem exists_nearness_bound (Γ : RibbonGraphB) (w : ℝ) :
    ∃ K > 0, ∀ (I : Finset (Fin Γ.coupons)) (r : Fin Γ.ribbons), ∀ s ∈ Icc (-1 : ℝ) 2,
      |nearness Γ w I r s| ≤ K ∧ |deriv (nearness Γ w I r) s| ≤ K := by
  have h (I : Finset (Fin Γ.coupons)) (r : Fin Γ.ribbons) : ∀ᶠ K in Filter.atTop,
      ∀ s ∈ Icc (-1 : ℝ) 2, |nearness Γ w I r s| ≤ K ∧ |deriv (nearness Γ w I r) s| ≤ K := by
    have hn := contDiff_nearness w I r
    obtain ⟨K₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 2)
      hn.continuous.continuousOn
    obtain ⟨K₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 2)
      (hn.continuous_deriv (by simp)).continuousOn
    filter_upwards [Filter.eventually_ge_atTop K₁, Filter.eventually_ge_atTop K₂] with K hK hK'
    exact fun s hs => ⟨(h₁ s hs).trans hK, (h₂ s hs).trans hK'⟩
  obtain ⟨K, h1, h2⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and
    (Filter.eventually_all.2 fun I => Filter.eventually_all.2 fun r => h I r)).exists
  exact ⟨K, h1, h2⟩

/-- A smooth time that stays small and is the time itself near `0`. -/
theorem exists_small_time {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ p, |φ p| < ε) ∧ φ 0 = 0 ∧ ∀ᶠ p in 𝓝 0, φ p = p := by
  have hη : 0 < ε / 2 := half_pos hε
  refine ⟨fun p => p * bump (ε / 2) p, contDiff_id.mul (contDiff_bump _), fun p => ?_,
    zero_mul _, ?_⟩
  · rcases le_or_gt (2 * (ε / 2)) |p| with h | h
    · show |p * bump (ε / 2) p| < ε
      rwa [bump_eq_zero hη h, mul_zero, abs_zero]
    · show |p * bump (ε / 2) p| < ε
      rw [abs_mul, abs_of_nonneg (bump_mem _ _).1]
      refine (mul_le_of_le_one_right (abs_nonneg p) (bump_mem _ _).2).trans_lt ?_
      linarith
  · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hη] with p hp
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hp
    show p * bump (ε / 2) p = p
    rw [bump_eq_one hη hp, mul_one]

/-! ### Times that vary along the ribbons -/

omit [IsOrientedAtlas M] [T2Space M] in
/-- A smooth family stays smooth when its time is made to depend smoothly on a new time and, along
the ribbons, on the parameter. -/
theorem isSmoothFamily_comp_time (hs : IsSmoothFamily univ γ ν κ)
    {T : Fin Γ.ribbons → ℝ × ℝ → ℝ} (hT : ∀ r, ContDiff ℝ ∞ (T r)) {τ : Fin Γ.coupons → ℝ → ℝ}
    (hτ : ∀ c, ContDiff ℝ ∞ (τ c)) :
    IsSmoothFamily univ (fun r p => γ r (T r p, p.2)) (fun r p => ν r (T r p, p.2))
      fun c p => κ c (τ c p.1, p.2) := by
  have h (r : Fin Γ.ribbons) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (T r p, p.2) :=
    (hT r).prodMk contDiff_snd
  have h' (c : Fin Γ.coupons) : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (τ c p.1, p.2) :=
    ((hτ c).comp contDiff_fst).prodMk contDiff_snd
  have hm (r : Fin Γ.ribbons) :
      MapsTo (fun p : ℝ × ℝ => (T r p, p.2)) (univ ×ˢ univ) (univ ×ˢ univ) :=
    fun _ _ => ⟨mem_univ _, mem_univ _⟩
  have hm' (c : Fin Γ.coupons) :
      MapsTo (fun p : ℝ × ℝ × ℝ => (τ c p.1, p.2)) (univ ×ˢ univ) (univ ×ˢ univ) :=
    fun _ _ => ⟨mem_univ _, mem_univ _⟩
  exact ⟨fun r => ⟨(hs.strand r).1.comp (h r).contMDiff.contMDiffOn (hm r),
      (hs.strand r).2.comp (h r).contDiffOn (hm r)⟩,
    fun r => ⟨(hs.framing r).1.comp (h r).contMDiff.contMDiffOn (hm r),
      (hs.framing r).2.comp (h r).contDiffOn (hm r)⟩,
    fun c => ⟨(hs.plaque c).1.comp (h' c).contMDiff.contMDiffOn (hm' c),
      (hs.plaque c).2.comp (h' c).contDiffOn (hm' c)⟩⟩

/-! ### Values of diagrams -/

variable {G : Type*} {v : SurfaceDiagram U A B → G}

omit [T2Space M] [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Diagrams with the same data have the same value. -/
theorem value_ofData_congr {d d' : Data C M} (e : d = d')
    (h : ∃ S : SurfaceDiagram U A B, S.data = d) (h' : ∃ S : SurfaceDiagram U A B, S.data = d') :
    v (ofData d h) = v (ofData d' h') := by
  subst e
  rfl

omit [T2Space M] [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A value that motions of space keep is the same for two diagrams that finitely many motions of
space join. -/
theorem value_eq_of_spaceIsotopic
    (hv : ∀ {S S' : SurfaceDiagram U A B}, S.IsotopicB S' → v S = v S')
    {S S' : SurfaceDiagram U A B} (h : S.SpaceIsotopic S') : v S = v S' := by
  induction h with
  | rel _ _ h => exact hv h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- In a family of diagrams whose ribbons stand still near their free ends, a value that motions of
space and cube relations keep is locally constant in the time. -/
theorem eventually_value_eq (hθ : TensorCat.IsRibbon θ)
    (hv : ∀ {S S' : SurfaceDiagram U A B}, S.IsotopicB S' → v S = v S')
    (hv' : ∀ {S S' : SurfaceDiagram U A B},
      SurfaceDiagram.IsCubeRelation k θ ![1, -1] ![S, S'] → v S = v S')
    (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t) (t₀ : ℝ) {w₀ : ℝ}
    (hw₀ : 0 < w₀) (hfree : ∀ b, Γ.IsFree b → ∀ t s, |s - level b.2| < w₀ →
      γ b.1 (t, s) = γ b.1 (t₀, s) ∧ ν b.1 (t, s) = ν b.1 (t₀, s)) :
    ∀ᶠ t in 𝓝 t₀, v (ofData _ (hS t)) = v (ofData _ (hS t₀)) := by
  choose b' b hb' hbb hb hF2 using
    CouponCube.exists_isCubeRelation_of_coupon k hθ (ofData _ (hS t₀))
  -- the width of the windows
  obtain ⟨w, hw, hw4, hww₀, hwb⟩ : ∃ w > 0, w ≤ 1 / 4 ∧ w ≤ w₀ ∧
      ∀ c : Fin Γ.coupons, 2 * w ≤ b' c := by
    have h1 : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w := self_mem_nhdsWithin
    have h2 : ∀ {a : ℝ}, 0 < a → ∀ᶠ w in 𝓝[>] (0 : ℝ), w ≤ a := fun ha =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds ha)
    have h3 : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ c : Fin Γ.coupons, w ≤ b' c / 2 :=
      Filter.eventually_all.2 fun c => h2 (half_pos (hb' c))
    obtain ⟨w, h1, h2, h3, h4⟩ := (h1.and ((h2 (by norm_num : (0 : ℝ) < 1 / 4)).and
      ((h2 hw₀).and h3))).exists
    exact ⟨w, h1, h2, h3, fun c => by linarith [h4 c]⟩
  obtain ⟨δ, hδ, hF1⟩ := exists_diagram_reclock hs hS t₀ hw
  obtain ⟨K, hK0, hK⟩ := exists_nearness_bound Γ w
  -- the hybrids
  have hyb (q u : ℝ) (hq : |q| < δ / (K + 1)) (hu : u ∈ Icc (0 : ℝ) 1)
      (I : Finset (Fin Γ.coupons)) (hI : u = 0 ∨ I = Finset.univ) :
      ∃ S : SurfaceDiagram U A B, S.data = ⟨Γ, x,
        fun r s => γ r (t₀ + q * ((1 - u) * nearness Γ w I r s + u), s),
        fun r s => ν r (t₀ + q * ((1 - u) * nearness Γ w I r s + u), s),
        fun c y => κ c (t₀ + q * (if c ∈ I then 1 else 0), y)⟩ := by
    have hqn := abs_nonneg q
    rw [lt_div_iff₀ (by positivity)] at hq
    refine hF1 (fun r s => t₀ + q * ((1 - u) * nearness Γ w I r s + u))
      (fun c => t₀ + q * if c ∈ I then 1 else 0) (fun r => ?_) (fun r hr s => ?_)
      (fun r s hs => ⟨?_, ?_⟩) (fun c => ?_) (fun c top b hc s hs => ?_) fun b hb s hs => ?_
    · exact contDiff_const.add (contDiff_const.mul
        ((contDiff_const.mul (contDiff_nearness w I r)).add contDiff_const))
    · show t₀ + q * ((1 - u) * nearness Γ w I r (s + 1) + u) =
        t₀ + q * ((1 - u) * nearness Γ w I r s + u)
      rw [nearness_of_annular w I hr, nearness_of_annular w I hr]
    · rw [add_sub_cancel_left, abs_mul]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hqn) hq
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
        have := (hK I r s hs).1
        nlinarith [hu.1, hu.2, abs_nonneg (nearness Γ w I r s)]
      · rw [abs_of_nonneg hu.1]
        exact hu.2
    · have hd : HasDerivAt (fun s => t₀ + q * ((1 - u) * nearness Γ w I r s + u))
          (q * ((1 - u) * deriv (nearness Γ w I r) s)) s :=
        ((((contDiff_nearness w I r).differentiable (by simp) s).hasDerivAt.const_mul
          (1 - u)).add_const u |>.const_mul q).const_add t₀
      rw [hd.deriv, abs_mul]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hqn) hq
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
      have := (hK I r s hs).2
      nlinarith [hu.1, hu.2, abs_nonneg (deriv (nearness Γ w I r) s)]
    · rw [add_sub_cancel_left, abs_mul]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hqn) hq
      split_ifs <;> simp <;> linarith
    · show t₀ + q * ((1 - u) * nearness Γ w I b.1 s + u) = _
      rw [nearness_of_mem hw hw4 I hc hs.le]
      obtain rfl | rfl := hI
      · ring
      · simp
    · show t₀ + q * ((1 - u) * nearness Γ w I b.1 s + u) =
        t₀ + q * ((1 - u) * nearness Γ w I b.1 (level b.2) + u)
      rw [nearness_of_isFree hw I hb (by linarith), nearness_of_isFree hw I hb
        (by rw [sub_self, abs_zero]; linarith)]
  obtain ⟨φ, hφ, hφδ, hφ0, hφid⟩ := exists_small_time (div_pos hδ (add_pos hK0 one_pos))
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the coupons move one after the other
  have key (I : Finset (Fin Γ.coupons)) : ∀ᶠ p in 𝓝 (0 : ℝ),
      v (ofData _ (hyb (φ p) 0 (hφδ p) h01 I (Or.inl rfl))) = v (ofData _ (hS t₀)) := by
    induction I using Finset.induction_on with
    | empty =>
      refine Filter.Eventually.of_forall fun p => value_ofData_congr ?_ _ _
      simp [dataAt, nearness]
    | insert c I hc ih =>
      have hfam (J : Finset (Fin Γ.coupons)) := isSmoothFamily_comp_time hs
        (T := fun r p => t₀ + φ p.1 * ((1 - 0) * nearness Γ w J r p.2 + 0))
        (fun r => contDiff_const.add ((hφ.comp contDiff_fst).mul ((contDiff_const.mul
          ((contDiff_nearness w J r).comp contDiff_snd)).add contDiff_const)))
        (τ := fun c p => t₀ + φ p * (if c ∈ J then 1 else 0))
        (fun c => contDiff_const.add (hφ.mul contDiff_const))
      have h0 (J : Finset (Fin Γ.coupons)) : (ofData _ (hS t₀)).data = dataAt x
          (fun r p => γ r (t₀ + φ p.1 * ((1 - 0) * nearness Γ w J r p.2 + 0), p.2))
          (fun r p => ν r (t₀ + φ p.1 * ((1 - 0) * nearness Γ w J r p.2 + 0), p.2))
          (fun c p => κ c (t₀ + φ p.1 * (if c ∈ J then 1 else 0), p.2)) 0 := by
        simp [dataAt, hφ0]
      have hsame (c' : Fin Γ.coupons) (hc' : c' ≠ c) :
          (fun p : ℝ × ℝ × ℝ => κ c' (t₀ + φ p.1 * (if c' ∈ I then 1 else 0), p.2)) =
            fun p => κ c' (t₀ + φ p.1 * (if c' ∈ insert c I then 1 else 0), p.2) :=
        funext fun p => congrArg (fun y : ℝ => κ c' (t₀ + φ p.1 * y, p.2))
          (if_congr (Finset.mem_insert.trans (or_iff_right hc')).symm rfl rfl)
      have := hF2 c _ _ _ _ _ _ (hfam I) (hfam (insert c I))
        (fun p => hyb (φ p) 0 (hφδ p) h01 I (Or.inl rfl))
        (fun p => hyb (φ p) 0 (hφδ p) h01 (insert c I) (Or.inl rfl)) (h0 I) (h0 (insert c I))
        (fun c' hc' => ?_) (fun r p s hrs => ?_) fun r e top hr p s hs hs' => ?_
      · filter_upwards [ih, this] with p h1 h2
        exact (hv' h2).symm.trans h1
      · exact hsame c' hc'
      · have e : nearness Γ w (insert c I) r s = nearness Γ w I r s :=
          nearness_insert hw I c fun e top h => (hwb c).trans (hrs e top h)
        show γ r (t₀ + φ p * ((1 - 0) * nearness Γ w I r s + 0), s) =
            γ r (t₀ + φ p * ((1 - 0) * nearness Γ w (insert c I) r s + 0), s) ∧
          ν r (t₀ + φ p * ((1 - 0) * nearness Γ w I r s + 0), s) =
            ν r (t₀ + φ p * ((1 - 0) * nearness Γ w (insert c I) r s + 0), s)
        rw [e]
        exact ⟨rfl, rfl⟩
      · have e : nearness Γ w I r s = 0 :=
          nearness_of_notMem hw hc (b := (r, e)) hr (by linarith [hb c])
        show γ r (t₀ + φ p * ((1 - 0) * nearness Γ w I r s + 0), s) =
            γ r (t₀ + φ 0 * ((1 - 0) * nearness Γ w I r s + 0), s) ∧
          ν r (t₀ + φ p * ((1 - 0) * nearness Γ w I r s + 0), s) =
            ν r (t₀ + φ 0 * ((1 - 0) * nearness Γ w I r s + 0), s)
        rw [e]
        simp only [mul_zero, add_zero, and_self]
  -- then the ribbons move away from the coupons
  have hlast (q : ℝ) (hq : |q| < δ / (K + 1)) :
      (ofData _ (hyb q 0 hq h01 Finset.univ (Or.inl rfl))).SpaceIsotopic
        (ofData _ (hS (t₀ + q))) := by
    have hu (u : ℝ) : Real.smoothTransition u ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    have hfam := isSmoothFamily_comp_time hs
      (T := fun r p => t₀ + q * ((1 - Real.smoothTransition p.1) *
        nearness Γ w Finset.univ r p.2 + Real.smoothTransition p.1))
      (fun r => contDiff_const.add (contDiff_const.mul (((contDiff_const.sub
        (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
          ((contDiff_nearness w Finset.univ r).comp contDiff_snd)).add
            (Real.smoothTransition.contDiff.comp contDiff_fst))))
      (τ := fun c _ => t₀ + q * (if c ∈ Finset.univ then 1 else 0)) fun c => contDiff_const
    have hD (u : ℝ) := hyb q _ hq (hu u) Finset.univ (Or.inr rfl)
    have h := isomorphic_of_ribbon_motion hfam (S := fun u => ofData _ (hD u)) (x := x)
      (fun u => rfl) (fun c t y => rfl) (fun r hr e => ?_) 0 1
    · have e0 : ofData _ (hD 0) = ofData _ (hyb q 0 hq h01 Finset.univ (Or.inl rfl)) :=
        data_injective (by simp [Real.smoothTransition.zero])
      have e1 : ofData _ (hD 1) = ofData _ (hS (t₀ + q)) :=
        data_injective (by simp [dataAt, Real.smoothTransition.one])
      rwa [e0, e1] at h
    · refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [Metric.ball_mem_nhds (level e) hw] with s hse u
      rw [Metric.mem_ball, Real.dist_eq] at hse
      by_cases hb : Γ.IsFree (r, e)
      · have h1 := hfree (r, e) hb
        exact ⟨((h1 _ s (hse.trans_le hww₀)).1).trans (h1 _ s (hse.trans_le hww₀)).1.symm,
          ((h1 _ s (hse.trans_le hww₀)).2).trans (h1 _ s (hse.trans_le hww₀)).2.symm⟩
      · obtain ⟨c, top, hc⟩ : ∃ c top, (r, e) ∈ Γ.legs c top := by
          by_contra! h
          exact hb ⟨hr, h⟩
        have h1 := nearness_of_mem hw hw4 Finset.univ hc hse.le
        rw [if_pos (Finset.mem_univ c)] at h1
        show γ r (t₀ + q * ((1 - Real.smoothTransition u) * nearness Γ w Finset.univ r s +
              Real.smoothTransition u), s) =
            γ r (t₀ + q * ((1 - Real.smoothTransition 0) * nearness Γ w Finset.univ r s +
              Real.smoothTransition 0), s) ∧
          ν r (t₀ + q * ((1 - Real.smoothTransition u) * nearness Γ w Finset.univ r s +
              Real.smoothTransition u), s) =
            ν r (t₀ + q * ((1 - Real.smoothTransition 0) * nearness Γ w Finset.univ r s +
              Real.smoothTransition 0), s)
        simp only [h1, mul_one, sub_add_cancel, and_self]
  have h1 : ∀ᶠ p in 𝓝 (0 : ℝ), v (ofData _ (hS (t₀ + p))) = v (ofData _ (hS t₀)) := by
    filter_upwards [key Finset.univ, hφid] with p h2 h3
    have h4 := (value_eq_of_spaceIsotopic hv (hlast (φ p) (hφδ p))).symm.trans h2
    rwa [h3] at h4
  have h2 : Filter.Tendsto (fun t => t - t₀) (𝓝 t₀) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' t₀ 0 (sub_self t₀)
  filter_upwards [h2.eventually h1] with t ht
  rwa [add_sub_cancel] at ht

/-- **Deformations keep every value that motions and cube relations keep**: if a function of the
diagrams over a surface has the same value at two diagrams that a motion of space joins, and at two
diagrams whose difference vanishes in a cube, then a deformation through ribbon diagrams with fixed
ends does not change it. -/
theorem value_eq_of_isDeformationStep (hθ : TensorCat.IsRibbon θ)
    (hv : ∀ {S S' : SurfaceDiagram U A B}, S.IsotopicB S' → v S = v S')
    (hv' : ∀ {S S' : SurfaceDiagram U A B},
      SurfaceDiagram.IsCubeRelation k θ ![1, -1] ![S, S'] → v S = v S')
    {E E' : SurfaceDiagram U A B} (h : E.IsDeformationStep E') : v E = v E' := by
  obtain ⟨F, F', γ, ν, κ, w, hF, hF', hs, hS, h0, h1, hw, hfree⟩ := exists_still_free_ends h
  have hloc : IsLocallyConstant fun t => v (ofData _ (hS t)) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      eventually_value_eq k hθ hv hv' hs hS t hw fun b hb t' s hs =>
        ⟨(hfree b.1 b.2 hb t' s hs).1.trans (hfree b.1 b.2 hb t s hs).1.symm,
          (hfree b.1 b.2 hb t' s hs).2.trans (hfree b.1 b.2 hb t s hs).2.symm⟩
  have e0 : F = ofData _ (hS 0) := data_injective h0
  have e1 : F' = ofData _ (hS 1) := data_injective h1
  rw [value_eq_of_spaceIsotopic hv hF, value_eq_of_spaceIsotopic hv hF', e0, e1]
  exact hloc.apply_eq_of_preconnectedSpace 0 1

/-- **Isotopies keep every value that motions and cube relations keep**: the isotopies of diagrams
over a surface are the motions of space and the deformations through ribbon diagrams. -/
theorem value_eq_of_isomorphic (hθ : TensorCat.IsRibbon θ)
    (hv : ∀ {S S' : SurfaceDiagram U A B}, S.IsotopicB S' → v S = v S')
    (hv' : ∀ {S S' : SurfaceDiagram U A B},
      SurfaceDiagram.IsCubeRelation k θ ![1, -1] ![S, S'] → v S = v S')
    {E E' : SurfaceDiagram U A B} (h : E.Isomorphic E') : v E = v E' := by
  induction h with
  | rel _ _ h => exact h.elim hv (value_eq_of_isDeformationStep k hθ hv hv')
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Deformations do not change a morphism of the skein category**: if a diagram over a surface is
deformed through ribbon diagrams with fixed ends, the two diagrams give the same morphism. This
needs only the motions of space among the isotopies of the category. -/
theorem homMk_eq_of_isDeformationStep (hθ : TensorCat.IsRibbon θ) {E E' : SurfaceDiagram U A B}
    (h : E.IsDeformationStep E') : SkeinCat.homMk k θ E = SkeinCat.homMk k θ E' :=
  value_eq_of_isDeformationStep k hθ (v := SkeinCat.homMk k θ)
    (fun h => SkeinCat.homMk_eq_of_isomorphic k θ (.rel _ _ (.inl h)))
    (RibbonCube.homMk_eq_of_isCubeRelation k) h

end FurtherNotions.SurfaceDeformation

end
