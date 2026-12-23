/-
Levels of a capped system that move with the parameter, and their sweeps.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Heights

/-!
# Levels in families

The levels of a capped system persist near a parameter.  When the parameter moves along a rested
path and a height stays a level, the links of the level are joined by the track of this motion, the sweep.
Sweeps commute with slabs: the slab slides along the path, the height moving only while the
parameter rests.

## Main results

* `LevelFamily.IsRegular.eventually`, `LevelFamily.isTransversal_of_isRegular`;
* `CappedSystem.IsLevel.eventually`;
* `CappedSystem.sweep`, `CappedSystem.sectSweep`, `CappedSystem.sweep_slab`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W W₁ W₂ : LevelFamily Q} {q : Q}

/-- Two linear images of the plane's unit vectors that are independent reach every vector. -/
theorem surjective_of_pairDet_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : V →ₗ[ℝ] ℝ × ℝ) {a b : V} (h : pairDet (D a) (D b) ≠ 0) : Function.Surjective D :=
  fun y => ⟨(pairDet y (D b) / pairDet (D a) (D b)) • a +
    (pairDet (D a) y / pairDet (D a) (D b)) • b, by simp [pairDet_solve h]⟩

/-- **Regular parameters form an open set.** -/
theorem IsRegular.eventually [FiniteDimensional ℝ Q] (h : W.IsRegular q) :
    ∀ᶠ q' in 𝓝 q, W.IsRegular q' := by
  classical
  have : ProperSpace Q := FiniteDimensional.proper ℝ Q
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 W.isOpen_dom' q h.1
  set K := Metric.closedBall q (r / 2)
  have hKdom : K ⊆ W.dom := (Metric.closedBall_subset_ball (by linarith)).trans hball
  -- the points at which some pair of equations is a submersion in space
  set N : Set (Q × R3) := {p | ∃ U g, W.IsEquation U g ∧ p ∈ U ∧ ∃ a b : R3,
    pairDet (fderiv ℝ g p (0, a)) (fderiv ℝ g p (0, b)) ≠ 0}
  have hN : IsOpen N := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨U, g, hg, hp, a, b, hab⟩
    obtain ⟨hU, hgs, -, -⟩ := W.isEquation' U g hg
    have hc : ∀ v, ContinuousAt (fun x => fderiv ℝ g x (0, v)) p := fun v : R3 =>
      (((hgs.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)).continuousAt
        (hU.mem_nhds hp)
    have hd : ContinuousAt (fun x => pairDet (fderiv ℝ g x (0, a)) (fderiv ℝ g x (0, b))) p :=
      ((hc a).fst.mul (hc b).snd).sub ((hc a).snd.mul (hc b).fst)
    filter_upwards [hU.mem_nhds hp, hd.eventually_ne hab] with x hxU hx
    exact ⟨U, g, hg, hxU, a, b, hx⟩
  have hC : IsCompact ((W.carrier ∩ K ×ˢ univ) ∩ Nᶜ) :=
    (W.proper' K hKdom (isCompact_closedBall _ _)).inter_right hN.isClosed_compl
  have hq : q ∉ Prod.fst '' ((W.carrier ∩ K ×ˢ univ) ∩ Nᶜ) := by
    rintro ⟨⟨q', x⟩, ⟨⟨hx, -⟩, hxN⟩, rfl⟩
    obtain ⟨U, g, hg, hU⟩ := W.exists_equation' _ hx h.1
    obtain ⟨a, ha⟩ := h.2 U g hg x ⟨hU, hx⟩ (1, 0)
    obtain ⟨b, hb⟩ := h.2 U g hg x ⟨hU, hx⟩ (0, 1)
    simp only at ha hb
    exact hxN ⟨U, g, hg, hU, a, b, by simp [ha, hb, pairDet]⟩
  filter_upwards [(hC.image continuous_fst).isClosed.isOpen_compl.mem_nhds hq,
    Metric.closedBall_mem_nhds q (half_pos hr)] with q' hq' hK'
  refine ⟨hKdom hK', fun U g hg x hx => ?_⟩
  have hxN : (q', x) ∈ N := by
    by_contra hxN
    exact hq' ⟨(q', x), ⟨⟨hx.2, hK', trivial⟩, hxN⟩, rfl⟩
  obtain ⟨U₁, g₁, hg₁, hU₁, a, b, hab⟩ := hxN
  have hs := surjective_of_pairDet_ne_zero
    ((fderiv ℝ g₁ (q', x)).toLinearMap.comp (LinearMap.inr ℝ Q R3)) (a := a) (b := b) hab
  obtain ⟨a', ha'⟩ := hs (1, 0)
  obtain ⟨b', hb'⟩ := hs (0, 1)
  exact surjective_of_pairDet_ne_zero ((fderiv ℝ g (q', x)).toLinearMap.comp (LinearMap.inr ℝ Q R3))
    (W.compatible' U₁ g₁ U g hg₁ hg (q', x) hx.2 hU₁ hx.1 _ _ ha' hb').ne'

/-- A path of regular parameters is transversal. -/
theorem isTransversal_of_isRegular {γ : ℝ → Q} (hγ : ContDiff ℝ ∞ γ)
    (hrest : ∃ ε > 0, (∀ t < ε, γ t = γ 0) ∧ ∀ t > 1 - ε, γ t = γ 1)
    (h : ∀ t, W.IsRegular (γ t)) : W.IsTransversal γ := by
  refine ⟨hγ, hrest, fun t => (h t).1, fun U g hg z hz y => ?_⟩
  obtain ⟨v, hv⟩ := (h z.2).2 U g hg z.1 hz y
  exact ⟨(v, 0), by rw [fderiv_comp_pathPoint hγ hg hz.1]; simpa [pathPoint] using hv⟩

end LevelFamily

namespace CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type}
  [DecidableEq ι] {X : CappedSystem P ι}

/-- **Levels persist.** -/
theorem IsLevel.eventually [FiniteDimensional ℝ P] {J : Finset ι} {q : P × ℝ} (h : X.IsLevel J q) :
    ∀ᶠ q' in 𝓝 q, X.IsLevel J q' :=
  h.isRegular.eventually.mono fun _ hq => ⟨hq.1, hq⟩

variable (X) {k : Type} [Field k] (A : SpaceTheory k) {J : Finset ι} {c : ℝ → P} {t : ℝ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem rest_sweepPath (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1) :
    ∃ ε > 0, (∀ u < ε, (c u, t) = (c 0, t)) ∧ ∀ u > 1 - ε, (c u, t) = (c 1, t) := by
  obtain ⟨ε, hε, h0, h1⟩ := hrest
  exact ⟨ε, hε, fun u hu => by rw [h0 u hu], fun u hu => by rw [h1 u hu]⟩

/-- The map of the track of a level along a rested path of parameters. -/
def sweep (hc : ContDiff ℝ ∞ c)
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1)
    (h : ∀ u, X.IsLevel J (c u, t)) (n : ℤ) :
    A.space (X.link (h 0)) n →ₗ[k] A.space (X.link (h 1)) n :=
  A.pathMap (LevelFamily.isTransversal_of_isRegular (γ := fun u => (c u, t))
      (hc.prodMk contDiff_const) (rest_sweepPath hrest) fun u => (h u).isRegular)
    (X.isLevelLink_link (h 0)) (X.isLevelLink_link (h 1)) n

/-- The map of the track of a section along a rested path of parameters. -/
def sectSweep {i : ι} (hc : ContDiff ℝ ∞ c)
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1)
    (h : ∀ u, (c u, t) ∈ (X.sect i).dom) (n : ℤ) :
    A.space (X.sectLink (h 0)) n →ₗ[k] A.space (X.sectLink (h 1)) n :=
  A.pathMap (LevelFamily.isTransversal_of_isRegular (γ := fun u => (c u, t))
      (hc.prodMk contDiff_const) (rest_sweepPath hrest) fun u => X.sect_regular' i _ (h u))
    (X.isLevelLink_sectLink (h 0)) (X.isLevelLink_sectLink (h 1)) n

/-- The smooth function that is `x` well before `0`, `0` on `[0, 1]` and `x - 1` well after. -/
def pauseTime (η x : ℝ) : ℝ :=
  x * (1 - Knot.smoothStep (-η) 0 x) + (x - 1) * Knot.smoothStep 1 (1 + η) x

theorem contDiff_pauseTime (η : ℝ) : ContDiff ℝ ∞ (pauseTime η) :=
  (contDiff_id.mul (contDiff_const.sub (Knot.contDiff_smoothStep _ _))).add
    ((contDiff_id.sub contDiff_const).mul (Knot.contDiff_smoothStep _ _))

theorem pauseTime_mem {η : ℝ} (hη : 0 < η) (x : ℝ) :
    (x ≤ 0 → x ≤ pauseTime η x ∧ pauseTime η x ≤ 0 ∧ (x ≤ -η → pauseTime η x = x)) ∧
      (0 ≤ x → x ≤ 1 → pauseTime η x = 0) ∧ (1 ≤ x → 0 ≤ pauseTime η x ∧
        pauseTime η x ≤ x - 1 ∧ (1 + η ≤ x → pauseTime η x = x - 1)) := by
  have h0 : x ≤ 1 → Knot.smoothStep 1 (1 + η) x = 0 :=
    fun h => Knot.smoothStep_of_le (by linarith) h
  have h1 : 0 ≤ x → Knot.smoothStep (-η) 0 x = 1 :=
    fun h => Knot.smoothStep_of_ge (by linarith) h
  have hs := fun a b => And.intro (Knot.smoothStep_nonneg a b x) (Knot.smoothStep_le_one a b x)
  refine ⟨fun h => ?_, fun h h' => by simp [pauseTime, h0 h', h1 h], fun h => ?_⟩
  · simp only [pauseTime, h0 (by linarith), mul_zero, add_zero]
    refine ⟨by nlinarith [(hs (-η) 0).1], by nlinarith [(hs (-η) 0).2], fun h' => ?_⟩
    rw [Knot.smoothStep_of_le (by linarith) h', sub_zero, mul_one]
  · simp only [pauseTime, h1 (by linarith), sub_self, mul_zero, zero_add]
    refine ⟨by nlinarith [(hs 1 (1 + η)).1], by nlinarith [(hs 1 (1 + η)).2], fun h' => ?_⟩
    rw [Knot.smoothStep_of_ge (by linarith) h', mul_one]

/-- **Sweeps commute with slabs.** -/
theorem sweep_slab (hc : ContDiff ℝ ∞ c)
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1) {a b : ℝ} (hab : a ≤ b)
    (ha : ∀ u, X.IsLevel J (c u, a)) (hb : ∀ u, X.IsLevel J (c u, b)) (n : ℤ) :
    X.sweep A hc hrest hb n ∘ₗ X.slab A hab (ha 0) (hb 0) n =
      X.slab A hab (ha 1) (hb 1) n ∘ₗ X.sweep A hc hrest ha n := by
  obtain ⟨ε, hε, hc0, hc1⟩ := id hrest
  have Ts : ∀ t, (∀ u, X.IsLevel J (c u, t)) →
      (X.family J).IsTransversal fun u => (c u, t) := fun t h =>
    LevelFamily.isTransversal_of_isRegular (hc.prodMk contDiff_const) (rest_sweepPath hrest)
      fun u => (h u).isRegular
  have T₀ := X.isTransversal_slabPath hab (ha 0) (hb 0)
  have T₁ := X.isTransversal_slabPath hab (ha 1) (hb 1)
  have j₀ : slabPath (c 0) a b 1 = (c 0, b) := slabPath_one _ _ _
  have j₁ : (c 1, a) = slabPath (c 1) a b 0 := (slabPath_zero _ _ _).symm
  have hJ₀ : pathJoin (slabPath (c 0) a b) (fun u => (c u, b)) 0 = (c 0, a) := by
    simp only [pathJoin, if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num), mul_zero, sub_zero,
      slabPath_zero]
  have hJ₀' : pathJoin (slabPath (c 0) a b) (fun u => (c u, b)) 1 = (c 1, b) := by
    simp only [pathJoin, if_neg (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num), mul_one,
      show (2 : ℝ) - 1 = 1 by norm_num]
  have hJ₁ : pathJoin (fun u => (c u, a)) (slabPath (c 1) a b) 0 = (c 0, a) := by
    simp only [pathJoin, if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num), mul_zero, sub_zero]
  have hJ₁' : pathJoin (fun u => (c u, a)) (slabPath (c 1) a b) 1 = (c 1, b) := by
    simp only [pathJoin, if_neg (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num), mul_one,
      show (2 : ℝ) - 1 = 1 by norm_num, slabPath_one]
  rw [sweep, sweep, slab, slab,
    ← A.pathMap_join T₀ (Ts b hb) j₀ _ _ (X.isLevelLink_link (hb 1))
      (by rw [hJ₀]; exact X.isLevelLink_link (ha 0))
      (by rw [hJ₀']; exact X.isLevelLink_link (hb 1)),
    ← A.pathMap_join (Ts a ha) T₁ j₁ (X.isLevelLink_link (ha 0)) (X.isLevelLink_link (ha 1)) _
      (by rw [hJ₁]; exact X.isLevelLink_link (ha 0))
      (by rw [hJ₁']; exact X.isLevelLink_link (hb 1))]
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism (T₀.join (Ts b hb) j₀)
    (L := X.link (ha 0)) (M := X.link (hb 1)) (by rw [hJ₀]; exact X.isLevelLink_link (ha 0))
    (by rw [hJ₀']; exact X.isLevelLink_link (hb 1))
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism ((Ts a ha).join T₁ j₁)
    (L := X.link (ha 0)) (M := X.link (hb 1)) (by rw [hJ₁]; exact X.isLevelLink_link (ha 0))
    (by rw [hJ₁']; exact X.isLevelLink_link (hb 1))
  rw [A.pathMap_eq _ _ _ hS, A.pathMap_eq _ _ _ hS']
  -- the slab slides from the beginning to the end
  set η := ε / 4 with hηdef
  have hη : 0 < η := by positivity
  let H : ℝ → ℝ → P × ℝ := fun u t =>
    (c (Real.smoothTransition u + pauseTime η (2 * t - Real.smoothTransition u)),
      slabHeight a b (2 * t - Real.smoothTransition u))
  have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * q.2 - Real.smoothTransition q.1 :=
    (contDiff_const.mul contDiff_snd).sub hσ
  have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => H q.1 q.2 :=
    (hc.comp (hσ.add ((contDiff_pauseTime η).comp hx))).prodMk ((contDiff_slabHeight a b).comp hx)
  have hlow : ∀ x, x ≤ 1 / 8 → slabHeight a b x = a := fun x h => by
    simp [slabHeight, restProfile_of_le h]
  have hhigh : ∀ x, 7 / 8 ≤ x → slabHeight a b x = b := fun x h => by
    simp [slabHeight, restProfile_of_ge h]
  set δ := min (ε / 4) (1 / 32) with hδdef
  have hδ : 0 < δ := by positivity
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδ32 : δ ≤ 1 / 32 := min_le_right _ _
  have hends : ∀ u t, (t < δ → H u t = (c 0, a)) ∧ (1 - δ < t → H u t = (c 1, b)) := by
    intro u t
    have s0 := Real.smoothTransition.nonneg u
    have s1 := Real.smoothTransition.le_one u
    obtain ⟨hp0, hp, hp1⟩ := pauseTime_mem hη (2 * t - Real.smoothTransition u)
    refine ⟨fun h => Prod.ext (hc0 _ ?_) (hlow _ (by linarith)),
      fun h => Prod.ext (hc1 _ ?_) (hhigh _ (by linarith))⟩
    · rcases le_total (2 * t - Real.smoothTransition u) 0 with h' | h'
      · obtain ⟨-, h2, h3⟩ := hp0 h'
        rcases le_total (2 * t - Real.smoothTransition u) (-η) with h4 | h4
        · linarith [h3 h4]
        · linarith
      · linarith [hp h' (by linarith)]
    · rcases le_total 1 (2 * t - Real.smoothTransition u) with h' | h'
      · obtain ⟨h2, -, h3⟩ := hp1 h'
        rcases le_total (1 + η) (2 * t - Real.smoothTransition u) with h4 | h4
        · linarith [h3 h4]
        · linarith
      · linarith [hp (by linarith) h']
  have hW : ∀ u, (X.family J).IsTransversal (H u) := by
    intro u
    have hc' : ContDiff ℝ ∞ (H u) := hH.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨hc', ⟨δ, hδ, fun t h => ((hends u t).1 h).trans ((hends u 0).1 hδ).symm, fun t h =>
      ((hends u t).2 h).trans ((hends u 1).2 (sub_lt_self 1 hδ)).symm⟩, fun t => ?_,
      fun U g hg z hz => ?_⟩
    · refine X.mem_dom_of_between (ha _).mem (hb _).mem ?_ ?_ <;> simp only [slabHeight] <;>
        nlinarith [(restProfile_mem_Icc (2 * t - Real.smoothTransition u)).1,
          (restProfile_mem_Icc (2 * t - Real.smoothTransition u)).2]
    set x := 2 * z.2 - Real.smoothTransition u with hxdef
    have hreg : slabHeight a b x = a ∨ slabHeight a b x = b →
        Function.Surjective (fderiv ℝ (g ∘ pathPoint (H u)) z) := by
      intro hab' y
      have hr : (X.family J).IsRegular (H u z.2) := by
        show (X.family J).IsRegular (_, slabHeight a b x)
        rcases hab' with e | e <;> rw [e]
        exacts [(ha _).isRegular, (hb _).isRegular]
      obtain ⟨v, hv⟩ := hr.2 U g hg z.1 hz y
      exact ⟨(v, 0), by
        rw [LevelFamily.fderiv_comp_pathPoint hc' hg hz.1]; simpa [pathPoint] using hv⟩
    rcases le_or_gt x (1 / 8) with h1 | h1
    · exact hreg (Or.inl (hlow x h1))
    rcases le_or_gt (7 / 8) x with h2 | h2
    · exact hreg (Or.inr (hhigh x h2))
    rcases hab.eq_or_lt with rfl | hlt
    · exact hreg (Or.inl (by simp [slabHeight]))
    intro y
    have hxd : HasDerivAt (fun s => 2 * s - Real.smoothTransition u) 2 z.2 := by
      simpa using ((hasDerivAt_id' z.2).const_mul 2).sub_const (Real.smoothTransition u)
    have hpause : pauseTime η =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < x by linarith) (show x < 1 by linarith)]
        with s hs
      exact (pauseTime_mem hη s).2.1 hs.1.le hs.2.le
    have hfst : (fun s => (H u s).1) =ᶠ[𝓝 z.2] fun _ => c (Real.smoothTransition u) := by
      filter_upwards [hxd.continuousAt.eventually hpause] with s hs
      simp only [H, hs, add_zero]
    have hd : deriv (H u) z.2 = ((0 : P), deriv (slabHeight a b) x * 2) := by
      refine HasDerivAt.deriv
        (HasDerivAt.prodMk ((hasDerivAt_const z.2 _).congr_of_eventuallyEq hfst) ?_)
      exact HasDerivAt.comp (h₂ := slabHeight a b) (h := fun s => 2 * s - Real.smoothTransition u)
        z.2 ((contDiff_slabHeight a b).differentiable (by simp) x).hasDerivAt hxd
    have hne : deriv (slabHeight a b) x * 2 ≠ 0 := by
      rw [deriv_slabHeight]
      exact (mul_pos (mul_pos (deriv_restProfile_pos h1 h2) (sub_pos.2 hlt)) two_pos).ne'
    obtain ⟨v, hv⟩ := X.isSurfaceOver' J _ U g hg (z.1, (H u z.2).2) hz
      (X.mem_dom_of_between (ha _).mem (hb _).mem
        (by simp only [H, slabHeight]; nlinarith [(restProfile_mem_Icc x).1])
        (by simp only [H, slabHeight]; nlinarith [(restProfile_mem_Icc x).2])) y
    refine ⟨(v.1, v.2 / (deriv (slabHeight a b) x * 2)), ?_⟩
    rw [LevelFamily.fderiv_comp_pathPoint hc' hg hz.1, hd]
    show fderiv ℝ g _ ((v.2 / (deriv (slabHeight a b) x * 2)) •
      ((0 : P), deriv (slabHeight a b) x * 2), v.1) = y
    rw [show (v.2 / (deriv (slabHeight a b) x * 2)) • ((0 : P), deriv (slabHeight a b) x * 2) =
      ((0 : P), v.2) by simp [div_mul_cancel₀ _ hne]]
    exact hv
  have hH0 : H 0 = pathJoin (slabPath (c 0) a b) (fun u => (c u, b)) := by
    funext t
    simp only [H, Real.smoothTransition.zero, sub_zero, zero_add, pathJoin, slabPath_eq]
    obtain ⟨hp0, hp, hp1⟩ := pauseTime_mem hη (2 * t)
    split_ifs with ht
    · refine Prod.ext (hc0 _ ?_) rfl
      rcases le_total (2 * t) 0 with h | h
      exacts [by linarith [(hp0 h).2.1], by linarith [hp h (by linarith)]]
    · obtain ⟨h2, h3, h4⟩ := hp1 (by linarith)
      refine Prod.ext ?_ (hhigh _ (by linarith))
      rcases le_total (1 + η) (2 * t) with h | h
      · rw [h4 h]
      · exact (hc0 _ (by linarith)).trans (hc0 _ (by linarith)).symm
  have hH1 : H 1 = pathJoin (fun u => (c u, a)) (slabPath (c 1) a b) := by
    funext t
    simp only [H, Real.smoothTransition.one, pathJoin, slabPath_eq, sub_zero]
    obtain ⟨hp0, hp, hp1⟩ := pauseTime_mem hη (2 * t - 1)
    split_ifs with ht
    · obtain ⟨h2, h3, h4⟩ := hp0 (by linarith)
      refine Prod.ext ?_ (hlow _ (by linarith))
      rcases le_total (2 * t - 1) (-η) with h | h
      · rw [h4 h, add_sub_cancel]
      · exact (hc1 _ (by linarith)).trans (hc1 _ (by linarith)).symm
    · refine Prod.ext (hc1 _ ?_) rfl
      rcases le_total (2 * t - 1) 1 with h | h
      exacts [by linarith [hp (by linarith) h], by linarith [(hp1 h).1]]
  exact congrFun (A.map_isotopic' S S' (LevelFamily.isotopicB_of_homotopy hH (fun u _ => hW u)
    ⟨δ, hδ, fun u t => ⟨fun h => ((hends u t).1 h).trans ((hends 0 0).1 hδ).symm, fun h =>
      ((hends u t).2 h).trans ((hends 0 1).2 (sub_lt_self 1 hδ)).symm⟩⟩ S S'
    (hH0.symm ▸ hS) (hH1.symm ▸ hS'))) n

end CappedSystem

end Lasagna.GlTwo

end
