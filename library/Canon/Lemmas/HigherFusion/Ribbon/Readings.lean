import Canon.Lemmas.HigherFusion.Ribbon.EndsComp
import Canon.Lemmas.HigherFusion.Ribbon.TangleRows
import Canon.Lemmas.HigherFusion.Ribbon.ChartChange

/-!
# Classes of families of tangles read along paths

A path in the parameters and heights of a family of tangles that rests near both ends reads the
family as curves with straightened ends, so for straightenings of its two configurations each
member has a class of framed tangles.  The class does not change when the path deforms or is run
through at another speed.

## Main definitions

* `HigherFusion.Ribbon.PathChart.rest`, `HigherFusion.Ribbon.PathChart.comap`: the resting path
  at a place and a path run along other parameters and times.
* `HigherFusion.Ribbon.IsReading`: paths that rest near both ends.
* `HigherFusion.Ribbon.IsEndOf`: the configuration of a family at a place of a path.
* `HigherFusion.Ribbon.ReadsAs`: the class of a family along a path.

## Main results

* `HigherFusion.Ribbon.ReadsAs.unique`, `HigherFusion.Ribbon.ReadsAs.of_family`,
  `HigherFusion.Ribbon.ReadsAs.congr_slice`, `HigherFusion.Ribbon.ReadsAs.comap`.
-/

open Set Filter Topology Function
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord TangleB

variable {k : Fin 3 → ℕ} {l : ℕ}

namespace PathChart

/-- The path that rests at the place `p`. -/
def rest (D : PathChart l) (p : ℝ × ℝ) : PathChart l where
  level _ := D.level p
  speed _ := 0
  point _ := D.point p
  left j _ := D.left j p
  width j _ := D.width j p

/-- The path at the parameters `g` and the times `φ`. -/
def comap (D : PathChart l) (g : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : PathChart l where
  level q := D.level (g q.1, φ q)
  speed q := D.speed (g q.1, φ q) * fderiv ℝ φ q (0, 1)
  point q := D.point (g q.1, φ q)
  left j q := D.left j (g q.1, φ q)
  width j q := D.width j (g q.1, φ q)

/-- The member over `u`, as a path that does not depend on the parameter. -/
def still (D : PathChart l) (u : ℝ) : PathChart l :=
  D.comap (fun _ => u) Prod.snd

/-- The speed of the member. -/
theorem still_speed (D : PathChart l) (u : ℝ) (q : ℝ × ℝ) :
    (D.still u).speed q = D.speed (u, q.2) := by
  show D.speed (u, q.2) * fderiv ℝ Prod.snd q (0, 1) = _
  rw [fderiv_snd]
  simp

end PathChart

/-- A path in the boxes that rests near both ends. -/
structure IsReading (I : ∀ i, IntSimplex (k i) l) (D : PathChart l) : Prop
    extends IsPathChart I D where
  bottom : IsRest D (Iio (1 / 4)) (0, 0)
  top : IsRest D (Ioi (3 / 4)) (0, 1)

/-- Changes of time that keep the rests at the ends. -/
structure IsEndFn (φ : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  deriv_pos : ∀ q, 0 < fderiv ℝ φ q (0, 1)
  lt_quarter : ∀ u, ∀ t < 1 / 4, φ (u, t) < 1 / 4
  quarters_lt : ∀ u, ∀ t, 3 / 4 < t → 3 / 4 < φ (u, t)

/-- Doing nothing to the time. -/
theorem isEndFn_snd : IsEndFn Prod.snd :=
  ⟨contDiff_snd, fun q => by rw [fderiv_snd]; simp, fun _ _ h => h, fun _ _ h => h⟩

namespace IsReading

variable {I : ∀ i, IntSimplex (k i) l} {D : PathChart l} (hD : IsReading I D)
include hD

/-- Near the ends the height waits in an interval. -/
theorem waiting {u t : ℝ} (ht : t < 1 / 4 ∨ 3 / 4 < t) :
    D.speed (u, t) = 0 ∧
      ∃ m, D.level (u, t) ∈ Icc ((I 2).a m (D.point (u, t))) ((I 2).b m (D.point (u, t))) := by
  rcases ht with ht | ht
  · obtain ⟨e1, e2, e3, -⟩ := hD.bottom u t ht
    exact ⟨e3, by rw [e1, e2]; exact hD.waits 0 0 (by norm_num) (by simp)⟩
  · obtain ⟨e1, e2, e3, -⟩ := hD.top u t ht
    exact ⟨e3, by rw [e1, e2]; exact hD.waits 0 1 (by norm_num) (by simp)⟩

/-- The conditions of a path hold at all times. -/
theorem at_all (u t : ℝ) :
    (∀ j : Fin 2, D.left j (u, t) ≤ (I j.castSucc).b 0 (D.point (u, t)) ∧
      (I j.castSucc).a (Fin.last _) (D.point (u, t)) ≤ D.left j (u, t) + D.width j (u, t)) ∧
    D.level (u, t) ∈ Ioo ((I 2).a 0 (D.point (u, t))) ((I 2).b (Fin.last _) (D.point (u, t))) ∧
    ((0 < D.speed (u, t) ∧ fderiv ℝ D.level (u, t) (0, 1) = D.speed (u, t) ∧
      fderiv ℝ (fun p => (D.point p).1) (u, t) (0, 1) = 0 ∧
      ∀ j, fderiv ℝ (D.left j) (u, t) (0, 1) = 0 ∧ fderiv ℝ (D.width j) (u, t) (0, 1) = 0) ∨
    (D.speed (u, t) = 0 ∧
      ∃ m, D.level (u, t) ∈ Icc ((I 2).a m (D.point (u, t))) ((I 2).b m (D.point (u, t))))) := by
  by_cases ht : t ∈ Ioo (-1 : ℝ) 2
  · exact ⟨hD.contains u t ht, hD.between u t ht, hD.climb_or_wait u t ht⟩
  have h : t < 1 / 4 ∨ 3 / 4 < t := by
    rcases not_and_or.1 ht with h | h <;> [left; right] <;> linarith [not_lt.1 h]
  refine ⟨?_, ?_, .inr (hD.waiting h)⟩
  · intro j
    rcases h with h | h
    · obtain ⟨-, e2, -, e4⟩ := hD.bottom u t h
      rw [e2, (e4 j).1, (e4 j).2]
      exact hD.contains 0 0 (by norm_num) j
    · obtain ⟨-, e2, -, e4⟩ := hD.top u t h
      rw [e2, (e4 j).1, (e4 j).2]
      exact hD.contains 0 1 (by norm_num) j
  · rcases h with h | h
    · obtain ⟨e1, e2, -, -⟩ := hD.bottom u t h
      rw [e1, e2]
      exact hD.between 0 0 (by norm_num)
    · obtain ⟨e1, e2, -, -⟩ := hD.top u t h
      rw [e1, e2]
      exact hD.between 0 1 (by norm_num)

/-- Resting at a place where the height waits gives a path. -/
theorem rest {p : ℝ × ℝ}
    (hp : ∃ m, D.level p ∈ Icc ((I 2).a m (D.point p)) ((I 2).b m (D.point p))) :
    IsReading I (D.rest p) := by
  obtain ⟨h1, h2, -⟩ := hD.at_all p.1 p.2
  exact
    { smooth := contDiff_const
      smooth_point := contDiff_const (c := (D.point p).1)
      smooth_left := fun _ => contDiff_const
      smooth_width := fun _ => contDiff_const
      continuous_speed := continuous_const
      width_pos := fun j _ => hD.width_pos j p
      contains := fun _ _ _ => h1
      climb_or_wait := fun _ _ _ => .inr ⟨rfl, hp⟩
      between := fun _ _ _ => h2
      waits := fun _ _ _ _ => hp
      bottom := fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
      top := fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩ }

/-- The resting path at the bottom. -/
theorem rest₀ : IsReading I (D.rest (0, 0)) :=
  hD.rest (hD.waits 0 0 (by norm_num) (by simp))

/-- The resting path at the top. -/
theorem rest₁ : IsReading I (D.rest (0, 1)) :=
  hD.rest (hD.waits 0 1 (by norm_num) (by simp))

/-- A path at other parameters and times that keep the rests. -/
theorem comap {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {φ : ℝ × ℝ → ℝ} (hφ : IsEndFn φ) :
    IsReading I (D.comap g φ) := by
  have hΦ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (g q.1, φ q) :=
    (hg.comp contDiff_fst).prodMk hφ.smooth
  have hd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F},
      ContDiff ℝ ∞ f → ∀ q : ℝ × ℝ, fderiv ℝ (fun q => f (g q.1, φ q)) q (0, 1) =
        fderiv ℝ φ q (0, 1) • fderiv ℝ f (g q.1, φ q) (0, 1) := by
    intro F _ _ f hf q
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (g q.1, φ q))
        (((fderiv ℝ g q.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (fderiv ℝ φ q)) q :=
      ((hg.differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst).prodMk
        (hφ.smooth.differentiable (by simp) q).hasFDerivAt
    have h2 := ((hf.differentiable (by simp) (g q.1, φ q)).hasFDerivAt.comp q h1).fderiv
    refine (congrArg (fun L => L (0, 1)) h2).trans ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', map_zero]
    rw [← map_smul]
    simp
  have hend : ∀ u : ℝ, ∀ t, t ∉ Ioo (0 : ℝ) 1 → φ (u, t) < 1 / 4 ∨ 3 / 4 < φ (u, t) := by
    intro u t ht
    rcases not_and_or.1 ht with h | h
    · exact .inl (hφ.lt_quarter u t (by linarith [not_lt.1 h]))
    · exact .inr (hφ.quarters_lt u t (by linarith [not_lt.1 h]))
  have ends : ∀ {J : Set ℝ} {p : ℝ × ℝ}, (∀ u, ∀ t ∈ J, φ (u, t) ∈ J) → IsRest D J p →
      ∀ q : ℝ × ℝ, q.2 ∈ J → IsRest (D.comap g φ) J q := by
    intro J p hJ hp q hq u t ht
    obtain ⟨a1, a2, a3, a4⟩ := hp (g u) _ (hJ u t ht)
    obtain ⟨b1, b2, -, b4⟩ := hp (g q.1) _ (hJ q.1 q.2 hq)
    refine ⟨a1.trans b1.symm, a2.trans b2.symm, ?_, fun j =>
      ⟨(a4 j).1.trans (b4 j).1.symm, (a4 j).2.trans (b4 j).2.symm⟩⟩
    show D.speed (g u, φ (u, t)) * _ = 0
    rw [a3, zero_mul]
  exact
    { smooth := hD.smooth.comp hΦ
      smooth_point := hD.smooth_point.comp hΦ
      smooth_left := fun j => (hD.smooth_left j).comp hΦ
      smooth_width := fun j => (hD.smooth_width j).comp hΦ
      continuous_speed := (hD.continuous_speed.comp hΦ.continuous).mul
        ((hφ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
      width_pos := fun j _ => hD.width_pos j _
      contains := fun u t _ => (hD.at_all _ _).1
      climb_or_wait := fun u t _ => by
        rcases (hD.at_all (g u) (φ (u, t))).2.2 with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1⟩
        · refine .inl ⟨mul_pos h0 (hφ.deriv_pos _), (hd hD.smooth (u, t)).trans ?_,
            (hd hD.smooth_point (u, t)).trans (by rw [h2, smul_zero]), fun j =>
              ⟨(hd (hD.smooth_left j) (u, t)).trans (by rw [(h3 j).1, smul_zero]),
                (hd (hD.smooth_width j) (u, t)).trans (by rw [(h3 j).2, smul_zero])⟩⟩
          rw [h1, smul_eq_mul, mul_comm]
          rfl
        · refine .inr ⟨?_, h1⟩
          show D.speed (g u, φ (u, t)) * _ = 0
          rw [h0, zero_mul]
      between := fun u t _ => (hD.at_all _ _).2.1
      waits := fun u t _ ht => (hD.waiting (hend u t ht)).2
      bottom := ends (fun u t => hφ.lt_quarter u t) hD.bottom (0, 0)
        (show (0 : ℝ) < 1 / 4 by norm_num)
      top := ends (fun u t => hφ.quarters_lt u t) hD.top (0, 1) (show (3 / 4 : ℝ) < 1 by norm_num) }

/-- The member over a parameter is a path. -/
theorem still (u : ℝ) : IsReading I (D.still u) :=
  hD.comap contDiff_const isEndFn_snd

end IsReading

/-- Scaling by ones changes nothing. -/
theorem scaleCoords_one (x : EuclideanThree) : scaleCoords (fun _ => 1) x = x :=
  PiLp.ext fun i => by simp [scaleCoords_apply]

section Rows

variable {σ : PBordSimplex 0 1 3 k l} {r : Total 0 3 l → Fin 2 → Fin 3 → ℝ}
  {I : ∀ i, IntSimplex (k i) l} {D D' : PathChart l}

/-- Where one path is the other at another parameter, the tangents and framings agree. -/
theorem IsNormalRows.rowFields_congr (hr : IsNormalRows σ r) (hg : IsPathChart I D)
    (hg' : IsPathChart I D') (hI : I = σ.I) {g : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hT : ∀ (x : EuclideanThree) (u : ℝ), height x ∈ J →
      boxTotal D' (x, u) = boxTotal D (x, g u) ∧ pathFactor D' (x, u) = pathFactor D (x, g u))
    {x : EuclideanThree} {u : ℝ} (hx : height x ∈ J) :
    ((x, u) ∈ chartFamily D' σ.M ↔ (x, g u) ∈ chartFamily D σ.M) ∧
      ((x, u) ∈ chartFamily D' σ.M → rowTangent D' σ r (x, u) = rowTangent D σ r (x, g u) ∧
        rowFraming D' r (x, u) = rowFraming D r (x, g u)) := by
  obtain ⟨e1, e2⟩ := hT x u hx
  have hmem : (x, u) ∈ chartFamily D' σ.M ↔ (x, g u) ∈ chartFamily D σ.M := by
    show boxTotal D' (x, u) ∈ σ.M ∧ _ ↔ _
    rw [e1]
    exact Iff.rfl
  have hrows : chartRow D' r (x, u) = chartRow D r (x, g u) := by
    funext j i
    simp only [chartRow, e1, e2]
  refine ⟨hmem, fun hy => ⟨?_, by simp only [rowFraming, hrows]⟩⟩
  have hz : (scaleCoords (fun _ => 1) x + 0, g u) ∈ chartFamily D σ.M := by
    rw [scaleCoords_one, add_zero]; exact hmem.1 hy
  obtain ⟨⟨c, -, hc⟩, -⟩ := hr.exists_change hg hg' hI (a := fun _ => 1) (fun _ => one_pos) 0
    (g := g) hJ (fun x u h => by rw [scaleCoords_one, add_zero]; exact (hT x u h).1)
    (fun x u h i => by rw [scaleCoords_one, add_zero, one_mul, (hT x u h).2]) hx hy hz
  rw [scaleCoords_one, scaleCoords_one, add_zero] at hc
  have h1 := ((hg'.isCurveFamily hI).unitTangent_spec (hr.orientsFibres hg' hI) hy).2
  have h2 := ((hg.isCurveFamily hI).unitTangent_spec (hr.orientsFibres hg hI) (hmem.1 hy)).2
  have hcov : rowCovector D' r (x, u) = rowCovector D r (x, g u) := by
    simp only [rowCovector, hrows]
  rw [hcov, show unitTangent (chartFamily D' σ.M) (rowCovector D' r) (x, u) =
    c • unitTangent (chartFamily D σ.M) (rowCovector D r) (x, g u) from hc, map_smul, h2,
    smul_eq_mul, mul_one] at h1
  rw [hc, h1, one_smul]

end Rows

variable {σ : OrientedTangSimplex k l} {D D' : PathChart l}

/-- The tangent field of a family of tangles read along a path. -/
abbrev readTangent (σ : OrientedTangSimplex k l) (D : PathChart l) :
    EuclideanThree × ℝ → EuclideanThree :=
  rowTangent D σ.toPBordSimplex (tangleRows σ)

/-- The framing of a family of tangles read along a path. -/
abbrev readFraming (σ : OrientedTangSimplex k l) (D : PathChart l) :
    EuclideanThree × ℝ → EuclideanThree :=
  rowFraming D (tangleRows σ)

/-- The configuration of a family of tangles at a place of a path: resting there, the family is
the vertical lines over it. -/
def IsEndOf {m : ℕ} (σ : OrientedTangSimplex k l) (D : PathChart l) (p : ℝ × ℝ)
    (P : PointConfig m) : Prop :=
  P.IsAlong (Ioo (-1) 2) (chartFamily (D.rest p) σ.M) (readTangent σ (D.rest p))
    (readFraming σ (D.rest p))

/-- At a waiting place of a path a family of tangles has a configuration. -/
theorem IsReading.exists_isEndOf (hD : IsReading σ.I D) {p : ℝ × ℝ}
    (hp : ∃ m, D.level p ∈ Icc ((σ.I 2).a m (D.point p)) ((σ.I 2).b m (D.point p))) :
    ∃ (m : ℕ) (P : PointConfig m), IsEndOf σ D p P :=
  (isNormalRows_tangleRows σ).exists_pointConfig (hD.rest hp).toIsPathChart rfl isOpen_Ioo
    subset_rfl (.inl rfl) (by norm_num) fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Where a path rests, a family agrees with the family read along the resting path. -/
theorem IsRest.fields_eq {p : ℝ × ℝ} {J : Set ℝ} (hrest : IsRest D J p) (hD : IsPathChart σ.I D)
    (hp : IsPathChart σ.I (D.rest p)) (hJ : IsOpen J) {y : EuclideanThree × ℝ}
    (hy : height y.1 ∈ J) :
    (y ∈ chartFamily D σ.M ↔ y ∈ chartFamily (D.rest p) σ.M) ∧
      (y ∈ chartFamily D σ.M → readTangent σ D y = readTangent σ (D.rest p) y ∧
        readFraming σ D y = readFraming σ (D.rest p) y) :=
  (isNormalRows_tangleRows σ).rowFields_congr hp hD rfl (g := id) hJ (fun x u hx => by
    obtain ⟨a1, a2, a3, a4⟩ := hrest u (height x) hx
    have hph : paramHeight (x, u) = (u, height x) := rfl
    refine ⟨Prod.ext rfl (Prod.ext (funext fun i => ?_) a2), funext fun i => ?_⟩
    · show boxCoord D i (x, u) = boxCoord (D.rest p) i (x, u)
      simp only [boxCoord, PathChart.rest, hph, a1, (a4 _).1, (a4 _).2]
    · simp only [pathFactor, PathChart.rest, hph, a3, (a4 _).2, id_eq]) hy

/-- Where a path rests, a family is the vertical lines over its configuration there. -/
theorem IsEndOf.isAlong {m : ℕ} {P : PointConfig m} {p : ℝ × ℝ} {J : Set ℝ}
    (hP : IsEndOf σ D p P) (hD : IsPathChart σ.I D) (hp : IsPathChart σ.I (D.rest p))
    (hJ : IsOpen J) (hJ' : J ⊆ Ioo (-1) 2) (hrest : IsRest D J p) :
    P.IsAlong J (chartFamily D σ.M) (readTangent σ D) (readFraming σ D) := by
  have key := fun y hy => hrest.fields_eq hD hp hJ (y := y) hy
  refine ⟨fun y hy => (key y hy).1.trans (hP.1 y (hJ' hy)), fun y hy hh i hi => ?_⟩
  rw [((key y hh).2 hy).1, ((key y hh).2 hy).2]
  exact hP.2 y ((key y hh).1.1 hy) (hJ' hh) i hi

variable {m n : ℕ} {P₀ : PointConfig m} {P₁ : PointConfig n}
  {S₀ : Straightening P₀} {S₁ : Straightening P₁}

/-- A family read along a path with configurations at both ends is a family with straightened
ends. -/
theorem IsReading.isEnded (hD : IsReading σ.I D) (h₀ : IsEndOf σ D (0, 0) P₀)
    (h₁ : IsEndOf σ D (0, 1) P₁) :
    IsEnded (chartFamily D σ.M) (readTangent σ D) (readFraming σ D) P₀ P₁ :=
  ⟨(isNormalRows_tangleRows σ).isRawFamily hD.toIsPathChart rfl,
    h₀.isAlong hD.toIsPathChart hD.rest₀.toIsPathChart isOpen_Ioo
      (Ioo_subset_Ioo le_rfl (by norm_num)) fun u t ht => hD.bottom u t ht.2,
    h₁.isAlong hD.toIsPathChart hD.rest₁.toIsPathChart isOpen_Ioo
      (Ioo_subset_Ioo (by norm_num) le_rfl) fun u t ht => hD.top u t ht.1⟩

/-- The member over a parameter does not depend on the parameter. -/
theorem IsReading.isStill (hD : IsReading σ.I D) (u₀ : ℝ) :
    IsStill (chartFamily (D.still u₀) σ.M) (readTangent σ (D.still u₀))
      (readFraming σ (D.still u₀)) := by
  have hp := (hD.still u₀).toIsPathChart
  have key : ∀ x u u', ((x, u) ∈ chartFamily (D.still u₀) σ.M ↔
        (x, u') ∈ chartFamily (D.still u₀) σ.M) ∧
      ((x, u) ∈ chartFamily (D.still u₀) σ.M →
        readTangent σ (D.still u₀) (x, u) = readTangent σ (D.still u₀) (x, u') ∧
          readFraming σ (D.still u₀) (x, u) = readFraming σ (D.still u₀) (x, u')) := by
    intro x u u'
    refine (isNormalRows_tangleRows σ).rowFields_congr hp hp rfl (g := fun _ => u') isOpen_univ
      (fun z w _ => ⟨rfl, funext fun i => ?_⟩) (mem_univ _)
    have hs : (D.still u₀).speed (paramHeight (z, w)) = (D.still u₀).speed (paramHeight (z, u')) :=
      by rw [PathChart.still_speed, PathChart.still_speed]; rfl
    simp only [pathFactor, hs]
    rfl
  exact ⟨fun x u u' => (key x u u').1, fun x u u' h => ((key x u u').2 h).1,
    fun x u u' h => ((key x u u').2 h).2⟩

/-- The class `f` is read by the member over `u` of the family along the path. -/
def ReadsAs (σ : OrientedTangSimplex k l) (D : PathChart l) (S₀ : Straightening P₀)
    (S₁ : Straightening P₁) (u : ℝ) (f : FramedHom S₀.word S₁.word) : Prop :=
  IsReading σ.I D ∧
    IsEndsClass (chartFamily D σ.M) (readTangent σ D) (readFraming σ D) S₀ S₁ u f

/-- Every member over `[0, 1]` reads a class. -/
theorem IsReading.exists_readsAs (hD : IsReading σ.I D) (h₀ : IsEndOf σ D (0, 0) P₀)
    (h₁ : IsEndOf σ D (0, 1) P₁) (S₀ : Straightening P₀) (S₁ : Straightening P₁) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : ∃ f, ReadsAs σ D S₀ S₁ u f :=
  ((hD.isEnded h₀ h₁).exists_isEndsClass S₀ S₁ hu).imp fun _ hf => ⟨hD, hf⟩

namespace ReadsAs

variable {f f' : FramedHom S₀.word S₁.word} {u u' : ℝ}

/-- A member reads one class. -/
theorem unique (hf : ReadsAs σ D S₀ S₁ u f) (hf' : ReadsAs σ D S₀ S₁ u f') : f = f' :=
  hf.2.unique hf'.2

/-- **Deformations of paths keep the class.** -/
theorem of_family (hf : ReadsAs σ D S₀ S₁ 0 f) : ReadsAs σ D S₀ S₁ 1 f :=
  ⟨hf.1, hf.2.of_family⟩

/-- Two members that are read at the same places have the same class. -/
theorem congr_slice (hf : ReadsAs σ D S₀ S₁ u f) (hD' : IsReading σ.I D')
    (h : ∀ t, D'.level (u', t) = D.level (u, t) ∧ D'.speed (u', t) = D.speed (u, t) ∧
      D'.point (u', t) = D.point (u, t) ∧
      ∀ j, D'.left j (u', t) = D.left j (u, t) ∧ D'.width j (u', t) = D.width j (u, t)) :
    ReadsAs σ D' S₀ S₁ u' f := by
  have hD := hf.1
  have hsame : D'.still u' = D.still u := by
    have hs : (D'.still u').speed = (D.still u).speed := funext fun q => by
      rw [PathChart.still_speed, PathChart.still_speed]
      exact (h q.2).2.1
    have hl : (D'.still u').level = (D.still u).level := funext fun q => (h q.2).1
    have hp : (D'.still u').point = (D.still u).point := funext fun q => (h q.2).2.2.1
    have hle : (D'.still u').left = (D.still u).left :=
      funext fun j => funext fun q => ((h q.2).2.2.2 j).1
    have hw : (D'.still u').width = (D.still u).width :=
      funext fun j => funext fun q => ((h q.2).2.2.2 j).2
    generalize D'.still u' = A, D.still u = B at hs hl hp hle hw
    cases A
    cases B
    congr
  have key : ∀ {E : PathChart l}, IsReading σ.I E → ∀ (w : ℝ) (x : EuclideanThree),
      ((x, w) ∈ chartFamily (E.still w) σ.M ↔ (x, w) ∈ chartFamily E σ.M) ∧
      ((x, w) ∈ chartFamily (E.still w) σ.M →
        readTangent σ (E.still w) (x, w) = readTangent σ E (x, w) ∧
          readFraming σ (E.still w) (x, w) = readFraming σ E (x, w)) := fun {E} hE w x => by
    refine (isNormalRows_tangleRows σ).rowFields_congr hE.toIsPathChart
      (hE.still w).toIsPathChart rfl (g := fun _ => w) isOpen_univ
      (fun z v _ => ⟨rfl, funext fun i => ?_⟩) (mem_univ _)
    have hs : (E.still w).speed (paramHeight (z, v)) = E.speed (paramHeight (z, w)) := by
      rw [PathChart.still_speed]; rfl
    simp only [pathFactor, hs]
    rfl
  have hst := hD.isStill u
  have mem : ∀ x, ((x, u) ∈ chartFamily D σ.M ↔ (x, u') ∈ chartFamily D' σ.M) ∧
      ((x, u) ∈ chartFamily D σ.M → readTangent σ D' (x, u') = readTangent σ D (x, u) ∧
        readFraming σ D' (x, u') = readFraming σ D (x, u)) := by
    intro x
    obtain ⟨a, a'⟩ := key hD u x
    obtain ⟨b, b'⟩ := key hD' u' x
    rw [hsame] at b b'
    have hm := hst.mem_iff x u u'
    refine ⟨a.symm.trans (hm.trans b), fun hx => ?_⟩
    have h1 := a.2 hx
    have h2 := hm.1 h1
    rw [← (b' h2).1, ← (b' h2).2, ← (a' h1).1, ← (a' h1).2]
    exact ⟨(hst.tangent_eq x u u' h1).symm, (hst.framing_eq x u u' h1).symm⟩
  -- next to the ends both paths rest at the same places
  have along : ∀ {q : ℕ} {P : PointConfig q} {J : Set ℝ} {t₀ : ℝ}, IsOpen J → t₀ ∈ J →
      IsRest D J (0, t₀) → IsRest D' J (0, t₀) → IsPathChart σ.I (D.rest (0, t₀)) →
      P.IsAlong J (chartFamily D σ.M) (readTangent σ D) (readFraming σ D) →
      P.IsAlong J (chartFamily D' σ.M) (readTangent σ D') (readFraming σ D') := by
    intro q P J t₀ hJ ht hr hr' hp hP
    have e : D'.rest (0, t₀) = D.rest (0, t₀) := by
      obtain ⟨a1, a2, -, a4⟩ := hr u t₀ ht
      obtain ⟨b1, b2, -, b4⟩ := hr' u' t₀ ht
      obtain ⟨c1, -, c3, c4⟩ := h t₀
      simp only [PathChart.rest, ← a1, ← b1, c1, ← a2, ← b2, c3, ← (a4 _).1, ← (a4 _).2,
        ← (b4 _).1, ← (b4 _).2, (c4 _).1, (c4 _).2]
    have k₁ := fun y hy => hr.fields_eq hD.toIsPathChart hp hJ (y := y) hy
    have k₂ := fun y hy => hr'.fields_eq hD'.toIsPathChart (e ▸ hp) hJ (y := y) hy
    rw [e] at k₂
    refine ⟨fun y hy => ((k₂ y hy).1.trans (k₁ y hy).1.symm).trans (hP.1 y hy),
      fun y hy hh i hi => ?_⟩
    have hy' := (k₁ y hh).1.2 ((k₂ y hh).1.1 hy)
    rw [((k₂ y hh).2 hy).1, ((k₂ y hh).2 hy).2, ← ((k₁ y hh).2 hy').1, ← ((k₁ y hh).2 hy').2]
    exact hP.2 y hy' hh i hi
  have hE : IsEnded (chartFamily D' σ.M) (readTangent σ D') (readFraming σ D') P₀ P₁ :=
    ⟨(isNormalRows_tangleRows σ).isRawFamily hD'.toIsPathChart rfl,
      along isOpen_Ioo (by norm_num) (fun w t ht => hD.bottom w t ht.2)
        (fun w t ht => hD'.bottom w t ht.2) hD.rest₀.toIsPathChart hf.2.1.along₀,
      along isOpen_Ioo (by norm_num) (fun w t ht => hD.top w t ht.1)
        (fun w t ht => hD'.top w t ht.1) hD.rest₁.toIsPathChart hf.2.1.along₁⟩
  exact ⟨hD', hf.2.congr_mod hE (fun x _ => (mem x).1)
    (fun x hx _ => ⟨1, one_pos, by rw [one_smul]; exact ((mem x).2 hx).1⟩)
    fun x hx _ => ⟨0, by rw [zero_smul, add_zero]; exact ((mem x).2 hx).2⟩⟩

/-- **Changes of time keep the class.** -/
theorem comap (hf : ReadsAs σ D S₀ S₁ u f) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {φ : ℝ × ℝ → ℝ}
    (hφ : IsEndFn φ) {w : ℝ} (hw : g w = u) : ReadsAs σ (D.comap g φ) S₀ S₁ w f := by
  set st := Real.smoothTransition
  have hst : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff
  let φw : ℝ → ℝ := fun t => φ (w, t)
  let Φ : ℝ × ℝ → ℝ := fun q => (1 - st q.1) * q.2 + st q.1 * φw q.2
  have hφw : ContDiff ℝ ∞ φw := hφ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hdw : ∀ t, HasDerivAt φw (fderiv ℝ φ (w, t) (0, 1)) t := fun t =>
    (hφ.smooth.differentiable (by simp) (w, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t w).prodMk (hasDerivAt_id t))
  have hΦ : ContDiff ℝ ∞ Φ := ((contDiff_const.sub (hst.comp contDiff_fst)).mul contDiff_snd).add
    ((hst.comp contDiff_fst).mul (hφw.comp contDiff_snd))
  have hdΦ : ∀ q : ℝ × ℝ, fderiv ℝ Φ q (0, 1) =
      (1 - st q.1) + st q.1 * fderiv ℝ φ (w, q.2) (0, 1) := fun q => by
    have h0 := (hΦ.differentiable (by simp) (q.1, q.2)).hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    have h1 : HasDerivAt (fun t => Φ (q.1, t)) (fderiv ℝ Φ q (0, 1)) q.2 := h0
    refine h1.unique ?_
    simpa [Φ, Pi.add_def] using ((hasDerivAt_id q.2).const_mul (1 - st q.1)).add
        ((hdw q.2).const_mul (st q.1))
  have hst01 : ∀ s, 0 ≤ st s ∧ st s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hE : IsEndFn Φ := by
    refine ⟨hΦ, fun q => ?_, fun s t ht => ?_, fun s t ht => ?_⟩
    · rw [hdΦ]
      rcases (hst01 q.1).1.lt_or_eq with h | h
      · nlinarith [mul_pos h (hφ.deriv_pos (w, q.2)), (hst01 q.1).2]
      · simp [← h]
    · have := hφ.lt_quarter w t ht
      simp only [Φ, φw]
      rcases (hst01 s).1.lt_or_eq with h | h
      · nlinarith [mul_pos h (sub_pos.2 this), (hst01 s).2]
      · rw [← h]; linarith
    · have := hφ.quarters_lt w t ht
      simp only [Φ, φw]
      rcases (hst01 s).1.lt_or_eq with h | h
      · nlinarith [mul_pos h (sub_pos.2 this), (hst01 s).2]
      · rw [← h]; linarith
  have hK := hf.1.comap (contDiff_const (c := u)) hE
  have hst0 : st 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hst1 : st 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have h0 : ReadsAs σ (D.comap (fun _ => u) Φ) S₀ S₁ 0 f := hf.congr_slice hK fun t => by
    have e : Φ (0, t) = t := by simp [Φ, hst0]
    refine ⟨?_, ?_, ?_, fun j => ⟨?_, ?_⟩⟩ <;> simp only [PathChart.comap, e]
    rw [hdΦ, hst0]
    simp
  refine h0.of_family.congr_slice (hf.1.comap hg hφ) fun t => ?_
  have e : Φ (1, t) = φ (w, t) := by simp [Φ, φw, hst1]
  refine ⟨?_, ?_, ?_, fun j => ⟨?_, ?_⟩⟩ <;> simp only [PathChart.comap, e, hw]
  rw [hdΦ, hst1]
  simp

end ReadsAs

end HigherFusion.Ribbon
