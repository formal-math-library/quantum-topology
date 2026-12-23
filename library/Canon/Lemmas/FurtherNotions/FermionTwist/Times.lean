import Canon.Lemmas.FurtherNotions.FermionTwist.CoreSigns
import Canon.Lemmas.Supergeometry.Line.LocalModel

/-!
# Differences of time in a family

## Main definitions

* `FurtherNotions.timeSub Y x y`: the difference of the times of the points `x` and `y` of the family
  `Y`, which are near each other.

## Main results

* `FurtherNotions.eventually_timeSub_map`: isometries preserve differences of time.
* `FurtherNotions.exists_timeCurve`: the curves that are parametrised by time.
-/

open TopologicalSpace Set Filter Topology Supermanifold

noncomputable section

namespace FurtherNotions

variable {S S' : Supermanifold.{0}} {f : Supermanifold.Hom S' S}

open Classical in
/-- The difference of the times of two near points of a family. -/
def timeSub (Y : LineFamily S) (x y : Y.total.space) : ℝ :=
  if h : y ∈ (nearChart Y x).domain then ((nearChart Y x).position Y.proj ⟨y, h⟩).2 -
    ((nearChart Y x).position Y.proj ⟨x, mem_nearChart Y x⟩).2 else 0

theorem timeSub_eq {Y : LineFamily S} {x y : Y.total.space} (h : y ∈ (nearChart Y x).domain) :
    timeSub Y x y = ((nearChart Y x).position Y.proj ⟨y, h⟩).2 -
      ((nearChart Y x).position Y.proj ⟨x, mem_nearChart Y x⟩).2 :=
  dif_pos h

/-- In every chart the difference of the times of near points with the same parameter is the
same. -/
theorem eventually_timeSub_eq {Y : LineFamily S} {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {y : Y.total.space} (hy : y ∈ c.domain) : ∀ᶠ z in 𝓝 y, ∀ h : z ∈ c.domain,
      Y.proj z = Y.proj y →
        timeSub Y y z = (c.position Y.proj ⟨z, h⟩).2 - (c.position Y.proj ⟨y, hy⟩).2 := by
  obtain ⟨W, h₁, h₂, hyW, hW⟩ :=
    (Y.isometricAt c hc _ (nearChart_mem Y y) y hy (mem_nearChart Y y)).time_sub_time
  filter_upwards [W.2.mem_nhds hyW] with z hz h hp
  exact (timeSub_eq (h₂ hz)).trans (hW ⟨z, hz⟩ ⟨y, hyW⟩ hp)

/-- The differences of time add up. -/
theorem timeSub_add {Y : LineFamily S} (x : Y.total.space) : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y,
    Y.proj z = Y.proj y → timeSub Y x z = timeSub Y x y + timeSub Y y z := by
  filter_upwards [(nearChart Y x).domain.2.mem_nhds (mem_nearChart Y x)] with y hy
  filter_upwards [eventually_timeSub_eq (nearChart_mem Y x) hy,
    (nearChart Y x).domain.2.mem_nhds hy] with z hz hz' hp
  rw [hz hz' hp, timeSub_eq hz', timeSub_eq hy]
  ring

/-- An isometry preserves differences of time. -/
theorem eventually_timeSub_map {Y' : LineFamily S'} {Y : LineFamily S}
    {φ : LocalHom Y'.total Y.total} (hφ : LineFamily.IsIsometry f Y' Y φ) (y : φ.domain) :
    ∀ᶠ z in 𝓝 y, Y'.proj z.1 = Y'.proj y.1 →
      timeSub Y (φ.map y) (φ.map z) = timeSub Y' y.1 z.1 := by
  obtain ⟨W, h₁, h₂, hyW, hW⟩ := (hφ.2 _ (nearChart_mem Y' y.1) _ (nearChart_mem Y (φ.map y)) y
    (mem_nearChart Y' y.1) (mem_nearChart Y (φ.map y))).time_sub_time
  filter_upwards [W.2.mem_nhds hyW] with z hz hp
  have k (x : W) := evalAt_pullback φ.map (nearChart Y (φ.map y)).coords.time ⟨x.1, h₂ x.2⟩
  have k' (x : W) := evalAt_pullback (Y'.total.incl φ.domain) (nearChart Y' y.1).coords.time
    ⟨x.1, h₁ x.2⟩
  refine (timeSub_eq (h₂ hz)).trans (Eq.trans ?_ (timeSub_eq (h₁ hz)).symm)
  exact (congrArg₂ (· - ·) (k ⟨z, hz⟩) (k ⟨y, hyW⟩)).symm.trans ((hW ⟨z, hz⟩ ⟨y, hyW⟩ hp).trans
    (congrArg₂ (· - ·) (k' ⟨z, hz⟩) (k' ⟨y, hyW⟩)))

/-- Through each point of a family there is a curve that is parametrised by time. -/
theorem exists_timeCurve (Y : LineFamily S) (x : Y.total.space) {P : Y.total.space → Prop}
    (hP : ∀ᶠ q in 𝓝 x, P q) : ∃ r > 0, ∃ g : ℝ → Y.total.space, ContinuousOn g {t | |t| ≤ r} ∧
      (∀ t, |t| ≤ r → P (g t) ∧ Y.proj (g t) = Y.proj x ∧ timeSub Y x (g t) = t) ∧
        ∀ᶠ q in 𝓝 x, Y.proj q = Y.proj x → |timeSub Y x q| < r ∧ g (timeSub Y x q) = q := by
  let c := nearChart Y x
  let f := c.position Y.proj
  have hf : IsOpenEmbedding f := (Y.isOpenEmbedding c (nearChart_mem Y x)).1
  let x' : c.domain := ⟨x, mem_nearChart Y x⟩
  have : Nonempty c.domain := ⟨x'⟩
  let e := hf.toOpenPartialHomeomorph f
  have he (z : c.domain) : e.symm (f z) = z := hf.toOpenPartialHomeomorph_left_inv f
  let k (t : ℝ) : S.space × ℝ := (Y.proj x, (f x').2 + t)
  have hk : Continuous k := by fun_prop
  have hk₀ : k 0 = f x' := Prod.ext rfl (add_zero _)
  obtain ⟨r, hr, hrk⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hk.continuousAt.preimage_mem_nhds
    (hk₀ ▸ hf.isOpenMap.image_mem_nhds (x := x')
      (continuous_subtype_val.continuousAt.eventually hP)))
  have key {t : ℝ} (ht : |t| ≤ r) : ∃ z : c.domain, P z ∧ f z = k t := by
    refine hrk ?_
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  refine ⟨r, hr, fun t => (e.symm (k t)).1, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨z, -, hz⟩ := key ht
    have h : k t ∈ e.target := (hf.toOpenPartialHomeomorph_target f).superset ⟨z, hz⟩
    exact (continuous_subtype_val.continuousAt.comp
      ((e.continuousAt_symm h).comp hk.continuousAt)).continuousWithinAt
  · obtain ⟨z, hz, hzt⟩ := key ht
    have e' : e.symm (k t) = z := hzt ▸ he z
    beta_reduce
    rw [e']
    exact ⟨hz, congrArg Prod.fst hzt, (timeSub_eq z.2).trans
      ((congrArg (fun k => k.2 - (f x').2) hzt).trans (add_sub_cancel_left _ _))⟩
  · have hf₂ : Continuous fun q => |(f q).2 - (f x').2| :=
      (hf.continuous.snd.sub continuous_const).abs
    have h := hf₂.continuousAt.eventually_lt (x₀ := x') (g := fun _ => r) continuousAt_const
      (by simpa using hr)
    rw [← c.domain.isOpenEmbedding'.map_nhds_eq x', eventually_map]
    filter_upwards [h] with q hq hp
    have e' : timeSub Y x q = (f q).2 - (f x').2 := timeSub_eq q.2
    have hk' : k (timeSub Y x q) = f q := Prod.ext hp.symm (by rw [e']; exact add_sub_cancel _ _)
    exact ⟨e' ▸ hq, by rw [hk', he]⟩

/-- Near each point there are points of positive and of negative time. -/
theorem exists_timeSub_neg (Y : LineFamily S) (x : Y.total.space) {P : Y.total.space → Prop}
    (hP : ∀ᶠ q in 𝓝 x, P q) (σ : ℤˣ) :
    ∃ q, P q ∧ Y.proj q = Y.proj x ∧ (σ : ℤ) * timeSub Y x q < 0 := by
  obtain ⟨r, hr, g, -, hg, -⟩ := exists_timeCurve Y x hP
  have hσ : ((σ : ℤ) : ℝ) * σ = 1 := by exact_mod_cast Int.units_coe_mul_self σ
  obtain ⟨h₁, h₂, h₃⟩ := hg (-((σ : ℤ) * r)) (by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [abs_of_pos hr])
  refine ⟨_, h₁, h₂, ?_⟩
  rwa [h₃, mul_neg, ← mul_assoc, hσ, one_mul, neg_lt_zero]

end FurtherNotions

end
