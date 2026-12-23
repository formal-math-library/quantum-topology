/-
The points of a drawing at one height.
-/
import Canon.Lemmas.Analysis.MorseReparam
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Drawing
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Slide
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The points of a drawing at one height

Two drawings with points of the same kinds at one height are carried onto each other near this
height.

## Main definitions

* `FurtherNotions.PlanarIsotopy.IsLike`: the local condition.
* `FurtherNotions.PlanarIsotopy.SameRow`: the sets have points of the same kind at one height.

## Main results

* `FurtherNotions.PlanarIsotopy.exists_isSlide_of_isLike`: the slide.
* `FurtherNotions.PlanarIsotopy.isLike_of_isRegularAt`, `FurtherNotions.PlanarIsotopy.isLike_of_isMinAt`,
  `FurtherNotions.PlanarIsotopy.isLike_of_isMaxAt`, `FurtherNotions.PlanarIsotopy.isLike_of_isVertexAt`:
  points of one kind look alike.
* `FurtherNotions.PlanarIsotopy.IsDrawing.finite_level`: finiteness.
* `FurtherNotions.PlanarIsotopy.eq_of_leftCount_eq`: the points are told apart by their numbers.
* `FurtherNotions.PlanarIsotopy.SameRow.eventually_ncard`: the difference of the numbers.
-/

open Set Filter Topology ShadedPlanar
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Sets that look alike near one height

Let two closed sets have the same finite number of points at one height, and let points of the same
number, counted from the left, have neighbourhoods that a map keeping the height identifies. Then a
slide of the plane carries one set onto the other near this height. -/

section Level

/-- A smooth map which keeps the height and increases along the horizontal lines identifies the set
`S` near `z` with the set `S'` near `z'`; it is a translation if `P` holds. -/
def IsLike (P : Prop) (S S' : Set ℂ) (z z' : ℂ) : Prop :=
  ∃ μ : ℂ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ w, 0 < fderiv ℝ μ w 1) ∧ μ z = z'.re ∧
    (P → ∀ w, μ w = w.re + (z'.re - z.re)) ∧ ∀ᶠ w in 𝓝 z, w ∈ S ↔ (⟨μ w, w.im⟩ : ℂ) ∈ S'

/-- The number of points on the left, counted on the real line. -/
theorem leftCount_mk (S : Set ℂ) (a y : ℝ) :
    leftCount S ⟨a, y⟩ = {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S ∧ x < a}.ncard := by
  have hinj : Function.Injective fun x : ℝ => (⟨x, y⟩ : ℂ) := fun _ _ h => congrArg Complex.re h
  rw [← ncard_image_of_injective _ hinj, leftCount]
  congr 1
  ext w
  constructor
  · rintro ⟨hw, h1, h2⟩
    have h3 : (⟨w.re, y⟩ : ℂ) = w := Complex.ext rfl h1.symm
    exact ⟨w.re, ⟨by rwa [h3], h2⟩, h3⟩
  · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩
    exact ⟨hx, rfl, hxa⟩

/-- Two finite sets of reals with the same number of elements are matched in order. -/
theorem exists_strictMonoOn_image_eq {A A' : Finset ℝ} (h : A.card = A'.card) :
    ∃ m : ℝ → ℝ, StrictMonoOn m A ∧ m '' A = A' := by
  let e : A ≃o A' := (A.orderIsoOfFin rfl).symm.trans (A'.orderIsoOfFin h.symm)
  classical
  refine ⟨fun x => if hx : x ∈ A then e ⟨x, hx⟩ else 0, fun a ha b hb hab => ?_, ?_⟩
  · simp only [Finset.mem_coe] at ha hb
    simp only [ha, hb, dif_pos]
    exact e.strictMono (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Finset.mem_coe] at hx
      simp only [hx, dif_pos]
      exact (e ⟨x, hx⟩).2
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).2, ?_⟩
      simp

/-- **Two sets that look alike near one height are carried onto each other near this height by a
slide.** The points of `V` are those near which the slide is a translation. -/
theorem exists_isSlide_of_isLike {S S' V : Set ℂ} {r y₀ : ℝ} (hr : 0 < r) (hS : IsClosed S)
    (hS' : IsClosed S') (hSr : ∀ z ∈ S, |z.re| < r) (hSr' : ∀ z ∈ S', |z.re| < r)
    (hfin : {x : ℝ | (⟨x, y₀⟩ : ℂ) ∈ S}.Finite) (hfin' : {x : ℝ | (⟨x, y₀⟩ : ℂ) ∈ S'}.Finite)
    (hcard : {x : ℝ | (⟨x, y₀⟩ : ℂ) ∈ S}.ncard = {x : ℝ | (⟨x, y₀⟩ : ℂ) ∈ S'}.ncard)
    (hlike : ∀ a a', (⟨a, y₀⟩ : ℂ) ∈ S → (⟨a', y₀⟩ : ℂ) ∈ S' →
      leftCount S ⟨a, y₀⟩ = leftCount S' ⟨a', y₀⟩ →
      IsLike ((⟨a, y₀⟩ : ℂ) ∈ V) S S' ⟨a, y₀⟩ ⟨a', y₀⟩) :
    ∃ F : ℂ → ℝ, IsSlide r F ∧
      (∀ᶠ y in 𝓝 y₀, ∀ x, (⟨x, y⟩ : ℂ) ∈ S ↔ (⟨F ⟨x, y⟩, y⟩ : ℂ) ∈ S') ∧
      ∀ a, (⟨a, y₀⟩ : ℂ) ∈ S → (⟨a, y₀⟩ : ℂ) ∈ V → ∃ a', (⟨a', y₀⟩ : ℂ) ∈ S' ∧
        leftCount S ⟨a, y₀⟩ = leftCount S' ⟨a', y₀⟩ ∧
        ∀ᶠ w in 𝓝 (⟨a, y₀⟩ : ℂ), F w = w.re + (a' - a) := by
  obtain ⟨A, hA⟩ : ∃ A : Finset ℝ, ↑A = {x : ℝ | (⟨x, y₀⟩ : ℂ) ∈ S} :=
    ⟨hfin.toFinset, hfin.coe_toFinset⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Finset ℝ, ↑A' = {x : ℝ | (⟨x, y₀⟩ : ℂ) ∈ S'} :=
    ⟨hfin'.toFinset, hfin'.coe_toFinset⟩
  have hmA : ∀ x, x ∈ A ↔ (⟨x, y₀⟩ : ℂ) ∈ S := fun x => Set.ext_iff.1 hA x
  have hmA' : ∀ x, x ∈ A' ↔ (⟨x, y₀⟩ : ℂ) ∈ S' := fun x => Set.ext_iff.1 hA' x
  rw [← hA, ← hA', ncard_coe_finset, ncard_coe_finset] at hcard
  obtain ⟨m, hm, hmi⟩ := exists_strictMonoOn_image_eq hcard
  have hmem : ∀ a ∈ A, m a ∈ A' := fun a ha => Finset.mem_coe.1 (hmi ▸ mem_image_of_mem m ha)
  -- the matching keeps the number of points on the left
  have hcount : ∀ a ∈ A, leftCount S ⟨a, y₀⟩ = leftCount S' ⟨m a, y₀⟩ := by
    intro a ha
    rw [leftCount_mk, leftCount_mk]
    have h1 : {x : ℝ | (⟨x, y₀⟩ : ℂ) ∈ S' ∧ x < m a} =
        m '' {x : ℝ | (⟨x, y₀⟩ : ℂ) ∈ S ∧ x < a} := by
      ext x
      constructor
      · rintro ⟨hx, hxa⟩
        obtain ⟨b, hb, rfl⟩ : x ∈ m '' A := hmi ▸ (hmA' x).2 hx
        exact ⟨b, ⟨(hmA b).1 hb, (hm.lt_iff_lt hb ha).1 hxa⟩, rfl⟩
      · rintro ⟨b, ⟨hb, hba⟩, rfl⟩
        exact ⟨(hmA' _).1 (hmem b ((hmA b).2 hb)), hm ((hmA b).2 hb) ha hba⟩
    rw [h1, (hm.injOn.mono fun x hx => (hmA x).2 hx.1).ncard_image]
  have hex : ∀ a, ∃ μ : ℂ → ℝ, a ∈ A → ContDiff ℝ ∞ μ ∧ (∀ w, 0 < fderiv ℝ μ w 1) ∧
      μ ⟨a, y₀⟩ = m a ∧ ((⟨a, y₀⟩ : ℂ) ∈ V → ∀ w, μ w = w.re + (m a - a)) ∧
      ∀ᶠ w in 𝓝 (⟨a, y₀⟩ : ℂ), w ∈ S ↔ (⟨μ w, w.im⟩ : ℂ) ∈ S' := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨μ, h⟩ := hlike a (m a) ((hmA a).1 ha) ((hmA' _).1 (hmem a ha)) (hcount a ha)
      exact ⟨μ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose μ hμ using hex
  obtain ⟨F, hF, hFA⟩ := exists_isSlide_germs (y₀ := y₀) hr A μ
    (fun a ha => hSr _ ((hmA a).1 ha)) (fun a ha => (hμ a ha).1) (fun a ha => (hμ a ha).2.1)
    (fun a ha => by rw [(hμ a ha).2.2.1]; exact hSr' _ ((hmA' _).1 (hmem a ha)))
    fun a ha b hb hab => by
      simp only [(hμ a ha).2.2.1, (hμ b hb).2.2.1]
      exact hm ha hb hab
  have hFm : ∀ a ∈ A, F ⟨a, y₀⟩ = m a := fun a ha => by
    rw [(hFA a ha).self_of_nhds, (hμ a ha).2.2.1]
  refine ⟨F, hF, ?_, fun a ha haV => ?_⟩
  · have hmain : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ Icc (-r) r,
        ((⟨x, y⟩ : ℂ) ∈ S ↔ (⟨F ⟨x, y⟩, y⟩ : ℂ) ∈ S') := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
      have hc : Continuous fun q : ℝ × ℝ => (⟨q.2, q.1⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk continuous_fst)
      have hev : ∀ᶠ w in 𝓝 (⟨x, y₀⟩ : ℂ), w ∈ S ↔ (⟨F w, w.im⟩ : ℂ) ∈ S' := by
        by_cases hx : x ∈ A
        · filter_upwards [hFA x hx, (hμ x hx).2.2.2.2] with w h1 h2
          rw [h1, h2]
        · have hcF : Continuous fun w : ℂ => (⟨F w, w.im⟩ : ℂ) :=
            Complex.equivRealProdCLM.symm.continuous.comp
              (hF.contDiff.continuous.prodMk Complex.continuous_im)
          have h1 : (⟨x, y₀⟩ : ℂ) ∉ S := fun h => hx ((hmA x).2 h)
          have h2 : (⟨F ⟨x, y₀⟩, y₀⟩ : ℂ) ∉ S' := by
            intro h
            obtain ⟨b, hb, hbx⟩ : F ⟨x, y₀⟩ ∈ m '' A := hmi ▸ (hmA' _).2 h
            have h3 : F ⟨b, y₀⟩ = F ⟨x, y₀⟩ := (hFm b hb).trans hbx
            exact hx ((hF.strictMono y₀).injective h3 ▸ hb)
          filter_upwards [hS.isOpen_compl.mem_nhds h1,
            hcF.continuousAt.eventually (hS'.isOpen_compl.mem_nhds h2)] with w h3 h4
          exact iff_of_false h3 h4
      exact (hc.tendsto' (y₀, x) ⟨x, y₀⟩ rfl).eventually hev
    filter_upwards [hmain] with y hy x
    by_cases hx : |x| ≤ r
    · exact hy x (abs_le.1 hx)
    · have h1 : F ⟨x, y⟩ = x := hF.eq_re ⟨x, y⟩ (not_le.1 hx).le
      rw [h1]
      exact iff_of_false (fun h => hx (hSr _ h).le) fun h => hx (hSr' _ h).le
  · have haA := (hmA a).2 ha
    refine ⟨m a, (hmA' _).1 (hmem a haA), hcount a haA, ?_⟩
    filter_upwards [hFA a haA] with w hw
    rw [hw, (hμ a haA).2.2.2.1 haV]

end Level

/-! ### Points of one kind look alike

Two regular points, two minima, two maxima or two vertices of two sets of the plane, at one height,
have neighbourhoods identified by a map that keeps the height. For minima and maxima this is the
Morse lemma in one variable. -/

section LocalForms

variable {S S' : Set ℂ} {z z' : ℂ}

/-- Two regular points look alike. -/
theorem isLike_of_isRegularAt (hz : IsRegularAt S z) (hz' : IsRegularAt S' z') (hzS : z ∈ S)
    (hzS' : z' ∈ S') (him : z.im = z'.im) : IsLike False S S' z z' := by
  obtain ⟨g, hg, h⟩ := hz
  obtain ⟨g', hg', h'⟩ := hz'
  have h0 : z.re = g z.im := h.self_of_nhds.1 hzS
  have h0' : z'.re = g' z'.im := h'.self_of_nhds.1 hzS'
  have him' : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  have hμ : ContDiff ℝ ∞ fun w : ℂ => w.re + (g' w.im - g w.im) :=
    Complex.reCLM.contDiff.add ((hg'.comp him').sub (hg.comp him'))
  refine ⟨fun w => w.re + (g' w.im - g w.im), hμ, fun w => ?_, ?_, False.elim, ?_⟩
  · have h1 := hasDerivAt_mk_left (hμ.differentiable (by simp)) w.re w.im
    have h2 : HasDerivAt (fun x : ℝ => x + (g' w.im - g w.im)) 1 w.re :=
      (hasDerivAt_id _).add_const _
    rw [show fderiv ℝ (fun w : ℂ => w.re + (g' w.im - g w.im)) w 1 = 1 from h1.unique h2]
    exact one_pos
  · simp only
    rw [h0, h0', him]
    ring
  · have hc : Tendsto (fun w : ℂ => (⟨w.re + (g' w.im - g w.im), w.im⟩ : ℂ)) (𝓝 z) (𝓝 z') := by
      have h1 : Continuous fun w : ℂ => (⟨w.re + (g' w.im - g w.im), w.im⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          (hμ.continuous.prodMk Complex.continuous_im)
      refine h1.tendsto' _ _ (Complex.ext ?_ him)
      simp only
      rw [h0, h0', him]
      ring
    filter_upwards [h, hc.eventually h'] with w h1 h2
    rw [h1, h2]
    constructor <;> intro h3 <;> linarith

/-- Two graphs over the real part with the same quadratic normal form look alike. -/
theorem isLike_of_sq {g g' a a' : ℝ → ℝ} {c : ℝ} (ha : TangleB.IsIncrDiffeo a)
    (ha' : TangleB.IsIncrDiffeo a') (h0 : a z.re = 0) (h0' : a' z'.re = 0)
    (hg : ∀ᶠ x in 𝓝 z.re, g x = z.im + c * a x ^ 2)
    (hg' : ∀ᶠ x in 𝓝 z'.re, g' x = z'.im + c * a' x ^ 2) (him : z.im = z'.im)
    (h : ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.im = g w.re) (h' : ∀ᶠ w in 𝓝 z', w ∈ S' ↔ w.im = g' w.re) :
    IsLike False S S' z z' := by
  have hb : TangleB.IsIncrDiffeo fun x => Function.invFun a' (a x) := ha'.invFun.comp ha
  have hbz : Function.invFun a' (a z.re) = z'.re := by rw [h0, ← h0', ha'.invFun_apply]
  have hμ : ContDiff ℝ ∞ fun w : ℂ => Function.invFun a' (a w.re) :=
    hb.contDiff.comp Complex.reCLM.contDiff
  refine ⟨fun w => Function.invFun a' (a w.re), hμ, fun w => ?_, hbz, False.elim, ?_⟩
  · have h1 := hasDerivAt_mk_left (hμ.differentiable (by simp)) w.re w.im
    rw [show fderiv ℝ (fun w : ℂ => Function.invFun a' (a w.re)) w 1 = _ from
      h1.unique (hb.hasDerivAt w.re)]
    exact hb.deriv_pos _
  · have hc : Tendsto (fun w : ℂ => (⟨Function.invFun a' (a w.re), w.im⟩ : ℂ)) (𝓝 z) (𝓝 z') := by
      have h1 : Continuous fun w : ℂ => (⟨Function.invFun a' (a w.re), w.im⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          (hμ.continuous.prodMk Complex.continuous_im)
      exact h1.tendsto' _ _ (Complex.ext hbz him)
    filter_upwards [h, hc.eventually h', (Complex.continuous_re.tendsto z).eventually hg,
      hc.eventually ((Complex.continuous_re.tendsto z').eventually hg')] with w h1 h2 h3 h4
    rw [h1, h2, h3, h4, ha'.apply_invFun, him]

/-- The quadratic normal form of a function at a nondegenerate minimum. -/
theorem exists_isIncrDiffeo_of_min {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {x₀ : ℝ} (h1 : deriv g x₀ = 0)
    (h2 : 0 < deriv (deriv g) x₀) :
    ∃ a : ℝ → ℝ, TangleB.IsIncrDiffeo a ∧ a x₀ = 0 ∧ ∀ᶠ x in 𝓝 x₀, g x = g x₀ + 1 * a x ^ 2 := by
  obtain ⟨ε, hε, h⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_sign_eq_of_deriv_pos h2 h1)
  have hdist : ∀ x, x₀ - ε / 2 ≤ x → x ≤ x₀ + ε / 2 → dist x x₀ < ε := fun x hx hx' => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨a, ha, ha0, hga⟩ := MorseReparam.exists_isIncrDiffeo_sq_of_min hg
    (p := x₀ - ε / 2) (q := x₀ + ε / 2) (by linarith) (by linarith) h1 h2
    (fun x hx => by
      have h3 := h (hdist x hx.1 (by linarith [hx.2]))
      rw [sign_neg (show x - x₀ < 0 by linarith [hx.2]), sign_eq_neg_one_iff] at h3
      exact h3)
    (fun x hx => by
      have h3 := h (hdist x (by linarith [hx.1]) hx.2)
      rw [sign_pos (show 0 < x - x₀ by linarith [hx.1]), sign_eq_one_iff] at h3
      exact h3)
  refine ⟨a, ha, ha0, ?_⟩
  filter_upwards [Icc_mem_nhds (show x₀ - ε / 2 < x₀ by linarith)
    (show x₀ < x₀ + ε / 2 by linarith)] with x hx
  rw [hga x hx, one_mul]

/-- Two minima look alike. -/
theorem isLike_of_isMinAt (hz : IsMinAt S z) (hz' : IsMinAt S' z') (hzS : z ∈ S) (hzS' : z' ∈ S')
    (him : z.im = z'.im) : IsLike False S S' z z' := by
  obtain ⟨g, hg, h1, h2, h⟩ := hz
  obtain ⟨g', hg', h1', h2', h'⟩ := hz'
  obtain ⟨a, ha, ha0, hga⟩ := exists_isIncrDiffeo_of_min hg h1 h2
  obtain ⟨a', ha', ha0', hga'⟩ := exists_isIncrDiffeo_of_min hg' h1' h2'
  rw [← h.self_of_nhds.1 hzS] at hga
  rw [← h'.self_of_nhds.1 hzS'] at hga'
  exact isLike_of_sq ha ha' ha0 ha0' hga hga' him h h'

/-- Two maxima look alike. -/
theorem isLike_of_isMaxAt (hz : IsMaxAt S z) (hz' : IsMaxAt S' z') (hzS : z ∈ S) (hzS' : z' ∈ S')
    (him : z.im = z'.im) : IsLike False S S' z z' := by
  obtain ⟨g, hg, h1, h2, h⟩ := hz
  obtain ⟨g', hg', h1', h2', h'⟩ := hz'
  have key : ∀ {g : ℝ → ℝ} {x₀ : ℝ}, ContDiff ℝ ∞ g → deriv g x₀ = 0 → deriv (deriv g) x₀ < 0 →
      ∃ a : ℝ → ℝ, TangleB.IsIncrDiffeo a ∧ a x₀ = 0 ∧
        ∀ᶠ x in 𝓝 x₀, g x = g x₀ + -1 * a x ^ 2 := by
    intro g x₀ hg h1 h2
    have hd : deriv (fun x => -g x) = fun x => -deriv g x := funext fun x => deriv.neg
    obtain ⟨a, ha, ha0, hga⟩ := exists_isIncrDiffeo_of_min (g := fun x => -g x) (x₀ := x₀) hg.neg
      (by rw [hd]; simp [h1]) (by rw [hd, deriv.fun_neg]; linarith)
    exact ⟨a, ha, ha0, hga.mono fun x hx => by linarith⟩
  obtain ⟨a, ha, ha0, hga⟩ := key hg h1 h2
  obtain ⟨a', ha', ha0', hga'⟩ := key hg' h1' h2'
  rw [← h.self_of_nhds.1 hzS] at hga
  rw [← h'.self_of_nhds.1 hzS'] at hga'
  exact isLike_of_sq ha ha' ha0 ha0' hga hga' him h h'

/-- Two vertices with the same number of rays look alike, by a translation. -/
theorem isLike_of_isVertexAt {P : Prop} {n : ℕ} (hz : IsVertexAt n S z) (hz' : IsVertexAt n S' z')
    (him : z.im = z'.im) : IsLike P S S' z z' := by
  have hμ : ContDiff ℝ ∞ fun w : ℂ => w.re + (z'.re - z.re) :=
    Complex.reCLM.contDiff.add contDiff_const
  refine ⟨fun w => w.re + (z'.re - z.re), hμ, fun w => ?_, by ring, fun _ _ => rfl, ?_⟩
  · have h1 := hasDerivAt_mk_left (hμ.differentiable (by simp)) w.re w.im
    have h2 : HasDerivAt (fun x : ℝ => x + (z'.re - z.re)) 1 w.re := (hasDerivAt_id _).add_const _
    rw [show fderiv ℝ (fun w : ℂ => w.re + (z'.re - z.re)) w 1 = 1 from h1.unique h2]
    exact one_pos
  · have hc : Tendsto (fun w : ℂ => (⟨w.re + (z'.re - z.re), w.im⟩ : ℂ)) (𝓝 z) (𝓝 z') := by
      have h1 : Continuous fun w : ℂ => (⟨w.re + (z'.re - z.re), w.im⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          (hμ.continuous.prodMk Complex.continuous_im)
      exact h1.tendsto' _ _ (Complex.ext (by ring) him)
    filter_upwards [hz, hc.eventually hz'] with w h1 h2
    rw [h1, h2, show w - z = (⟨w.re + (z'.re - z.re), w.im⟩ : ℂ) - z' from
      Complex.ext (by simp; ring) (by simp [him])]

end LocalForms

/-! ### The points of a drawing at one height

A drawing has finitely many points at every height, so each of them is determined by the number of
points on its left. -/

section Finite

variable {ι : Type} {S : Set ℂ} {z : ℂ}

/-- The directions of the marked points point upwards. -/
theorem markDir_im_pos {n j : ℕ} (h : j < n) : 0 < (markDir n j).im := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hj : (j : ℝ) < n := by exact_mod_cast h
  have h1 : 0 < ((j : ℝ) + 1) / (n + 1) := by positivity
  have h2 : ((j : ℝ) + 1) / (n + 1) < 1 := by rw [div_lt_one hn]; linarith
  have hpi := Real.pi_pos
  rw [markDir, Complex.exp_ofReal_mul_I_im]
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_ <;> nlinarith

/-- A regular point is isolated among the points of its height. -/
theorem IsRegularAt.isolated (h : IsRegularAt S z) (hz : z ∈ S) :
    ∀ᶠ x in 𝓝 z.re, (⟨x, z.im⟩ : ℂ) ∈ S → x = z.re := by
  obtain ⟨g, -, h⟩ := h
  have hc : Tendsto (fun x : ℝ => (⟨x, z.im⟩ : ℂ)) (𝓝 z.re) (𝓝 z) :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk continuous_const)).tendsto' _ _ rfl
  filter_upwards [hc.eventually h] with x hx hxS
  exact (hx.1 hxS).trans (h.self_of_nhds.1 hz).symm

/-- A minimum is isolated among the points of its height. -/
theorem IsMinAt.isolated (h : IsMinAt S z) (hz : z ∈ S) :
    ∀ᶠ x in 𝓝 z.re, (⟨x, z.im⟩ : ℂ) ∈ S → x = z.re := by
  obtain ⟨g, hg, h1, h2, h⟩ := h
  obtain ⟨a, ha, ha0, hga⟩ := exists_isIncrDiffeo_of_min hg h1 h2
  have hc : Tendsto (fun x : ℝ => (⟨x, z.im⟩ : ℂ)) (𝓝 z.re) (𝓝 z) :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk continuous_const)).tendsto' _ _ rfl
  filter_upwards [hc.eventually h, hga] with x hx hx' hxS
  have h3 : z.im = g x := hx.1 hxS
  have h4 : z.im = g z.re := h.self_of_nhds.1 hz
  refine ha.strictMono.injective (ha0.symm ▸ ?_)
  exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

/-- A maximum is isolated among the points of its height. -/
theorem IsMaxAt.isolated (h : IsMaxAt S z) (hz : z ∈ S) :
    ∀ᶠ x in 𝓝 z.re, (⟨x, z.im⟩ : ℂ) ∈ S → x = z.re := by
  obtain ⟨g, hg, h1, h2, h⟩ := h
  have hd : deriv (fun x => -g x) = fun x => -deriv g x := funext fun x => deriv.neg
  obtain ⟨a, ha, ha0, hga⟩ := exists_isIncrDiffeo_of_min (g := fun x => -g x) (x₀ := z.re) hg.neg
    (by rw [hd]; simp [h1]) (by rw [hd, deriv.fun_neg]; linarith)
  have hc : Tendsto (fun x : ℝ => (⟨x, z.im⟩ : ℂ)) (𝓝 z.re) (𝓝 z) :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk continuous_const)).tendsto' _ _ rfl
  filter_upwards [hc.eventually h, hga] with x hx hx' hxS
  have h3 : z.im = g x := hx.1 hxS
  have h4 : z.im = g z.re := h.self_of_nhds.1 hz
  refine ha.strictMono.injective (ha0.symm ▸ ?_)
  exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

/-- A vertex is isolated among the points of its height. -/
theorem IsVertexAt.isolated {n : ℕ} (h : IsVertexAt n S z) :
    ∀ᶠ x in 𝓝 z.re, (⟨x, z.im⟩ : ℂ) ∈ S → x = z.re := by
  have hc : Tendsto (fun x : ℝ => (⟨x, z.im⟩ : ℂ)) (𝓝 z.re) (𝓝 z) :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk continuous_const)).tendsto' _ _ rfl
  filter_upwards [hc.eventually h] with x hx hxS
  rcases hx.1 hxS with h0 | ⟨j, hj, t, -, ht⟩
  · exact congrArg Complex.re (sub_eq_zero.1 h0)
  · have him := congrArg Complex.im ht
    have hre := congrArg Complex.re ht
    simp only [Complex.sub_im, sub_self, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.sub_re] at him hre
    rcases mul_eq_zero.1 him.symm with h1 | h1
    · rw [h1, zero_mul] at hre
      linarith
    · exact absurd h1 (markDir_im_pos hj).ne'

/-- An event is isolated among the points of its height. -/
theorem IsEvent.isolated {X : ι → Colour} {v : ι → ℂ} {g : Slice ι} (h : IsEvent X v S g z) :
    ∀ᶠ x in 𝓝 z.re, (⟨x, z.im⟩ : ℂ) ∈ S → x = z.re := by
  obtain ⟨hz, -, h⟩ := h
  cases g with
  | min p => exact IsMinAt.isolated h hz
  | max p => exact IsMaxAt.isolated h hz
  | disc p i => exact IsVertexAt.isolated h.2

/-- A closed set in a strip has finitely many points at every height if every point is isolated
among the points of its height. -/
theorem finite_level_of_isolated {r : ℝ} (hS : IsClosed S) (hr : ∀ z ∈ S, |z.re| < r)
    (h : ∀ z ∈ S, ∀ᶠ x in 𝓝 z.re, (⟨x, z.im⟩ : ℂ) ∈ S → x = z.re) (y : ℝ) :
    {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.Finite := by
  have hc : Continuous fun x : ℝ => (⟨x, y⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hK : IsCompact {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S} :=
    isCompact_Icc.of_isClosed_subset (hS.preimage hc) fun x hx => abs_le.1 (hr _ hx).le
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK subset_rfl
  rw [accPt_iff_frequently] at hacc
  obtain ⟨x', ⟨hne, hx'⟩, hiso⟩ := (hacc.and_eventually (h _ hx)).exists
  exact hne (hiso hx')

namespace IsDrawing

variable {X : ι → Colour} {v : ι → ℂ} {s t r : ℝ} {A B : Set ℝ} {w : List (Slice ι)}

/-- A drawing has finitely many points at every height. -/
theorem finite_level (h : IsDrawing X v s t r A w B S) (y : ℝ) :
    {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.Finite := by
  obtain ⟨e, -, he, hreg⟩ := h.events
  refine finite_level_of_isolated h.isClosed h.abs_re_lt (fun z hz => ?_) y
  rcases hreg z hz with hze | hzr
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hze
    exact (he.get (he.length_eq ▸ hk) hk).isolated
  · exact hzr.isolated hz

end IsDrawing

/-- Of two points at one height, the left one has fewer points on its left. -/
theorem leftCount_lt {z z' : ℂ} (hfin : {x : ℝ | (⟨x, z.im⟩ : ℂ) ∈ S}.Finite) (hz : z ∈ S)
    (him : z.im = z'.im) (hre : z.re < z'.re) : leftCount S z < leftCount S z' := by
  have h1 := leftCount_mk S z.re z.im
  have h2 := leftCount_mk S z'.re z.im
  rw [show (⟨z'.re, z.im⟩ : ℂ) = z' from Complex.ext rfl him] at h2
  change leftCount S z = _ at h1
  rw [h1, h2]
  refine ncard_lt_ncard ⟨fun x hx => ⟨hx.1, hx.2.trans hre⟩, fun h => ?_⟩
    (hfin.subset fun x hx => hx.1)
  exact lt_irrefl _ (h (⟨hz, hre⟩ : z.re ∈ {x : ℝ | (⟨x, z.im⟩ : ℂ) ∈ S ∧ x < z'.re})).2

/-- Two points at one height with equally many points on their left are equal. -/
theorem eq_of_leftCount_eq {z z' : ℂ} (hfin : {x : ℝ | (⟨x, z.im⟩ : ℂ) ∈ S}.Finite) (hz : z ∈ S)
    (hz' : z' ∈ S) (him : z.im = z'.im) (h : leftCount S z = leftCount S z') : z = z' := by
  rcases lt_trichotomy z.re z'.re with hlt | heq | hgt
  · exact absurd h (leftCount_lt hfin hz him hlt).ne
  · exact Complex.ext heq him
  · exact absurd h (leftCount_lt (him ▸ hfin) hz' him.symm hgt).ne'

end Finite

/-! ### The number of points at nearby heights

Let two sets of the plane have points of the same kind at one height, wherever both have a point
with a given number of points on its left. Then the difference of their numbers of points is
constant near this height. For the proof vertical lines are added on the right of both sets, which
makes the numbers equal, so that a slide carries one set onto the other. -/

section Count

/-- At the height `y`, points of `S` and `S'` with equally many points on their left look alike, and
every irregular point of one set has such a partner in the other. Near the points of `V` the
comparison is a translation. -/
structure SameRow (V S S' : Set ℂ) (y : ℝ) : Prop where
  like : ∀ a a', (⟨a, y⟩ : ℂ) ∈ S → (⟨a', y⟩ : ℂ) ∈ S' →
    leftCount S ⟨a, y⟩ = leftCount S' ⟨a', y⟩ → IsLike ((⟨a, y⟩ : ℂ) ∈ V) S S' ⟨a, y⟩ ⟨a', y⟩
  left : ∀ a, (⟨a, y⟩ : ℂ) ∈ S → ¬IsRegularAt S ⟨a, y⟩ →
    ∃ a', (⟨a', y⟩ : ℂ) ∈ S' ∧ leftCount S ⟨a, y⟩ = leftCount S' ⟨a', y⟩
  right : ∀ a', (⟨a', y⟩ : ℂ) ∈ S' → ¬IsRegularAt S' ⟨a', y⟩ →
    ∃ a, (⟨a, y⟩ : ℂ) ∈ S ∧ leftCount S ⟨a, y⟩ = leftCount S' ⟨a', y⟩

/-- The set `S` with `n` vertical lines added on its right. -/
def addLines (r : ℝ) (n : ℕ) (S : Set ℂ) : Set ℂ :=
  S ∪ {w | ∃ k < n, w.re = r + 1 + (k : ℝ)}

variable {S S' V : Set ℂ} {r y : ℝ} {n : ℕ}

/-- A closed set with vertical lines added is closed. -/
theorem isClosed_addLines (hS : IsClosed S) : IsClosed (addLines r n S) := by
  refine hS.union ?_
  rw [show {w : ℂ | ∃ k < n, w.re = r + 1 + (k : ℝ)} =
    ⋃ k ∈ Finset.range n, {w : ℂ | w.re = r + 1 + (k : ℝ)} by ext w; simp]
  exact isClosed_biUnion_finset fun k _ => isClosed_eq Complex.continuous_re continuous_const

/-- A set in the strip `|re| < r`, with `n` lines added, lies in the strip `|re| < r + 1 + m` for
every `m ≥ n`. -/
theorem abs_re_lt_of_mem_addLines (hr : 0 < r) (hS : ∀ z ∈ S, |z.re| < r) {z : ℂ} {m : ℕ}
    (hm : n ≤ m) (hz : z ∈ addLines r n S) : |z.re| < r + 1 + m := by
  have hm' : (n : ℝ) ≤ m := by exact_mod_cast hm
  rcases hz with hz | ⟨k, hk, hz⟩
  · have : (0 : ℝ) ≤ m := by positivity
    linarith [hS z hz]
  · have hk' : (k : ℝ) < n := by exact_mod_cast hk
    rw [hz, abs_of_pos (by positivity)]
    linarith

/-- The points of a row with added lines. -/
theorem setOf_mem_addLines (S : Set ℂ) (r y : ℝ) (n : ℕ) : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ addLines r n S} =
    {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S} ∪ (fun k : ℕ => r + 1 + (k : ℝ)) '' Finset.range n := by
  ext x
  simp only [addLines, mem_union, mem_ofPred_eq, mem_image, Finset.coe_range, mem_Iio]
  exact or_congr Iff.rfl (exists_congr fun k => and_congr Iff.rfl eq_comm)

/-- The number of points of a row with added lines. -/
theorem ncard_addLines (hS : ∀ z ∈ S, |z.re| < r) (hfin : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.Finite) :
    {x : ℝ | (⟨x, y⟩ : ℂ) ∈ addLines r n S}.ncard = {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.ncard + n := by
  have hinj : Function.Injective fun k : ℕ => r + 1 + (k : ℝ) := fun a b h => by simpa using h
  rw [setOf_mem_addLines, ncard_union_eq ?_ hfin ((Finset.finite_toSet _).image _),
    ncard_image_of_injective _ hinj, ncard_coe_finset, Finset.card_range]
  rw [Set.disjoint_left]
  rintro x hx ⟨k, -, rfl⟩
  have h1 := (le_abs_self _).trans_lt (hS _ hx)
  have h2 : (0 : ℝ) ≤ k := by positivity
  simp only at h1
  linarith

/-- Lines added on the right do not change the number of points on the left. -/
theorem leftCount_addLines (hS : ∀ z ∈ S, |z.re| < r) {z : ℂ} (hz : z ∈ S) :
    leftCount (addLines r n S) z = leftCount S z := by
  rw [leftCount, leftCount]
  congr 1
  ext w
  refine and_congr_left fun hw => ⟨fun h => h.resolve_right ?_, Or.inl⟩
  rintro ⟨k, -, hk⟩
  have h1 := (le_abs_self _).trans_lt (hS _ hz)
  have h2 : (0 : ℝ) ≤ k := by positivity
  linarith [hw.2]

/-- Near a point of `S` the added lines are not seen. -/
theorem eventually_mem_addLines (hS : ∀ z ∈ S, |z.re| < r) {z : ℂ} (hz : z ∈ S) :
    ∀ᶠ w in 𝓝 z, w ∈ addLines r n S ↔ w ∈ S := by
  have h1 := (le_abs_self _).trans_lt (hS _ hz)
  filter_upwards [(Complex.continuous_re.tendsto z).eventually (eventually_lt_nhds h1)] with w hw
  refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
  rintro ⟨k, -, hk⟩
  have h2 : (0 : ℝ) ≤ k := by positivity
  linarith

/-- The points of the added lines are regular. -/
theorem isRegularAt_addLines (hS : ∀ z ∈ S, |z.re| < r) {z : ℂ} (hz : z ∈ addLines r n S)
    (hzS : z ∉ S) : IsRegularAt (addLines r n S) z := by
  obtain ⟨k, hk, hz⟩ := hz.resolve_left hzS
  refine ⟨fun _ => r + 1 + k, contDiff_const, ?_⟩
  have h0 : (0 : ℝ) ≤ k := by positivity
  have h1 : ∀ᶠ w : ℂ in 𝓝 z, |w.re - (r + 1 + k)| < 1 := by
    have hc : Continuous fun w : ℂ => |w.re - (r + 1 + k)| := by fun_prop
    refine (hc.tendsto z).eventually (eventually_lt_nhds ?_)
    rw [hz, sub_self, abs_zero]
    exact one_pos
  filter_upwards [h1] with w hw
  rw [abs_lt] at hw
  refine ⟨fun h => ?_, fun h => Or.inr ⟨k, hk, h⟩⟩
  rcases h with h | ⟨l, -, hl⟩
  · linarith [(le_abs_self _).trans_lt (hS _ h), hw.1]
  · have h2 : l = k := by
      have h3 : (l : ℝ) < k + 1 := by linarith [hw.2]
      have h4 : (k : ℝ) < l + 1 := by linarith [hw.1]
      have h5 : l < k + 1 := by exact_mod_cast h3
      have h6 : k < l + 1 := by exact_mod_cast h4
      omega
    rw [hl, h2]

/-- A point of an added line has the whole row of `S` on its left. -/
theorem ncard_le_leftCount_addLines (hS : ∀ z ∈ S, |z.re| < r)
    (hfin : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.Finite) {a : ℝ} (ha : (⟨a, y⟩ : ℂ) ∈ addLines r n S)
    (haS : (⟨a, y⟩ : ℂ) ∉ S) :
    {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.ncard ≤ leftCount (addLines r n S) ⟨a, y⟩ := by
  obtain ⟨k, -, hk⟩ := ha.resolve_left haS
  have h0 : (0 : ℝ) ≤ k := by positivity
  rw [leftCount_mk]
  refine ncard_le_ncard (fun x hx => ⟨Or.inl hx, ?_⟩) ?_
  · have h1 := (le_abs_self _).trans_lt (hS _ hx)
    simp only at hk h1
    linarith
  · have h2 : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ addLines r n S}.Finite := by
      rw [setOf_mem_addLines]
      exact hfin.union ((Finset.finite_toSet _).image _)
    exact h2.subset fun x hx => hx.1

/-- A point of `S` has fewer points on its left than there are in its row. -/
theorem leftCount_lt_ncard (hfin : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.Finite) {a : ℝ}
    (ha : (⟨a, y⟩ : ℂ) ∈ S) : leftCount S ⟨a, y⟩ < {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.ncard := by
  rw [leftCount_mk]
  exact ncard_lt_ncard ⟨fun x hx => hx.1, fun h => lt_irrefl a (h ha).2⟩ hfin

/-- Regular points stay regular when lines are added. -/
theorem IsRegularAt.addLines (hS : ∀ z ∈ S, |z.re| < r) {z : ℂ} (hz : z ∈ S)
    (h : IsRegularAt S z) : IsRegularAt (addLines r n S) z := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, by
    filter_upwards [h, eventually_mem_addLines hS hz] with w h1 h2
    rw [h2, h1]⟩

/-- **The difference of the numbers of points is constant near a height at which the two sets have
points of the same kind.** -/
theorem SameRow.eventually_ncard (h : SameRow V S S' y) (hr : 0 < r) (hS : IsClosed S)
    (hS' : IsClosed S') (hSr : ∀ z ∈ S, |z.re| < r) (hSr' : ∀ z ∈ S', |z.re| < r)
    (hfin : ∀ y, {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.Finite)
    (hfin' : ∀ y, {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S'}.Finite) :
    ∀ᶠ u in 𝓝 y, {x : ℝ | (⟨x, u⟩ : ℂ) ∈ S}.ncard + {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S'}.ncard =
      {x : ℝ | (⟨x, u⟩ : ℂ) ∈ S'}.ncard + {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.ncard := by
  set N := {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.ncard with hN
  set N' := {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S'}.ncard with hN'
  have hfa : ∀ {S : Set ℂ} {n : ℕ}, {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.Finite →
      {x : ℝ | (⟨x, y⟩ : ℂ) ∈ PlanarIsotopy.addLines r n S}.Finite := fun h => by
    rw [setOf_mem_addLines]
    exact h.union ((Finset.finite_toSet _).image _)
  have hlike : ∀ a a', (⟨a, y⟩ : ℂ) ∈ PlanarIsotopy.addLines r N' S →
      (⟨a', y⟩ : ℂ) ∈ PlanarIsotopy.addLines r N S' →
      leftCount (PlanarIsotopy.addLines r N' S) ⟨a, y⟩ =
        leftCount (PlanarIsotopy.addLines r N S') ⟨a', y⟩ →
      IsLike ((⟨a, y⟩ : ℂ) ∈ (∅ : Set ℂ)) (PlanarIsotopy.addLines r N' S)
        (PlanarIsotopy.addLines r N S') ⟨a, y⟩ ⟨a', y⟩ := by
    intro a a' ha ha' hcount
    have key : IsRegularAt (PlanarIsotopy.addLines r N' S) ⟨a, y⟩ →
        IsRegularAt (PlanarIsotopy.addLines r N S') ⟨a', y⟩ →
        IsLike ((⟨a, y⟩ : ℂ) ∈ (∅ : Set ℂ)) (PlanarIsotopy.addLines r N' S)
          (PlanarIsotopy.addLines r N S') ⟨a, y⟩ ⟨a', y⟩ :=
      fun h1 h2 => isLike_of_isRegularAt h1 h2 ha ha' rfl
    by_cases haS : (⟨a, y⟩ : ℂ) ∈ S
    · by_cases haS' : (⟨a', y⟩ : ℂ) ∈ S'
      · rw [leftCount_addLines hSr haS, leftCount_addLines hSr' haS'] at hcount
        obtain ⟨μ, hμ, h1, h2, -, h3⟩ := h.like a a' haS haS' hcount
        refine ⟨μ, hμ, h1, h2, False.elim, ?_⟩
        have hc : Tendsto (fun w : ℂ => (⟨μ w, w.im⟩ : ℂ)) (𝓝 ⟨a, y⟩) (𝓝 ⟨a', y⟩) :=
          (Complex.equivRealProdCLM.symm.continuous.comp
            (hμ.continuous.prodMk Complex.continuous_im)).tendsto' _ _ (Complex.ext h2 rfl)
        filter_upwards [h3, eventually_mem_addLines hSr haS,
          hc.eventually (eventually_mem_addLines hSr' haS')] with w h4 h5 h6
        rw [h5, h6, h4]
      · refine key ?_ (isRegularAt_addLines hSr' ha' haS')
        by_contra hreg
        obtain ⟨b, hb, hab⟩ := h.left a haS fun hreg' => hreg (hreg'.addLines hSr haS)
        have h1 := ncard_le_leftCount_addLines hSr' (hfin' y) ha' haS'
        have h2 := leftCount_lt_ncard (hfin' y) hb
        rw [← hcount, leftCount_addLines hSr haS, hab] at h1
        exact absurd h1 (not_le.2 h2)
    · by_cases haS' : (⟨a', y⟩ : ℂ) ∈ S'
      · refine key (isRegularAt_addLines hSr ha haS) ?_
        by_contra hreg
        obtain ⟨b, hb, hab⟩ := h.right a' haS' fun hreg' => hreg (hreg'.addLines hSr' haS')
        have h1 := ncard_le_leftCount_addLines hSr (hfin y) ha haS
        have h2 := leftCount_lt_ncard (hfin y) hb
        rw [hcount, leftCount_addLines hSr' haS', ← hab] at h1
        exact absurd h1 (not_le.2 h2)
      · exact key (isRegularAt_addLines hSr ha haS) (isRegularAt_addLines hSr' ha' haS')
  obtain ⟨F, hF, hFm, -⟩ := exists_isSlide_of_isLike (V := ∅) (y₀ := y)
    (S := PlanarIsotopy.addLines r N' S) (S' := PlanarIsotopy.addLines r N S')
    (r := r + 1 + (max N N' : ℕ)) (by positivity) (isClosed_addLines hS) (isClosed_addLines hS')
    (fun z hz => abs_re_lt_of_mem_addLines hr hSr (le_max_right _ _) hz)
    (fun z hz => abs_re_lt_of_mem_addLines hr hSr' (le_max_left _ _) hz) (hfa (hfin y))
    (hfa (hfin' y)) (by rw [ncard_addLines hSr (hfin y), ncard_addLines hSr' (hfin' y), ← hN, ← hN',
      add_comm]) hlike
  filter_upwards [hFm] with u hu
  have h1 : {x : ℝ | (⟨x, u⟩ : ℂ) ∈ PlanarIsotopy.addLines r N S'} =
      (fun x : ℝ => F ⟨x, u⟩) '' {x : ℝ | (⟨x, u⟩ : ℂ) ∈ PlanarIsotopy.addLines r N' S} := by
    ext x
    constructor
    · intro hx
      obtain ⟨x', rfl⟩ := hF.surjective u x
      exact ⟨x', (hu x').2 hx, rfl⟩
    · rintro ⟨x', hx', rfl⟩
      exact (hu x').1 hx'
  have h2 := congrArg ncard h1
  rw [ncard_image_of_injective _ (hF.strictMono u).injective, ncard_addLines hSr (hfin u),
    ncard_addLines hSr' (hfin' u)] at h2
  exact h2.symm

end Count

end FurtherNotions.PlanarIsotopy
