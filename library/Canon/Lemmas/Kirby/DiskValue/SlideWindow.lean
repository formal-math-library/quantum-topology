/-
The window in the box of a handle slide.
-/
import Canon.Lemmas.Kirby.DiskValue.SlidePosition
import Canon.Lemmas.Kirby.DiskValue.TangleRibbons
import Canon.Lemmas.Kirby.EmbeddedTangle.HalfPlanes
import Canon.Lemmas.FurtherNotions.KirbyValue.AnyDirections
import Canon.Lemmas.Tangle.CurveLevels

/-!
# The window in the box of a handle slide

A handle slide takes place in a box, in which the Kirby tangle consists of two vertical strands.
When the Kirby tangle is drawn as a ribbon diagram, in the standard way near the box, the two
strands are seen through a window, and they pass through a disk in its middle level.

## Main results

* `Kirby.DiskValue.exists_isWindow_slideWindow`: the statement above.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB Manifold
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff Topology

universe v u

noncomputable section

namespace Kirby.DiskValue

/-- The half plane of the blackboard framing at an inner point of a vertical segment. -/
theorem mem_halfPlanes_iff_of_segment {a c : ℕ} {T : FramedTangleB a c} (hT : T.IsBlackboard)
    {p w : ℝ × ℝ × ℝ} (hp : ∀ᶠ z in 𝓝 p.2.2, (p.1, p.2.1, z) ∈ T.carrier) :
    (p, w) ∈ halfPlanes T ↔ w.1 = 0 ∧ w.2.1 < 0 := by
  have hp' : p ∈ T.carrier := hp.self_of_nhds
  obtain ⟨⟨q, v⟩, hj, e, hv, -⟩ := T.exists_mem_jets_of_mem_framing
    (q := (p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))) (by
      rw [FramedTangleB.framing_eq_of_isBlackboard T hT]
      exact mem_image_of_mem _ hp')
  obtain rfl : q = p := e
  obtain ⟨h1, h2⟩ := T.fst_eq_zero_of_segment hj hp
  obtain ⟨v1, v2, k⟩ := v
  obtain rfl : v1 = 0 := h1
  obtain rfl : v2 = 0 := h2
  have hk : k ≠ 0 := fun h => hv (by rw [h]; rfl)
  rw [mem_halfPlanes_iff (mem_halfPlanes_of_isBlackboard hT hp') (T.jets_subset_orientedCarrier hj)]
  constructor
  · rintro ⟨s, r, hs, rfl⟩
    simpa using hs
  · rintro ⟨h1, h2⟩
    refine ⟨-w.2.1, w.2.2 / k, neg_pos.2 h2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;> simp [h1, hk]

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {S : V}
  {X Y : Finset ℝ} {A B : Boundary V}

/-- A vertical piece of a ribbon diagram of one colour runs upwards or downwards. -/
theorem exists_direction {D : Diagram A B} (hD : IsColoured S D) {x : ℝ} {ζ : ℝ → ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hζ : Continuous ζ) (hζ' : ∀ t ∈ Icc (0 : ℝ) 1, ζ t ∈ Ioo (0 : ℝ) 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ((1 / 2, x, ζ t), w) ∈ framedPoints D.figure ↔
      0 < w.1 ∧ w.2.1 = 0) :
    ∃ u : Bool, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, ((1 / 2, x, ζ t), q) ∈ D.figure.1 ↔
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, q = ((0, 0, a * outward u), (b, 0, c), S) := by
  classical
  let D' := (Boundary.point (1 / 2, x) ⟨by norm_num, hx⟩ S true).cylinderDiagram
  have hD' {t k : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
      ((1 / 2, x, ζ t), (0, 0, k), (1, 0, 0), S) ∈ D'.figure.1 := by
    rw [Boundary.figure_cylinderDiagram]
    exact ⟨_, rfl, ζ t, Ioo_subset_Icc_self (hζ' t ht), k, hk, 1, one_pos, 0, by
      simp [outward]⟩
  -- the tangent vectors are vertical
  have hv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q} (hq : ((1 / 2, x, ζ t), q) ∈ D.figure.1) :
      ∃ k ≠ 0, q.1 = (0, 0, k) ∧ 0 < q.2.1.1 ∧ q.2.1.2.1 = 0 ∧ q.2.2 = S := by
    have h1 (s : ℝ) := (h t ht _).1 (mem_image_of_mem _ (D.mem_figure_rescale hq one_pos one_pos s))
    simp only [one_smul] at h1
    have h2 := (h1 0).2
    have h3 := (h1 1).2
    have h4 : q.1.1 = 0 := by
      by_contra h5
      have h6 := (h1 (-q.2.1.1 / q.1.1)).1
      simp [h5] at h6
    have h5 := (h1 0).1
    simp at h2 h3 h5
    rw [h2, zero_add] at h3
    refine ⟨q.1.2.2, fun h6 => (D.linearIndependent_of_mem_figure hq).ne_zero 0 ?_,
      Prod.ext h4 (Prod.ext h3 rfl), h5, h2, hD _ hq⟩
    exact Prod.ext h4 (Prod.ext h3 h6)
  let P := (fun t => ((1 / 2 : ℝ), x, ζ t)) '' Icc 0 1
  have hP : IsPair (commonPoints (-1) D D' ∩ P) (commonPoints 1 D D') :=
    ⟨(isClosed_commonPoints D D' (by norm_num)).inter
        (isCompact_Icc.image (by fun_prop)).isClosed, isClosed_commonPoints D D' one_ne_zero,
      (disjoint_commonPoints D D').mono_left inter_subset_left, by
        rintro _ ⟨-, t, ht, rfl⟩
        exact ⟨⟨by norm_num, hx⟩, hζ' t ht⟩⟩
  have hk {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q} (hq : ((1 / 2, x, ζ t), q) ∈ D.figure.1) {k : ℝ}
      (hk : k ≠ 0) (e : q.1 = (0, 0, k)) :
      (1 / 2, x, ζ t) ∈ commonPoints (-1) D D' ∪ commonPoints 1 D D' ∧
        ((1 / 2, x, ζ t) ∈ commonPoints (-1) D D' ↔ k < 0) := by
    rcases hk.lt_or_gt with h1 | h1
    · have h2 : (1 / 2, x, ζ t) ∈ commonPoints (-1) D D' :=
        ⟨_, hq, _, hD' ht (neg_pos.2 h1), rfl, rfl, by simp [e]⟩
      exact ⟨.inl h2, iff_of_true h2 h1⟩
    · have h2 : (1 / 2, x, ζ t) ∈ commonPoints 1 D D' :=
        ⟨_, hq, _, hD' ht h1, rfl, rfl, by simp [e]⟩
      exact ⟨.inr h2, iff_of_false (fun h3 => (disjoint_commonPoints D D').le_bot ⟨h3, h2⟩)
        h1.not_gt⟩
  have hex {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ v, ((1 / 2, x, ζ t), v, (1, 0, 0), S) ∈
      D.figure.1 := by
    obtain ⟨⟨p, v, w, Y⟩, hz, e⟩ := (h t ht (1, 0, 0)).2 (by simp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain rfl : Y = S := hD _ hz
    exact ⟨v, hz⟩
  have hiff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 / 2, x, ζ t) ∈ commonPoints (-1) D D' ↔ (1 / 2, x, ζ 0) ∈ commonPoints (-1) D D' := by
    have h1 := hP.mem_iff (γ := fun t => (1 / 2, x, ζ t)) (by fun_prop) (fun t ht => ?_) ht
      (left_mem_Icc.2 zero_le_one)
    · have h2 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1 / 2, x, ζ t) ∈ P := mem_image_of_mem _ ht
      simpa only [mem_inter_iff, h2 ht, h2 (left_mem_Icc.2 zero_le_one), and_true] using h1
    · obtain ⟨v, hq⟩ := hex ht
      obtain ⟨k, hk0, e, -⟩ := hv ht hq
      exact (hk ht hq hk0 e).1.imp (fun h2 => ⟨h2, mem_image_of_mem _ ht⟩) id
  obtain ⟨u, hu⟩ : ∃ u : Bool, (1 / 2, x, ζ 0) ∈ commonPoints (-1) D D' ↔ u = false :=
    ⟨!decide ((1 / 2, x, ζ 0) ∈ commonPoints (-1) D D'), by simp⟩
  refine ⟨u, fun t ht q => ?_⟩
  have key {q} (hq : ((1 / 2, x, ζ t), q) ∈ D.figure.1) :
      ∃ a > (0 : ℝ), q.1 = (0, 0, a * outward u) := by
    obtain ⟨k, hk0, e, -⟩ := hv ht hq
    refine ⟨|k|, abs_pos.2 hk0, e.trans ?_⟩
    have h1 := (hu.symm.trans (hiff ht).symm).trans (hk ht hq hk0 e).2
    cases u
    · simp [outward, abs_of_neg (h1.1 rfl)]
    · simp [outward, abs_of_nonneg (not_lt.1 (mt h1.2 (by simp)))]
  constructor
  · intro hq
    obtain ⟨a, ha, e⟩ := key hq
    obtain ⟨-, -, -, h1, h2, h3⟩ := hv ht hq
    exact ⟨a, ha, q.2.1.1, h1, q.2.1.2.2, Prod.ext e (Prod.ext (Prod.ext rfl (Prod.ext h2 rfl)) h3)⟩
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    obtain ⟨v, hq⟩ := hex ht
    obtain ⟨a', ha', e⟩ := key hq
    obtain rfl : v = _ := e
    have h1 := D.mem_figure_rescale hq (div_pos ha ha') hb (c / (a' * outward u))
    have h2 := outward_ne_zero u
    convert h1 using 2
    simp only [mul_zero, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero, zero_add]
    field_simp

/-- The points of the ribbon diagram in the box. -/
theorem mem_framedPoints_iff_of_box (K : CubeTangle X Y) {c d r s h : ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : U = {q | |q.1 - c| < 4 * r ∧ |q.2.1| < s ∧ |q.2.2 - d| < 2 * h})
    (hKU : K.undotted ∩ U = {q ∈ U | (q.1 = c - 3 * r ∨ q.1 = c + r) ∧ q.2.1 = 0})
    {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : Function.Injective G)
    (hGU : ∀ q : ℝ × ℝ × ℝ, |q.1 - c| < 31 / 8 * r → |q.2.1| < 3 / 4 * s → |q.2.2 - d| < 7 / 4 * h →
      G q = toCube q) {p w : ℝ × ℝ × ℝ} (h1 : |p.1 - c| < 31 / 8 * r) (h2 : |p.2.1| < 3 / 4 * s)
    (h3 : |p.2.2 - d| < 7 / 4 * h) :
    (toCube p, w) ∈ pushPair G '' halfPlanes K.toKirbyTangle.toFramedTangleB ↔
      ((p.1 = c - 3 * r ∨ p.1 = c + r) ∧ p.2.1 = 0) ∧ 0 < w.1 ∧ w.2.1 = 0 := by
  have hnear : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p,
      |q.1 - c| < 31 / 8 * r ∧ |q.2.1| < 3 / 4 * s ∧ |q.2.2 - d| < 7 / 4 * h := by
    refine .and ?_ (.and ?_ ?_)
    · exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const h1
    · exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const h2
    · exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const h3
  have hG' : G =ᶠ[𝓝 p] toCube := hnear.mono fun q hq => hGU q hq.1 hq.2.1 hq.2.2
  have hK : ∀ᶠ q in 𝓝 p, (q ∈ K.undotted ↔ (q.1 = c - 3 * r ∨ q.1 = c + r) ∧ q.2.1 = 0) := by
    filter_upwards [hnear] with q hq
    have hq' : q ∈ U := by
      have := (abs_nonneg _).trans_lt h1
      have := (abs_nonneg _).trans_lt h2
      have := (abs_nonneg _).trans_lt h3
      rw [hU]
      exact ⟨by linarith, by linarith, by linarith⟩
    exact ⟨fun h => (hKU.subset ⟨h, hq'⟩).2, fun h => (hKU.superset ⟨hq', h⟩).1⟩
  have hseg (h4 : (p.1 = c - 3 * r ∨ p.1 = c + r) ∧ p.2.1 = 0) :
      ∀ᶠ z in 𝓝 p.2.2, (p.1, p.2.1, z) ∈ K.toKirbyTangle.toFramedTangleB.carrier := by
    have hc : ContinuousAt (fun z => (p.1, p.2.1, z)) p.2.2 := by fun_prop
    exact (hc.tendsto.eventually hK).mono fun z hz => hz.2 h4
  constructor
  · rintro ⟨⟨q, u⟩, hq, e⟩
    obtain ⟨e', rfl⟩ := Prod.mk.inj e
    obtain rfl : q = p := hG (e'.trans hG'.self_of_nhds.symm)
    have h4 := hK.self_of_nhds.1 (by
      obtain ⟨ν, -, hν, -⟩ := hq
      exact FramedTangleB.fst_mem_carrier_of_mem_framing _ hν)
    have h5 := (mem_halfPlanes_iff_of_segment K.toKirbyTangle.isBlackboard (hseg h4)).1 hq
    rw [hG'.fderiv_eq, fderiv_toCube]
    exact ⟨h4, by simpa using h5.2, h5.1⟩
  · rintro ⟨h4, h5, h6⟩
    refine ⟨(p, (w.2.1, -2 * w.1, w.2.2)), (mem_halfPlanes_iff_of_segment
      K.toKirbyTangle.isBlackboard (hseg h4)).2 ⟨h6, by simpa using h5⟩,
      Prod.ext hG'.self_of_nhds ?_⟩
    simp [pushPair, hG'.fderiv_eq, fderiv_toCube]

/-- **The window in the box of a slide.**  The map `G` draws the Kirby tangle `K` as the ribbon
diagram `D` of one colour.  Near the box, in which `K` consists of two vertical strands, it is the
standard map to the cube.  Then there is a window, in which these strands pass through a disk. -/
theorem exists_isWindow_slideWindow (K : CubeTangle X Y) {c d r s h : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hh : 0 < h) {U : Set (ℝ × ℝ × ℝ)}
    (hU : U = {q | |q.1 - c| < 4 * r ∧ |q.2.1| < s ∧ |q.2.2 - d| < 2 * h}) (hUo : U ⊆ openBox 1 1)
    (hKU : K.undotted ∩ U = {q ∈ U | (q.1 = c - 3 * r ∨ q.1 = c + r) ∧ q.2.1 = 0})
    {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : Function.Injective G)
    (hGU : ∀ q : ℝ × ℝ × ℝ, |q.1 - c| < 31 / 8 * r → |q.2.1| < 3 / 4 * s → |q.2.2 - d| < 7 / 4 * h →
      G q = toCube q) {D : Diagram A B} (h0 : D.graph.coupons = 0) (hD : IsColoured S D)
    (hf : framedPoints D.figure = pushPair G '' halfPlanes K.toKirbyTangle.toFramedTangleB) :
    ∃ (u v : Bool) (P : Boundary V), P.pts = {((1 / 2, 3 / 22), (1, 0), S, u),
        ((1 / 2, 19 / 22), (1, 0), S, v)} ∧
      IsWindow D.figure (slideDisk c d r s h) (slideWindow c d r s h) P := by
  have hΩ (q) : slideWindow c d r s h q = toCube (c - 15 / 4 * r + 11 / 2 * r * q.2.1,
      -s * (q.1 - 1 / 2), d + 3 * h * (q.2.2 - 1 / 2)) :=
    Prod.ext (by simp only [slideWindow, toCube]; ring) rfl
  have hq {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc 0 1) :
      |c - 15 / 4 * r + 11 / 2 * r * q.2.1 - c| < 31 / 8 * r ∧ |-s * (q.1 - 1 / 2)| < 3 / 4 * s ∧
        |d + 3 * h * (q.2.2 - 1 / 2) - d| < 7 / 4 * h := by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hq
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;> nlinarith
  have hcont : ContDiff ℝ ∞ (slideWindow c d r s h) := by
    unfold slideWindow
    fun_prop
  have hderiv (q v) : fderiv ℝ (slideWindow c d r s h) q v =
      (s / 2 * v.1, 11 / 2 * r * v.2.1, 3 * h * v.2.2) := by
    have h1 := hasFDerivAt_id (𝕜 := ℝ) q
    have h2 : HasFDerivAt (slideWindow c d r s h) _ q :=
      (((h1.fst.sub_const (1 / 2)).const_mul (s / 2)).const_add (1 / 2)).prodMk
        (((h1.snd.fst.const_mul (11 / 2 * r)).const_add (c - 15 / 4 * r)).prodMk
          (((h1.snd.snd.sub_const (1 / 2)).const_mul (3 * h)).const_add d))
    rw [h2.fderiv]
    rfl
  have hmem {q : ℝ × ℝ × ℝ} (hq' : q ∈ Icc 0 1) : slideWindow c d r s h q ∈ openCube := by
    obtain ⟨h1, h2, h3⟩ := hq hq'
    rw [hΩ]
    obtain ⟨h4, h5, h6, h7, h8, h9⟩ := @hUo (_, _, _) (hU.superset ⟨h1.trans (by linarith),
      h2.trans (by linarith), h3.trans (by linarith)⟩)
    exact ⟨⟨⟨div_pos (sub_pos.2 h7) two_pos, (div_lt_one two_pos).2 (by linarith)⟩, h4, h5⟩, h8, h9⟩
  have hframed {q : ℝ × ℝ × ℝ} (hq' : q ∈ Icc 0 1) (w) :
      (slideWindow c d r s h q, w) ∈ framedPoints D.figure ↔
        ((q.2.1 = 3 / 22 ∨ q.2.1 = 19 / 22) ∧ q.1 = 1 / 2) ∧ 0 < w.1 ∧ w.2.1 = 0 := by
    obtain ⟨h1, h2, h3⟩ := hq hq'
    rw [hf, hΩ, mem_framedPoints_iff_of_box K hU hKU hG hGU h1 h2 h3]
    refine and_congr_left' (and_congr (or_congr ?_ ?_) ?_)
    · constructor <;> intro h4
      · exact mul_left_cancel₀ hr.ne' (by linarith)
      · simp only [h4]
        ring
    · constructor <;> intro h4
      · exact mul_left_cancel₀ hr.ne' (by linarith)
      · simp only [h4]
        ring
    · simp [hs.ne', sub_eq_zero]
  have hcyl {y t : ℝ} (hy : y ∈ ({3 / 22, 19 / 22} : Set ℝ)) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 / 2, y, t) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    obtain ⟨h1, h2⟩ : y ∈ Icc (0 : ℝ) 1 := by
      rcases hy with rfl | rfl <;> constructor <;> norm_num
    exact ⟨⟨by norm_num, h1, ht.1⟩, by norm_num, h2, ht.2⟩
  have hdir (y : ℝ) (hy : y ∈ ({3 / 22, 19 / 22} : Set ℝ)) : ∃ u : Bool, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q,
      (slideWindow c d r s h (1 / 2, y, t), q) ∈ D.figure.1 ↔ ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        q = ((0, 0, a * outward u), (b, 0, c), S) := by
    have e (t) : slideWindow c d r s h (1 / 2, y, t) =
        (1 / 2, c - 15 / 4 * r + 11 / 2 * r * y, d + 3 * h * (t - 1 / 2)) := by simp [slideWindow]
    simp only [e]
    refine exists_direction hD ?_ (by fun_prop) (fun t ht => ?_) fun t ht w => ?_
    · have h1 := hmem (hcyl hy (left_mem_Icc.2 zero_le_one))
      rw [e] at h1
      exact h1.1.2
    · have h1 := hmem (hcyl hy ht)
      rw [e] at h1
      exact h1.2
    · rw [← e, hframed (hcyl hy ht), and_iff_right ⟨hy, rfl⟩]
  choose! u hu using hdir
  let P : Boundary V :=
    { pts := (fun y => ((1 / 2, y), (1, 0), S, u y)) '' {3 / 22, 19 / 22}
      finite := (toFinite _).image _
      mem_openSquare := by
        rintro _ ⟨y, hy, rfl⟩
        rcases hy with rfl | rfl <;> constructor <;> constructor <;> norm_num
      framing_ne_zero := by
        rintro _ ⟨y, -, rfl⟩
        simp
      position_injective := by
        rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩ e
        rw [(Prod.mk.inj e).2] }
  refine ⟨u (3 / 22), u (19 / 22), P, image_pair _ _ _, hcont, fun q _ q' _ e => ?_, fun q => hmem,
    fun q _ => ?_, ⟨d - 3 / 2 * h, 3 * h, by positivity, fun q => ?_⟩, ?_, ⟨?_, ?_⟩, 2 / 5,
    by norm_num, rfl, ?_⟩
  · simp only [slideWindow, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, sub_left_inj] at e
    exact Prod.ext (e.1.resolve_right (by positivity)) (Prod.ext
      (e.2.1.resolve_right (by positivity)) (e.2.2.resolve_right (by positivity)))
  · have h1 : 0 < s / 2 * (11 / 2 * r * (3 * h)) := by positivity
    simpa [hderiv, det3] using h1
  · simp only [slideWindow]
    ring
  · rintro _ ⟨y, -, rfl⟩
    exact ⟨rfl, rfl⟩
  · ext ⟨p, z⟩
    constructor
    · rintro ⟨hz, q, hq', rfl⟩
      obtain ⟨⟨h1, h2⟩, -⟩ := (hframed hq' _).1 (mem_image_of_mem _ hz)
      obtain ⟨x, y, t⟩ := q
      obtain rfl : x = 1 / 2 := h2
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨hq'.1.2.2, hq'.2.2.2⟩
      obtain ⟨a, ha, b, hb, w, rfl⟩ := (hu y h1 t ht z).1 hz
      refine ⟨_, ⟨_, mem_image_of_mem _ h1, t, ht, a / (3 * h), by positivity, b / (s / 2),
        by positivity, w / (3 * h), rfl⟩, ?_⟩
      simp only [hderiv]
      field_simp
      simp
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, t, ht, a, ha, b, hb, w, rfl⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨(hu y hy t ht _).2 ⟨3 * h * a, by positivity, s / 2 * b, by positivity, 3 * h * w,
        ?_⟩, mem_image_of_mem _ (hcyl hy ht)⟩
      simp [hderiv, mul_assoc]
  · have : IsEmpty (Fin D.graph.coupons) := h0 ▸ Fin.isEmpty
    have h1 : D.figure.2 = ∅ := range_eq_empty _
    simp [h1, Figure.map, Boundary.cylinder]
  · rintro _ ⟨y, rfl | rfl, rfl⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

end Kirby.DiskValue

end
