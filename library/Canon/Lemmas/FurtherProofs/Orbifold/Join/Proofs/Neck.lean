/-
The join of a cylinder over an orbifold near time zero.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Cross
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Sheet

/-!
# The join near time zero

Near time zero the join of the cylinder over `Y` is a cylinder over the orbifold which arises when
`Y` is cut along two copies of `S` and glued again crosswise.

## Main result

* `FurtherProofs.Orbifold.Join.IsJoin.exists_neck`: the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (fold abs_im_fold)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y Y' Z : Type*}
  [TopologicalSpace Y] [T2Space Y] [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y']
  [TopologicalSpace Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod I) Z]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type*}
  [TopologicalSpace S] [CompactSpace S] [OrbifoldSpace I' S] {n : ℕ}
  {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)} {TS : MetricFrame I' S n}
  {TZ : MetricFrame (𝓘(ℝ, ℝ).prod I) Z (n + 2)} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {G : QuaternionBundle TS} {F₀ : QuaternionBundle TZ}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'} {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z}
  {t : Z → ℝ}

/-- **The join near time zero.** -/
theorem IsJoin.exists_neck [Nonempty Y'] (hΨ : IsCrossing G F F' u v Ψ) (h : IsJoin u i r t)
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) :
    ∃ c : OpenPartialHomeomorph (ℝ × Y') Z, c.source = Ioo (-1) 1 ×ˢ univ ∧
      c.target = {z | |t z| < 1} ∧ F'.cylinder.AgreesAlong F₀.toMetricBundle c ∧
      (∀ q ∈ c.source, t (c q) = q.1) ∧
      ∀ a y, |a| < 1 → (∀ b s, u b (0, s) ≠ y) → c (a, Ψ y) = i (a, y) := by
  have hu := hΨ.isPair
  have hv := hΨ.isPair'
  -- the middles
  have hmid (y : Y) : (∀ b s, v b (0, s) ≠ Ψ y) ↔ ∀ b s, u b (0, s) ≠ y :=
    forall₂_congr fun b s => by rw [← hΨ.apply_of_nonpos b 0 s le_rfl, Ne, Ψ.apply_eq_iff_eq]
  have hsrc {a : ℝ} {y : Y} (hy : ∀ b s, u b (0, s) ≠ y) : (a, y) ∈ i.source :=
    h.source_left.ge fun ⟨_, b, s, h1⟩ => hy b s h1
  classical
  let k (q : ℝ × Y') : Z := if h : ∃ p : Bool × S, v p.1 (0, p.2) = q.2 then
    r (planeMap (sheet h.choose.1) (q.1, 0, h.choose.2)) else i (q.1, Ψ.symm q.2)
  have hk1 {a : ℝ} {y : Y} (hy : ∀ b s, u b (0, s) ≠ y) : k (a, Ψ y) = i (a, y) := by
    refine (dif_neg fun ⟨p, h1⟩ => (hmid y).2 hy p.1 p.2 h1).trans ?_
    rw [Ψ.symm_apply_apply]
  have hk (b : Bool) {a : ℝ} (ha : |a| < 1) (x : ℝ) (s : S) :
      k (a, v b (x, s)) = r (planeMap (sheet b) (a, x, s)) := by
    rcases eq_or_ne x 0 with rfl | hx
    · have h1 : ∃ p : Bool × S, v p.1 (0, p.2) = v b (0, s) := ⟨(b, s), rfl⟩
      obtain ⟨h2, h3⟩ := hv.apply_eq_iff.1 h1.choose_spec
      have h4 : h1.choose = (b, s) := Prod.ext h2 (Prod.ext_iff.1 h3).2
      refine (dif_pos h1).trans ?_
      rw [h4]
    have key (b' : Bool) (h1 : Ψ (u b' (x, s)) = v b (x, s))
        (h2 : decide (1 < ‖sheet b (toPlane (a, x, s))‖) = b') :
        k (a, v b (x, s)) = r (planeMap (sheet b) (a, x, s)) := by
      rw [← h1, hk1 fun b'' s'' h3 => hx (congrArg Prod.fst (hu.apply_eq_iff.1 h3).2).symm,
        h.apply_right (planeMap (sheet b) (a, x, s)) sheet_ne_zero
          ((norm_sheet_eq_one_iff (z := toPlane (a, x, s)) ha).not.2 hx)]
      refine congrArg i ?_
      have h3 : planeMap fold (planeMap (sheet b) (a, x, s)) = (a, x, s) := Prod.ext
        (congrArg Complex.im fold_sheet) (Prod.ext (congrArg Complex.re fold_sheet) rfl)
      rw [cross, h3, toPlane_planeMap, h2]
      rfl
    have h1 := one_lt_norm_sheet_iff (b := b) (z := toPlane (a, x, s)) ha
    rcases hx.lt_or_gt with hx | hx
    · refine key b (hΨ.apply_of_nonpos b x s hx.le) ?_
      cases b
      · exact decide_eq_false (h1.not.2 hx.not_gt)
      · exact decide_eq_true (h1.2 hx)
    · refine key (!b) ((hΨ.apply_of_pos (!b) x s hx).trans (by rw [Bool.not_not])) ?_
      cases b
      · exact decide_eq_true (h1.2 hx)
      · exact decide_eq_false (h1.not.2 hx.not_gt)
  have hoff {y' : Y'} (hy : ¬∃ b s, v b (0, s) = y') :
      ∃ y, Ψ y = y' ∧ ∀ b s, u b (0, s) ≠ y := by
    obtain ⟨y, rfl⟩ := Ψ.surjective y'
    exact ⟨y, rfl, (hmid y).1 fun b s h1 => hy ⟨b, s, h1⟩⟩
  have hka {q : ℝ × Y'} (hq : |q.1| < 1) :
      F'.cylinder.AgreesAt F₀.toMetricBundle k q := by
    obtain ⟨a, y'⟩ := q
    by_cases hy : ∃ b s, v b (0, s) = y'
    · obtain ⟨b, s, rfl⟩ := hy
      refine ((agreesAlong_tube (hΨ.agreesAlong' b)).agreesAt (x := (a, 0, s))
        ⟨mem_univ _, hv.mem_source _ _⟩).of_comp_eq ((hr.agreesAt
          (x := planeMap (sheet b) (a, 0, s)) (h.source_right.ge sheet_ne_zero)).comp
            (G.agreesAt_planeMap_of_analyticAt (analyticAt_sheet hq) (deriv_sheet_ne_zero hq))) ?_
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × S => |p.1|)
        continuous_const).mem_nhds hq] with p hp using hk b hp p.2.1 p.2.2
    · obtain ⟨y, rfl, hx⟩ := hoff hy
      refine ((hΨ.agreesAt y hx).prodMap a).of_comp_eq (hi.agreesAt (hsrc hx)) ?_
      have h1 : IsClosed (⋃ b, range fun s => u b (0, s)) := isClosed_iUnion_of_finite fun b =>
        (isCompact_range ((u b).continuousOn.comp_continuous (by fun_prop) fun s =>
          hu.mem_source b (0, s))).isClosed
      filter_upwards [continuous_snd.continuousAt.eventually_mem (h1.isOpen_compl.mem_nhds
        (x := y) (by simpa using hx))] with p hp
      exact hk1 (by simpa using hp)
  -- the middles do not lie in the cylinder over `Y`
  have hmid' (b : Bool) {a : ℝ} (ha : |a| < 1) (s : S) : k (a, v b (0, s)) ∉ i.target := by
    rw [hk b ha]
    exact h.compl_target.ge ⟨_, (norm_sheet_eq_one_iff (z := toPlane (a, 0, s)) ha).2 rfl, rfl⟩
  have htime {q : ℝ × Y'} (hq : |q.1| < 1) : t (k q) = q.1 := by
    obtain ⟨a, y'⟩ := q
    by_cases hy : ∃ b s, v b (0, s) = y'
    · obtain ⟨b, s, rfl⟩ := hy
      rw [hk b hq, h.time_right (planeMap (sheet b) (a, 0, s)) sheet_ne_zero, toPlane_planeMap,
        fold_sheet]
      rfl
    · obtain ⟨y, rfl, hx⟩ := hoff hy
      rw [hk1 hx, h.time_left _ (hsrc hx)]
  have hinj : InjOn k {q | |q.1| < 1} := by
    rintro ⟨a, y⟩ ha ⟨a', y'⟩ ha' he
    obtain rfl : a = a' := (htime ha).symm.trans ((congrArg t he).trans (htime ha'))
    by_cases hy : ∃ b s, v b (0, s) = y <;> by_cases hy' : ∃ b s, v b (0, s) = y'
    · obtain ⟨b, s, rfl⟩ := hy
      obtain ⟨b', s', rfl⟩ := hy'
      rw [hk b ha, hk b' ha] at he
      have h1 := r.injOn (h.source_right.ge sheet_ne_zero) (h.source_right.ge sheet_ne_zero) he
      obtain ⟨h2, -⟩ := (sheet_eq_sheet_iff (z := toPlane (a, 0, s)) (z' := toPlane (a, 0, s'))
        ha ha).1 (congrArg toPlane h1)
      have h3 : s = s' := congrArg (fun p => p.2.2) h1
      rw [h2, h3]
    · obtain ⟨b, s, rfl⟩ := hy
      obtain ⟨x', rfl, hx'⟩ := hoff hy'
      exact absurd (he ▸ hk1 hx' ▸ i.map_source (hsrc hx')) (hmid' b ha s)
    · obtain ⟨b, s, rfl⟩ := hy'
      obtain ⟨x, rfl, hx⟩ := hoff hy
      exact absurd (he ▸ hk1 hx ▸ i.map_source (hsrc hx)) (hmid' b ha s)
    · obtain ⟨x, rfl, hx⟩ := hoff hy
      obtain ⟨x', rfl, hx'⟩ := hoff hy'
      rw [hk1 hx, hk1 hx'] at he
      have h1 : x = x' := (Prod.ext_iff.1 (i.injOn (hsrc hx) (hsrc hx') he)).2
      rw [h1]
  obtain ⟨c, hcs, hc, h1⟩ := MetricBundle.exists_agreesAlong_of_agreesAt
    (isOpen_lt (by fun_prop) continuous_const) hinj fun q hq => hka hq
  have hcs' {q : ℝ × Y'} : q ∈ c.source ↔ |q.1| < 1 := hcs ▸ Iff.rfl
  refine ⟨c, ?_, ?_, h1, fun q hq => (congrArg t (hc q)).trans (htime (hcs'.1 hq)),
    fun a y _ hy => (hc _).trans (hk1 hy)⟩
  · ext q
    rw [hcs', abs_lt]
    simp
  · ext z
    constructor
    · intro hz
      obtain ⟨q, hq, rfl⟩ := c.image_source_eq_target.ge hz
      show |t (c q)| < 1
      rw [hc, htime (hcs'.1 hq)]
      exact hcs'.1 hq
    · intro hz
      have hz : |t z| < 1 := hz
      by_cases hz' : z ∈ i.target
      · obtain ⟨⟨a, y⟩, hq, rfl⟩ := i.image_source_eq_target.ge hz'
        rw [h.time_left _ hq] at hz
        have hy : ∀ b s, u b (0, s) ≠ y := fun b s h2 => h.source_left.le hq ⟨hz.le, b, s, h2⟩
        rw [← hk1 hy, ← hc]
        exact c.map_source (hcs'.2 hz)
      · obtain ⟨p, hp, rfl⟩ := h.compl_target.le hz'
        have hp : ‖toPlane p‖ = 1 := hp
        have h0 : toPlane p ≠ 0 := norm_pos_iff.1 (hp ▸ one_pos)
        rw [h.time_right p h0] at hz
        obtain ⟨b, a, ha, h2⟩ := exists_sheet_eq hp fun h2 => by
          rw [abs_im_fold h0 h2, hp] at hz
          norm_num at hz
        have h3 : p = planeMap (sheet b) (a, 0, p.2.2) := Prod.ext (congrArg Complex.im h2.symm)
          (Prod.ext (congrArg Complex.re h2.symm) rfl)
        rw [h3, ← hk b ha, ← hc]
        exact c.map_source (hcs'.2 ha)

end FurtherProofs.Orbifold.Join
