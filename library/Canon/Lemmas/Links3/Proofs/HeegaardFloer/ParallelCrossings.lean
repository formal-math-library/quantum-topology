/-
The cell code of two circles that meet in one cyclic order.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.EdgeSides
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.ReadingCode
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams

/-!
# Two circles with parallel crossings

Two circles on a closed Riemann surface meet in `m` points, at the same angles `t 0 < t 1 < …` on
both.  Then the code of the diagram is given by the signs of the crossings.

## Main definitions

* `Published3.Links.ParallelCrossings.parallelEdge`: the code of the signs.
* `Published3.Links.ParallelCrossings.IsParallel`: the crossings and signs of two circles.

## Main results

* `Published3.Links.ParallelCrossings.exists_isParallel`: the crossings at given angles.
* `Published3.Links.ParallelCrossings.IsParallel.isCellCode`: the code is read off the two circles.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Cells
open scoped ComplexConjugate Real

noncomputable section

namespace Published3.Links.ParallelCrossings

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {P : CurvePair S d}

omit [RiemannSurface S] in
/-- In a frame the curve of an end runs along the half axis of that end. -/
theorem hasDerivAt_frame {p : S} (F : P.Frame p) (j : ZMod 4) :
    HasDerivAt (fun φ => F.chart (P.path (endFamily j) (F.index (endFamily j)) φ))
      (((F.radius * sgn (endForward F.sign j))⁻¹ : ℝ) * dir j) (F.angle (endFamily j)) := by
  set r := F.radius * sgn (endForward F.sign j) with hr
  set θ := F.angle (endFamily j) with hθ
  have hr0 : r ≠ 0 := mul_ne_zero F.radius_pos.ne' (sgn_ne_zero _)
  have h1 : HasDerivAt (fun φ : ℝ => (((φ - θ) * r⁻¹ : ℝ) : ℂ) * dir j) ((r⁻¹ : ℝ) * dir j) θ := by
    simpa using ((((hasDerivAt_id θ).sub_const θ).mul_const r⁻¹).ofReal_comp).mul_const (dir j)
  refine h1.congr_of_eventuallyEq ?_
  have hc : ∀ᶠ φ in 𝓝 θ, |(φ - θ) * r⁻¹| < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
  filter_upwards [hc] with φ hφ
  have h2 := F.symm_dir j _ hφ
  have h3 : θ + F.radius * (sgn (endForward F.sign j) * ((φ - θ) * r⁻¹)) = φ := by
    rw [← mul_assoc, ← hr]
    field_simp
    ring
  rw [h3] at h2
  rw [← h2, F.chart.right_inv]
  rw [F.target_eq, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa [dir] using hφ

/-- The sign of a crossing: the second family runs upwards in the frame when the velocities of the
two curves there are positively oriented. -/
theorem sgn_sign_mul_pos (p : P.Crossing) :
    0 < sgn (P.frame p).sign * (conj (velocity (P.curve false ((P.frame p).index false))
      (Circle.exp ((P.frame p).angle false))) * velocity (P.curve true ((P.frame p).index true))
        (Circle.exp ((P.frame p).angle true))).im := by
  set F := P.frame p
  have hp : (p : S) ∈ F.chart.source :=
    mem_of_eq_of_mem F.symm_zero.symm (F.chart.map_target (by simp [F.target_eq]))
  obtain ⟨L, hL, hpos⟩ := F.isPositive p hp
  have hv : ∀ j : ZMod 4, L (velocity (P.curve (endFamily j) (F.index (endFamily j)))
      (Circle.exp (F.angle (endFamily j)))) =
        ((F.radius * sgn (endForward F.sign j))⁻¹ : ℝ) * dir j := fun j => by
    have hc := (P.isCurveFamily (endFamily j)).contMDiff (F.index (endFamily j))
    have h1 := hasDerivAt_velocity hc (F.angle (endFamily j))
    have hpt : P.curve (endFamily j) (F.index (endFamily j))
      (Circle.exp (F.angle (endFamily j))) = p := F.path_angle (endFamily j)
    rw [hpt] at h1
    refine HasDerivAt.unique ((hL.comp_hasDerivAt_of_eq _ h1 (by rw [hpt])).congr_of_eventuallyEq
      ?_) (hasDerivAt_frame F j)
    have hs : P.curve (endFamily j) (F.index (endFamily j)) (Circle.exp (F.angle (endFamily j))) ∈
        (chartAt ℂ (p : S)).source := by
      rw [hpt]
      exact mem_chart_source ℂ _
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
      ((chartAt ℂ (p : S)).open_source.mem_nhds hs)] with φ hφ
    simp only [Function.comp_apply]
    rw [(chartAt ℂ (p : S)).left_inv hφ]
    rfl
  have h0 := hv 0
  have h1 := hv 1
  rw [show endFamily (0 : ZMod 4) = false from rfl, show endForward F.sign 0 = true from rfl] at h0
  rw [show endFamily (1 : ZMod 4) = true from rfl, show endForward F.sign 1 = F.sign from rfl] at h1
  refine pos_of_mul_pos_left ?_ hpos.le
  rw [mul_assoc, mul_comm _ (area L), ← im_conj_mul_map, h0, h1,
    show dir 0 = 1 by simp [dir], show dir 1 = Complex.I by
      simp [dir, show (1 : ZMod 4).val = 1 from rfl], map_mul, Complex.conj_ofReal, map_one,
    mul_one, ← mul_assoc, ← Complex.ofReal_mul, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    sgn_true, mul_one, mul_inv, mul_left_comm, mul_left_comm (sgn F.sign),
    mul_inv_cancel₀ (sgn_ne_zero _), mul_one]
  exact mul_pos (inv_pos.2 F.radius_pos) (inv_pos.2 F.radius_pos)

/-- When every circle passes through a crossing, every region has a corner. -/
theorem exists_cornerRegion_eq [PreconnectedSpace S] (hcr : ∀ c i, ∃ φ, P.path c i φ ∈ P.crossings)
    (hne : P.crossings.Nonempty) {q : S} (hq : q ∈ P.off) :
    ∃ e, P.cornerRegion e = P.regionOf q := by
  have hmem : q ∈ P.regionOf q := mem_connectedComponentIn hq
  have heq : ∀ {r}, r ∈ P.regionOf q → P.regionOf r = P.regionOf q :=
    fun hr => (connectedComponentIn_eq hr).symm
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ closure (P.regionOf q), y ∉ P.regionOf q := by
    by_contra! hcl
    have h1 := IsClopen.eq_univ ⟨isClosed_of_closure_subset hcl, P.isOpen_regionOf q⟩ ⟨q, hmem⟩
    obtain ⟨z, hz⟩ := hne
    exact P.mem_off_iff.1 (connectedComponentIn_subset _ _ (h1.symm ▸ mem_univ z)) false hz.1
  by_cases hyc : y ∈ P.crossings
  · set F := P.frame ⟨y, hyc⟩
    have hys : y ∈ F.chart.source :=
      mem_of_eq_of_mem F.symm_zero.symm (F.chart.map_target (by simp [F.target_eq]))
    obtain ⟨r, hr, hrq⟩ := mem_closure_iff.1 hy _ F.chart.open_source hys
    have hz := F.target_eq ▸ F.chart.map_source hr
    obtain ⟨h1, h2⟩ := F.mem_union_iff _ hz
    rw [F.chart.left_inv hr] at h1 h2
    have hoff := P.mem_off_iff.1 (connectedComponentIn_subset _ _ hrq)
    obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz)
      (fun h => hoff true (h2.2 h)) fun h => hoff false (h1.2 h)
    have hrj : r ∈ P.cornerRegion (⟨y, hyc⟩, j) :=
      P.quarter_subset_cornerRegion _ ⟨_, hj, F.chart.left_inv hr⟩
    exact ⟨(⟨y, hyc⟩, j), (connectedComponentIn_eq hrj).trans (heq hrq)⟩
  · obtain ⟨c, hc⟩ : ∃ c, y ∈ P.union c := by
      rcases P.mem_union_of_mem_closure_regionOf hy hy' with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    obtain ⟨i, θ, rfl⟩ := P.exists_path_eq hc
    obtain ⟨φ, hφ⟩ := hcr c i
    obtain ⟨e, he⟩ := FloerTheory.BorderedPairing.exists_covers hφ hyc
    obtain ⟨r, hr, hrq⟩ := mem_closure_iff_nhds.1 hy _
      (FloerTheory.BorderedPairing.eventually_side hyc)
    obtain ⟨v, hv⟩ := hr (connectedComponentIn_subset _ _ hrq)
    rw [heq hrq] at hv
    by_cases hvt : v = true
    · subst hvt
      exact ⟨e, he.side_eq.symm.trans hv⟩
    · obtain rfl : v = !true := Bool.eq_not.2 hvt
      exact ⟨_, he.flip.side_eq.symm.trans hv⟩

/-! ### The crossings in their cyclic order -/

variable {n : ℕ}

/-- The code of two circles that pass through the crossings `0, 1, …, n` in this order, when the
second circle crosses the first from right to left at the crossings `p` with `s p` and from left to
right at the others. -/
def parallelEdge (s : Fin (n + 1) → Bool) (e : Fin (n + 1) × ZMod 4) : Fin (n + 1) × ZMod 4 :=
  let v := endForward (s e.1) e.2
  let q := if v then e.1 + 1 else e.1 - 1
  (q, endOf (s q) (endFamily e.2) (!v))

/-- The two circles of a pair meet at the points `x p`, which lie at the angles `t p` on both, and
`s p` tells whether the second circle crosses the first from right to left there. -/
structure IsParallel (P : CurvePair S 1) (t : Fin (n + 1) → ℝ) (s : Fin (n + 1) → Bool)
    (x : Fin (n + 1) ≃ P.Crossing) : Prop where
  /-- The angles increase. -/
  strictMono : StrictMono t
  /-- They lie within one turn. -/
  lt_add : t (Fin.last n) < t 0 + 2 * π
  /-- They are the angles of the crossings on both circles. -/
  path_eq : ∀ c p, P.path c 0 (t p) = x p
  /-- The signs are those of the crossings. -/
  sign_eq : ∀ p, (P.frame (x p)).sign = s p

/-- Two circles that meet at the angles `t p` on both have parallel crossings; the signs `s p` are
those of the orientations of the velocities. -/
theorem exists_isParallel {P : CurvePair S 1} {t : Fin (n + 1) → ℝ} {s : Fin (n + 1) → Bool}
    (ht : StrictMono t) (hlt : t (Fin.last n) < t 0 + 2 * π)
    (hpath : ∀ p, P.path false 0 (t p) = P.path true 0 (t p))
    (hcr : ∀ θ φ, P.path false 0 θ = P.path true 0 φ →
      ∃ p, P.path false 0 θ = P.path false 0 (t p))
    (hs : ∀ p, 0 < sgn (s p) * (conj (velocity (P.curve false 0) (Circle.exp (t p))) *
      velocity (P.curve true 0) (Circle.exp (t p))).im) :
    ∃ x, IsParallel P t s x := by
  have hmem : ∀ p, P.path false 0 (t p) ∈ P.crossings := fun p =>
    P.path_mem_crossings_iff.2 (hpath p ▸ P.path_mem_union true 0 _)
  let f : Fin (n + 1) → P.Crossing := fun p => ⟨P.path false 0 (t p), hmem p⟩
  have hf : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun y => ?_⟩
    · by_contra hne
      refine GenusOneDiagrams.exp_ne_exp (ht.injective.ne hne) ?_
        (P.eq_of_path_eq (congrArg Subtype.val hpq)).2
      have h1 := ht.monotone (Fin.zero_le p)
      have h2 := ht.monotone (Fin.le_last p)
      have h3 := ht.monotone (Fin.zero_le q)
      have h4 := ht.monotone (Fin.le_last q)
      rw [abs_lt]
      constructor <;> linarith
    · obtain ⟨i, θ, hθ⟩ := P.exists_path_eq y.2.1
      obtain ⟨j, φ, hφ⟩ := P.exists_path_eq y.2.2
      rw [Subsingleton.elim i 0] at hθ
      rw [Subsingleton.elim j 0] at hφ
      obtain ⟨p, hp⟩ := hcr θ φ (hθ.trans hφ.symm)
      exact ⟨p, Subtype.ext (hp.symm.trans hθ)⟩
  have hx : ∀ c p, P.path c 0 (t p) = Equiv.ofBijective f hf p := fun c p => by
    cases c
    exacts [rfl, (hpath p).symm]
  refine ⟨Equiv.ofBijective f hf, ht, hlt, hx, fun p => ?_⟩
  have h1 := sgn_sign_mul_pos (Equiv.ofBijective f hf p)
  set F := P.frame (Equiv.ofBijective f hf p)
  have hexp : ∀ c, Circle.exp (F.angle c) = Circle.exp (t p) := fun c =>
    (P.eq_of_path_eq ((F.path_angle c).trans (hx c p).symm)).2
  rw [hexp, hexp, Subsingleton.elim (F.index false) 0, Subsingleton.elim (F.index true) 0] at h1
  by_contra hne
  have h2 := hs p
  rw [Bool.eq_not.2 (Ne.symm hne), sgn_not] at h2
  linarith

namespace IsParallel

variable {P : CurvePair S 1} {t : Fin (n + 1) → ℝ} {s : Fin (n + 1) → Bool}
  {x : Fin (n + 1) ≃ P.Crossing} (h : IsParallel P t s x)
include h

/-- Between two consecutive crossings there is no other one. -/
theorem exists_next (p : Fin (n + 1)) :
    ∃ u > 0, Circle.exp (t p + u) = Circle.exp (t (p + 1)) ∧
      ∀ w ∈ Ioo 0 u, ∀ q, Circle.exp (t p + w) ≠ Circle.exp (t q) := by
  have hmin : ∀ q, t 0 ≤ t q := fun q => h.strictMono.monotone (Fin.zero_le q)
  have hmax : ∀ q, t q ≤ t (Fin.last n) := fun q => h.strictMono.monotone (Fin.le_last q)
  have hlt := h.lt_add
  obtain ⟨T, hT, hTp, hexp, hq⟩ : ∃ T, t p < T ∧ T ≤ t 0 + 2 * π ∧
      Circle.exp T = Circle.exp (t (p + 1)) ∧ ∀ q, t p < t q → T ≤ t q := by
    by_cases hp : p = Fin.last n
    · subst hp
      refine ⟨t 0 + 2 * π, hlt, le_rfl, ?_, fun q hq => absurd (hmax q) (not_le.2 hq)⟩
      rw [Fin.last_add_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    · have hp' : p < p + 1 := Fin.lt_add_one_iff.2 (Fin.lt_last_iff_ne_last.2 hp)
      refine ⟨t (p + 1), h.strictMono hp', ((hmax _).trans hlt.le), rfl, fun q hq => ?_⟩
      exact h.strictMono.monotone (Fin.add_one_le_of_lt (h.strictMono.lt_iff_lt.1 hq))
  refine ⟨T - t p, sub_pos.2 hT, by rw [add_sub_cancel, hexp], fun w hw q => ?_⟩
  have h1 := hw.1
  have h2 := hw.2
  have h3 := hmin q
  have h4 := hmin p
  have h5 := hmax q
  rcases lt_or_ge (t p) (t q) with h6 | h6
  · have := hq q h6
    exact GenusOneDiagrams.exp_ne_exp (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)
  · exact GenusOneDiagrams.exp_ne_exp (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- The crossings of the path of either circle are those at the angles `t q`. -/
theorem exists_of_mem {c : Bool} {θ : ℝ} (hθ : P.path c 0 θ ∈ P.crossings) :
    ∃ q, Circle.exp θ = Circle.exp (t q) := by
  obtain ⟨q, hq⟩ := x.surjective ⟨_, hθ⟩
  exact ⟨q, (P.eq_of_path_eq ((congrArg Subtype.val hq).symm.trans (h.path_eq c q).symm)).2⟩

/-- The angle of a dart is that of its crossing. -/
theorem exp_angleOf (p : Fin (n + 1)) (j : ZMod 4) :
    Circle.exp (P.angleOf (x p, j)) = Circle.exp (t p) := by
  have h1 := P.path_angleOf (x p, j)
  rw [Subsingleton.elim (P.curveIndex (x p, j)) 0] at h1
  exact (P.eq_of_path_eq (h1.trans (h.path_eq _ p).symm)).2

/-- The direction of a dart, by the sign of its crossing. -/
theorem forward_eq (p : Fin (n + 1)) (j : ZMod 4) : P.forward (x p, j) = endForward (s p) j := by
  rw [CurvePair.forward, h.sign_eq]

/-- The length of the edge of a forward dart is the distance to the next crossing. -/
theorem flipDart_eq_of_forward {p : Fin (n + 1)} {j : ZMod 4} (hj : endForward (s p) j = true) :
    P.flipDart (x p, j) = (x (p + 1), endOf (s (p + 1)) (endFamily j) false) := by
  obtain ⟨u, hu, hexp, hno⟩ := h.exists_next p
  have hf : P.forward (x p, j) = true := (h.forward_eq p j).trans hj
  have hangle : ∀ w, Circle.exp (P.angleOf (x p, j) + w) = Circle.exp (t p + w) := fun w => by
    rw [Circle.exp_add, h.exp_angleOf, ← Circle.exp_add]
  have hlen : P.len (x p, j) = u := by
    rw [CurvePair.len, Subsingleton.elim (P.curveIndex (x p, j)) 0, hf]
    refine P.gap_eq_of hu ?_ fun w hw hmem => ?_
    · rw [sgn_true, one_mul, P.path_congr ((hangle u).trans hexp), h.path_eq]
      exact (x (p + 1)).2
    · rw [sgn_true, one_mul] at hmem
      obtain ⟨q, hq⟩ := h.exists_of_mem hmem
      exact hno w hw q ((hangle w).symm.trans hq)
  obtain ⟨h1, h2, -, h4⟩ := P.flipDart_spec (x p, j)
  refine P.dart_ext ?_ ?_ ?_
  · rw [← P.path_angleOf, Subsingleton.elim (P.curveIndex _) 0,
      ← h.path_eq (P.family (P.flipDart (x p, j)))]
    refine P.path_congr (h4.trans ?_)
    rw [CurvePair.farAngle, hf, sgn_true, one_mul, hlen, hangle, hexp]
  · exact h1.trans (endOf_spec _ _ _).1.symm
  · rw [h2, hf, h.forward_eq, (endOf_spec _ _ _).2]
    rfl

/-- The arcs of the circles are those of the code. -/
theorem flipDart_eq (e : Fin (n + 1) × ZMod 4) :
    P.flipDart (x e.1, e.2) = (x (parallelEdge s e).1, (parallelEdge s e).2) := by
  obtain ⟨p, j⟩ := e
  rcases Bool.eq_false_or_eq_true (endForward (s p) j) with hj | hj
  · rw [h.flipDart_eq_of_forward hj]
    simp [parallelEdge, hj]
  · have h1 := h.flipDart_eq_of_forward (p := p - 1) (j := endOf (s (p - 1)) (endFamily j) true)
      (endOf_spec _ _ _).2
    rw [(endOf_spec _ _ _).1, sub_add_cancel, ← hj, endOf_endFamily] at h1
    rw [← h1, P.flipDart_flipDart]
    simp [parallelEdge, hj]

/-- The first circle between the crossing `p` and the next one is an edge with the corner
`(p, 0)` on its left. -/
theorem covers {p : Fin (n + 1)} {θ : ℝ} (hp : t p < θ) (hθ : θ < t 0 + 2 * π)
    (hno : ∀ q, t q ≤ t p ∨ θ < t q) : P.Covers (x p, 0) false 0 θ true := by
  have hmin : ∀ q, t 0 ≤ t q := fun q => h.strictMono.monotone (Fin.zero_le q)
  have hmax : ∀ q, t q ≤ t (Fin.last n) := fun q => h.strictMono.monotone (Fin.le_last q)
  have hlt := h.lt_add
  have hf : P.forward (x p, 0) = true := h.forward_eq p 0
  have hangle : ∀ w, Circle.exp (P.angleOf (x p, 0) + w) = Circle.exp (t p + w) := fun w => by
    rw [Circle.exp_add, h.exp_angleOf, ← Circle.exp_add]
  refine ⟨rfl, hf, Subsingleton.elim _ _, θ - t p, ⟨sub_pos.2 hp, not_le.1 fun hle => ?_⟩, by
    rw [sgn_true, one_mul, hangle, add_sub_cancel]⟩
  obtain ⟨hl, hmem, -⟩ := P.len_spec (x p, 0)
  rw [CurvePair.farAngle, hf, sgn_true, one_mul, Subsingleton.elim (P.curveIndex _) 0] at hmem
  obtain ⟨q, hq⟩ := h.exists_of_mem hmem
  rw [hangle] at hq
  have h1 := hmin q
  have h2 := hmax q
  have h3 := hmin p
  refine GenusOneDiagrams.exp_ne_exp ?_ ?_ hq
  · rcases hno q with h4 | h4
    · exact (by linarith : t q < t p + P.len (x p, 0)).ne'
    · exact (by linarith : t p + P.len (x p, 0) < t q).ne
  · rw [abs_lt]
    constructor <;> linarith

/-- The next corner of a face of the code is the next corner on the surface. -/
theorem cornerRegion_faceNext (e : Fin (n + 1) × ZMod 4) :
    P.cornerRegion (x (faceNext (parallelEdge s) e).1, (faceNext (parallelEdge s) e).2) =
      P.cornerRegion (x e.1, e.2) := by
  have h1 := P.cornerRegion_next (x e.1, e.2)
  rwa [P.dartMap_next, h.flipDart_eq] at h1

/-- When the corners `B` outside the discs with the corners `A` form one face, every region without
the basepoint is one of those discs. -/
theorem exists_disc_eq [PreconnectedSpace S] {w : S} (hw : w ∈ P.off)
    {A : Set (Fin (n + 1) × ZMod 4)} {B : Finset (Fin (n + 1) × ZMod 4)}
    (hA : ∀ a ∈ A, w ∉ P.cornerRegion (x a.1, a.2))
    (hout : ∀ e ∉ B, ∃ a ∈ A, e = a ∨ e = faceNext (parallelEdge s) a)
    {b : Fin (n + 1) × ZMod 4} (hB : ∀ e ∈ B, ∃ k : ℕ, (faceNext (parallelEdge s))^[k] b = e)
    {q : S} (hq : q ∈ P.off) (hwq : w ∉ P.regionOf q) :
    ∃ a ∈ A, P.cornerRegion (x a.1, a.2) = P.regionOf q := by
  have hcorner : ∀ {y}, y ∈ P.off → (∃ a ∈ A, P.cornerRegion (x a.1, a.2) = P.regionOf y) ∨
      P.cornerRegion (x b.1, b.2) = P.regionOf y := fun {y} hy => by
    have hcr : ∀ c i, ∃ φ, P.path c i φ ∈ P.crossings := fun c i =>
      ⟨t 0, by rw [Subsingleton.elim i 0, h.path_eq]; exact (x 0).2⟩
    obtain ⟨⟨p, j⟩, he⟩ := exists_cornerRegion_eq hcr ⟨_, (x 0).2⟩ hy
    obtain ⟨p, rfl⟩ := x.surjective p
    by_cases hpB : (p, j) ∈ B
    · obtain ⟨k, hk⟩ := hB _ hpB
      refine Or.inr (Eq.trans ?_ he)
      have hk' : ∀ k, P.cornerRegion (x ((faceNext (parallelEdge s))^[k] b).1,
          ((faceNext (parallelEdge s))^[k] b).2) = P.cornerRegion (x b.1, b.2) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', h.cornerRegion_faceNext, ih]
      rw [← hk' k, hk]
    · obtain ⟨a, ha, hpa⟩ := hout _ hpB
      refine Or.inl ⟨a, ha, Eq.trans ?_ he⟩
      rcases hpa with hpa | hpa
      · rw [← hpa]
      · rw [← h.cornerRegion_faceNext a, ← hpa]
  refine (hcorner hq).resolve_right fun hbq => ?_
  rcases hcorner hw with ⟨a, ha, haw⟩ | hbw
  · exact hA a ha (haw ▸ mem_connectedComponentIn hw)
  · exact hwq (hbq.symm.trans hbw ▸ mem_connectedComponentIn hw)

/-- **The code of parallel crossings.**  Suppose that the regions without the basepoint are discs
with the corners `A`, that the corners outside `B` are those of `A` and the next ones, and that `B`
is a union of faces.  Then the code of the signs, with the corners `B` in the region of the
basepoint, is read off the two circles. -/
theorem isCellCode [CompactSpace S] [PreconnectedSpace S] {w : S} (hw : w ∈ P.off)
    {A : Set (Fin (n + 1) × ZMod 4)} {B : Finset (Fin (n + 1) × ZMod 4)}
    (hA : ∀ a ∈ A, a ∉ B ∧ w ∉ P.cornerRegion (x a.1, a.2) ∧
      Nonempty (P.cornerRegion (x a.1, a.2) ≃ₜ ball (0 : ℂ) 1))
    (hreg : ∀ q ∈ P.off, w ∉ P.regionOf q → ∃ a ∈ A, P.cornerRegion (x a.1, a.2) = P.regionOf q)
    (hout : ∀ e ∉ B, ∃ a ∈ A, e = a ∨ e = faceNext (parallelEdge s) a)
    (hface : ∀ e, faceNext (parallelEdge s) e ∈ B ↔ e ∈ B) :
    IsCellCode (univ : Set S) (Function.uncurry (P.curve false))
      (Function.uncurry (P.curve true)) w (parallelEdge s) (fun _ => 0) B := by
  let σ : Fin (n + 1) × ZMod 4 ≃ P.Dart := x.prodCongr (Equiv.refl _)
  have hσ : ∀ e, σ e = (x e.1, e.2) := fun _ => rfl
  have hmark : ∀ e : P.Dart, P.IsMarked {w} e ↔ w ∈ P.cornerRegion e := fun e => by
    rw [CurvePair.IsMarked, disjoint_singleton_right, not_not]
  have hfaces : ∀ {e e' : P.Dart}, P.dartMap.next.SameCycle e e' →
      (σ.symm e ∈ B ↔ σ.symm e' ∈ B) := by
    have hnext : ∀ e, σ.symm (P.dartMap.next e) ∈ B ↔ σ.symm e ∈ B := fun e => by
      rw [← hface (σ.symm e), P.dartMap_next]
      have h1 := h.flipDart_eq (σ.symm e)
      rw [← hσ, σ.apply_symm_apply] at h1
      rw [h1]
      exact iff_of_eq (congrArg (· ∈ B) (σ.symm_apply_eq.2 rfl))
    intro e e' he
    obtain ⟨k, -, rfl⟩ := he.exists_pow_eq'
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hnext, ih (Equiv.Perm.SameCycle.pow_right (.refl _ _))]
  refine CodeCells.IsReading.isCellCode (σ := σ) ?_ hw
  exact
  { rot := fun _ _ => rfl
    flip := fun e => (h.flipDart_eq e).symm
    family := fun _ => rfl
    curve := fun _ => Subsingleton.elim _ _
    base := fun e => by
      rw [hmark]
      refine ⟨fun he => ?_, fun he => ?_⟩
      · by_contra hwe
        obtain ⟨a, ha, hae⟩ := hreg _ (P.cornerPoint_mem_off (σ e)) hwe
        refine (hA a ha).1 ?_
        have h1 := hfaces (P.sameCycle_of_isDisc (x := P.cornerPoint (σ a)) (hA a ha).2.2
          (e := σ a) (e' := σ e) rfl hae.symm)
        rw [σ.symm_apply_apply, σ.symm_apply_apply] at h1
        exact h1.2 he
      · by_contra heB
        obtain ⟨a, ha, hea | hea⟩ := hout e heB
        · exact (hA a ha).2.1 (hea ▸ he)
        · rw [hea, hσ, h.cornerRegion_faceNext] at he
          exact (hA a ha).2.1 he
    isDisc := fun e he => by
      rw [hmark] at he
      obtain ⟨a, ha, hae⟩ := hreg _ (P.cornerPoint_mem_off e) he
      have h1 := (hA a ha).2.2
      rwa [hae] at h1
    exists_corner := fun q hq hwq => by
      obtain ⟨a, -, ha⟩ := hreg q hq hwq
      exact ⟨_, ha⟩ }

end IsParallel

end Published3.Links.ParallelCrossings

end
