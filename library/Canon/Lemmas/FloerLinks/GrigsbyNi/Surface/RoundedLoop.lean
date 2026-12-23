/-
Lemmas only: lattice curves with their corners rounded off are links in their class.
-/
import Canon.Lemmas.FloerLinks.Detection.LatticeLink.Drawing
import Canon.Lemmas.FloerLinks.Detection.Tongue.CurveClass
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Profile

/-!
# Rounded lattice curves

Near the vertex `V` between `P` and `Q` the rounded polygon is
`V + (t - |t|) / 2 • (V - P) + (t + |t|) / 2 • (Q - V)`, with the rounded absolute value in the
place of `|t|`.  Its velocity is a weighted mean of the two edges, so for a small width it is near
the polygon, hence in its class.

## Main results

* `FloerLinks.GrigsbyNi.exists_rounded_link`
-/

noncomputable section

open Set Function Grid.Cubical Diagram
open scoped Manifold ContDiff RealInnerProductSpace

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection

/-- The rounded polygon near the vertex `V` between `P` and `Q`. -/
def roundedCorner (δ : ℝ) (P V Q : PolyLink.R3) (t : ℝ) : PolyLink.R3 :=
  V + ((t - roundAbs δ t) / 2) • (V - P) + ((t + roundAbs δ t) / 2) • (Q - V)

variable {δ : ℝ} (P V Q : PolyLink.R3)

/-- From the width on the rounded corner runs along the edge leaving the vertex. -/
theorem roundedCorner_of_le (hδ : 0 < δ) {t : ℝ} (h : δ ≤ t) :
    roundedCorner δ P V Q t = V + t • (Q - V) := by
  rw [roundedCorner, roundAbs_of_le hδ h]
  module

/-- Up to minus the width it runs along the edge entering the vertex. -/
theorem roundedCorner_of_le_neg (hδ : 0 < δ) {t : ℝ} (h : t ≤ -δ) :
    roundedCorner δ P V Q t = V + t • (V - P) := by
  rw [roundedCorner, roundAbs_of_le_neg hδ h]
  module

/-- A rounded corner is smooth. -/
theorem contDiff_roundedCorner : ContDiff ℝ ∞ (roundedCorner δ P V Q) :=
  (contDiff_const.add (((contDiff_id.sub (contDiff_roundAbs δ)).div_const 2).smul
    contDiff_const)).add (((contDiff_id.add (contDiff_roundAbs δ)).div_const 2).smul contDiff_const)

/-- Its velocity is a weighted mean of the two edges. -/
theorem hasDerivAt_roundedCorner (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (roundedCorner δ P V Q) (((1 - roundSlope (t / δ)) / 2) • (V - P) +
      ((1 + roundSlope (t / δ)) / 2) • (Q - V)) t :=
  ((((hasDerivAt_id t).sub (hasDerivAt_roundAbs hδ t)).div_const 2).smul_const
    (V - P)).const_add V |>.add
      ((((hasDerivAt_id t).add (hasDerivAt_roundAbs hδ t)).div_const 2).smul_const (Q - V))

/-- A rounded corner stays close to the two edges. -/
theorem norm_roundedCorner_sub_le (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    ‖roundedCorner δ P V Q t - (V + t • (Q - V))‖ ≤ δ * (‖V - P‖ + ‖Q - V‖) ∧
      ‖roundedCorner δ P V Q (-t) - (V + (-t) • (V - P))‖ ≤ δ * (‖V - P‖ + ‖Q - V‖) := by
  have h₁ := abs_le_roundAbs hδ t
  have h₂ := roundAbs_le hδ t
  rw [abs_of_nonneg ht] at h₁ h₂
  have key : ‖((t - roundAbs δ t) / 2) • ((V - P) - (Q - V))‖ ≤ δ * (‖V - P‖ + ‖Q - V‖) := by
    rw [norm_smul]
    refine mul_le_mul ?_ (norm_sub_le _ _) (norm_nonneg _) hδ.le
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  constructor
  · convert key using 2
    rw [roundedCorner]
    module
  · convert key using 2
    rw [roundedCorner, roundAbs_neg]
    module

variable {n : ℕ} (w : Fin (n + 1) → PolyLink.R3)

/-- The rounded polygon with one unit of time for each edge. -/
def roundedRun (δ : ℝ) (r : ℝ) : PolyLink.R3 :=
  roundedCorner δ (w (polygonEdgeAt n (⌊r + 1 / 2⌋ : ℝ) - 1))
    (w (polygonEdgeAt n (⌊r + 1 / 2⌋ : ℝ))) (w (polygonEdgeAt n (⌊r + 1 / 2⌋ : ℝ) + 1))
    (r - (⌊r + 1 / 2⌋ : ℝ))

/-- Up to nearly one unit from a vertex the rounded polygon is that of the vertex. -/
theorem roundedRun_eq (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {r : ℝ} {j : ℤ}
    (h : |r - j| ≤ 1 - δ) :
    roundedRun w δ r = roundedCorner δ (w (polygonEdgeAt n (j : ℝ) - 1))
      (w (polygonEdgeAt n (j : ℝ))) (w (polygonEdgeAt n (j : ℝ) + 1)) (r - j) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have f₁ := Int.floor_le (r + 1 / 2)
  have f₂ := Int.lt_floor_add_one (r + 1 / 2)
  rw [roundedRun]
  set i := ⌊r + 1 / 2⌋
  have hi : i = j - 1 ∨ i = j ∨ i = j + 1 := by
    have : ((j - 2 : ℤ) : ℝ) < i := by push_cast; linarith
    have : (i : ℝ) < ((j + 2 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 ‹((j - 2 : ℤ) : ℝ) < i›
    have := Int.cast_lt.1 ‹(i : ℝ) < ((j + 2 : ℤ) : ℝ)›
    omega
  rcases hi with e | e | e
  · rw [e] at f₁ f₂ ⊢
    push_cast at f₁ f₂ ⊢
    rw [polygonEdgeAt_sub_one, roundedCorner_of_le _ _ _ hδ (by linarith),
      roundedCorner_of_le_neg _ _ _ hδ (by linarith), sub_add_cancel]
    module
  · rw [e]
  · rw [e] at f₁ f₂ ⊢
    push_cast at f₁ f₂ ⊢
    rw [polygonEdgeAt_add_one, roundedCorner_of_le_neg _ _ _ hδ (by linarith),
      roundedCorner_of_le _ _ _ hδ (by linarith), add_sub_cancel_right]
    module

/-- The rounded polygon has the period of the polygon. -/
theorem roundedRun_periodic (δ : ℝ) : Periodic (roundedRun w δ) ((n : ℝ) + 1) := by
  intro r
  have e : ⌊r + ((n : ℝ) + 1) + 1 / 2⌋ = ⌊r + 1 / 2⌋ + ((n + 1 : ℕ) : ℤ) := by
    rw [show r + ((n : ℝ) + 1) + 1 / 2 = r + 1 / 2 + ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Int.floor_add_natCast]
  rw [roundedRun, roundedRun, e]
  push_cast
  rw [polygonEdgeAt_add_period]
  congr 1
  ring

/-- A time is at most one half from the nearest whole one. -/
theorem abs_sub_floor_half_le (r : ℝ) : |r - ⌊r + 1 / 2⌋| ≤ 1 / 2 :=
  abs_le.2 ⟨by linarith [Int.floor_le (r + 1 / 2)], by linarith [Int.lt_floor_add_one (r + 1 / 2)]⟩

/-- Near a time the rounded polygon is that of the nearest vertex. -/
theorem roundedRun_eventuallyEq (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (r₀ : ℝ) :
    roundedRun w δ =ᶠ[nhds r₀] fun r =>
      roundedCorner δ (w (polygonEdgeAt n (⌊r₀ + 1 / 2⌋ : ℝ) - 1))
        (w (polygonEdgeAt n (⌊r₀ + 1 / 2⌋ : ℝ))) (w (polygonEdgeAt n (⌊r₀ + 1 / 2⌋ : ℝ) + 1))
        (r - (⌊r₀ + 1 / 2⌋ : ℝ)) := by
  have h := abs_sub_floor_half_le r₀
  filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
    (show |id r₀ - (⌊r₀ + 1 / 2⌋ : ℝ)| < 1 - δ by simp only [id]; linarith)] with r hr
  exact roundedRun_eq w hδ (by linarith) (le_of_lt hr)

/-- The rounded polygon is smooth. -/
theorem contDiff_roundedRun (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : ContDiff ℝ ∞ (roundedRun w δ) :=
  contDiff_iff_contDiffAt.2 fun r₀ =>
    ((contDiff_roundedCorner _ _ _).comp (contDiff_id.sub contDiff_const)).contDiffAt
      |>.congr_of_eventuallyEq (roundedRun_eventuallyEq w hδ hδ' r₀)

/-- The velocity of the rounded polygon. -/
theorem hasDerivAt_roundedRun (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (r : ℝ) :
    HasDerivAt (roundedRun w δ)
      (((1 - roundSlope ((r - (⌊r + 1 / 2⌋ : ℝ)) / δ)) / 2) •
          (w (polygonEdgeAt n (⌊r + 1 / 2⌋ : ℝ)) - w (polygonEdgeAt n (⌊r + 1 / 2⌋ : ℝ) - 1)) +
        ((1 + roundSlope ((r - (⌊r + 1 / 2⌋ : ℝ)) / δ)) / 2) •
          (w (polygonEdgeAt n (⌊r + 1 / 2⌋ : ℝ) + 1) - w (polygonEdgeAt n (⌊r + 1 / 2⌋ : ℝ)))) r :=
  ((hasDerivAt_roundedCorner _ _ _ hδ _).comp_sub_const r _).congr_of_eventuallyEq
    (roundedRun_eventuallyEq w hδ hδ' r)

/-- A positive rate of advance of a polygon makes the edge advance on which part of the time
passes. -/
theorem inner_edge_pos {ρ r : ℝ} {u : PolyLink.R3} {m : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (h : ∀ a b, r - ρ ≤ a → a ≤ b → b ≤ r + ρ → m * (b - a) ≤
      ⟪polygonRun w b - polygonRun w a, u⟫) {i : ℤ} (h₁ : (i : ℝ) < r + ρ) (h₂ : r - ρ < i + 1) :
    0 < ⟪w (polygonEdgeAt n (i : ℝ) + 1) - w (polygonEdgeAt n (i : ℝ)), u⟫ := by
  set lo := max (i : ℝ) (r - ρ)
  set hi := min ((i : ℝ) + 1) (r + ρ)
  have hlt : lo < hi := max_lt (lt_min (by linarith) h₁) (lt_min h₂ (by linarith))
  have hrun : ∀ s, lo ≤ s → s ≤ hi → polygonRun w s = AffineMap.lineMap
      (w (polygonEdgeAt n (i : ℝ))) (w (polygonEdgeAt n (i : ℝ) + 1)) (s - i) := fun s hs hs' => by
    have := polygonRun_of_floor_le w (i : ℝ) (x := s)
      (by simp; linarith [le_max_left (i : ℝ) (r - ρ)])
      (by simp; linarith [min_le_left ((i : ℝ) + 1) (r + ρ)])
    simpa using this
  have key := h lo hi (le_max_right _ _) hlt.le (min_le_right _ _)
  rw [hrun lo le_rfl hlt.le, hrun hi hlt.le le_rfl, AffineMap.lineMap_apply_module',
    AffineMap.lineMap_apply_module', show ∀ (x y : ℝ) (a b : PolyLink.R3),
      x • a + b - (y • a + b) = (x - y) • a from fun x y a b => by module,
    real_inner_smul_left] at key
  by_contra hc
  nlinarith [mul_pos hm (sub_pos.2 hlt)]

variable {k : ℕ} {m : Fin k → ℕ}

/-- For a small width the rounded polygons are near the polygons. -/
theorem isNear_roundedRun (v : (i : Fin k) → Fin (m i + 1) → PolyLink.R3)
    (hM : ∀ i r, ‖v i (r + 1) - v i r‖ ≤ 1) {ρ ε : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 4) (hδε : 2 * δ ≤ ε) (hδρ : δ < ρ / (2 * Real.pi)) :
    Knot.IsNear (fun i => polygonLoop (v i)) ρ ε
      fun i θ => roundedRun (v i) δ (θ * ((m i : ℝ) + 1) / (2 * Real.pi)) := by
  refine ⟨fun i θ => ?_, fun i x u μ hμ hmono => ?_⟩
  · set r := θ * ((m i : ℝ) + 1) / (2 * Real.pi)
    show ‖roundedRun (v i) δ r - polygonRun (v i) r‖ ≤ ε
    refine le_trans ?_ hδε
    set j := ⌊r + 1 / 2⌋
    set e := polygonEdgeAt (m i) (j : ℝ)
    have hP : ‖v i e - v i (e - 1)‖ ≤ 1 := by simpa using hM i (e - 1)
    have hQ := hM i e
    have hn := norm_roundedCorner_sub_le (v i (e - 1)) (v i e) (v i (e + 1)) hδ
      (abs_nonneg (r - j))
    rw [roundedRun_eq (v i) hδ (by linarith)
      ((abs_sub_floor_half_le r).trans (by linarith))]
    rcases le_total 0 (r - j) with hτ | hτ
    · rw [abs_of_nonneg hτ] at hn
      have := (abs_le.1 (abs_sub_floor_half_le r)).2
      rw [polygonRun_of_floor_le (v i) (j : ℝ) (x := r) (by simp; linarith) (by simp; linarith)]
      refine le_trans (le_of_eq ?_) (hn.1.trans ?_)
      · congr 1
        rw [AffineMap.lineMap_apply_module', Int.floor_intCast]
        module
      · nlinarith
    · rw [abs_of_nonpos hτ, neg_neg] at hn
      have := (abs_le.1 (abs_sub_floor_half_le r)).1
      rw [polygonRun_of_floor_le (v i) ((j - 1 : ℤ) : ℝ) (x := r) (by simp; linarith)
        (by simp; linarith)]
      refine le_trans (le_of_eq ?_) (hn.2.trans ?_)
      · congr 1
        rw [show polygonEdgeAt (m i) ((j - 1 : ℤ) : ℝ) = e - 1 by
          push_cast; exact polygonEdgeAt_sub_one _ _, AffineMap.lineMap_apply_module',
          sub_add_cancel, Int.floor_intCast]
        push_cast
        module
      · nlinarith
  · set c := ((m i : ℝ) + 1) / (2 * Real.pi) with hc
    have hc0 : 0 < c := by positivity
    set r := x * c with hr
    set j := ⌊r + 1 / 2⌋ with hj
    have hδc : δ < ρ * c := hδρ.trans_le (by
      rw [hc, mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right hρ.le (by linarith [show (0 : ℝ) ≤ m i by positivity]))
        (by positivity))
    have hrate : ∀ a b, r - ρ * c ≤ a → a ≤ b → b ≤ r + ρ * c → μ / c * (b - a) ≤
        ⟪polygonRun (v i) b - polygonRun (v i) a, u⟫ := fun a b ha hab hb => by
      have e : ∀ s, polygonLoop (v i) (s / c) = polygonRun (v i) s := fun s => by
        show polygonRun (v i) _ = _
        congr 1
        rw [hc]
        field_simp
      have := hmono (a / c) (b / c) (by rw [le_div_iff₀ hc0]; linarith)
        ((div_le_div_iff_of_pos_right hc0).2 hab) (by rw [div_le_iff₀ hc0]; linarith)
      rw [show (fun i => polygonLoop (v i)) i = polygonLoop (v i) from rfl, e, e] at this
      rwa [div_mul_eq_mul_div, mul_div_assoc, sub_div]
    have hd : HasDerivAt (fun θ => roundedRun (v i) δ (θ * ((m i : ℝ) + 1) / (2 * Real.pi)))
        (c • (((1 - roundSlope ((r - j) / δ)) / 2) •
          (v i (polygonEdgeAt (m i) (j : ℝ)) - v i (polygonEdgeAt (m i) (j : ℝ) - 1)) +
        ((1 + roundSlope ((r - j) / δ)) / 2) •
          (v i (polygonEdgeAt (m i) (j : ℝ) + 1) - v i (polygonEdgeAt (m i) (j : ℝ))))) x := by
      refine ((hasDerivAt_roundedRun (v i) hδ hδ' r).scomp x
        (show HasDerivAt (fun θ => θ * c) c x by simpa using (hasDerivAt_id x).mul_const c)
        ).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun θ => by simp [hc, mul_div_assoc]
    rw [hd.deriv, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    refine mul_pos hc0 ?_
    have hρc : 0 < ρ * c := mul_pos hρ hc0
    have hs := abs_le.1 (abs_roundSlope_le ((r - j) / δ))
    have hj' := abs_le.1 (hj ▸ abs_sub_floor_half_le r)
    have hin : ∀ a b A B : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → (0 < a → 0 < A) → (0 < b → 0 < B) →
        0 < a * A + b * B := fun a b A B ha hb hab hA hB => by
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_mul, zero_add]
        exact mul_pos (by linarith) (hB (by linarith))
      · rcases hb.eq_or_lt with rfl | hb
        · rw [zero_mul, add_zero]
          exact mul_pos ha (hA ha)
        · exact add_pos (mul_pos ha (hA ha)) (mul_pos hb (hB hb))
    refine hin _ _ _ _ (by linarith) (by linarith) (by ring) (fun h => ?_) fun h => ?_
    · have hlt : r - j < δ := by
        by_contra hge
        rw [roundSlope_of_one_le ((one_le_div hδ).2 (not_lt.1 hge))] at h
        norm_num at h
      have := inner_edge_pos (v i) (div_pos hμ hc0) hρc hrate (i := j - 1)
        (by push_cast; linarith) (by push_cast; linarith)
      push_cast at this
      rwa [polygonEdgeAt_sub_one, sub_add_cancel] at this
    · have hlt : -δ < r - j := by
        by_contra hge
        rw [roundSlope_of_le_neg_one (by rw [div_le_iff₀ hδ]; linarith)] at h
        norm_num at h
      exact inner_edge_pos (v i) (div_pos hμ hc0) hρc hrate (i := j) (by linarith) (by linarith)

/-- The points of the rounded curve near its vertices. -/
def roundedCurve (δ : ℝ) (S : Finset Vertex) (next : Equiv.Perm Vertex) : Set PolyLink.R3 :=
  {x | ∃ v ∈ S, ∃ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), x = roundedCorner δ
    (latticePoint (next.symm v)) (latticePoint v) (latticePoint (next v)) t}

/-- Neighbouring lattice points are at distance at most one. -/
theorem norm_latticePoint_sub {v w : Vertex} (h : Adjacent v w) :
    ‖latticePoint w - latticePoint v‖ ≤ 1 := by
  have key : ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs = 1 → a * a + b * b + c * c = 1 :=
    fun a b c h => by
    obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ : (a.natAbs = 0 ∧ b.natAbs = 0) ∨
        (a.natAbs = 0 ∧ c.natAbs = 0) ∨ (b.natAbs = 0 ∧ c.natAbs = 0) := by omega
    all_goals
      rw [Int.natAbs_eq_zero] at ha hb
      subst ha hb
      simp at h ⊢
      rcases Int.natAbs_eq_iff.1 h with rfl | rfl <;> norm_num
  have e := key (w.y - v.y) (w.x - v.x) (w.z - v.z) (by
    unfold Adjacent at h
    omega)
  rw [← abs_norm, ← abs_one, ← sq_le_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  refine le_of_eq ?_
  have e' := congrArg (fun z : ℤ => (z : ℝ)) e
  push_cast at e'
  simp only [latticePoint, PiLp.sub_apply]
  simp
  linarith

variable {l : ℕ} {S : Finset Vertex} {next : Equiv.Perm Vertex}
  {L : Knot.Link 𝓘(ℝ, PolyLink.R3) PolyLink.R3 l}

/-- **A lattice curve rounded off with a small width is a link in its class**, which passes in
every component through the middle of an edge in the direction of the edge. -/
theorem exists_rounded_link (h : HasCurveClass S next L) :
    ∃ δ₀, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ : Knot.Link 𝓘(ℝ, PolyLink.R3) PolyLink.R3 l,
      L₀.IsotopicB L ∧ (⋃ i, range (L₀ i)) = roundedCurve δ S next ∧
      ∀ i, ∃ v ∈ S, ∃ θ c : ℝ, 0 < c ∧
        L₀ i θ = latticePoint v + (1 / 2 : ℝ) • (latticePoint (next v) - latticePoint v) ∧
        HasDerivAt (L₀ i) (c • (latticePoint (next v) - latticePoint v)) θ := by
  obtain ⟨m, u, hu, hinj, hadj, hm, hS, hnext, hL⟩ := h.exists_nearIso
  have hmem : ∀ i r, u i r ∈ S := fun i r => (hS _).2 ⟨i, r, rfl⟩
  obtain ⟨εs, hεs⟩ := exists_isSmallFor S
  set v : (i : Fin l) → Fin (m i + 1) → PolyLink.R3 := fun i r => latticePoint (u i r)
  have hpts : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1) :=
    LatticeLink.injOn_polygonPoint_of_isEdgeEmbedding (u := u)
      (isEdgeEmbedding_latticePoint hεs) hu hinj hmem hadj hm
  obtain ⟨δ', hδ', hloc⟩ := exists_locDir_polygonLoop hpts
  obtain ⟨c₀, hc₀, hfar⟩ := Knot.exists_farSep (K := Unit) (fun _ => fun i => polygonLoop (v i))
    (fun i => (continuous_polygonLoop (v i)).comp continuous_snd)
    (fun _ i => polygonLoop_periodic (v i)) (fun _ => polygonLoop_injective hpts) (half_pos hδ')
  obtain ⟨ρ₁, hρ₁, ε₁, hε₁, H⟩ := hL
  set ρ := min ρ₁ (δ' / 4)
  set ε := min ε₁ (c₀ / 3)
  have hρ : 0 < ρ := lt_min hρ₁ (by positivity)
  have hε : 0 < ε := lt_min hε₁ (by positivity)
  refine ⟨min (1 / 4) (min (ε / 2) (ρ / (4 * Real.pi))),
    lt_min (by norm_num) (lt_min (by positivity) (by positivity)), fun δ hδ hle => ?_⟩
  have h₁ : δ ≤ 1 / 4 := hle.trans (min_le_left _ _)
  have h₂ : 2 * δ ≤ ε := by linarith [hle.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have h₃ : δ < ρ / (2 * Real.pi) := by
    refine (hle.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt ?_
    exact div_lt_div_of_pos_left hρ (by positivity) (by linarith [Real.pi_pos])
  have hnear := isNear_roundedRun v (fun i r => norm_latticePoint_sub (hadj i r)) hρ hδ h₁ h₂ h₃
  set g : Fin l → ℝ → PolyLink.R3 :=
    fun i θ => roundedRun (v i) δ (θ * ((m i : ℝ) + 1) / (2 * Real.pi))
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i => (contDiff_roundedRun (v i) hδ h₁).comp
    ((contDiff_id.mul contDiff_const).div_const _)
  have hper : ∀ i, Periodic (g i) (2 * Real.pi) := fun i θ => by
    show roundedRun (v i) δ _ = roundedRun (v i) δ _
    rw [← roundedRun_periodic (v i) δ (θ * ((m i : ℝ) + 1) / (2 * Real.pi))]
    congr 1
    field_simp
  obtain ⟨L₀, hL₀⟩ := Knot.Link.exists_of_isNear (half_pos hδ')
    (by linarith [min_le_right ρ₁ (δ' / 4)]) (hfar ()) hloc
    (by linarith [min_le_right ε₁ (c₀ / 3)]) hg hper hnear
  have hLg : ∀ i, (L₀ i : ℝ → PolyLink.R3) = g i := fun i => funext (hL₀ i)
  have hprev : ∀ i r, next.symm (u i r) = u i (r - 1) := fun i r => by
    rw [Equiv.symm_apply_eq, hnext, sub_add_cancel]
  have hpiece : ∀ i (r : ℝ), roundedRun (v i) δ r = roundedCorner δ
      (latticePoint (next.symm (u i (polygonEdgeAt (m i) (⌊r + 1 / 2⌋ : ℝ)))))
      (latticePoint (u i (polygonEdgeAt (m i) (⌊r + 1 / 2⌋ : ℝ))))
      (latticePoint (next (u i (polygonEdgeAt (m i) (⌊r + 1 / 2⌋ : ℝ)))))
      (r - (⌊r + 1 / 2⌋ : ℝ)) := fun i r => by
    rw [hprev, hnext]
    rfl
  refine ⟨L₀, H L₀ ?_, ?_, fun i => ?_⟩
  · have e : (L₀ : Fin l → ℝ → PolyLink.R3) = g := funext hLg
    exact (e ▸ hnear).mono (min_le_left _ _) (min_le_left _ _)
  · ext x
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, θ, rfl⟩
      rw [hL₀]
      exact ⟨_, hmem i _, _, abs_le.1 (abs_sub_floor_half_le _), hpiece i _⟩
    · rintro ⟨w, hw, t, ht, rfl⟩
      obtain ⟨i, r, rfl⟩ := (hS w).1 hw
      refine ⟨i, polygonAngle (m i) ((r : ℕ) + t), ?_⟩
      rw [hL₀]
      show roundedRun (v i) δ _ = _
      rw [polygonAngle_mul_div', roundedRun_eq (v i) hδ (by linarith) (j := ((r : ℕ) : ℤ))
        (by push_cast; rw [add_sub_cancel_left]
            exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      have e : polygonEdgeAt (m i) (((r : ℕ) : ℤ) : ℝ) = r := by
        simpa using polygonEdgeAt_natCast_add r (s := 0) ⟨le_rfl, one_pos⟩
      rw [e, hprev, hnext]
      push_cast
      rw [add_sub_cancel_left]
  · refine ⟨u i 0, hmem i 0, polygonAngle (m i) (1 / 2), ((m i : ℝ) + 1) / (2 * Real.pi),
      by positivity, ?_, ?_⟩
    · have e : roundedRun (v i) δ (1 / 2) =
          latticePoint (u i 0) +
            (1 / 2 : ℝ) • (latticePoint (next (u i 0)) - latticePoint (u i 0)) := by
        rw [roundedRun_eq (v i) hδ (by linarith) (j := 0)
          (by norm_num; linarith), roundedCorner_of_le _ _ _ hδ (by norm_num; linarith), hnext]
        have e : polygonEdgeAt (m i) ((0 : ℤ) : ℝ) = 0 := by
          simpa using polygonEdgeAt_natCast_add (0 : Fin (m i + 1)) (s := 0) ⟨le_rfl, one_pos⟩
        rw [e]
        simp [v]
      rw [hL₀]
      show roundedRun (v i) δ _ = _
      rw [polygonAngle_mul_div']
      exact e
    · have hd : HasDerivAt (roundedRun (v i) δ)
          (latticePoint (next (u i 0)) - latticePoint (u i 0)) (1 / 2) := by
        refine (((hasDerivAt_id (1 / 2 : ℝ)).smul_const
          (latticePoint (next (u i 0)) - latticePoint (u i 0))).const_add
            (latticePoint (u i 0))).congr_of_eventuallyEq ?_ |>.congr_deriv (one_smul _ _)
        filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds
          (show δ < id (1 / 2 : ℝ) by simp only [id]; linarith),
          (isOpen_lt continuous_id continuous_const).mem_nhds
          (show id (1 / 2 : ℝ) < 1 - δ by simp only [id]; linarith)] with r hr hr'
        simp only [id] at hr hr' ⊢
        rw [roundedRun_eq (v i) hδ (by linarith) (j := 0)
          (by rw [Int.cast_zero, sub_zero, abs_of_pos (hδ.trans hr)]; linarith),
          roundedCorner_of_le _ _ _ hδ (by simpa using hr.le), hnext]
        have e : polygonEdgeAt (m i) ((0 : ℤ) : ℝ) = 0 := by
          simpa using polygonEdgeAt_natCast_add (0 : Fin (m i + 1)) (s := 0) ⟨le_rfl, one_pos⟩
        rw [e]
        simp [v]
      rw [hLg]
      have hθ : HasDerivAt (fun θ : ℝ => θ * ((m i : ℝ) + 1) / (2 * Real.pi))
          (((m i : ℝ) + 1) / (2 * Real.pi)) (polygonAngle (m i) (1 / 2)) := by
        simpa using ((hasDerivAt_id _).mul_const ((m i : ℝ) + 1)).div_const (2 * Real.pi)
      refine HasDerivAt.scomp (g₁ := roundedRun (v i) δ) (polygonAngle (m i) (1 / 2)) ?_ hθ
      rw [polygonAngle_mul_div']
      exact hd

end FloerLinks.GrigsbyNi

end
