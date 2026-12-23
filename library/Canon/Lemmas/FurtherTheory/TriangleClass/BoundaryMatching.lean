/-
A triangle is moved to one with the same boundary as another triangle.
-/
import Canon.Lemmas.FloerAnalysis.HS.ArcMatching
import Canon.Lemmas.FloerAnalysis.HS.EdgeMatching

/-!
# Matching the boundaries of two triangles

Let two Whitney triangles on the tori of three families of curves have the same vertices, and let
their angles increase equally along each edge.  Then the first is homotopic through Whitney
triangles to one with the boundary of the second.

## Main results

* `FurtherTheory.isWhitneyTriangle_of_angles`: triangles, read at the angles of the circle.
* `FurtherTheory.exists_homotopicWith_eq_on_circle`: the homotopy.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Polygon
open Complex (exp I)
open scoped Real

namespace FurtherTheory

/-- The angles of the points of the three edges. -/
theorem exists_angle {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → ∃ s ∈ Icc (triangleTimes 0) (triangleTimes 1), z = exp (s * I)) ∧
      (z.re ≤ 0 → 0 ≤ z.im → ∃ s ∈ Icc (triangleTimes 1) (triangleTimes 2), z = exp (s * I)) ∧
      (z.re ≤ 0 → z.im ≤ 0 → ∃ s ∈ Icc (triangleTimes 2) (triangleTimes 3), z = exp (s * I)) := by
  have harg : ∀ z : ℂ, ‖z‖ = 1 → z = exp (z.arg * I) := fun z hz => by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at this
    exact this.symm
  refine ⟨fun hr => ⟨_, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hr), harg z hz⟩,
    fun hr hi => ⟨_, ⟨not_lt.1 fun h => ?_, Complex.arg_le_pi _⟩, harg z hz⟩,
    fun hr hi => ⟨π + (-z).arg, ?_, ?_⟩⟩
  · rcases Complex.arg_lt_pi_div_two_iff.1 h with h | h | h
    · exact hr.not_gt h
    · exact hi.not_gt h
    · rw [h, norm_zero] at hz
      exact zero_ne_one hz
  · have h1 := Complex.arg_nonneg_iff.2 (show 0 ≤ (-z).im by simpa using hi)
    have h2 := Complex.arg_le_pi_div_two_iff.2 (Or.inl (show 0 ≤ (-z).re by simpa using hr))
    constructor <;> simp only [triangleTimes] <;> linarith
  · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      ← harg _ (by rwa [norm_neg]), neg_one_mul, neg_neg]

/-- A map of the disk is a Whitney triangle when its values at the angles of the vertices are the
given points and those at the angles of the edges lie in the given subsets. -/
theorem isWhitneyTriangle_of_angles {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X} {x y v : X}
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hv : ∀ i < 3, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = exp (triangleTimes i * I) →
      u z = triangleVertices x y v i)
    (he : ∀ i < 3, ∀ s ∈ Icc (triangleTimes i) (triangleTimes (i + 1)),
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = exp (s * I) → u z ∈ triangleFamilies Tα Tβ Tγ i) :
    IsWhitneyTriangle Tα Tβ Tγ x y v u := by
  refine ⟨fun z hz => hv 0 (by omega) z ?_, fun z hz => hv 2 (by omega) z ?_,
    fun z hz => hv 1 (by omega) z ?_, fun z hz hr => ?_, fun z hz hr hi => ?_,
    fun z hz hr hi => ?_⟩
  · rw [hz]
    apply Complex.ext <;> simp [triangleTimes, Complex.exp_re, Complex.exp_im]
  · rw [hz]
    simp [triangleTimes]
  · rw [hz]
    apply Complex.ext <;> simp [triangleTimes]
  · obtain ⟨s, hs, e⟩ := (exists_angle hz).1 hr
    exact he 0 (by omega) s hs z e
  · obtain ⟨s, hs, e⟩ := (exists_angle hz).2.2 hr hi
    exact he 2 (by omega) s hs z e
  · obtain ⟨s, hs, e⟩ := (exists_angle hz).2.1 hr hi
    exact he 1 (by omega) s hs z e

/-- The points of an edge are not inside another one. -/
theorem exp_ne_exp {i m : ℕ} (hi : i < 3) (hm : m < 3) {s t : ℝ}
    (hs : s ∈ Icc (triangleTimes i) (triangleTimes (i + 1))) (hsi : i = m → s = triangleTimes i)
    (ht : t ∈ Ioo (triangleTimes m) (triangleTimes (m + 1))) : exp (s * I) ≠ exp (t * I) := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hn' : s = t + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hπ := Real.pi_pos
  have key : s ≠ t ∧ |s - t| < 2 * π := by
    rw [abs_lt]
    interval_cases i <;> interval_cases m <;>
      simp only [triangleTimes, Nat.reduceAdd, mem_Icc, mem_Ioo] at hs ht hsi <;>
      first
      | (have := hsi trivial; exact ⟨by rintro rfl; linarith [ht.1], by constructor <;> linarith⟩)
      | exact ⟨by rintro rfl; linarith [hs.1, hs.2, ht.1, ht.2],
          by constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]⟩
  obtain ⟨h1, h2⟩ := key
  have h3 : s - t = n * (2 * π) := by linarith
  rw [h3, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h2
  have h4 : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right (by linarith) (by positivity : 0 ≤ 2 * π)
  have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  rw [h5] at h3
  exact h1 (by linarith [h3, (by push_cast; ring : ((0 : ℤ) : ℝ) * (2 * π) = 0)])

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] {d : ℕ}
  {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}
  {u u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **Matching the boundaries.**  A triangle whose angles increase along every edge as those of a
triangle with the same vertices is homotopic through triangles to one with its boundary. -/
theorem exists_homotopicWith_eq_on_circle (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hu₀ : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u₀)
    {V W : ℕ → Fin d → ℝ → ℝ}
    (hV : ∀ i < 3, IsBoundaryLift (triangleFamilies a b c i) u (triangleTimes i)
      (triangleTimes (i + 1)) (V i))
    (hW : ∀ i < 3, IsBoundaryLift (triangleFamilies a b c i) u₀ (triangleTimes i)
      (triangleTimes (i + 1)) (W i))
    (hinc : ∀ i < 3, ∀ k, V i k (triangleTimes (i + 1)) - V i k (triangleTimes i) =
      W i k (triangleTimes (i + 1)) - W i k (triangleTimes i)) :
    ∃ u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u' ∧
      u.HomotopicWith u'
        (IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u' z = u₀ z := by
  set T := IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v
  have hfam : ∀ i < 3, IsCurveFamily (triangleFamilies a b c i) := fun i hi => match i, hi with
    | 0, _ => ha
    | 1, _ => hc
    | 2, _ => hb
  have hpoly : ∀ {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}, T u →
      (∀ i < 3, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = exp (triangleTimes i * I) →
        u z = triangleVertices x y v i) ∧
      ∀ i < 3, ∀ s ∈ Icc (triangleTimes i) (triangleTimes (i + 1)), ∀ z : closedBall (0 : ℂ) 1,
        (z : ℂ) = exp (s * I) → u z ∈ torus fun k => range (triangleFamilies a b c i k) := by
    intro u hu
    obtain ⟨h1, h2⟩ := isPolygonMap_of_isWhitneyTriangle (q := SymmetricProductSpace.mk)
      (a := a) (b := b) (c := c) hu
    have hz : ∀ z : closedBall (0 : ℂ) 1, u z = diskExtension u z := fun z => by
      rw [diskExtension, dif_pos z.2]
    refine ⟨fun i hi z e => ?_, fun i hi s hs z e => ?_⟩
    · rw [hz, e]
      exact h1 i hi.le
    · rw [hz, e]
      exact h2 i hi s hs
  have key : ∀ m ≤ 3, ∃ u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d), T u' ∧
      u.HomotopicWith u' T ∧ ∀ i < 3, ∀ s ∈ Icc (triangleTimes i) (triangleTimes (i + 1)),
        ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = exp (s * I) →
          (i < m → u' z = u₀ z) ∧ (m ≤ i → u' z = u z) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨u, hu, ContinuousMap.HomotopicWith.refl u hu,
        fun i _ s _ z _ => ⟨fun h => absurd h (by omega), fun _ => rfl⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨u', hu', hh, heq⟩ := ih (by omega)
      have hm3 : m < 3 := by omega
      have hle := triangleTimes_le m hm3
      have hlen : triangleTimes (m + 1) < triangleTimes m + 2 * π := by
        interval_cases m <;> simp only [triangleTimes] <;> linarith [Real.pi_pos]
      have hmem : ∀ s : ℝ, exp (s * I) ∈ closedBall (0 : ℂ) 1 := fun s =>
        mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
      have hext : ∀ (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (s : ℝ),
          diskExtension w (exp (s * I)) = w ⟨_, hmem s⟩ := fun w s => dif_pos (hmem s)
      have hVm : IsBoundaryLift (triangleFamilies a b c m) u' (triangleTimes m)
          (triangleTimes (m + 1)) (V m) := ⟨(hV m hm3).1, fun s hs => by
        rw [(hV m hm3).2 s hs, hext, hext, (heq m hm3 s hs _ rfl).2 le_rfl]⟩
      -- the angles of the second triangle, from the same start
      have hexp : ∀ k, Circle.exp (W m k (triangleTimes m)) =
          Circle.exp (V m k (triangleTimes m)) := congrFun
        ((isClosedEmbedding_mk_curves (hfam m hm3)).injective
          ((((hW m hm3).2 _ (left_mem_Icc.2 hle)).trans ((hext _ _).trans
            ((hpoly hu₀).1 m hm3 _ rfl))).trans
          ((hVm.2 _ (left_mem_Icc.2 hle)).trans ((hext _ _).trans
            ((hpoly hu').1 m hm3 _ rfl))).symm))
      let W' : Fin d → ℝ → ℝ := fun k s =>
        W m k s + (V m k (triangleTimes m) - W m k (triangleTimes m))
      have hW'W : ∀ k s, Circle.exp (W' k s) = Circle.exp (W m k s) := fun k s => by
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hexp k)
        exact Circle.exp_eq_exp.2 ⟨-n, by simp only [W']; push_cast; linarith⟩
      obtain ⟨U, hU0, hUoff, hUon⟩ := HS.exists_homotopy_on_arc
        (fun k => (hfam m hm3).continuous k) u' hle hlen hVm (W := W')
        (fun k => ((hW m hm3).1 k).add continuousOn_const) (fun k => by simp only [W']; ring)
        fun k => by simp only [W']; linarith [hinc m hm3 k]
      have hT : ∀ r, T ⟨fun z => U (r, z), by fun_prop⟩ := by
        refine fun r => isWhitneyTriangle_of_angles (fun i hi z e => ?_) fun i hi s hs z e => ?_
        · refine (hUoff r z (by rw [e, Complex.norm_exp_ofReal_mul_I]) fun t ht => e ▸
            exp_ne_exp hi hm3 (left_mem_Icc.2 (triangleTimes_le i hi)) (fun _ => rfl) ht).trans
              ((hpoly hu').1 i hi z e)
        · have hset : triangleFamilies (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) i
              = torus fun k => range (triangleFamilies a b c i k) := by
            interval_cases i <;> rfl
          rw [hset]
          change U (r, z) ∈ _
          rcases eq_or_ne i m with rfl | hne
          · rw [hUon r z s hs e]
            exact ⟨_, fun k => mem_range_self _, rfl⟩
          · rw [hUoff r z (by rw [e, Complex.norm_exp_ofReal_mul_I]) fun t ht => e ▸
              exp_ne_exp hi hm3 hs (fun h => absurd h hne) ht]
            exact (hpoly hu').2 i hi s hs z e
      refine ⟨⟨fun z => U (1, z), by fun_prop⟩, hT 1, hh.trans
        ⟨{ toContinuousMap := U
           map_zero_left := hU0
           map_one_left := fun z => rfl
           prop' := hT }⟩, fun i hi s hs z e => ?_⟩
      change (_ → U (1, z) = _) ∧ (_ → U (1, z) = _)
      rcases eq_or_ne i m with rfl | hne
      · refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
        rw [hUon 1 z s hs e]
        simp only [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, hW'W]
        rw [(hW i hi).2 s hs, hext]
        exact congrArg u₀ (Subtype.ext e.symm)
      · rw [hUoff 1 z (by rw [e, Complex.norm_exp_ofReal_mul_I]) fun t ht => e ▸
          exp_ne_exp hi hm3 hs (fun h => absurd h hne) ht]
        exact ⟨fun h => (heq i hi s hs z e).1 (by omega), fun h => (heq i hi s hs z e).2 (by omega)⟩
  obtain ⟨u', h1, h2, h3⟩ := key 3 le_rfl
  refine ⟨u', h1, h2, fun z hz => ?_⟩
  rcases le_total 0 (z : ℂ).re with hr | hr
  · obtain ⟨s, hs, e⟩ := (exists_angle hz).1 hr
    exact (h3 0 (by omega) s hs z e).1 (by omega)
  · rcases le_total 0 (z : ℂ).im with hi | hi
    · obtain ⟨s, hs, e⟩ := (exists_angle hz).2.1 hr hi
      exact (h3 1 (by omega) s hs z e).1 (by omega)
    · obtain ⟨s, hs, e⟩ := (exists_angle hz).2.2 hr hi
      exact (h3 2 (by omega) s hs z e).1 (by omega)

end FurtherTheory
