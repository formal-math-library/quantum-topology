/-
The Thurston–Bennequin number is the linking with a vertical push-off, and is unique.
-/
import Canon.Knot.Legendrian
import Canon.Lemmas.Diagram.Vertical
import Canon.Lemmas.Khovanov.FrontBound.OfPlane
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Legendrian.Desingularise
import Canon.Lemmas.Legendrian.FrontPairs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The linking number of a Legendrian link with its vertical push-off

For a Legendrian link with generic front and a small `δ ≠ 0` the Gauss linking integrals of the
components with the components moved by `δ` along the `z`-axis are read off the front: each
crossing contributes its sign, and the cusps with `δ x'' < 0` contribute `-1` each.  The sum is
the same for `δ` and `-δ`, so it is the writhe minus half the number of cusps.  As the `z`-axis is
transverse to the contact planes the sum does not change along a Legendrian isotopy.  Hence the
Thurston–Bennequin number is unique.

## Main results

* `Knot.Link.IsFrontNumber.eventually_pushoffLinking_eq`: the linking sum of a generic front.
* `Knot.Link.LegendrianIsotopic.eventually_pushoffLinking_eq`: its invariance.
* `Knot.Link.IsThurstonBennequinNumber.eventually_pushoffLinking_eq`: the number is this sum.
* `Knot.Link.IsThurstonBennequinNumber.unique`: a link has at most one number.
-/

open scoped Manifold ContDiff Topology
open Diagram (SameParam vertical)
open Filter Set GaussLinking

noncomputable section

namespace Knot.Link

variable {n : ℕ}

/-- The sum of the Gauss linking integrals of the components of a link with all the components
moved by `δ` along the `z`-axis. -/
def pushoffLinking (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (δ : ℝ) : ℝ :=
  ∑ i, ∑ j, linkingIntegral (L i) fun t => L j t + δ • vertical

/-! ### Seeing space from the side of negative `y` -/

/-- The coordinates `(x, z, -y)`: the front with the height over it. -/
def frontCoords : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 2).prod (-EuclideanSpace.proj 1))

/-- The front coordinates of a point. -/
theorem frontCoords_apply (v : EuclideanSpace ℝ (Fin 3)) : frontCoords v = (v 0, v 2, -v 1) := rfl

/-- The turn of space that brings the front into the horizontal plane keeps the linking
integral. -/
theorem linkingIntegral_eq_frontCoords {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 1 c₁) (h₂ : ContDiff ℝ 1 c₂) :
    linkingIntegral c₁ c₂ = gaussLinking (2 * Real.pi) (fun s => frontCoords (c₁ s))
      (fun t => frontCoords (c₂ t)) := by
  have hd : ∀ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ) {c : ℝ → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ 1 c → deriv (fun s => A (c s)) = fun s => A (deriv c s) := fun A c hc => by
    funext s
    exact (A.hasFDerivAt.comp_hasDerivAt s ((hc.differentiable (by simp)) s).hasDerivAt).deriv
  have key : ∀ a b d : EuclideanSpace ℝ (Fin 3),
      gaussIntegrand (frontCoords a) (frontCoords b) (frontCoords d) =
        gaussIntegrand (coords3 a) (coords3 b) (coords3 d) := by
    intro a b d
    simp only [gaussIntegrand, frontCoords_apply, coords3_apply, det3, dot3]
    ring_nf
  simp only [linkingIntegral, gaussLinking, hd _ h₁, hd _ h₂, ← map_sub, key]

variable (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The velocity of a lifted component in front coordinates. -/
theorem deriv_frontCoords (i : Fin n) (δ t : ℝ) :
    deriv (fun u => frontCoords (L i u + δ • vertical)) t =
      (deriv (L i) t 0, deriv (L i) t 2, -deriv (L i) t 1) :=
  (frontCoords.hasFDerivAt.comp_hasDerivAt t
    (((L.contDiff i).differentiable (by simp) t).hasDerivAt.add_const (δ • vertical))).deriv.trans
    (frontCoords_apply _)

/-! ### Pairs of points over the same point of two translated fronts -/

/-- The front of `L` at the parameter `q.1` of the component `i` is the front at the parameter
`q.2` of the component `j` moved up by `δ`. -/
def IsFrontPair (δ : ℝ) (i j : Fin n) (q : ℝ × ℝ) : Prop :=
  L i q.1 0 = L j q.2 0 ∧ L i q.1 2 = L j q.2 2 + δ

/-- The pairs of a period in which the fixed front passes over the front moved up by `δ`. -/
def frontPairs (δ : ℝ) : Set ((Fin n × ℝ) × (Fin n × ℝ)) :=
  {a | a.1.2 ∈ Ico 0 (2 * Real.pi) ∧ a.2.2 ∈ Ico 0 (2 * Real.pi) ∧
    L.IsFrontPair δ a.1.1 a.2.1 (a.1.2, a.2.2) ∧ L a.1.1 a.1.2 1 < L a.2.1 a.2.2 1}

/-- The sign of a pair: `+1` exactly when the branches move the same way in `x`. -/
def frontSign (a : (Fin n × ℝ) × (Fin n × ℝ)) : ℤ :=
  if 0 < deriv (L a.1.1) a.1.2 0 * deriv (L a.2.1) a.2.2 0 then 1 else -1

/-- The crossings of the front and those of its cusps, as diagonal pairs, that a translation by
`δ` turns into a crossing with the fixed front over. -/
def frontSources (δ : ℝ) : Set ((Fin n × ℝ) × (Fin n × ℝ)) :=
  frontCrossings L ∪ {a | a.1 = a.2 ∧ (a.1.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (L a.1.1) a.1.2 0 = 0) ∧
    δ * deriv (fun u => deriv (L a.1.1) u 0) a.1.2 < 0}

/-- A component takes the same value after whole periods. -/
theorem apply_add_int_mul (i : Fin n) (t : ℝ) (k : ℤ) : L i (t + k * (2 * Real.pi)) = L i t :=
  (L.periodic i).int_mul k t

/-- The velocity takes the same value after whole periods. -/
theorem deriv_add_int_mul (i : Fin n) (t : ℝ) (k : ℤ) :
    deriv (L i) (t + k * (2 * Real.pi)) = deriv (L i) t :=
  (L.periodic_deriv i).int_mul k t

/-- The reduction of a parameter to the standard period. -/
theorem exists_mem_Ico_add_int_mul (t : ℝ) :
    ∃ t' ∈ Ico 0 (2 * Real.pi), ∃ k : ℤ, t = t' + k * (2 * Real.pi) := by
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  refine ⟨toIcoMod hp 0 t, by simpa using toIcoMod_mem_Ico hp 0 t, toIcoDiv hp 0 t, ?_⟩
  rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]

/-- Two parameters of a period which differ by whole periods are equal. -/
theorem eq_of_coe_angle_eq {s t : ℝ} (hs : s ∈ Ico 0 (2 * Real.pi))
    (ht : t ∈ Ico 0 (2 * Real.pi)) (h : (s : Real.Angle) = t) : s = t := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hp := Real.two_pi_pos
  have h1 : (k : ℝ) < 1 := by nlinarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < k := by nlinarith [hs.1, ht.2]
  have h1' : k < 1 := by exact_mod_cast h1
  have h2' : -1 < k := by exact_mod_cast h2
  obtain rfl : k = 0 := by omega
  simpa [sub_eq_zero] using hk

/-- The coordinates of a component at a continuously moving parameter are continuous. -/
theorem continuous_apply_comp {X : Type*} [TopologicalSpace X] (i : Fin n) (c : Fin 3)
    {f : X → ℝ} (hf : Continuous f) : Continuous fun x => L i (f x) c :=
  (L.contDiff_apply i c).continuous.comp hf

/-- The velocity of a component at a continuously moving parameter is continuous. -/
theorem continuous_deriv_apply_comp {X : Type*} [TopologicalSpace X] (i : Fin n) (c : Fin 3)
    {f : X → ℝ} (hf : Continuous f) : Continuous fun x => deriv (L i) (f x) c :=
  (L.contDiff_deriv_apply i c).continuous.comp hf

/-- Being a front pair is a closed condition on the translation and the parameters. -/
theorem eventually_not_isFrontPair {δ : ℝ} {i j : Fin n} {p : ℝ × ℝ}
    (h : ¬ L.IsFrontPair δ i j p) :
    ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (δ, p), ¬ L.IsFrontPair x.1 i j x.2 :=
  ((isClosed_eq (L.continuous_apply_comp i 0 continuous_snd.fst)
      (L.continuous_apply_comp j 0 continuous_snd.snd)).inter
    (isClosed_eq (L.continuous_apply_comp i 2 continuous_snd.fst)
      ((L.continuous_apply_comp j 2 continuous_snd.snd).add continuous_fst))
    ).isOpen_compl.mem_nhds h

variable {L}

/-- Near a parameter at which a coordinate moves, that coordinate is injective. -/
theorem exists_nhds_injOn_apply {i : Fin n} {τ : ℝ} {c : Fin 3} (h : deriv (L i) τ c ≠ 0) :
    ∃ V ∈ 𝓝 τ, InjOn (fun u => L i u c) V :=
  Diagram.exists_nhds_injOn_of_deriv_ne_zero
    ((L.contDiff_apply i c).contDiffAt.hasStrictDerivAt' (L.hasDerivAt_apply i c τ) (by simp)) h

/-- **The neighbourhood of a cusp.**  Two points near a cusp over the same point of `x` have
different `y` and `z`, move oppositely in `x`, and with `δ x'' < 0` exactly one such pair with
smaller `y` first lifts the second by `δ`. -/
theorem exists_cusp_window (hleg : L.IsLegendrian) {i : Fin n} {τ : ℝ}
    (h0 : deriv (L i) τ 0 = 0) (h2 : deriv (fun u => deriv (L i) u 0) τ ≠ 0)
    {P : Set (ℝ × ℝ)} (hP : P ∈ 𝓝 (τ, τ)) :
    ∃ W ⊆ P, W ∈ 𝓝 (τ, τ) ∧
      (∀ q ∈ W, L i q.1 0 = L i q.2 0 → q.1 ≠ q.2 →
        L i q.1 1 ≠ L i q.2 1 ∧ L i q.1 2 ≠ L i q.2 2 ∧
          deriv (L i) q.1 0 * deriv (L i) q.2 0 < 0 ∧
          (L i q.1 1 < L i q.2 1 →
            (L i q.1 2 - L i q.2 2) * deriv (fun u => deriv (L i) u 0) τ < 0)) ∧
      ∀ᶠ δ in 𝓝 (0 : ℝ), δ * deriv (fun u => deriv (L i) u 0) τ < 0 →
        ∃! q, q ∈ W ∧ L.IsFrontPair δ i i q ∧ L i q.1 1 < L i q.2 1 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -deriv (fun u => deriv (L i) u 0) τ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact neg_ne_zero.2 h2
  have hy0 : deriv (L i) τ 1 ≠ 0 := deriv_apply_one_ne_zero hleg h0
  have hA : ∀ᶠ u in 𝓝 τ, c * deriv (fun u => deriv (L i) u 0) u < 0 :=
    (continuousAt_const.mul (L.continuous_deriv_deriv_apply i 0).continuousAt).eventually_lt
      continuousAt_const (by
        show c * _ < (0 : ℝ)
        rw [hc, neg_mul]
        exact neg_neg_of_pos (mul_self_pos.2 h2))
  have hB : ∀ᶠ u in 𝓝 τ, 0 < deriv (L i) τ 1 * deriv (L i) u 1 :=
    continuousAt_const.eventually_lt
      (continuousAt_const.mul (L.contDiff_deriv_apply i 1).continuous.continuousAt)
      (mul_self_pos.2 hy0)
  obtain ⟨r₁, hr₁, hgood⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and hB)
  obtain ⟨r₂, hr₂, hsub⟩ := Metric.mem_nhds_iff.1 hP
  obtain ⟨r, hr, hrr₁, hrr₂⟩ : ∃ r > (0 : ℝ), r < r₁ ∧ r < r₂ :=
    ⟨min r₁ r₂ / 2, by positivity, by linarith [min_le_left r₁ r₂],
      by linarith [min_le_right r₁ r₂]⟩
  have hI : ∀ u ∈ Icc (τ - r) (τ + r), dist u τ < r₁ ∧ dist u τ < r₂ := fun u hu => by
    have : dist u τ ≤ r := by rw [Real.dist_eq, abs_le]; constructor <;> linarith [hu.1, hu.2]
    exact ⟨this.trans_lt hrr₁, this.trans_lt hrr₂⟩
  have hanti : StrictAntiOn (fun u => c * deriv (L i) u 0) (Icc (τ - r) (τ + r)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (continuous_const.mul (L.contDiff_deriv_apply i 0).continuous).continuousOn
      (fun u _ => ((L.hasDerivAt_deriv_apply i 0 u).const_mul c).hasDerivWithinAt) fun u hu => ?_
    exact (hgood u (Metric.mem_ball.2 (hI u (interior_subset hu)).1)).1
  have hy : StrictMonoOn (fun u => L i u 1) (Icc (τ - r) (τ + r)) ∨
      StrictAntiOn (fun u => L i u 1) (Icc (τ - r) (τ + r)) := by
    have hB' := fun u (hu : u ∈ interior (Icc (τ - r) (τ + r))) =>
      (hgood u (Metric.mem_ball.2 (hI u (interior_subset hu)).1)).2
    rcases lt_or_gt_of_ne hy0 with h | h
    · exact Or.inr (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
        (L.contDiff_apply i 1).continuous.continuousOn
        (fun u _ => (L.hasDerivAt_apply i 1 u).hasDerivWithinAt) fun u hu => by
          nlinarith [hB' u hu])
    · exact Or.inl (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
        (L.contDiff_apply i 1).continuous.continuousOn
        (fun u _ => (L.hasDerivAt_apply i 1 u).hasDerivWithinAt) fun u hu => by
          nlinarith [hB' u hu])
  obtain ⟨h1, δ₀, hδ₀, hex⟩ := exists_pos_cusp_translate
    (x := fun u => c * L i u 0) (x' := fun u => c * deriv (L i) u 0)
    (y := fun u => L i u 1) (z := fun u => c * L i u 2)
    (fun u => (L.hasDerivAt_apply i 0 u).const_mul c)
    (fun u => by
      have := (L.hasDerivAt_apply i 2 u).const_mul c
      rw [hleg i u] at this
      exact this.congr_deriv (by ring)) hr (by simp [h0]) hanti hy
  refine ⟨Icc (τ - r) (τ + r) ×ˢ Icc (τ - r) (τ + r), fun q hq => hsub ?_,
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
      (Icc_mem_nhds (by linarith) (by linarith)), fun q hq hx hne => ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (hI _ hq.1).2 (hI _ hq.2).2
  · obtain ⟨a1, a2, a3, a4⟩ := h1 q.1 hq.1 q.2 hq.2 (by simp [hx]) hne
    refine ⟨a1, fun e => a2 (by simp [e]), ?_, fun h => ?_⟩
    · nlinarith [mul_self_pos.2 hc0]
    · have := a4 h
      have e : deriv (fun u => deriv (L i) u 0) τ = -c := by rw [hc, neg_neg]
      rw [e]
      nlinarith
  · have hlim : ∀ᶠ δ in 𝓝 (0 : ℝ), c * δ < δ₀ :=
      ((continuous_const_mul c).tendsto' 0 0 (by simp)).eventually_lt_const hδ₀
    filter_upwards [hlim] with δ hδ hneg
    have hpos : 0 < c * δ := by rw [hc]; linarith
    have hiff : ∀ q : ℝ × ℝ, L.IsFrontPair δ i i q ↔
        c * L i q.1 0 = c * L i q.2 0 ∧ c * L i q.1 2 = c * L i q.2 2 + c * δ := fun q => by
      simp [IsFrontPair, ← mul_add, hc0]
    simpa only [hiff] using hex (c * δ) ⟨hpos, hδ⟩

/-- Near a pair of equal parameters off the cusps no front pair has a non-zero translation. -/
theorem eventually_not_isFrontPair_diag {i : Fin n} {τ : ℝ} (h0 : deriv (L i) τ 0 ≠ 0) :
    ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (0, τ, τ), L.IsFrontPair x.1 i i x.2 → x.2.1 = x.2.2 ∧ x.1 = 0 := by
  obtain ⟨V, hV, hinj⟩ := exists_nhds_injOn_apply h0
  filter_upwards [prod_mem_nhds univ_mem (prod_mem_nhds hV hV)] with x hx h
  have e := hinj hx.2.1 hx.2.2 h.1
  exact ⟨e, by have := h.2; rw [e] at this; linarith⟩

/-- Front pairs may be moved by whole periods. -/
theorem isFrontPair_add_int_mul {δ : ℝ} {i j : Fin n} {s t : ℝ} (k l : ℤ) :
    L.IsFrontPair δ i j (s + k * (2 * Real.pi), t + l * (2 * Real.pi)) ↔
      L.IsFrontPair δ i j (s, t) := by
  simp [IsFrontPair, L.apply_add_int_mul]

/-- Near any two parameters, a front pair with a small non-zero translation has both branches off
the cusps and at different heights. -/
theorem eventually_regular_pair (hleg : L.IsLegendrian) (hgen : L.HasGenericFront) (i j : Fin n)
    (p : ℝ × ℝ) :
    ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (0, p), x.1 ≠ 0 → L.IsFrontPair x.1 i j x.2 →
      deriv (L i) x.2.1 0 ≠ 0 ∧ deriv (L j) x.2.2 0 ≠ 0 ∧ L i x.2.1 1 ≠ L j x.2.2 1 := by
  by_cases hp : L.IsFrontPair 0 i j p
  swap
  · filter_upwards [L.eventually_not_isFrontPair hp] with x hx _ h
    exact absurd h hx
  obtain ⟨hx, hz⟩ := hp
  rw [add_zero] at hz
  by_cases hsp : SameParam i j p.1 p.2
  · obtain ⟨rfl, k, hk⟩ := hsp
    -- move the second parameter next to the first
    have hmove : Tendsto (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1, x.2.2 + k * (2 * Real.pi)))
        (𝓝 (0, p)) (𝓝 (0, p.1, p.1)) :=
      (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ =>
        (x.1, x.2.1, x.2.2 + k * (2 * Real.pi))).tendsto' _ _
        (by simp only [Prod.mk.injEq, true_and]; linarith)
    by_cases h0 : deriv (L i) p.1 0 = 0
    · obtain ⟨W, -, hW, hW', -⟩ := exists_cusp_window hleg h0 (hgen.2.1 i _ h0) univ_mem
      filter_upwards [hmove (prod_mem_nhds univ_mem hW)] with x hx hδ h
      obtain ⟨h1, h2⟩ := h
      have e : L i (x.2.2 + k * (2 * Real.pi)) = L i x.2.2 := L.apply_add_int_mul i _ k
      have hne : x.2.1 ≠ x.2.2 + k * (2 * Real.pi) := fun e' => by
        rw [e', e] at h2
        exact hδ (by linarith)
      obtain ⟨a1, -, a3, -⟩ := hW' _ hx.2 (by simp only [e]; exact h1) hne
      rw [e] at a1
      rw [L.deriv_add_int_mul] at a3
      exact ⟨left_ne_zero_of_mul a3.ne, right_ne_zero_of_mul a3.ne, a1⟩
    · filter_upwards [hmove.eventually (eventually_not_isFrontPair_diag h0)] with x hx hδ h
      refine absurd (hx ?_).2 hδ
      simpa [IsFrontPair, L.apply_add_int_mul] using h
  · have ha := hgen.2.2.1 i j p.1 p.2 hx hz hsp
    have hb := hgen.2.2.1 j i p.2 p.1 hx.symm hz.symm fun h => hsp h.symm
    have hy := apply_one_ne_of_frontDouble hx hz hsp
    have hc : Continuous fun x : ℝ × ℝ × ℝ => deriv (L i) x.2.1 0 * deriv (L j) x.2.2 0 *
        (L i x.2.1 1 - L j x.2.2 1) :=
      ((L.continuous_deriv_apply_comp i 0 continuous_snd.fst).mul
        (L.continuous_deriv_apply_comp j 0 continuous_snd.snd)).mul
        ((L.continuous_apply_comp i 1 continuous_snd.fst).sub
          (L.continuous_apply_comp j 1 continuous_snd.snd))
    filter_upwards [hc.continuousAt.eventually_ne (y := (0 : ℝ))
      (mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.2 hy))] with x hx _ _
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hx), right_ne_zero_of_mul
      (left_ne_zero_of_mul hx), sub_ne_zero.1 (right_ne_zero_of_mul hx)⟩

/-- For small non-zero translations all front pairs are transversal. -/
theorem eventually_forall_regular_pair (hleg : L.IsLegendrian) (hgen : L.HasGenericFront) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), δ ≠ 0 → ∀ i j (q : ℝ × ℝ), L.IsFrontPair δ i j q →
      deriv (L i) q.1 0 ≠ 0 ∧ deriv (L j) q.2 0 ≠ 0 ∧ L i q.1 1 ≠ L j q.2 1 := by
  have h : ∀ i j, ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi),
      δ ≠ 0 → L.IsFrontPair δ i j q →
      deriv (L i) q.1 0 ≠ 0 ∧ deriv (L j) q.2 0 ≠ 0 ∧ L i q.1 1 ≠ L j q.2 1 := fun i j =>
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ =>
      eventually_regular_pair hleg hgen i j p
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (h i)] with δ hδ hδ0 i j q hq
  obtain ⟨s, hs, k, hk⟩ := exists_mem_Ico_add_int_mul q.1
  obtain ⟨t, ht, l, hl⟩ := exists_mem_Ico_add_int_mul q.2
  rw [show q = (s + k * (2 * Real.pi), t + l * (2 * Real.pi)) from Prod.ext hk hl] at hq ⊢
  simpa [L.apply_add_int_mul, L.deriv_add_int_mul] using
    hδ i j (s, t) ⟨Ico_subset_Icc_self hs, Ico_subset_Icc_self ht⟩ hδ0
      ((isFrontPair_add_int_mul k l).1 hq)

/-- The neighbourhood of a double point of the front. -/
theorem exists_crossing_window (hleg : L.IsLegendrian) {i j : Fin n} {s t : ℝ}
    (hx : L i s 0 = L j t 0)
    (hz : L i s 2 = L j t 2) (ha : deriv (L i) s 0 ≠ 0) (hb : deriv (L j) t 0 ≠ 0)
    (hy : L i s 1 ≠ L j t 1) {P : Set (ℝ × ℝ)} (hP : P ∈ 𝓝 (s, t)) :
    ∃ W ⊆ P, W ∈ 𝓝 (s, t) ∧
      ∀ᶠ δ in 𝓝 (0 : ℝ), ∃! q, q ∈ W ∧ L.IsFrontPair δ i j q := by
  have hd := fun k u c => (L.contDiff_apply k c).contDiffAt.hasStrictDerivAt'
    (L.hasDerivAt_apply k c u) (by simp)
  refine exists_nhds_existsUnique_crossing (hd i s 0) (hd i s 2) (hd j t 0) (hd j t 2) ?_ hx hz hP
  rw [hleg i s, hleg j t, show deriv (L i) s 0 * (L j t 1 * deriv (L j) t 0) -
    L i s 1 * deriv (L i) s 0 * deriv (L j) t 0 =
    deriv (L i) s 0 * deriv (L j) t 0 * (L j t 1 - L i s 1) by ring]
  exact mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.2 hy.symm)

/-- A generic front has finitely many crossings. -/
theorem finite_frontCrossings (hleg : L.IsLegendrian) (hgen : L.HasGenericFront) :
    (frontCrossings L).Finite := by
  have h : ∀ i j, {q : ℝ × ℝ | ((i, q.1), (j, q.2)) ∈ frontCrossings L}.Finite := by
    intro i j
    refine finite_of_subset_compact_of_subsingleton (isCompact_Icc.prod isCompact_Icc)
      (fun q hq => ⟨Ico_subset_Icc_self hq.1, Ico_subset_Icc_self hq.2.1⟩) fun p _ => ?_
    by_cases hp : L i p.1 0 = L j p.2 0 ∧ L i p.1 2 = L j p.2 2
    swap
    · have hp' : ¬ L.IsFrontPair 0 i j p := by simpa [IsFrontPair] using hp
      refine ⟨_, (L.eventually_not_isFrontPair hp').curry_nhds.self_of_nhds,
        fun q hq => absurd ?_ hq.2⟩
      exact ⟨hq.1.2.2.1, by simpa using hq.1.2.2.2.1⟩
    obtain ⟨hx, hz⟩ := hp
    by_cases hsp : SameParam i j p.1 p.2
    · obtain ⟨rfl, k, hk⟩ := hsp
      have hmove : Tendsto (fun q : ℝ × ℝ => (q.1, q.2 + k * (2 * Real.pi))) (𝓝 p)
          (𝓝 (p.1, p.1)) :=
        (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, q.2 + k * (2 * Real.pi))).tendsto' _ _
          (by simp only [Prod.mk.injEq, true_and]; linarith)
      have hout : ∀ q : ℝ × ℝ, ((i, q.1), (i, q.2)) ∈ frontCrossings L →
          q.1 ≠ q.2 + k * (2 * Real.pi) := fun q hq e => by
        have := hq.2.2.2.2
        simp only [e, L.apply_add_int_mul] at this
        exact lt_irrefl _ this
      by_cases h0 : deriv (L i) p.1 0 = 0
      · obtain ⟨W, -, hW, hW', -⟩ := exists_cusp_window hleg h0 (hgen.2.1 i _ h0) univ_mem
        refine ⟨_, hmove hW, fun q hq => absurd ?_ (hW' _ hq.2
          (by simp only [L.apply_add_int_mul]; exact hq.1.2.2.1) (hout q hq.1)).2.1⟩
        simp only [L.apply_add_int_mul]
        exact hq.1.2.2.2.1
      · obtain ⟨V, hV, hinj⟩ := exists_nhds_injOn_apply h0
        refine ⟨_, hmove (prod_mem_nhds hV hV), fun q hq => absurd ?_ (hout q hq.1)⟩
        exact hinj hq.2.1 hq.2.2 (by simp only [L.apply_add_int_mul]; exact hq.1.2.2.1)
    · have ha := hgen.2.2.1 i j p.1 p.2 hx hz hsp
      have hb := hgen.2.2.1 j i p.2 p.1 hx.symm hz.symm fun h => hsp h.symm
      have hy := apply_one_ne_of_frontDouble hx hz hsp
      obtain ⟨W, -, hW, huniq⟩ := exists_crossing_window hleg hx hz ha hb hy univ_mem
      exact ⟨W, hW, fun q hq r hr => huniq.self_of_nhds.unique
        ⟨hq.2, hq.1.2.2.1, by simpa using hq.1.2.2.2.1⟩
        ⟨hr.2, hr.1.2.2.1, by simpa using hr.1.2.2.2.1⟩⟩
  refine (finite_iUnion fun i => finite_iUnion fun j => (h i j).image
    fun q : ℝ × ℝ => ((i, q.1), (j, q.2))).subset fun a ha => ?_
  exact mem_iUnion.2 ⟨a.1.1, mem_iUnion.2 ⟨a.2.1, (a.1.2, a.2.2), ha, rfl⟩⟩

/-- The cusps of a generic front in one period are finitely many. -/
theorem finite_frontCusps (hgen : L.HasGenericFront) :
    {p : Fin n × ℝ | p.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (L p.1) p.2 0 = 0}.Finite := by
  refine (finite_iUnion fun i => (Diagram.finite_zeros_Icc (L.hasDerivAt_deriv_apply i 0)
    (hgen.2.1 i) 0 (2 * Real.pi)).image fun t => (i, t)).subset fun p hp => ?_
  exact mem_iUnion.2 ⟨p.1, p.2, ⟨Ico_subset_Icc_self hp.1, hp.2⟩, rfl⟩

/-! ### Counting the pairs -/

/-- For a small non-zero translation the signs of the pairs add up to those of their sources. -/
theorem eventually_finsum_frontPairs (hleg : L.IsLegendrian) (hgen : L.HasGenericFront) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), δ ≠ 0 →
      ∑ᶠ a ∈ frontPairs L δ, L.frontSign a = ∑ᶠ a ∈ L.frontSources δ, L.frontSign a := by
  classical
  obtain ⟨A, hAdef⟩ : ∃ A : Set ((Fin n × ℝ) × (Fin n × ℝ)), A = frontCrossings L ∪
      {a | a.1 = a.2 ∧ a.1.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (L a.1.1) a.1.2 0 = 0} := ⟨_, rfl⟩
  have hA : A.Finite := by
    rw [hAdef]
    refine (finite_frontCrossings hleg hgen).union
      (((finite_frontCusps hgen).image fun p => (p, p)).subset ?_)
    rintro ⟨p, p'⟩ ⟨(rfl : p = p'), h⟩
    exact ⟨p, h, rfl⟩
  have hsub : ∀ δ, L.frontSources δ ⊆ A := fun δ a ha => by
    rw [hAdef]
    exact ha.imp_right fun h => ⟨h.1, h.2.1⟩
  -- separate the sources on the circles
  obtain ⟨e, he⟩ : ∃ e : (Fin n × ℝ) × (Fin n × ℝ) → (Fin n × Fin n) × Real.Angle × Real.Angle,
      ∀ a, e a = ((a.1.1, a.2.1), (a.1.2 : Real.Angle), (a.2.2 : Real.Angle)) := ⟨_, fun _ => rfl⟩
  have hbox : ∀ a ∈ A, a.1.2 ∈ Ico 0 (2 * Real.pi) ∧ a.2.2 ∈ Ico 0 (2 * Real.pi) := fun a ha => by
    rw [hAdef] at ha
    rcases ha with h | ⟨h, h', -⟩
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h', h ▸ h'⟩
  have heinj : InjOn e A := by
    intro a ha b hb h
    simp only [he, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact Prod.ext (Prod.ext h1 (eq_of_coe_angle_eq (hbox a ha).1 (hbox b hb).1 h3))
      (Prod.ext h2 (eq_of_coe_angle_eq (hbox a ha).2 (hbox b hb).2 h4))
  obtain ⟨U, hU, hUdisj⟩ := (hA.image e).t2_separation
  have hwin : ∀ a ∈ A, ∃ W : Set (ℝ × ℝ), W ∈ 𝓝 (a.1.2, a.2.2) ∧
      (∀ q ∈ W, e ((a.1.1, q.1), (a.2.1, q.2)) ∈ U (e a)) ∧
      ∀ᶠ δ in 𝓝 (0 : ℝ), δ ≠ 0 →
        (∀ q ∈ W, L.IsFrontPair δ a.1.1 a.2.1 q → L a.1.1 q.1 1 < L a.2.1 q.2 1 →
          a ∈ L.frontSources δ ∧ L.frontSign ((a.1.1, q.1), (a.2.1, q.2)) = L.frontSign a) ∧
        (a ∈ L.frontSources δ →
          ∃! q, q ∈ W ∧ L.IsFrontPair δ a.1.1 a.2.1 q ∧ L a.1.1 q.1 1 < L a.2.1 q.2 1) := by
    intro a ha
    have hP : {q : ℝ × ℝ | e ((a.1.1, q.1), (a.2.1, q.2)) ∈ U (e a)} ∈ 𝓝 (a.1.2, a.2.2) := by
      refine ContinuousAt.preimage_mem_nhds ?_ ((hU (e a)).2.mem_nhds (hU (e a)).1)
      simp only [he]
      exact (continuous_const.prodMk ((Real.Angle.continuous_coe.comp continuous_fst).prodMk
        (Real.Angle.continuous_coe.comp continuous_snd))).continuousAt
    rw [hAdef] at ha
    rcases ha with ha | ha
    · obtain ⟨⟨i, s⟩, j, t⟩ := a
      obtain ⟨hs, ht, hx, hz, hy⟩ := ha
      simp only at hs ht hx hz hy hP ⊢
      have hsp : ¬ SameParam i j s t := by
        rintro ⟨rfl, k, hk⟩
        rw [show s = t + k * (2 * Real.pi) by linarith, L.apply_add_int_mul] at hy
        exact lt_irrefl _ hy
      have hda := hgen.2.2.1 i j s t hx hz hsp
      have hdb := hgen.2.2.1 j i t s hx.symm hz.symm fun h => hsp h.symm
      have hsame : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), L i q.1 1 < L j q.2 1 ∧
          0 < deriv (L i) s 0 * deriv (L j) t 0 * (deriv (L i) q.1 0 * deriv (L j) q.2 0) :=
        ((L.continuous_apply_comp i 1 continuous_fst).continuousAt.eventually_lt
          (L.continuous_apply_comp j 1 continuous_snd).continuousAt hy).and
          (continuousAt_const.eventually_lt (continuousAt_const.mul
            ((L.continuous_deriv_apply_comp i 0 continuous_fst).mul
              (L.continuous_deriv_apply_comp j 0 continuous_snd)).continuousAt)
            (mul_self_pos.2 (mul_ne_zero hda hdb)))
      obtain ⟨W, hWP, hW, hex⟩ := exists_crossing_window hleg hx hz hda hdb hy.ne
        (inter_mem hP hsame)
      refine ⟨W, hW, fun q hq => (hWP hq).1, ?_⟩
      filter_upwards [hex] with δ hδ _
      refine ⟨fun q hq _ _ => ⟨Or.inl ⟨hs, ht, hx, hz, hy⟩, ?_⟩, fun _ => ?_⟩
      · have h := (hWP hq).2.2
        exact if_congr ⟨fun h' => pos_of_mul_pos_left h h'.le,
          fun h' => pos_of_mul_pos_right h h'.le⟩ rfl rfl
      · obtain ⟨q, ⟨hqW, hq⟩, hu⟩ := hδ
        exact ⟨q, ⟨hqW, hq, (hWP hqW).2.1⟩, fun q' hq' => hu q' ⟨hq'.1, hq'.2.1⟩⟩
    · obtain ⟨⟨i, τ⟩, ⟨j, τ'⟩⟩ := a
      obtain ⟨hd, hτ, h0⟩ := ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hd
      simp only at hτ h0 hP ⊢
      obtain ⟨W, hWP, hW, hW', hex⟩ := exists_cusp_window hleg h0 (hgen.2.1 i τ h0) hP
      refine ⟨W, hW, fun q hq => hWP hq, ?_⟩
      filter_upwards [hex] with δ hδ hδ0
      refine ⟨fun q hq hp hlt => ?_, fun h => hδ ?_⟩
      · have hne : q.1 ≠ q.2 := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
        obtain ⟨-, -, hopp, hdir⟩ := hW' q hq hp.1 hne
        refine ⟨Or.inr ⟨rfl, ⟨hτ, h0⟩, ?_⟩, ?_⟩
        · have h3 := hdir hlt
          rwa [hp.2, add_sub_cancel_left] at h3
        · simp [frontSign, h0, hopp.not_gt]
      · rcases h with h | ⟨-, -, h⟩
        · exact absurd h.2.2.2.2 (lt_irrefl _)
        · exact h
  choose! W hW hWU hWex using hwin
  -- every pair is next to a source
  have hcover : ∀ i j, ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi),
      δ ≠ 0 → L.IsFrontPair δ i j q → L i q.1 1 < L j q.2 1 → ∃ a ∈ A, a.1.1 = i ∧ a.2.1 = j ∧
        ∃ k l : ℤ, (q.1 + k * (2 * Real.pi), q.2 + l * (2 * Real.pi)) ∈ W a := by
    intro i j
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ => ?_
    by_cases hp : L.IsFrontPair 0 i j p ∧ L i p.1 1 ≤ L j p.2 1
    swap
    · rcases not_and_or.1 hp with hp | hp
      · filter_upwards [L.eventually_not_isFrontPair hp] with x hx _ h _
        exact absurd h hx
      · filter_upwards [(L.continuous_apply_comp j 1 (continuous_snd.snd :
            Continuous fun x : ℝ × ℝ × ℝ => x.2.2)).continuousAt.eventually_lt
          (x₀ := ((0 : ℝ), p)) (L.continuous_apply_comp i 1 continuous_snd.fst).continuousAt
          (not_le.1 hp)] with x hx _ _ h
        exact absurd h hx.asymm
    obtain ⟨⟨hx, hz⟩, hy⟩ := hp
    rw [add_zero] at hz
    obtain ⟨s, hs, k, hk⟩ := exists_mem_Ico_add_int_mul p.1
    obtain ⟨t, ht, l, hl⟩ := exists_mem_Ico_add_int_mul p.2
    have hnear : ∀ a ∈ A, a = ((i, s), (j, t)) → ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (0, p),
        x.1 ≠ 0 → L.IsFrontPair x.1 i j x.2 → L i x.2.1 1 < L j x.2.2 1 → ∃ a ∈ A,
          a.1.1 = i ∧ a.2.1 = j ∧
          ∃ k l : ℤ, (x.2.1 + k * (2 * Real.pi), x.2.2 + l * (2 * Real.pi)) ∈ W a := by
      rintro a ha rfl
      have hm : Tendsto (fun x : ℝ × ℝ × ℝ => (x.2.1 + (-k : ℤ) * (2 * Real.pi),
          x.2.2 + (-l : ℤ) * (2 * Real.pi))) (𝓝 (0, p)) (𝓝 (s, t)) :=
        (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ => (x.2.1 + (-k : ℤ) * (2 * Real.pi),
          x.2.2 + (-l : ℤ) * (2 * Real.pi))).tendsto' _ _
          (by push_cast; simp only [Prod.mk.injEq]; constructor <;> linarith)
      filter_upwards [hm (hW _ ha)] with x hx _ _ _
      exact ⟨_, ha, rfl, rfl, -k, -l, hx⟩
    have hx' : L i s 0 = L j t 0 ∧ L i s 2 = L j t 2 ∧ L i s 1 ≤ L j t 1 := by
      rw [hk, hl, L.apply_add_int_mul, L.apply_add_int_mul] at hx hz hy
      exact ⟨hx, hz, hy⟩
    by_cases hsp : SameParam i j s t
    · obtain ⟨rfl, m, hm⟩ := hsp
      have hst : s = t := eq_of_coe_angle_eq hs ht
        (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, by linarith⟩)
      subst hst
      by_cases h0 : deriv (L i) s 0 = 0
      · exact hnear _ (hAdef ▸ Or.inr ⟨rfl, hs, h0⟩) rfl
      · have hm : Tendsto (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1 + (-k : ℤ) * (2 * Real.pi),
            x.2.2 + (-l : ℤ) * (2 * Real.pi))) (𝓝 (0, p)) (𝓝 (0, s, s)) :=
          (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ => (x.1, x.2.1 + (-k : ℤ) * (2 * Real.pi),
            x.2.2 + (-l : ℤ) * (2 * Real.pi))).tendsto' _ _
            (by push_cast; simp only [Prod.mk.injEq, true_and]; constructor <;> linarith)
        filter_upwards [hm.eventually (eventually_not_isFrontPair_diag h0)] with x hx hδ h _
        exact absurd (hx ((isFrontPair_add_int_mul _ _).2 h)).2 hδ
    · exact hnear _ (hAdef ▸ Or.inl ⟨hs, ht, hx'.1, hx'.2.1, hx'.2.2.lt_of_ne
        (apply_one_ne_of_frontDouble hx'.1 hx'.2.1 hsp)⟩) rfl
  filter_upwards [(hA.eventually_all).2 hWex,
    eventually_all.2 fun i => eventually_all.2 (hcover i)] with δ hδW hδC hδ
  choose! g hg hguniq using fun a (ha : a ∈ A) (h : a ∈ L.frontSources δ) =>
    (hδW a ha hδ).2 h
  obtain ⟨F, hF⟩ : ∃ F : (Fin n × ℝ) × (Fin n × ℝ) → (Fin n × ℝ) × (Fin n × ℝ), ∀ a, F a =
      ((a.1.1, toIcoMod Real.two_pi_pos 0 (g a).1), (a.2.1, toIcoMod Real.two_pi_pos 0 (g a).2)) :=
    ⟨_, fun _ => rfl⟩
  have hmod : ∀ u : ℝ, ∃ k : ℤ, toIcoMod Real.two_pi_pos 0 u = u + k * (2 * Real.pi) := fun u =>
    ⟨-toIcoDiv Real.two_pi_pos 0 u, by rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩
  symm
  refine finsum_mem_eq_of_bijOn F ⟨?_, ?_, ?_⟩ ?_
  · intro a ha
    obtain ⟨-, hp, hlt⟩ := hg a (hsub δ ha) ha
    obtain ⟨k, hk⟩ := hmod (g a).1
    obtain ⟨l, hl⟩ := hmod (g a).2
    rw [hF]
    refine ⟨by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (g a).1,
      by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (g a).2, ?_, ?_⟩ <;> simp only [hk, hl]
    · exact (isFrontPair_add_int_mul k l).2 hp
    · rwa [L.apply_add_int_mul, L.apply_add_int_mul]
  · intro a ha b hb h
    have key : e ((a.1.1, (g a).1), (a.2.1, (g a).2)) =
        e ((b.1.1, (g b).1), (b.2.1, (g b).2)) := by
      have hcast : ∀ u : ℝ, ((toIcoMod Real.two_pi_pos 0 u : ℝ) : Real.Angle) = u := fun u => by
        simp
      have h' := congrArg e h
      simpa only [hF, he, hcast] using h'
    by_contra hne
    refine disjoint_left.1 (hUdisj (mem_image_of_mem e (hsub δ ha)) (mem_image_of_mem e (hsub δ hb))
      fun h' => hne (heinj (hsub δ ha) (hsub δ hb) h'))
      (hWU a (hsub δ ha) _ (hg a (hsub δ ha) ha).1) ?_
    rw [key]
    exact hWU b (hsub δ hb) _ (hg b (hsub δ hb) hb).1
  · rintro ⟨⟨i, s⟩, j, t⟩ ⟨hs, ht, hp, hlt⟩
    obtain ⟨a, haA, rfl, rfl, k, l, hq⟩ :=
      hδC i j (s, t) ⟨Ico_subset_Icc_self hs, Ico_subset_Icc_self ht⟩ hδ hp hlt
    have hp' := (isFrontPair_add_int_mul k l).2 hp
    have hlt' : L a.1.1 (s + k * (2 * Real.pi)) 1 < L a.2.1 (t + l * (2 * Real.pi)) 1 := by
      simpa [L.apply_add_int_mul] using hlt
    have haS := ((hδW a haA hδ).1 _ hq hp' hlt').1
    refine ⟨a, haS, ?_⟩
    have hga := hguniq a haA haS _ ⟨hq, hp', hlt'⟩
    have hred : ∀ (u : ℝ) (m : ℤ), u ∈ Ico 0 (2 * Real.pi) →
        toIcoMod Real.two_pi_pos 0 (u + m * (2 * Real.pi)) = u := fun u m hu => by
      rw [← zsmul_eq_mul, toIcoMod_add_zsmul]
      exact (toIcoMod_eq_self _).2 (by simpa using hu)
    simp [hF, ← hga, hred _ _ hs, hred _ _ ht]
  · intro a ha
    obtain ⟨hq, hp, hlt⟩ := hg a (hsub δ ha) ha
    obtain ⟨k, hk⟩ := hmod (g a).1
    obtain ⟨l, hl⟩ := hmod (g a).2
    rw [← ((hδW a (hsub δ ha) hδ).1 _ hq hp hlt).2, hF]
    simp [frontSign, hk, hl, L.deriv_add_int_mul]

/-- The signs of the sources add up to the writhe less one for each cusp with `δ x'' < 0`. -/
theorem finsum_frontSources (hleg : L.IsLegendrian) (hgen : L.HasGenericFront) (δ : ℝ) :
    ∑ᶠ a ∈ L.frontSources δ, L.frontSign a = frontWrithe L -
      ({p : Fin n × ℝ | (p.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (L p.1) p.2 0 = 0) ∧
        δ * deriv (fun u => deriv (L p.1) u 0) p.2 < 0}.ncard : ℤ) := by
  have hfin : {p : Fin n × ℝ | (p.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (L p.1) p.2 0 = 0) ∧
      δ * deriv (fun u => deriv (L p.1) u 0) p.2 < 0}.Finite :=
    (finite_frontCusps hgen).subset fun p hp => hp.1
  have hdiag : {a : (Fin n × ℝ) × (Fin n × ℝ) | a.1 = a.2 ∧
      (a.1.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (L a.1.1) a.1.2 0 = 0) ∧
      δ * deriv (fun u => deriv (L a.1.1) u 0) a.1.2 < 0} = (fun p => (p, p)) ''
      {p : Fin n × ℝ | (p.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (L p.1) p.2 0 = 0) ∧
        δ * deriv (fun u => deriv (L p.1) u 0) p.2 < 0} := by
    ext ⟨p, p'⟩
    simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq]
    exact ⟨fun h => ⟨p, h.2, rfl, h.1⟩, fun ⟨_, h, h1, h2⟩ => by subst h1; exact ⟨h2, h⟩⟩
  rw [frontSources, hdiag, finsum_mem_union ?_ (finite_frontCrossings hleg hgen) (hfin.image _),
    finsum_mem_image fun p _ p' _ h => (Prod.mk.inj h).1,
    finsum_mem_eq_finite_toFinset_sum _ hfin, ncard_eq_toFinset_card _ hfin]
  · rw [Finset.sum_congr rfl fun p hp => show L.frontSign (p, p) = -1 by
      simp [frontSign, ((Set.Finite.mem_toFinset _).1 hp).1.2], Finset.sum_const]
    simp [frontWrithe, frontSign, sub_eq_add_neg]
  · refine disjoint_left.2 ?_
    rintro a h ⟨p, -, rfl⟩
    exact lt_irrefl _ h.2.2.2.2

/-! ### The linking integrals -/

/-- For a small non-zero translation the linking sum is `4π` times the signs of the pairs. -/
theorem eventually_pushoffLinking_eq_finsum (hleg : L.IsLegendrian) (hgen : L.HasGenericFront) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), δ ≠ 0 →
      (∀ i j s t, L i s ≠ L j t + δ • vertical) ∧
      L.pushoffLinking δ = 4 * Real.pi * ((∑ᶠ a ∈ frontPairs L δ, L.frontSign a : ℤ) : ℝ) := by
  filter_upwards [eventually_forall_regular_pair hleg hgen] with δ hreg hδ
  have hne : ∀ i j s t, L i s ≠ L j t + δ • vertical := fun i j s t h => by
    have h' := fun c : Fin 3 => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v c) h
    refine (hreg hδ i j (s, t) ⟨?_, ?_⟩).2.2 ?_
    · simpa using h' 0
    · simpa using h' 2
    · simpa using h' 1
  refine ⟨hne, ?_⟩
  have hco : ∀ j t, frontCoords (L j t + δ • vertical) = (L j t 0, L j t 2 + δ, -L j t 1) :=
    fun j t => by simp [frontCoords_apply]
  have hco₀ : ∀ j t, frontCoords (L j t) = (L j t 0, L j t 2, -L j t 1) := fun j t => rfl
  have hC : ∀ j, ContDiff ℝ 2 fun t => L j t + δ • vertical := fun j =>
    ((L.contDiff j).of_le ENat.LEInfty.out).add contDiff_const
  have hterm : ∀ i j, {q : ℝ × ℝ | ((i, q.1), (j, q.2)) ∈ frontPairs L δ}.Finite ∧
      linkingIntegral (L i) (fun t => L j t + δ • vertical) = 4 * Real.pi *
        ((∑ᶠ q ∈ {q : ℝ × ℝ | ((i, q.1), (j, q.2)) ∈ frontPairs L δ},
          L.frontSign ((i, q.1), (j, q.2)) : ℤ) : ℝ) := by
    intro i j
    have hzero : ∀ q : ℝ × ℝ, planeDistSq (fun s => frontCoords (L i s))
        (fun t => frontCoords (L j t + δ • vertical)) q = 0 ↔ L.IsFrontPair δ i j q := fun q => by
      rw [planeDistSq_eq_zero_iff]
      simp [hco, hco₀, IsFrontPair]
    have hdet : ∀ q, crossDet (fun s => frontCoords (L i s))
        (fun t => frontCoords (L j t + δ • vertical)) q =
          deriv (L i) q.1 0 * deriv (L j) q.2 0 * (L j q.2 1 - L i q.1 1) := fun q => by
      rw [crossDet, deriv_frontCoords, show (fun s => frontCoords (L i s)) =
        fun s => frontCoords (L i s + (0 : ℝ) • vertical) by simp, deriv_frontCoords]
      simp only [hleg i q.1, hleg j q.2]
      ring
    obtain ⟨hfin, hval⟩ := gaussLinking_eq_finsum_over Real.two_pi_pos
      (c₁ := fun s => frontCoords (L i s)) (c₂ := fun t => frontCoords (L j t + δ • vertical))
      (frontCoords.contDiff.comp ((L.contDiff i).of_le ENat.LEInfty.out))
      (frontCoords.contDiff.comp (hC j))
      (fun s => by simp only [L.periodic i s]) (fun t => by simp only [L.periodic j t])
      (fun s t h => hne i j s t (PiLp.ext fun c => by
        simp only [hco, hco₀, Prod.mk.injEq, neg_inj] at h
        fin_cases c <;> simp [h.1, h.2.1, h.2.2]))
      (fun q hq => by
        obtain ⟨a, b, c⟩ := hreg hδ i j q ((hzero q).1 hq)
        rw [hdet]
        exact mul_ne_zero (mul_ne_zero a b) (sub_ne_zero.2 c.symm))
    have hset : {q : ℝ × ℝ | ((i, q.1), (j, q.2)) ∈ frontPairs L δ} =
        {q | q ∈ Ico 0 (2 * Real.pi) ×ˢ Ico 0 (2 * Real.pi) ∧
          planeDistSq (fun s => frontCoords (L i s))
            (fun t => frontCoords (L j t + δ • vertical)) q = 0 ∧
          0 < heightDiff (fun s => frontCoords (L i s))
            (fun t => frontCoords (L j t + δ • vertical)) q} := by
      ext q
      rw [mem_ofPred_eq, mem_ofPred_eq, hzero q]
      simp only [mem_prod, heightDiff, hco, hco₀, frontPairs, mem_ofPred_eq, neg_sub_neg, sub_pos,
        and_assoc]
    refine ⟨hset ▸ hfin.subset fun q hq => ⟨hq.1, hq.2.1⟩, ?_⟩
    rw [linkingIntegral_eq_frontCoords ((L.contDiff i).of_le ENat.LEInfty.out)
      ((hC j).of_le (by norm_num)), hval, hset]
    congr 2
    refine finsum_mem_congr rfl fun q hq => ?_
    obtain ⟨-, hz, hh⟩ := hq
    obtain ⟨a, b, -⟩ := hreg hδ i j q ((hzero q).1 hz)
    simp only [heightDiff, hco, hco₀] at hh
    rw [hdet, sign_mul, sign_pos (by linarith : 0 < L j q.2 1 - L i q.1 1), mul_one, frontSign]
    rcases lt_or_gt_of_ne (mul_ne_zero a b) with h | h
    · simp [sign_neg h, h.not_gt]
    · simp [sign_pos h, h]
  have hset : frontPairs L δ = ⋃ k : Fin n × Fin n, (fun q : ℝ × ℝ => ((k.1, q.1), (k.2, q.2))) ''
      {q : ℝ × ℝ | ((k.1, q.1), (k.2, q.2)) ∈ frontPairs L δ} := by
    ext a
    simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    exact ⟨fun h => ⟨(a.1.1, a.2.1), (a.1.2, a.2.2), h, rfl⟩,
      fun ⟨k, q, h, e⟩ => e ▸ h⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin n × Fin n =>
      (fun q : ℝ × ℝ => ((k.1, q.1), (k.2, q.2))) ''
        {q : ℝ × ℝ | ((k.1, q.1), (k.2, q.2)) ∈ frontPairs L δ}) := by
    intro k k' hkk'
    refine disjoint_left.2 ?_
    rintro _ ⟨q, -, rfl⟩ ⟨q', -, e⟩
    simp only [Prod.mk.injEq] at e
    exact hkk' (Prod.ext e.1.1.symm e.2.1.symm)
  conv_rhs => rw [hset]
  rw [finsum_mem_iUnion hdisj fun k => (hterm k.1 k.2).1.image _, finsum_eq_sum_of_fintype,
    Int.cast_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [finsum_mem_image fun q _ q' _ h => ?_, (hterm i j).2]
  simp only [Prod.mk.injEq, true_and] at h
  exact Prod.ext h.1 h.2

/-- **The number read off a generic front is the linking with a vertical push-off.** -/
theorem IsFrontNumber.eventually_pushoffLinking_eq {z : ℤ} (hz : L.IsFrontNumber z)
    (hleg : L.IsLegendrian) (hgen : L.HasGenericFront) :
    ∀ᶠ δ in 𝓝[≠] (0 : ℝ), L.pushoffLinking δ = 4 * Real.pi * (z : ℝ) := by
  have h := (eventually_pushoffLinking_eq_finsum hleg hgen).and
    (eventually_finsum_frontPairs hleg hgen)
  have hneg : Tendsto (fun δ : ℝ => -δ) (𝓝 0) (𝓝 0) := continuous_neg.tendsto' 0 0 neg_zero
  filter_upwards [nhdsWithin_le_nhds (h.and (hneg.eventually h)), self_mem_nhdsWithin]
    with δ ⟨⟨hT, hS⟩, hT', hS'⟩ (hδ : δ ≠ 0)
  obtain ⟨hne, hv⟩ := hT hδ
  obtain ⟨hne', hv'⟩ := hT' (neg_ne_zero.2 hδ)
  -- the translation by `-δ` gives the same sum
  have hC : ∀ i, ContDiff ℝ 1 (L i) := fun i => (L.contDiff i).of_le ENat.LEInfty.out
  have hsymm : L.pushoffLinking (-δ) = L.pushoffLinking δ := by
    rw [pushoffLinking, pushoffLinking, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [linkingIntegral_symm (hC j) ((hC i).add contDiff_const) (hne' j i)]
    unfold linkingIntegral
    rw [← GaussLinking.gaussLinking_add_const (2 * Real.pi) _ _ (coords3 (δ • vertical))]
    simp [add_assoc]
  rw [hS hδ, finsum_frontSources hleg hgen] at hv
  rw [hS' (neg_ne_zero.2 hδ), finsum_frontSources hleg hgen, hsymm, hv] at hv'
  have hsplit : frontCuspCount L =
      {p : Fin n × ℝ | (p.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (L p.1) p.2 0 = 0) ∧
        δ * deriv (fun u => deriv (L p.1) u 0) p.2 < 0}.ncard +
      {p : Fin n × ℝ | (p.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (L p.1) p.2 0 = 0) ∧
        -δ * deriv (fun u => deriv (L p.1) u 0) p.2 < 0}.ncard := by
    have hf := finite_frontCusps hgen
    rw [frontCuspCount, ← ncard_union_eq ?_ (hf.subset fun p hp => hp.1)
      (hf.subset fun p hp => hp.1)]
    · congr 1
      ext p
      simp only [mem_union, mem_ofPred_eq, neg_mul, neg_lt_zero]
      refine ⟨fun hp => ?_, fun hp => hp.elim And.left And.left⟩
      rcases lt_or_gt_of_ne (mul_ne_zero hδ (hgen.2.1 p.1 p.2 hp.2)) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · exact disjoint_left.2 fun p h h' => by linarith [h.2, h'.2]
  rw [hv]
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have heq := Int.cast_injective (mul_left_cancel₀ hpi hv')
  unfold IsFrontNumber at hz
  congr 2
  push_cast [hsplit] at hz
  omega

/-! ### Legendrian isotopy -/

/-- Along a Legendrian isotopy the linking sum of small translations is constant. -/
theorem LegendrianIsotopic.eventually_pushoffLinking_eq
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.LegendrianIsotopic L') :
    ∀ᶠ δ in 𝓝[≠] (0 : ℝ), L'.pushoffLinking δ = L.pushoffLinking δ := by
  obtain ⟨σ, F, hF, h0, h1, hFleg⟩ := h
  have hFd : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2 := fun i => by
    have h' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2 := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hF i
    exact contMDiff_iff_contDiff.1 h'
  have hev : ∀ i j, ∀ᶠ δ in 𝓝 (0 : ℝ),
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)),
        δ ≠ 0 → F x.1 i x.2.1 ≠ F x.1 j x.2.2 + δ • vertical := by
    intro i j
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      ).eventually_forall_of_forall_eventually fun p _ => ?_
    by_cases hp : F p.1 i p.2.1 = F p.1 j p.2.2
    swap
    · have hc : Continuous fun y : ℝ × ℝ × ℝ × ℝ =>
          F y.2.1 i y.2.2.1 - (F y.2.1 j y.2.2.2 + y.1 • vertical) :=
        (((hFd i).continuous).comp (continuous_snd.fst.prodMk continuous_snd.snd.fst)).sub
          ((((hFd j).continuous).comp (continuous_snd.fst.prodMk continuous_snd.snd.snd)).add
            (continuous_fst.smul continuous_const))
      filter_upwards [hc.continuousAt.eventually_ne (x := ((0 : ℝ), p)) (y := 0)
        (by simpa [sub_eq_zero] using hp)] with y hy _ e
      exact hy (sub_eq_zero.2 e)
    obtain ⟨rfl, k, hk⟩ := (F p.1).injective hp
    obtain ⟨u₀, s₀, t₀⟩ := p
    -- a horizontal coordinate moves
    obtain ⟨c, hc2, hc⟩ : ∃ c : Fin 3, c ≠ 2 ∧ deriv (F u₀ i) s₀ c ≠ 0 := by
      by_cases hd : deriv (F u₀ i) s₀ 0 = 0
      · exact ⟨1, by decide, deriv_apply_one_ne_zero (hFleg u₀) hd⟩
      · exact ⟨0, by decide, hd⟩
    have hd : HasStrictFDerivAt (fun q : ℝ × ℝ => (q.1, F q.1 i q.2 c))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (fderiv ℝ (fun q : ℝ × ℝ => F q.1 i q.2 c) (u₀, s₀))) (u₀, s₀) :=
      hasStrictFDerivAt_fst.prodMk
        (((EuclideanSpace.proj c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (hFd i)
          ).contDiffAt.hasStrictFDerivAt (by simp))
    have hval : fderiv ℝ (fun q : ℝ × ℝ => F q.1 i q.2 c) (u₀, s₀) (0, 1) =
        deriv (F u₀ i) s₀ c := by
      have h1' := (((EuclideanSpace.proj c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (hFd i)).differentiable (by simp) (u₀, s₀)).hasFDerivAt.comp_hasDerivAt s₀
        ((hasDerivAt_const s₀ u₀).prodMk (hasDerivAt_id s₀))
      exact h1'.unique ((F u₀).hasDerivAt_apply i c s₀)
    obtain ⟨V, hV, hinj⟩ := hd.exists_nhds_injOn (by
      refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨a, b⟩ hab
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        Prod.mk_eq_zero] at hab
      obtain ⟨rfl, hb⟩ := hab
      rw [show ((0 : ℝ), b) = b • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, hval, smul_eq_mul] at hb
      exact Prod.ext rfl ((mul_eq_zero.1 hb).resolve_right hc))
    have hk' : t₀ + k * (2 * Real.pi) = s₀ := by simp only at hk; linarith
    have hm1 : Tendsto (fun y : ℝ × ℝ × ℝ × ℝ => (y.2.1, y.2.2.1)) (𝓝 (0, u₀, s₀, t₀))
        (𝓝 (u₀, s₀)) :=
      (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ × ℝ => (y.2.1, y.2.2.1)).tendsto' _ _ rfl
    have hm2 : Tendsto (fun y : ℝ × ℝ × ℝ × ℝ => (y.2.1, y.2.2.2 + k * (2 * Real.pi)))
        (𝓝 (0, u₀, s₀, t₀)) (𝓝 (u₀, s₀)) :=
      (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ × ℝ =>
        (y.2.1, y.2.2.2 + k * (2 * Real.pi))).tendsto' _ _ (by simp [hk'])
    filter_upwards [hm1 hV, hm2 hV] with y hy1 hy2 hδ e
    have heq := hinj hy1 hy2 (by
      simp only [Prod.mk.injEq, true_and, (F y.2.1).apply_add_int_mul, e]
      fin_cases c <;> simp_all)
    simp only [Prod.mk.injEq, true_and] at heq
    rw [heq, (F y.2.1).apply_add_int_mul] at e
    simpa [hδ] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
  filter_upwards [nhdsWithin_le_nhds (eventually_all.2 fun i => eventually_all.2 (hev i)),
    self_mem_nhdsWithin] with δ hev (hδ : δ ≠ 0)
  have hsame : (F 1).pushoffLinking δ = (F 0).pushoffLinking δ := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine gaussLinking_eq_of_disjoint_on_uIcc (T := 2 * Real.pi)
      (c₁ := fun u s => coords3 (F u i s)) (c₂ := fun u t => coords3 (F u j t + δ • vertical))
      (coords3.contDiff.comp ((hFd i).of_le ENat.LEInfty.out))
      (coords3.contDiff.comp (((hFd j).of_le ENat.LEInfty.out).add contDiff_const))
      (fun u s => by rw [(F u).periodic i s]) (fun u t => by rw [(F u).periodic j t])
      (u := 1) (u' := 0) fun v hv s t e => ?_
    rw [uIcc_of_ge zero_le_one] at hv
    obtain ⟨s', hs', k, rfl⟩ := exists_mem_Ico_add_int_mul s
    obtain ⟨t', ht', l, rfl⟩ := exists_mem_Ico_add_int_mul t
    refine hev i j (v, s', t') ⟨hv, Ico_subset_Icc_self hs', Ico_subset_Icc_self ht'⟩ hδ ?_
    simpa [(F v).apply_add_int_mul] using coords3_injective e
  rw [← h1, hsame, h0]
  simp only [pushoffLinking, reindex, sublink]
  exact Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => rfl

/-- **The Thurston–Bennequin number is the linking number with a small vertical push-off.** -/
theorem IsThurstonBennequinNumber.eventually_pushoffLinking_eq {z : ℤ}
    (h : L.IsThurstonBennequinNumber z) :
    ∀ᶠ δ in 𝓝[≠] (0 : ℝ), L.pushoffLinking δ = 4 * Real.pi * (z : ℝ) := by
  obtain ⟨-, L', hiso, hgen, hz⟩ := h
  have hleg' : L'.IsLegendrian := by
    obtain ⟨-, F, -, -, h1, hF⟩ := hiso
    exact h1 ▸ hF 1
  filter_upwards [hiso.eventually_pushoffLinking_eq, hz.eventually_pushoffLinking_eq hleg' hgen]
    with δ h1 h2
  rw [← h1, h2]

/-- **A Legendrian link has at most one Thurston–Bennequin number.** -/
theorem IsThurstonBennequinNumber.unique {z z' : ℤ} (h : L.IsThurstonBennequinNumber z)
    (h' : L.IsThurstonBennequinNumber z') : z = z' := by
  obtain ⟨δ, h1, h2⟩ := (h.eventually_pushoffLinking_eq.and h'.eventually_pushoffLinking_eq).exists
  exact Int.cast_injective (mul_left_cancel₀ (by positivity) (h1.symm.trans h2))

end Knot.Link

end
