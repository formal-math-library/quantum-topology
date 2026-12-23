import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.ClearSegments
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.Squash
import Canon.Lemmas.HeegaardFloer.ModelDisk
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.BandDisc
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Order.CompletePartialOrder

/-!
# The discs and sides of a member

For arcs of the first family of a triple from crossings with the second to crossings with the third,
rectangles about the arcs in the bands and a small disc about the base point are disjoint discs. In
them are the four families of centres over the ends of slightly longer arcs, with straight paths,
heights and sides for which the lines of the three families are clear as
`FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.sum_bandNumber_eq_regions`
asks.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_regionGeometry`: the discs, centres,
  heights and sides. -/

open Set Function Filter Metric FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
  HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk

open scoped Manifold ContDiff Topology Real unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A point off a closed set is the centre of a disc off it. -/
theorem exists_disc_about {K : Set S} (hK : IsClosed K) {z : S} (hz : z ∉ K) :
    ∃ e : OpenPartialHomeomorph S ℂ, closedBall (0 : ℂ) 1 ⊆ e.target ∧ e.symm 0 = z ∧
      ∀ u ∈ closedBall (0 : ℂ) 1, e.symm u ∉ K := by
  set φ := chartAt ℂ z
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (φ.open_target.mem_nhds (mem_chart_target ℂ z))
      ((φ.continuousAt_symm (mem_chart_target ℂ z)).preimage_mem_nhds
        (show Kᶜ ∈ 𝓝 (φ.symm (φ z)) by
          rw [φ.left_inv (mem_chart_source ℂ z)]; exact hK.isOpen_compl.mem_nhds hz)))
  set T : ℂ ≃ₜ ℂ := ((Homeomorph.mulLeft₀ (r : ℂ) (by exact_mod_cast hr.ne')).trans
    (Homeomorph.addLeft (φ z))).symm
  have hin : ∀ u ∈ closedBall (0 : ℂ) 1, T.symm u ∈ closedBall (φ z) r := fun u hu => by
    rw [mem_closedBall_zero_iff] at hu
    simp only [T, Homeomorph.symm_symm, Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀,
      Homeomorph.coe_addLeft, mem_closedBall, dist_self_add_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hu
  refine ⟨φ.trans T.toOpenPartialHomeomorph, fun u hu => ?_, ?_, fun u hu => ?_⟩
  · exact ⟨mem_univ _, (hball (hin u hu)).1⟩
  · show φ.symm (T.symm 0) = z
    simp [T, φ.left_inv (mem_chart_source ℂ z), φ]
  · exact (hball (hin u hu)).2

/-- A closed strip of a band is closed. -/
theorem isClosed_image_strip [T2Space S] {G : ℝ × ℝ → S} (hG : IsBand G) (r : ℝ) :
    IsClosed (G '' (univ ×ˢ Icc (-r) r)) := by
  have h : G '' (univ ×ˢ Icc (-r) r) = G '' (Icc 0 (2 * π) ×ˢ Icc (-r) r) := by
    refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
    rintro _ ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩
    obtain ⟨t', ht', he⟩ := (show Periodic (fun s => G (s, v)) (2 * π) from
      fun s => hG.periodic s v).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(t', v), ⟨Ico_subset_Icc_self ht', hv⟩, he.symm⟩
  rw [h]
  exact ((isCompact_Icc.prod isCompact_Icc).image hG.contMDiff.continuous).isClosed

/-- Heights near zero at which the lines of a band miss the points of a compact family that misses
its middle line. -/
theorem eventually_line_ne [T2Space S] {G : ℝ × ℝ → S} (hG : IsBand G) {Y : Type*}
    [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {f : Y → S} (hf : Continuous f)
    (h : ∀ y ∈ K, ∀ t, f y ≠ G (t, 0)) :
    ∀ᶠ H in 𝓝[>] (0 : ℝ), ∀ v, |v| ≤ H → ∀ y ∈ K, ∀ t, f y ≠ G (t, v) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_forall_line_ne hG hK
    (f := fun p : Unit × Y => f p.2) (hf.comp continuous_snd) (x₀ := ()) h)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr)] with H (hH : H < r) v hv
  refine hball (y := ((), v)) ?_
  rw [Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs]
  exact ⟨by simpa using hr, hv.trans_lt hH⟩

/-- Radii near zero of balls on which an eventual property holds. -/
theorem eventually_radius {E : Type*} [SeminormedAddCommGroup E] {p : E → Prop} {x : E}
    (h : ∀ᶠ u in 𝓝 x, p u) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ u, ‖u - x‖ < ρ → p u := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr)] with ρ (hρ : ρ < r) u hu
  exact hball (by rw [dist_eq_norm]; linarith)

variable {n : ℕ}

/-- Radii near zero of balls whose points in coordinates are off a line of a band that misses
their centre. -/
theorem eventually_radius_line_ne [T2Space S] {G : ℝ × ℝ → S} (hG : IsBand G) {f : ℂ → S}
    (hf : Continuous f) {x : ℂ} {v₀ : ℝ} (h : ∀ t, f x ≠ G (t, v₀)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ u, ‖u - x‖ < ρ → ∀ t, G (t, v₀) ≠ f u := by
  refine eventually_radius ?_
  filter_upwards [((continuous_id.prodMk continuous_const).tendsto' x (x, v₀) rfl).eventually
    (eventually_forall_line_ne hG (K := (univ : Set Unit)) isCompact_univ
      (f := fun p : ℂ × Unit => f p.1) (hf.comp continuous_fst) fun _ _ => h)] with u hu t e
  exact hu () (mem_univ _) t e.symm

/-- The heights between zero and a signed height are small and on its side. -/
theorem abs_le_and_nonneg_of_mem_uIcc {s : ℤ} {h₀ v : ℝ} (hs : s = 1 ∨ s = -1) (h0 : 0 ≤ h₀)
    (hv : v ∈ uIcc 0 ((s : ℝ) * h₀)) : |v| ≤ h₀ ∧ 0 ≤ (s : ℝ) * v := by
  rcases hs with rfl | rfl <;> norm_num at hv ⊢
  · rw [uIcc_of_le h0] at hv
    exact ⟨abs_le.2 ⟨by linarith [hv.1], hv.2⟩, hv.1⟩
  · rw [uIcc_of_ge (by linarith)] at hv
    exact ⟨abs_le.2 ⟨hv.1, by linarith [hv.2]⟩, hv.2⟩

/-- A signed positive height has that size and is not zero. -/
theorem abs_signed {s : ℤ} {h₀ : ℝ} (hs : s = 1 ∨ s = -1) (h0 : 0 < h₀) :
    |(s : ℝ) * h₀| = h₀ ∧ (s : ℝ) * h₀ ≠ 0 := by
  rcases hs with rfl | rfl <;> simp [abs_of_pos h0, h0.ne']

/-- The coordinates of rectangles about intervals in bands. -/
theorem exists_rectangles {Γ : Fin n → ℝ × ℝ → S} (hΓ : ∀ k, IsBand (Γ k)) {u w : Fin n → ℝ}
    (hspan : ∀ k, |w k - u k| < 2 * π) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ (e : Fin n → OpenPartialHomeomorph S ℂ) (ξ : Fin n → ℝ × ℝ → ℂ),
      (∀ k, closedBall (0 : ℂ) 1 ⊆ (e k).target) ∧ (∀ k, Continuous (e k).symm) ∧
      (∀ k, Continuous (ξ k)) ∧ (∀ k p, (e k).symm (ξ k p) = Γ k p) ∧
      (∀ k, ∀ r ∈ uIcc (u k) (w k), ‖ξ k (r, 0)‖ < 1) ∧
      (∀ k p q (τ : ℝ), (1 - τ) • ξ k p + τ • ξ k q = ξ k ((1 - τ) • p + τ • q)) ∧
      ∀ k x, ‖x‖ ≤ 1 → ∃ r y, |y| ≤ ε ∧ (e k).symm x = Γ k (r, y) := by
  set m : Fin n → ℝ := fun k => (u k + w k) / 2 with hm
  set L : Fin n → ℝ := fun k => (|w k - u k| / 2 + π) / 2 with hLdef
  have hL : ∀ k, |w k - u k| / 2 < L k ∧ L k < π := fun k => by
    have := hspan k
    simp only [hLdef]
    constructor <;> linarith
  have hL0 : ∀ k, 0 < L k := fun k => by linarith [(hL k).1, abs_nonneg (w k - u k)]
  choose e he hes using fun k => exists_bandDisc (hΓ k) (m k) (hL0 k) (hL k).2 hε hε₁
  refine ⟨e, fun k p => (((p.1 - m k) / L k : ℝ) : ℂ) + ((p.2 / ε : ℝ) : ℂ) * Complex.I, he,
    fun k => ((hΓ k).contMDiff.continuous.comp (f := fun x : ℂ => (m k + L k * x.re, ε * x.im))
      (by fun_prop)).congr fun x => (hes k x).symm, fun k => by fun_prop, fun k p => ?_,
    fun k r hr => ?_, fun k p q τ => ?_, fun k x hx => ⟨_, _, ?_, hes k x⟩⟩
  · rw [hes]
    congr 1
    have := (hL0 k).ne'
    ext <;> simp [mul_div_cancel₀ _ this, mul_div_cancel₀ _ hε.ne']
  · simp only [zero_div, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos (hL0 k), div_lt_one (hL0 k)]
    refine lt_of_le_of_lt ?_ (hL k).1
    rcases le_total (u k) (w k) with h | h
    · rw [uIcc_of_le h] at hr
      rw [abs_of_nonneg (sub_nonneg.2 h), abs_le]
      simp only [hm]
      constructor <;> linarith [hr.1, hr.2]
    · rw [uIcc_of_ge h] at hr
      rw [abs_of_nonpos (sub_nonpos.2 h), abs_le]
      simp only [hm]
      constructor <;> linarith [hr.1, hr.2]
  · apply Complex.ext <;> simp <;> ring
  · rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le ((Complex.abs_im_le_norm x).trans hx)

omit [ChartedSpace ℂ S] in
/-- A line of a family is clear of the straight paths and small discs of a crossing. -/
theorem line_clear {e : Option (Fin n) → OpenPartialHomeomorph S ℂ} {q x : Option (Fin n) → ℂ}
    {cp : C(I, Option (Fin n) → ℂ)} {ρ : Option (Fin n) → ℝ} {Zs : Set S}
    (hcp : ∀ r, ‖cp r none‖ ≤ 1) (hq : cp 1 = q) {Γ G : Fin n → ℝ × ℝ → S} {α U : Fin n → ℝ}
    {y η h₀ : ℝ}
    (hcps : ∀ (r : I) k, (e (some k)).symm (cp r (some k)) =
      Γ k (α k + (r : ℝ) * (U k - α k), (r : ℝ) * y))
    {s : Fin n → ℤ} (hs : ∀ j, s j = 1 ∨ s j = -1) (h0 : 0 < h₀) (hη : h₀ ≤ η)
    (hseg : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j t v, |v| ≤ η →
      (j = k → 0 ≤ (s k : ℝ) * v ∧ (τ ≠ 0 ∨ v ≠ 0)) →
        Γ k (α k + τ * (U k - α k), τ * y) ≠ G j (t, v))
    (hfree : ∀ j v, |v| ≤ h₀ → ∀ t, G j (t, v) ∉ Zs ∧
      ∀ u ∈ closedBall (0 : ℂ) 1, G j (t, v) ≠ (e none).symm u)
    (hball : ∀ j t k, ∀ u, ‖u - x (some k)‖ < ρ (some k) →
      G j (t, (s j : ℝ) * h₀) ≠ (e (some k)).symm u) (j : Fin n) (t : ℝ) :
    (∀ v ∈ uIcc 0 ((s j : ℝ) * h₀), G j (t, v) ∉ Zs ∧ ∀ k, G j (t, v) ≠ (e k).symm (q k)) ∧
      ∀ k, (∀ r, G j (t, (s j : ℝ) * h₀) ≠ (e k).symm (cp r k)) ∧
        ∀ u, ‖u - x k‖ < ρ k → ‖u‖ ≤ 1 → G j (t, (s j : ℝ) * h₀) ≠ (e k).symm u := by
  obtain ⟨habs, hne⟩ := abs_signed (hs j) h0
  subst hq
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨hv', hsv⟩ := abs_le_and_nonneg_of_mem_uIcc (hs j) h0.le hv
    refine ⟨(hfree j v hv' t).1, ?_⟩
    rintro (_ | k) e'
    · exact (hfree j v hv' t).2 _ (mem_closedBall_zero_iff.2 (hcp 1)) e'
    · rw [hcps] at e'
      exact hseg k _ (1 : I).2 j t v (hv'.trans hη)
        (fun hjk => ⟨hjk ▸ hsv, Or.inl one_ne_zero⟩) e'.symm
  · rintro (_ | k)
    · exact ⟨fun r => (hfree j _ habs.le t).2 _ (mem_closedBall_zero_iff.2 (hcp r)),
        fun u _ hu => (hfree j _ habs.le t).2 u (mem_closedBall_zero_iff.2 hu)⟩
    · refine ⟨fun r e' => ?_, fun u hu _ => hball j t k u hu⟩
      rw [hcps] at e'
      exact hseg k r r.2 j t _ (habs.le.trans hη) (fun hjk => ⟨hjk ▸
        (abs_le_and_nonneg_of_mem_uIcc (hs j) h0.le right_mem_uIcc).2, Or.inr hne⟩) e'.symm

variable [RiemannSurface S] {a b c : Fin n → Circle → S}

/-- Sides of the lines of a family for segments from crossings in several directions. -/
theorem exists_line_sides {g : Fin n → Circle → S} (hg : IsCurveFamily g) (hag : Crosses a g)
    (ha : IsCurveFamily a) {G : Fin n → ℝ × ℝ → S} (hG : ∀ j, IsBand (G j))
    (hG₀ : ∀ j t, g j (Circle.exp t) = G j (t, 0)) {Γ : Fin n → ℝ × ℝ → S}
    (hΓ : ∀ j, IsBand (Γ j)) (i : Fin n → Fin n)
    (hΓ₀ : ∀ k t, a (i k) (Circle.exp t) = Γ k (t, 0)) {α : Fin n → ℝ}
    (hk : ∀ k, Γ k (α k, 0) ∈ range (g k)) (U : Fin 4 → Fin n → ℝ) (ν : Fin 4 → ℝ)
    (Qs : Set (Fin 4)) (hU : ∀ Q ∈ Qs, ∀ k, U Q k ≠ α k ∧
      ∀ θ ∈ uIcc (α k) (U Q k), θ ≠ α k → Γ k (θ, 0) ∉ Manifold3.circleSet g) :
    ∃ (s : Fin 4 → Fin n → ℤ) (η : ℝ), 0 < η ∧ (∀ Q k, s Q k = 1 ∨ s Q k = -1) ∧
      (∀ Q Q' k, s Q k = if (α k < U Q k ↔ α k < U Q' k) then s Q' k else -s Q' k) ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ Q ∈ Qs, ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j t v, |v| ≤ η →
        (j = k → 0 ≤ (s Q k : ℝ) * v ∧ (τ ≠ 0 ∨ v ≠ 0)) →
          Γ k (α k + τ * (U Q k - α k), τ * (ν Q * h)) ≠ G j (t, v) := by
  choose κ hκ hseg using fun k => exists_clear_segments hg hG hG₀ (hΓ k) (hk k) fun φ₀ hφ =>
    im_bandDeriv_ne_zero ha hg hag (hΓ k) (hΓ₀ k) (hG k) (hG₀ k) hφ
  set s : Fin 4 → Fin n → ℤ := fun Q k => if α k < U Q k then -κ k else κ k with hs
  have hev : ∀ Q k, ∀ᶠ η in 𝓝[>] (0 : ℝ), Q ∈ Qs → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j t v, |v| ≤ η →
        (j = k → 0 ≤ (s Q k : ℝ) * v ∧ (τ ≠ 0 ∨ v ≠ 0)) →
          Γ k (α k + τ * (U Q k - α k), τ * (ν Q * h)) ≠ G j (t, v) := fun Q k => by
    by_cases hQ : Q ∈ Qs
    swap
    · exact Eventually.of_forall fun η h => absurd h hQ
    obtain ⟨η₀, hη₀, hev⟩ := hseg k (U Q k) (hU Q hQ k).1 (hU Q hQ k).2 (s Q k) rfl
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hη₀)] with η hη _
    have hν : Tendsto (fun h : ℝ => ν Q * h) (𝓝 0) (𝓝 0) :=
      (continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hν.eventually hev)]
      with h hh τ hτ j t v hv using hh τ hτ j t v (hv.trans hη)
  obtain ⟨η, hη, hη'⟩ := (eventually_mem_nhdsWithin.and
    (eventually_all.2 fun Q => eventually_all.2 fun k => hev Q k)).exists
  refine ⟨s, η, hη, fun Q k => ?_, fun Q Q' k => ?_, ?_⟩
  · rcases hκ k with h | h <;> simp only [hs, h] <;> split_ifs <;> simp
  · by_cases h₁ : α k < U Q k <;> by_cases h₂ : α k < U Q' k <;> simp [hs, h₁, h₂]
  · refine (eventually_all.2 fun Q => ?_)
    by_cases hQ : Q ∈ Qs
    · exact (eventually_all.2 fun k => hη' Q k hQ).mono fun h hh _ => hh
    · exact Eventually.of_forall fun h h' => absurd h' hQ

/-- **The discs and sides.** -/
theorem exists_regionGeometry (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hac : Crosses a c)
    {Γa Γb Γc : Fin n → ℝ × ℝ → S} (hΓa : ∀ j, IsBand (Γa j)) (hΓb : ∀ j, IsBand (Γb j))
    (hΓc : ∀ j, IsBand (Γc j)) (hΓa₀ : ∀ j t, a j (Circle.exp t) = Γa j (t, 0))
    (hΓb₀ : ∀ j t, b j (Circle.exp t) = Γb j (t, 0))
    (hΓc₀ : ∀ j t, c j (Circle.exp t) = Γc j (t, 0))
    (hΓad : ∀ j l (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → Γa j p = Γa l q → j = l)
    {z : S} (hz : z ∈ offTriple a b c) (hΓaz : ∀ j (p : ℝ × ℝ), |p.2| < 1 → Γa j p ≠ z)
    {Zs : Finset S} (hZ : ∀ p ∈ Zs, p ∈ offTriple a b c ∧ p ≠ z)
    (i : Equiv.Perm (Fin n)) {α β u₀ u₁ w₀ w₁ : Fin n → ℝ}
    (hαb : ∀ k, a (i k) (Circle.exp (α k)) ∈ range (b k))
    (hβc : ∀ k, a (i k) (Circle.exp (β k)) ∈ range (c k))
    (hu₀ : ∀ k, (u₀ k - α k) * (β k - α k) < 0)
    (hu₁ : ∀ k, 0 < (u₁ k - α k) * (β k - α k) ∧ (u₁ k - β k) * (β k - α k) < 0)
    (hw₀ : ∀ k, 0 < (w₀ k - α k) * (β k - α k) ∧ (w₀ k - β k) * (β k - α k) < 0)
    (hw₁ : ∀ k, 0 < (w₁ k - β k) * (β k - α k))
    (hspan : ∀ k, |w₁ k - u₀ k| < 2 * π)
    (hub : ∀ k, ∀ r ∈ uIcc (u₀ k) (w₁ k), r ≠ α k →
      a (i k) (Circle.exp r) ∉ Manifold3.circleSet b)
    (huc : ∀ k, ∀ r ∈ uIcc (u₀ k) (u₁ k), a (i k) (Circle.exp r) ∉ Manifold3.circleSet c)
    (hwc : ∀ k, ∀ r ∈ uIcc (w₀ k) (w₁ k), r ≠ β k →
      a (i k) (Circle.exp r) ∉ Manifold3.circleSet c)
    {δ : ℝ} (hδ : 0 < δ) {P : S → ℤ} (hPz : P z = 0) :
    ∃ (e : Option (Fin n) → OpenPartialHomeomorph S ℂ) (q : Fin 4 → Option (Fin n) → ℂ)
      (xM xN : Option (Fin n) → ℂ) (ρ : Option (Fin n) → ℝ)
      (cM cN : Fin 4 → C(I, Option (Fin n) → ℂ)) (c₀₃ : C(I, Option (Fin n) → ℂ))
      (h ha₀ H : ℝ) (sa sb sc : Fin 4 → Fin n → ℤ),
      (0 < h ∧ h < δ) ∧ (0 < ha₀ ∧ ha₀ ≤ 1 / 4) ∧ (0 < H ∧ H ≤ 1 / 4) ∧
      (∀ k, closedBall (0 : ℂ) 1 ⊆ (e k).target) ∧
      (Pairwise fun j k => Disjoint (closedDisc e j) (closedDisc e k)) ∧
      (∀ p ∈ Zs, ∀ k, p ∉ closedDisc e k) ∧
      ((e none).symm 0 = z ∧ xM none = 0 ∧ xN none = 0) ∧
      (∀ k, (e (some k)).symm (xM (some k)) = a (i k) (Circle.exp (α k)) ∧
        (e (some k)).symm (xN (some k)) = a (i k) (Circle.exp (β k)) ∧
        ∀ r ∈ uIcc (α k) (β k), a (i k) (Circle.exp r) ∈ openDisc e (some k)) ∧
      (∀ k, 0 < ρ k ∧ ‖xM k‖ + ρ k ≤ 1 ∧ ‖xN k‖ + ρ k ≤ 1) ∧
      (∀ Q k, (e k).symm (q Q k) ∈ offTriple a b c) ∧
      (∀ Q, (e none).symm (q Q none) = z) ∧
      (∀ Q k, (e (some k)).symm (q Q (some k)) =
        Γa (i k) (![u₀ k, w₁ k, w₀ k, u₁ k] Q, ![h, -h, h, h] Q)) ∧
      (∀ Q τ k, ‖cM Q τ k‖ < 1) ∧ (∀ Q, cM Q 0 = xM) ∧ (∀ Q, cM Q 1 = q Q) ∧
      (∀ Q, Q = 1 ∨ Q = 2 → (∀ τ k, ‖cN Q τ k‖ < 1) ∧ cN Q 0 = xN ∧ cN Q 1 = q Q) ∧
      (∀ τ k, ‖c₀₃ τ k‖ < 1) ∧ c₀₃ 0 = q 0 ∧ c₀₃ 1 = q 3 ∧
      (∀ j w τ k, c j w ≠ (e k).symm (c₀₃ τ k)) ∧
      (∀ Q j, (sa Q j = 1 ∨ sa Q j = -1) ∧ (sb Q j = 1 ∨ sb Q j = -1) ∧
        (sc Q j = 1 ∨ sc Q j = -1)) ∧
      (∀ j, sa 0 j + sa 1 j + sa 2 j - sa 3 j = 0 ∧ sb 0 j + sb 1 j + sb 2 j - sb 3 j = 0 ∧
        sc 1 j + sc 2 j = 0) ∧
      (∀ (G : Fin n → ℝ × ℝ → S) (h₀ : ℝ) (s : Fin 4 → Fin n → ℤ) (x : Option (Fin n) → ℂ)
        (cp : Fin 4 → C(I, Option (Fin n) → ℂ)) (Q : Fin 4),
        (G, h₀, s, x, cp) ∈ ({(Γa, ha₀, sa, xM, cM), (Γb, H, sb, xM, cM)} : Set _) ∨
          ((G, h₀, s, x, cp) = (Γc, H, sc, xN, cN) ∧ (Q = 1 ∨ Q = 2)) → ∀ j t,
        (∀ v ∈ uIcc 0 ((s Q j : ℝ) * h₀),
          G j (t, v) ∉ Zs ∧ ∀ k, G j (t, v) ≠ (e k).symm (q Q k)) ∧
        ∀ k, (∀ r, G j (t, (s Q j : ℝ) * h₀) ≠ (e k).symm (cp Q r k)) ∧
          ∀ u, ‖u - x k‖ < ρ k → ‖u‖ ≤ 1 → G j (t, (s Q j : ℝ) * h₀) ≠ (e k).symm u) ∧
      ∀ Q k, P ((e k).symm (q Q k)) = 0 ∨ ∃ j,
        (e k).symm (q Q k) ∈ Γa j '' (univ ×ˢ Ioo (-ha₀) ha₀) ∧
        (∀ p ∈ Zs, p ∉ Γa j '' (univ ×ˢ Icc (-ha₀) ha₀)) ∧
        (∀ l, l ≠ k → (e l).symm (q Q l) ∉ Γa j '' (univ ×ˢ Icc (-ha₀) ha₀)) ∧
        ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ t l, (∀ r, Γa j (t, s * ha₀) ≠ (e l).symm (cM Q r l)) ∧
          ∀ u, ‖u - xM l‖ < ρ l → ‖u‖ ≤ 1 → Γa j (t, s * ha₀) ≠ (e l).symm u := by
  classical
  have hma : ∀ j t, Γa j (t, 0) ∈ Manifold3.circleSet a := fun j t =>
    mem_iUnion.2 ⟨j, _, hΓa₀ j t⟩
  have hmb : ∀ j t, Γb j (t, 0) ∈ Manifold3.circleSet b := fun j t =>
    mem_iUnion.2 ⟨j, _, hΓb₀ j t⟩
  have hmc : ∀ j t, Γc j (t, 0) ∈ Manifold3.circleSet c := fun j t =>
    mem_iUnion.2 ⟨j, _, hΓc₀ j t⟩
  have hzf : z ∉ Manifold3.circleSet a ∧ z ∉ Manifold3.circleSet b ∧
      z ∉ Manifold3.circleSet c := by
    simpa [offTriple, not_or, and_assoc] using hz
  have hZf : ∀ p ∈ Zs, p ∉ Manifold3.circleSet a ∧ p ∉ Manifold3.circleSet b ∧
      p ∉ Manifold3.circleSet c := fun p hp => by
    simpa [offTriple, not_or, and_assoc] using (hZ p hp).1
  -- the order of the six parameters
  have hord : ∀ k, (u₀ k < α k ∧ α k < u₁ k ∧ u₁ k < β k ∧ α k < w₀ k ∧ w₀ k < β k ∧
      β k < w₁ k) ∨ (α k < u₀ k ∧ u₁ k < α k ∧ β k < u₁ k ∧ w₀ k < α k ∧ β k < w₀ k ∧
      w₁ k < β k) := fun k => by
    obtain ⟨a₁, a₂⟩ := hu₁ k
    obtain ⟨a₃, a₄⟩ := hw₀ k
    have a₀ := hu₀ k
    have a₅ := hw₁ k
    rcases lt_trichotomy (α k) (β k) with h | h | h
    · have hd : 0 < β k - α k := sub_pos.2 h
      exact Or.inl ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
        by nlinarith⟩
    · simp [h] at a₅
    · have hd : β k - α k < 0 := sub_neg.2 h
      exact Or.inr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
        by nlinarith⟩
  set U : Fin 4 → Fin n → ℝ := fun Q k => ![u₀ k, w₁ k, w₀ k, u₁ k] Q with hU
  set sy : Fin 4 → ℤ := ![1, -1, 1, 1] with hsy
  have hsy1 : ∀ Q, (sy Q : ℝ) = 1 ∨ (sy Q : ℝ) = -1 := fun Q => by
    fin_cases Q <;> simp [hsy]
  have hαI : ∀ k, α k ∈ uIcc (u₀ k) (w₁ k) ∧ β k ∈ uIcc (u₀ k) (w₁ k) ∧
      (∀ Q, U Q k ∈ uIcc (u₀ k) (w₁ k)) ∧ β k ≠ α k := fun k => by
    refine ⟨?_, ?_, fun Q => ?_, ?_⟩
    · rcases hord k with h | h <;> rw [mem_uIcc] <;>
        [left; right] <;> constructor <;> linarith
    · rcases hord k with h | h <;> rw [mem_uIcc] <;>
        [left; right] <;> constructor <;> linarith
    · rw [mem_uIcc]
      fin_cases Q <;> simp [hU] <;> rcases hord k with h | h <;>
        first
          | (left; constructor <;> linarith)
          | (right; constructor <;> linarith)
          | (left; linarith)
          | (right; linarith)
    · rcases hord k with h | h <;> exact fun e => by linarith
  -- the disc about the base point
  obtain ⟨e₀, he₀, he₀z, he₀K⟩ := exists_disc_about (z := z)
    (K := (⋃ j, Γa j '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))) ∪
      ((Manifold3.circleSet b ∪ Manifold3.circleSet c) ∪ (Zs : Set S)))
    ((isClosed_iUnion_of_finite fun j => isClosed_image_strip (hΓa j) _).union
      (((isClosed_iUnion_of_finite fun j => (isCompact_range (hb.continuous j)).isClosed).union
        (isClosed_iUnion_of_finite fun j => (isCompact_range (hc.continuous j)).isClosed)).union
          Zs.finite_toSet.isClosed))
    (by
      rintro (h | (h | h) | h)
      · obtain ⟨j, ⟨t, v⟩, ⟨-, hv⟩, e⟩ := mem_iUnion.1 h
        exact hΓaz j _ (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩) e
      exacts [hzf.2.1 h, hzf.2.2 h, (hZ z h).2 rfl])
  have he₀a : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ j t v, |v| ≤ 1 / 2 → Γa j (t, v) ≠ e₀.symm u :=
    fun u hu j t v hv e => he₀K u hu
      (Or.inl (mem_iUnion.2 ⟨j, _, ⟨mem_univ t, abs_le.1 hv⟩, e⟩))
  -- the width of the rectangles
  obtain ⟨ε, hε, hε4, hεZ⟩ : ∃ ε > 0, ε ≤ 1 / 4 ∧
      ∀ j, ∀ p ∈ Zs, ∀ t v, |v| ≤ ε → Γa j (t, v) ≠ p := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 / 4 ∧
        ∀ j, ∀ v, |v| ≤ ε → ∀ p ∈ (Zs : Set S), ∀ t, id p ≠ Γa j (t, v) :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by norm_num))).and
        (eventually_all.2 fun j => eventually_line_ne (hΓa j) Zs.finite_toSet.isCompact
          continuous_id fun p hp t (e : p = _) => (hZf p hp).1 (e ▸ hma j t))
    obtain ⟨ε, h1, h2, h3⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨ε, h1, h2, fun j p hp t v hv e => h3 j v hv p hp t e.symm⟩
  -- the rectangles
  obtain ⟨eb, ξ, heb, hebc, hξc, hξ, hξ1, hξaff, hebstrip⟩ :=
    exists_rectangles (fun k => hΓa (i k)) hspan hε (by linarith : ε < 1)
  -- the crossings
  have hwI : ∀ k Q, Q = 1 ∨ Q = 2 → uIcc (β k) (U Q k) ⊆ uIcc (w₀ k) (w₁ k) := fun k Q hQ =>
    uIcc_subset_uIcc (by rcases hord k with h | h <;> rw [mem_uIcc] <;>
        [left; right] <;> constructor <;> linarith)
      (by rcases hQ with rfl | rfl; exacts [right_mem_uIcc, left_mem_uIcc])
  obtain ⟨sb, ηb, hηb, hsb1, hsbrule, hevb⟩ := exists_line_sides hb hab ha hΓb hΓb₀
    (fun k => hΓa (i k)) i (fun k t => hΓa₀ (i k) t) (α := α)
    (fun k => hΓa₀ (i k) (α k) ▸ hαb k) U (fun Q => (sy Q : ℝ)) univ fun Q _ k => ⟨by
      rcases hord k with h | h <;> fin_cases Q <;> simp [hU] <;> linarith,
      fun θ hθ hθα hm' => hub k θ (uIcc_subset_uIcc (hαI k).1 ((hαI k).2.2.1 Q) hθ) hθα
        ((hΓa₀ (i k) θ).symm ▸ hm')⟩
  obtain ⟨sc, ηc, hηc, hsc1, hscrule, hevc⟩ := exists_line_sides hc hac ha hΓc hΓc₀
    (fun k => hΓa (i k)) i (fun k t => hΓa₀ (i k) t) (α := β)
    (fun k => hΓa₀ (i k) (β k) ▸ hβc k) U (fun Q => (sy Q : ℝ)) {Q | Q = 1 ∨ Q = 2}
    fun Q hQ k => ⟨by rcases hord k with h | h <;> rcases hQ with rfl | rfl <;> simp [hU] <;>
        linarith,
      fun θ hθ hθβ hm' => hwc k θ (hwI k Q hQ hθ) hθβ ((hΓa₀ (i k) θ).symm ▸ hm')⟩
  set sa : Fin 4 → Fin n → ℤ := fun Q _ => -sy Q with hsa
  have hsa1 : ∀ Q j, sa Q j = 1 ∨ sa Q j = -1 := fun Q j => by fin_cases Q <;> simp [hsa, hsy]
  have hsums : ∀ k, sb 0 k + sb 1 k + sb 2 k - sb 3 k = 0 ∧ sc 1 k + sc 2 k = 0 := fun k => by
    have e₁ := hsbrule 0 1 k
    have e₂ := hsbrule 2 3 k
    have e₃ := hscrule 1 2 k
    rcases hord k with h | h
    · simp [hU, h.2.1, h.2.2.2.1, h.1.not_gt, show α k < w₁ k by linarith, h.2.2.2.2.2,
        h.2.2.2.2.1.not_gt] at e₁ e₂ e₃
      omega
    · simp [hU, h.1, h.2.1.not_gt, h.2.2.2.1.not_gt, show ¬α k < w₁ k by linarith,
        h.2.2.2.2.2.not_gt, h.2.2.2.2.1] at e₁ e₂ e₃
      omega
  have hc₀₃ : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j t,
      Γa (i k) (u₀ k + τ * (u₁ k - u₀ k), h) ≠ Γc j (t, 0) := by
    refine eventually_all.2 fun k => ?_
    suffices h' : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t,
        Γa (i k) (u₀ k + τ * (u₁ k - u₀ k), h) ≠ Γc j (t, 0) from
      h'.mono fun h hh τ hτ j => hh j τ hτ
    refine eventually_all.2 fun j => ?_
    refine ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) ((0 : ℝ), (0 : ℝ)) rfl
      ).eventually (eventually_forall_line_ne (hΓc j) isCompact_Icc
      (f := fun r : ℝ × ℝ => Γa (i k) (u₀ k + r.2 * (u₁ k - u₀ k), r.1))
      ((hΓa (i k)).contMDiff.continuous.comp (by fun_prop)) fun τ hτ t e => ?_)
    refine huc k _ ?_ ((hΓa₀ (i k) (u₀ k + τ * (u₁ k - u₀ k))).symm ▸ e ▸ hmc j t)
    rw [← segment_eq_uIcc]
    exact ⟨1 - τ, τ, by linarith [hτ.2], hτ.1, by ring, by simp only [smul_eq_mul]; ring⟩
  -- the height of the centres
  obtain ⟨h, hh0, hhδ, hhε, hsegB, hsegC, h03, hnorm⟩ : ∃ h > 0, h < δ ∧ h < ε / 4 ∧
      (∀ Q ∈ (univ : Set (Fin 4)), ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j t v, |v| ≤ ηb →
        (j = k → 0 ≤ (sb Q k : ℝ) * v ∧ (τ ≠ 0 ∨ v ≠ 0)) →
          Γa (i k) (α k + τ * (U Q k - α k), τ * ((sy Q : ℝ) * h)) ≠ Γb j (t, v)) ∧
      (∀ Q ∈ {Q : Fin 4 | Q = 1 ∨ Q = 2}, ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j t v, |v| ≤ ηc →
        (j = k → 0 ≤ (sc Q k : ℝ) * v ∧ (τ ≠ 0 ∨ v ≠ 0)) →
          Γa (i k) (β k + τ * (U Q k - β k), τ * ((sy Q : ℝ) * h)) ≠ Γc j (t, v)) ∧
      (∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j t,
        Γa (i k) (u₀ k + τ * (u₁ k - u₀ k), h) ≠ Γc j (t, 0)) ∧
      ∀ k Q, ‖ξ k (U Q k, (sy Q : ℝ) * h)‖ < 1 := by
    have hn : ∀ k Q, ∀ᶠ h in 𝓝 (0 : ℝ), ‖ξ k (U Q k, (sy Q : ℝ) * h)‖ < 1 := fun k Q =>
      Tendsto.eventually_lt_const (hξ1 k _ ((hαI k).2.2.1 Q))
        (((hξc k).comp (f := fun h : ℝ => (U Q k, (sy Q : ℝ) * h)) (by fun_prop)).norm.tendsto' 0 _
          (by simp))
    obtain ⟨h, h1, h2, h3, h4, h5, h6, h7⟩ := (eventually_mem_nhdsWithin.and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ)).and
        ((eventually_nhdsWithin_of_eventually_nhds
            (eventually_lt_nhds (by linarith : 0 < ε / 4))).and
          (hevb.and (hevc.and
            ((eventually_nhdsWithin_of_eventually_nhds hc₀₃).and
              (eventually_nhdsWithin_of_eventually_nhds
                (eventually_all.2 fun k => eventually_all.2 fun Q => hn k Q)))))))).exists
    exact ⟨h, h1, h2, h3, h4, h5, h6, h7⟩
  -- the height of the lines of the second and third families
  obtain ⟨H, hH0, hH4, hHη, hHB, hHC⟩ : ∃ H > 0, H ≤ 1 / 4 ∧
      (H ≤ ηb ∧ H ≤ ηc) ∧
      (∀ j v, |v| ≤ H → ∀ t, Γb j (t, v) ∉ Zs ∧
        ∀ u ∈ closedBall (0 : ℂ) 1, Γb j (t, v) ≠ e₀.symm u) ∧
      ∀ j v, |v| ≤ H → ∀ t, Γc j (t, v) ∉ Zs ∧
        ∀ u ∈ closedBall (0 : ℂ) 1, Γc j (t, v) ≠ e₀.symm u := by
    have hone : ∀ (G : ℝ × ℝ → S), IsBand G → (∀ t, ∀ p ∈ (Zs : Set S), p ≠ G (t, 0)) →
        (∀ t, ∀ u ∈ closedBall (0 : ℂ) 1, e₀.symm u ≠ G (t, 0)) →
        ∀ᶠ H in 𝓝[>] (0 : ℝ), ∀ v, |v| ≤ H → ∀ t, G (t, v) ∉ Zs ∧
          ∀ u ∈ closedBall (0 : ℂ) 1, G (t, v) ≠ e₀.symm u := fun G hG h₁ h₂ => by
      filter_upwards [eventually_line_ne hG Zs.finite_toSet.isCompact continuous_id
          fun p hp t => h₁ t p hp,
        eventually_line_ne hG (isCompact_univ (X := closedBall (0 : ℂ) 1))
          (e₀.continuousOn_symm.domRestrict.comp
            (continuous_inclusion he₀)) fun u _ t => h₂ t u u.2] with H g₁ g₂ v hv t
      exact ⟨fun hp => g₁ v hv _ hp t rfl,
        fun u hu e => g₂ v hv ⟨u, hu⟩ (mem_univ _) t e.symm⟩
    have hev : ∀ᶠ H in 𝓝[>] (0 : ℝ), H ≤ 1 / 4 ∧ _ :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by norm_num))).and
        ((eventually_nhdsWithin_of_eventually_nhds ((eventually_le_nhds hηb).and
            (eventually_le_nhds hηc))).and
        ((eventually_all.2 fun j => hone (Γb j) (hΓb j)
          (fun t p hp e => (hZf p hp).2.1 (e ▸ hmb j t))
          fun t u hu e => he₀K u hu (Or.inr (Or.inl (Or.inl (e ▸ hmb j t))))).and
        (eventually_all.2 fun j => hone (Γc j) (hΓc j)
          (fun t p hp e => (hZf p hp).2.2 (e ▸ hmc j t))
          fun t u hu e => he₀K u hu (Or.inr (Or.inl (Or.inr (e ▸ hmc j t)))))))
    obtain ⟨H, h1, h2, h3, h4, h5⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨H, h1, h2, h3, h4, h5⟩
  -- the points of the rectangles and the lines of the first family
  have hainj : ∀ j k t v r y, |v| ≤ 2 * h → |y| < 1 → Γa j (t, v) = Γa (i k) (r, y) →
      j = i k ∧ v = y := fun j k t v r y hv hy e => by
    have hv1 : |v| < 1 := hv.trans_lt (by linarith)
    obtain rfl := hΓad j (i k) (t, v) (r, y) hv1 hy e
    exact ⟨rfl, ((hΓa (i k)).injective (t, v) (r, y) hv1 hy e).1⟩
  have hsyh : ∀ Q (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 →
      |τ * ((sy Q : ℝ) * h)| ≤ h ∧ |τ * ((sy Q : ℝ) * h)| < 1 := fun Q τ hτ => by
    have e : |τ * ((sy Q : ℝ) * h)| = τ * h := by
      rcases hsy1 Q with e | e <;> simp [e, abs_of_nonneg hτ.1, abs_of_pos hh0]
    have := mul_le_of_le_one_left hh0.le hτ.2
    exact ⟨e ▸ this, by rw [e]; linarith⟩
  set pt : (Fin n → ℂ) → Option (Fin n) → ℂ := fun f k => k.elim 0 f with hpt
  set q : Fin 4 → Option (Fin n) → ℂ :=
    fun Q => pt fun k => ξ k (U Q k, (sy Q : ℝ) * h) with hq
  set xM : Option (Fin n) → ℂ := pt fun k => ξ k (α k, 0) with hxM
  set xN : Option (Fin n) → ℂ := pt fun k => ξ k (β k, 0) with hxN
  set e : Option (Fin n) → OpenPartialHomeomorph S ℂ := fun k => k.elim e₀ eb with he
  set sg : (Option (Fin n) → ℂ) → (Option (Fin n) → ℂ) → C(I, Option (Fin n) → ℂ) :=
    fun x y => ⟨fun τ k => (1 - (τ : ℝ)) • x k + (τ : ℝ) • y k, by fun_prop⟩ with hsg
  have hsg0 : ∀ x y, sg x y 0 = x ∧ sg x y 1 = y := fun x y =>
    ⟨funext fun k => by simp [hsg], funext fun k => by simp [hsg]⟩
  have hsgn : ∀ x y, (∀ k, ‖x k‖ < 1) → (∀ k, ‖y k‖ < 1) → ∀ τ k, ‖sg x y τ k‖ < 1 :=
    fun x y hx hy τ k => mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1
      (mem_ball_zero_iff.2 (hx k)) (mem_ball_zero_iff.2 (hy k))
      (sub_nonneg.2 τ.2.2) τ.2.1 (by ring))
  have hsgs : ∀ (f g : Fin n → ℝ × ℝ) (τ : I) k, (e (some k)).symm
      (sg (pt fun k => ξ k (f k)) (pt fun k => ξ k (g k)) τ (some k)) =
      Γa (i k) ((f k).1 + (τ : ℝ) * ((g k).1 - (f k).1),
        (f k).2 + (τ : ℝ) * ((g k).2 - (f k).2)) := fun f g τ k => by
    show (eb k).symm ((1 - (τ : ℝ)) • ξ k (f k) + (τ : ℝ) • ξ k (g k)) = _
    rw [hξaff, hξ]
    congr 1
    ext <;> simp <;> ring
  have hxM1 : ∀ k, ‖xM k‖ < 1 := fun k => by
    rcases k with _ | k <;> simp [hxM, hpt]
    exact hξ1 k _ (hαI k).1
  have hxN1 : ∀ k, ‖xN k‖ < 1 := fun k => by
    rcases k with _ | k <;> simp [hxN, hpt]
    exact hξ1 k _ (hαI k).2.1
  have hq1 : ∀ Q k, ‖q Q k‖ < 1 := fun Q k => by
    rcases k with _ | k <;> simp [hq, hpt]
    exact hnorm k Q
  have hqs : ∀ Q k, (e (some k)).symm (q Q (some k)) = Γa (i k) (U Q k, (sy Q : ℝ) * h) :=
    fun Q k => hξ k _
  have hqn : ∀ Q, (e none).symm (q Q none) = z := fun Q => he₀z
  have hcMs : ∀ Q (τ : I) k, (e (some k)).symm (sg xM (q Q) τ (some k)) =
      Γa (i k) (α k + (τ : ℝ) * (U Q k - α k), (τ : ℝ) * ((sy Q : ℝ) * h)) := fun Q τ k =>
    (hsgs _ _ τ k).trans (by simp)
  have hcNs : ∀ Q (τ : I) k, (e (some k)).symm (sg xN (q Q) τ (some k)) =
      Γa (i k) (β k + (τ : ℝ) * (U Q k - β k), (τ : ℝ) * ((sy Q : ℝ) * h)) := fun Q τ k =>
    (hsgs _ _ τ k).trans (by simp)
  have hc₀₃s : ∀ (τ : I) k, (e (some k)).symm (sg (q 0) (q 3) τ (some k)) =
      Γa (i k) (u₀ k + (τ : ℝ) * (u₁ k - u₀ k), h) := fun τ k =>
    (hsgs _ _ τ k).trans (by simp [hU, hsy])
  -- the radius
  obtain ⟨ρ₀, hρ₀, hρn, hρa, hρb, hρc⟩ : ∃ ρ₀ > 0,
      (∀ k, ‖xM (some k)‖ + ρ₀ ≤ 1 ∧ ‖xN (some k)‖ + ρ₀ ≤ 1) ∧
      (∀ k u, ‖u - xM (some k)‖ < ρ₀ → ∀ j t (s : ℤ), s = 1 ∨ s = -1 →
        Γa j (t, s * (2 * h)) ≠ (eb k).symm u) ∧
      (∀ Q j t k u, ‖u - xM (some k)‖ < ρ₀ → Γb j (t, (sb Q j : ℝ) * H) ≠ (eb k).symm u) ∧
      ∀ Q, Q = 1 ∨ Q = 2 → ∀ j t k u, ‖u - xN (some k)‖ < ρ₀ →
        Γc j (t, (sc Q j : ℝ) * H) ≠ (eb k).symm u := by
    have e₁ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        ∀ k, ‖xM (some k)‖ + ρ ≤ 1 ∧ ‖xN (some k)‖ + ρ ≤ 1 := eventually_all.2 fun k => by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 (hxM1 (some k)))),
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 (hxN1 (some k))))] with ρ h₁ h₂
      rw [mem_Iio] at h₁ h₂
      constructor <;> linarith
    have e₂ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ k j (b : Bool), ∀ u, ‖u - xM (some k)‖ < ρ → ∀ t,
        Γa j (t, (if b then 1 else -1 : ℝ) * (2 * h)) ≠ (eb k).symm u :=
      eventually_all.2 fun k => eventually_all.2 fun j => eventually_all.2 fun b =>
        eventually_radius_line_ne (hΓa j) (hebc k) fun t e => by
          have habs : |(if b then 1 else -1 : ℝ) * (2 * h)| = 2 * h := by
            cases b <;> simp [abs_of_pos hh0]
          have := (hainj j k t _ (α k) 0 habs.le (by simp) (e.symm.trans (hξ k _))).2
          rw [this, abs_zero] at habs
          linarith
    have e₃ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ Q j k, ∀ u, ‖u - xM (some k)‖ < ρ → ∀ t,
        Γb j (t, (sb Q j : ℝ) * H) ≠ (eb k).symm u :=
      eventually_all.2 fun Q => eventually_all.2 fun j => eventually_all.2 fun k =>
        eventually_radius_line_ne (hΓb j) (hebc k) fun t e => by
          obtain ⟨habs, hne⟩ := abs_signed (hsb1 Q j) hH0
          refine hsegB Q (mem_univ _) k 0 (left_mem_Icc.2 zero_le_one) j t _
            (habs.le.trans hHη.1) (fun hjk => ⟨?_, Or.inr hne⟩) ?_
          · exact (abs_le_and_nonneg_of_mem_uIcc (hsb1 Q k) hH0.le (hjk ▸ right_mem_uIcc)).2
          · simpa [hξ, hxM, hpt] using e
    have e₄ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ Q j k, ∀ u, ‖u - xN (some k)‖ < ρ → Q = 1 ∨ Q = 2 →
        ∀ t, Γc j (t, (sc Q j : ℝ) * H) ≠ (eb k).symm u :=
      eventually_all.2 fun Q => eventually_all.2 fun j => eventually_all.2 fun k => by
        by_cases hQ : Q = 1 ∨ Q = 2
        swap
        · exact Eventually.of_forall fun ρ u _ h' => absurd h' hQ
        refine (eventually_radius_line_ne (hΓc j) (hebc k) (x := xN (some k)) fun t e => ?_).mono
          fun ρ g u hu _ => g u hu
        obtain ⟨habs, hne⟩ := abs_signed (hsc1 Q j) hH0
        refine hsegC Q hQ k 0 (left_mem_Icc.2 zero_le_one) j t _
          (habs.le.trans hHη.2) (fun hjk => ⟨?_, Or.inr hne⟩) ?_
        · exact (abs_le_and_nonneg_of_mem_uIcc (hsc1 Q k) hH0.le (hjk ▸ right_mem_uIcc)).2
        · simpa [hξ, hxN, hpt] using e
    obtain ⟨ρ, h0, h1, h2, h3, h4⟩ :=
      (eventually_mem_nhdsWithin.and (e₁.and (e₂.and (e₃.and e₄)))).exists
    refine ⟨ρ, h0, h1, fun k u hu j t s hs => ?_, fun Q j t k u hu => h3 Q j k u hu t,
      fun Q hQ j t k u hu => h4 Q j k u hu hQ t⟩
    rcases hs with rfl | rfl
    · simpa using h2 k j true u hu t
    · simpa using h2 k j false u hu t
  set ρ : Option (Fin n) → ℝ := fun k => k.elim (1 / 2) fun _ => ρ₀ with hρ
  have hstrip : ∀ k, ∀ p ∈ closedDisc e (some k), ∃ r y, |y| ≤ ε ∧ p = Γa (i k) (r, y) := by
    rintro k _ ⟨u, hu, rfl⟩
    exact hebstrip k u (mem_closedBall_zero_iff.1 hu)
  have hnone : ∀ {u}, ‖u‖ ≤ 1 → u ∈ closedBall (0 : ℂ) 1 := fun h => mem_closedBall_zero_iff.2 h
  have haclear : ∀ (j : Fin n) (t : ℝ) (s : ℤ), s = 1 ∨ s = -1 → ∀ Q k,
      (∀ r, Γa j (t, s * (2 * h)) ≠ (e k).symm (sg xM (q Q) r k)) ∧
      ∀ u, ‖u - xM k‖ < ρ k → ‖u‖ ≤ 1 → Γa j (t, s * (2 * h)) ≠ (e k).symm u := by
    intro j t s hs Q
    obtain ⟨habs, hne⟩ := abs_signed hs (show 0 < 2 * h by linarith)
    rintro (_ | k)
    · refine ⟨fun r => he₀a _ (hnone (hsgn _ _ hxM1 (hq1 Q) r none).le) j t _ ?_,
        fun u _ hu => he₀a u (hnone hu) j t _ ?_⟩ <;> rw [habs] <;> linarith
    · refine ⟨fun r e' => ?_, fun u hu _ => hρa k u hu j t s hs⟩
      rw [hcMs] at e'
      obtain ⟨hy, hy1⟩ := hsyh Q r r.2
      have := (hainj j k t _ _ _ habs.le hy1 e').2
      rw [← this, habs] at hy
      linarith
  refine ⟨e, q, xM, xN, ρ, fun Q => sg xM (q Q), fun Q => sg xN (q Q), sg (q 0) (q 3), h, 2 * h, H,
    sa, sb, sc, ⟨hh0, hhδ⟩, ⟨by linarith, by linarith⟩, ⟨hH0, hH4⟩, ?_, ?_, ?_,
    ⟨he₀z, rfl, rfl⟩, fun k => ⟨?_, ?_, fun r hr => ?_⟩, ?_, ?_, hqn, fun Q k => ?_,
    fun Q => hsgn _ _ hxM1 (hq1 Q), fun Q => (hsg0 _ _).1, fun Q => (hsg0 _ _).2,
    fun Q _ => ⟨hsgn _ _ hxN1 (hq1 Q), hsg0 _ _⟩, hsgn _ _ (hq1 0) (hq1 3), (hsg0 _ _).1,
    (hsg0 _ _).2, ?_, fun Q j => ⟨hsa1 Q j, hsb1 Q j, hsc1 Q j⟩,
    fun j => ⟨by simp [hsa, hsy], hsums j⟩, ?_, ?_⟩
  · rintro (_ | k)
    exacts [he₀, heb k]
  · rintro (_ | k) (_ | l) hkl
    · exact absurd rfl hkl
    · refine Set.disjoint_left.2 fun p hp hp' => ?_
      obtain ⟨u, hu, rfl⟩ := hp
      obtain ⟨r, y, hy, e'⟩ := hstrip l _ hp'
      exact he₀a u hu _ _ _ (by linarith) e'.symm
    · refine Set.disjoint_right.2 fun p hp hp' => ?_
      obtain ⟨u, hu, rfl⟩ := hp
      obtain ⟨r, y, hy, e'⟩ := hstrip k _ hp'
      exact he₀a u hu _ _ _ (by linarith) e'.symm
    · refine Set.disjoint_left.2 fun p hp hp' => hkl ?_
      obtain ⟨r, y, hy, rfl⟩ := hstrip k _ hp
      obtain ⟨r', y', hy', e'⟩ := hstrip l _ hp'
      rw [i.injective (hΓad _ _ (r, y) (r', y') (by linarith) (by linarith) e')]
  · rintro p hp (_ | k) hpk
    · obtain ⟨u, hu, rfl⟩ := hpk
      exact he₀K u hu (Or.inr (Or.inr hp))
    · obtain ⟨r, y, hy, rfl⟩ := hstrip k _ hpk
      exact hεZ _ _ hp r y hy rfl
  · exact (hξ k _).trans (hΓa₀ _ _).symm
  · exact (hξ k _).trans (hΓa₀ _ _).symm
  · exact ⟨ξ k (r, 0), mem_ball_zero_iff.2
      (hξ1 k r (uIcc_subset_uIcc (hαI k).1 (hαI k).2.1 hr)), (hξ k (r, 0)).trans (hΓa₀ _ _).symm⟩
  · rintro (_ | k)
    · norm_num [hρ, hxM, hxN, hpt]
    · exact ⟨hρ₀, hρn k⟩
  · rintro Q (_ | k)
    · rw [hqn]; exact hz
    rw [hqs]
    obtain ⟨hy, hy1⟩ := hsyh Q 1 (right_mem_Icc.2 zero_le_one)
    rw [one_mul] at hy hy1
    rintro ((h' | h') | h')
    · obtain ⟨j, w, hw⟩ := mem_iUnion.1 h'
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      have := (hainj j k t 0 _ _ (by simp; linarith) hy1 ((hΓa₀ j t).symm.trans hw)).2
      rcases hsy1 Q with e' | e' <;> rw [e'] at this <;> linarith
    · obtain ⟨j, w, hw⟩ := mem_iUnion.1 h'
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      refine hsegB Q (mem_univ _) k 1 (right_mem_Icc.2 zero_le_one) j t 0 (by simp [hηb.le])
        (fun _ => ⟨by simp, Or.inl one_ne_zero⟩) ?_
      rw [← hΓb₀, hw]
      simp
    · obtain ⟨j, w, hw⟩ := mem_iUnion.1 h'
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      have h₀ := h03 k 0 (left_mem_Icc.2 zero_le_one) j t
      have h₁ := h03 k 1 (right_mem_Icc.2 zero_le_one) j t
      have h₂ := fun hQ => hsegC Q hQ k 1 (right_mem_Icc.2 zero_le_one) j t 0
        (by simp [hηc.le]) (fun _ => ⟨by simp, Or.inl one_ne_zero⟩)
      rw [← hΓc₀, hw] at h₀ h₁ h₂
      fin_cases Q <;> simp [hU, hsy] at h₀ h₁ h₂
  · rw [hqs]
    fin_cases Q <;> simp [hU, hsy]
  · rintro j w τ (_ | k) ew
    · refine hzf.2.2 (mem_iUnion.2 ⟨j, w, ?_⟩)
      rw [ew]
      simp [hsg, hq, hpt, he, he₀z]
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      rw [hc₀₃s, hΓc₀] at ew
      exact h03 k τ τ.2 j t ew.symm
  · intro G h₀ s x cp Q hG j t
    rcases hG with hG | ⟨hG, hQ⟩
    · rcases hG with hG | hG
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : G = Γa ∧ h₀ = 2 * h ∧ s = sa ∧ x = xM ∧
            cp = fun Q => sg xM (q Q) := by simpa [Prod.ext_iff] using hG
        refine ⟨fun v hv => ?_, fun k => haclear j t _ (hsa1 Q j) Q k⟩
        obtain ⟨hv', hsv⟩ := abs_le_and_nonneg_of_mem_uIcc (hsa1 Q j) (by linarith) hv
        refine ⟨fun hp => hεZ j _ hp t v (by linarith) rfl, ?_⟩
        rintro (_ | k) e'
        · exact he₀a 0 (by simp) j t v (by linarith) (e'.trans ((hqn Q).trans he₀z.symm))
        · rw [hqs] at e'
          have hy := (hsyh Q 1 (right_mem_Icc.2 zero_le_one)).2
          rw [one_mul] at hy
          obtain rfl := (hainj j k t v _ _ hv' hy e').2
          simp only [hsa, Int.cast_neg] at hsv
          rcases hsy1 Q with e₁ | e₁ <;> rw [e₁] at hsv <;> linarith
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : G = Γb ∧ h₀ = H ∧ s = sb ∧ x = xM ∧
            cp = fun Q => sg xM (q Q) := by simpa [Prod.ext_iff] using hG
        exact line_clear (Γ := fun k => Γa (i k)) (fun r => (hsgn _ _ hxM1 (hq1 Q) r none).le)
          (hsg0 _ _).2 (hcMs Q) (hsb1 Q) hH0 hHη.1 (hsegB Q (mem_univ _)) hHB
          (fun j t k u hu => hρb Q j t k u hu) j t
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : G = Γc ∧ h₀ = H ∧ s = sc ∧ x = xN ∧
          cp = fun Q => sg xN (q Q) := by simpa [Prod.ext_iff] using hG
      exact line_clear (Γ := fun k => Γa (i k)) (fun r => (hsgn _ _ hxN1 (hq1 Q) r none).le)
        (hsg0 _ _).2 (hcNs Q) (hsc1 Q) hH0 hHη.2 (hsegC Q hQ) hHC
        (fun j t k u hu => hρc Q hQ j t k u hu) j t
  · rintro Q (_ | k)
    · exact Or.inl (by rw [hqn, hPz])
    obtain ⟨hy, hy1⟩ := hsyh Q 1 (right_mem_Icc.2 zero_le_one)
    rw [one_mul] at hy hy1
    refine Or.inr ⟨i k, ?_, fun p hp => ?_, ?_, fun s hs t => ?_⟩
    · rw [hqs]
      exact ⟨_, ⟨mem_univ _, abs_lt.1 (by linarith)⟩, rfl⟩
    · rintro ⟨⟨r, v⟩, ⟨-, hv⟩, e'⟩
      exact hεZ _ p hp r v ((abs_le.2 hv).trans (by linarith)) e'
    · rintro (_ | l) hl ⟨⟨r, v⟩, ⟨-, hv⟩, e'⟩
      · exact he₀a 0 (by simp) _ r v ((abs_le.2 hv).trans (by linarith))
          (e'.trans ((hqn Q).trans he₀z.symm))
      · rw [hqs] at e'
        have hy' := (hsyh Q 1 (right_mem_Icc.2 zero_le_one)).2
        rw [one_mul] at hy'
        exact hl (by rw [i.injective (hainj _ l r v _ _ (abs_le.2 hv) hy' e').1])
    · exact haclear _ t s hs Q

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
