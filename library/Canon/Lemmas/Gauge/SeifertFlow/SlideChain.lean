/-
The cost of a slide from segments without and with one crossing.
-/
import Canon.Lemmas.Gauge.SeifertFlow.FibreCurvature

/-!
# The cost of a slide

Along a slide the fibre component of the first line of the right factor falls by one. A flat
connection in the left factor may first be moved to the configuration of its lines, since no
difference of fibre components is an integer there. The slide then has one crossing for the left
configuration and one for the zero form, each in the first column, and the two counts differ by
twice the sum of the steps.

The costs of segments without and with one crossing are hypotheses here.

## Main definitions and results

* `Gauge.SeifertFlow.HasZeroFlows`, `Gauge.SeifertFlow.HasCrossingFlows`: the two costs.
* `Gauge.SeifertFlow.eventually_slide_eq`: the cost of a slide.
-/

open Set Filter Manifold3.SeifertBlocks
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {α β a b : Fin 3 → ℤ}

/-- Configurations of the same lines are affine in the fibre components. -/
theorem lineForm_segment (n : Fin 3 → Fin 2 → ℤ) (c c' : Fin 2 → ℝ) (t : ℝ) :
    lineForm α β n c + t • (lineForm α β n c' - lineForm α β n c) =
      lineForm α β n (c + t • (c' - c)) := by
  funext p
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, _root_.add_apply, _root_.smul_apply,
    _root_.sub_apply, lineForm_apply, ← map_sub, ← map_smul, ← map_add]
  congr 1
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Forms constant along the fibre with the same components form an affine space. -/
theorem IsFibreConstant.segment {n : Fin 3 → Fin 2 → ℤ} {c : Fin 2 → ℝ}
    {D D' : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} (h : IsFibreConstant α β n c D)
    (h' : IsFibreConstant α β n c D') (t : ℝ) :
    IsFibreConstant α β n c (D + t • (D' - D)) where
  contDiffOn := h.contDiffOn.add ((h'.contDiffOn.sub h.contDiffOn).const_smul t)
  invariant φ ψ z hz := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, h.invariant φ ψ z hz,
      h'.invariant φ ψ z hz]
  skew p hp v := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, _root_.add_apply, _root_.smul_apply,
      _root_.sub_apply, star_add, star_smul, star_sub, h.skew p hp v, h'.skew p hp v, star_trivial]
    module
  fibre p hp := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, _root_.add_apply, _root_.smul_apply,
      _root_.sub_apply, h.fibre p hp, h'.fibre p hp, sub_self, smul_zero, add_zero]
  nearCusp i := by
    obtain ⟨s, hs, hD⟩ := h.nearCusp i
    obtain ⟨s', hs', hD'⟩ := h'.nearCusp i
    refine ⟨min s s', lt_min hs hs', fun p hp hps => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      hD p hp (hps.trans_le (min_le_left _ _)), hD' p hp (hps.trans_le (min_le_right _ _)),
      sub_self, smul_zero, add_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {X : Type*} {S : X → Type*} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
  {g : X → Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- Segments of pairs without integral difference of fibre components cost nothing near `l`. -/
def HasZeroFlows (B : Manifold3.SeifertBlocks o α β a b) (l : Filter X)
    (R : ∀ x, RegularRealisation MatrixValues (g x) o (S x)) : Prop :=
  ∀ (n n' : Fin 3 → Fin 2 → ℤ) (G H : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (D₀ D₁ E₀ E₁ : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (c₀ c₁ d₀ d₁ : Fin 2 → ℝ)
    (f₀ f₁ e₀ e₁ : skewHermitianForms (𝓡 3) M),
    IsPantsFrame α β a b n G → IsPantsFrame α β a b n' H →
    HasReading B G D₀ f₀.1 → HasReading B G D₁ f₁.1 →
    HasReading B H E₀ e₀.1 → HasReading B H E₁ e₁.1 →
    (∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → D₀ p (1, 0) = imagDiag c₀ ∧ D₁ p (1, 0) = imagDiag c₁ ∧
      E₀ p (1, 0) = imagDiag d₀ ∧ E₁ p (1, 0) = imagDiag d₁) →
    (∀ t : ℝ, IsFibreFlat B (f₀ + t • (f₁ - f₀)).1 ∧ IsFibreFlat B (e₀ + t • (e₁ - e₀)).1) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j (k : ℤ),
      (c₀ i + t * (c₁ i - c₀ i)) - (d₀ j + t * (d₁ j - d₀ j)) ≠ k) →
    ∀ᶠ x in l, (R x).family.flow (matrixPair (𝓡 3) M (f₀, e₀)) (matrixPair (𝓡 3) M (f₁, e₁)) = 0

/-- A segment along which the first fibre component of the right configuration falls by a half
through an integral difference from both left components costs near `l` twice the counts of the
two lines of the first column. -/
def HasCrossingFlows (B : Manifold3.SeifertBlocks o α β a b) (l : Filter X)
    (R : ∀ x, RegularRealisation MatrixValues (g x) o (S x)) : Prop :=
  ∀ (n n' : Fin 3 → Fin 2 → ℤ) (G H : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ) (d : Fin 2 → ℝ)
    (k : ℤ) (f e₀ e₁ : skewHermitianForms (𝓡 3) M),
    IsPantsFrame α β a b n G → IsPantsFrame α β a b n' H →
    c - d 0 = k → (∀ k' : ℤ, c - d 1 ≠ k') →
    HasReading B G (lineForm α β n fun _ => c) f.1 →
    HasReading B H (lineForm α β n' (d + ![1 / 4, 0])) e₀.1 →
    HasReading B H (lineForm α β n' (d - ![1 / 4, 0])) e₁.1 →
    ∀ᶠ x in l, (R x).family.flow (matrixPair (𝓡 3) M (f, e₀)) (matrixPair (𝓡 3) M (f, e₁)) =
      2 * ∑ l, ∑ i, floorCeil (β l) (n l i - n' l 0 + k * α l)

variable {B : Manifold3.SeifertBlocks o α β a b} {l : Filter X}
  {R : ∀ x, RegularRealisation MatrixValues (g x) o (S x)}
  (hz : HasZeroFlows B l R) (hc : HasCrossingFlows B l R) (hβ : ∀ i, 1 ≤ β i)

/-- A number whose distance to `τ` is less than one and not zero is no integer further. -/
theorem sub_ne_intCast {c c₀ τ s : ℝ} {k : ℤ} (hk : c - (c₀ - τ) = k) (hlt : |s - τ| < 1)
    (hne : s ≠ τ) (k' : ℤ) : c - (c₀ - s) ≠ k' := fun he => by
  have hkk : ((k' - k : ℤ) : ℝ) = s - τ := by push_cast; linarith
  have h0 : k' - k = 0 := Int.abs_lt_one_iff.1 <| by
    rw [← hkk] at hlt
    exact_mod_cast hlt
  rw [h0, Int.cast_zero] at hkk
  exact hne (by linarith)

include hz in
/-- A part of a slide without crossing costs nothing. -/
theorem eventually_flow_side {n n' : Fin 3 → Fin 2 → ℤ}
    {G H : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsPantsFrame α β a b n G)
    (hH : IsPantsFrame α β a b n' H) {c c₀ u w : ℝ} (hne : ∀ k' : ℤ, c - c₀ ≠ k')
    (huw : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k' : ℤ, c - (c₀ - (u + t * (w - u))) ≠ k')
    {f y y' : skewHermitianForms (𝓡 3) M} (hf : HasReading B G (lineForm α β n fun _ => c) f.1)
    (hy : HasReading B H (lineForm α β n' ![c₀ - u, c₀]) y.1)
    (hy' : HasReading B H (lineForm α β n' ![c₀ - w, c₀]) y'.1) :
    ∀ᶠ x in l, (R x).family.flow (matrixPair (𝓡 3) M (f, y)) (matrixPair (𝓡 3) M (f, y')) = 0 := by
  refine hz n n' G H _ _ _ _ (fun _ => c) (fun _ => c) ![c₀ - u, c₀] ![c₀ - w, c₀] f f y y'
    hG hH hf hf hy hy'
    (fun p _ => ⟨lineForm_fibre p, lineForm_fibre p, lineForm_fibre p, lineForm_fibre p⟩)
    (fun t => ⟨by simpa using IsFibreFlat.of_lineForm hG hf, ?_⟩) fun t ht i j k' => ?_
  · refine IsFibreFlat.of_lineForm hH (c := ![c₀ - u, c₀] + t • (![c₀ - w, c₀] - ![c₀ - u, c₀])) ?_
    rw [← lineForm_segment]
    exact hy.segment hy' t
  · fin_cases j
    · intro he
      refine huw t ht k' ?_
      simp at he
      linarith
    · simpa using hne k'

include hz hc hβ in
/-- The flow along a slide of the right factor against a configuration with scalar fibre
component `c`, if `c - c₀` is no integer and `c - (c₀ - τ)` is `k`. -/
theorem eventually_flow_slide {n n' : Fin 3 → Fin 2 → ℤ}
    {G H : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsPantsFrame α β a b n G)
    (hH : IsPantsFrame α β a b n' H) {c c₀ τ : ℝ} {k : ℤ} (hτ : τ ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (hk : c - (c₀ - τ) = k) (hne : ∀ k' : ℤ, c - c₀ ≠ k')
    {f e e' : skewHermitianForms (𝓡 3) M} (hf : HasReading B G (lineForm α β n fun _ => c) f.1)
    (he : HasReading B H (lineForm α β n' ![c₀ - 0, c₀]) e.1)
    (he' : HasReading B H (lineForm α β n' ![c₀ - 1, c₀]) e'.1) :
    ∀ᶠ x in l, (R x).family.flow (matrixPair (𝓡 3) M (f, e)) (matrixPair (𝓡 3) M (f, e')) =
      2 * ∑ l, ∑ i, floorCeil (β l) (n l i - n' l 0 + k * α l) := by
  have e0 : ![c₀ - τ, c₀] + ![1 / 4, 0] = ![c₀ - (τ - 1 / 4), c₀] := by simp; ring
  have e1 : ![c₀ - τ, c₀] - ![1 / 4, 0] = ![c₀ - (τ + 1 / 4), c₀] := by simp; ring
  obtain ⟨e₀, he₀⟩ := exists_hasReading_lineForm (B := B) hβ hH (![c₀ - τ, c₀] + ![1 / 4, 0])
  obtain ⟨e₁, he₁⟩ := exists_hasReading_lineForm (B := B) hβ hH (![c₀ - τ, c₀] - ![1 / 4, 0])
  filter_upwards [eventually_flow_side hz hG hH hne (fun t ht => sub_ne_intCast hk
        (abs_lt.2 ⟨by nlinarith [ht.1, hτ.1, hτ.2], by nlinarith [ht.2, hτ.1]⟩)
        (by nlinarith [ht.2, hτ.1])) hf he (e0 ▸ he₀),
    hc n n' G H c ![c₀ - τ, c₀] k f e₀ e₁ hG hH (by simpa using hk)
      (fun k' => by simpa using hne k') hf he₀ he₁,
    eventually_flow_side hz hG hH hne (fun t ht => sub_ne_intCast hk
        (abs_lt.2 ⟨by nlinarith [ht.1, hτ.2], by nlinarith [ht.2, hτ.1, hτ.2]⟩)
        (by nlinarith [ht.1, hτ.2])) hf (e1 ▸ he₁) he'] with x h1 h2 h3
  have a1 := (R x).family.flow_add_flow (matrixPair (𝓡 3) M (f, e)) (matrixPair (𝓡 3) M (f, e₀))
    (matrixPair (𝓡 3) M (f, e₁))
  have a2 := (R x).family.flow_add_flow (matrixPair (𝓡 3) M (f, e)) (matrixPair (𝓡 3) M (f, e₁))
    (matrixPair (𝓡 3) M (f, e'))
  linarith

/-- A defect difference from four flows. -/
theorem matrixDefect_sub_of_flows {x : X} {A A' y y' : skewHermitianForms (𝓡 3) M} {p q : ℤ}
    (h₁ : (R x).family.flow (matrixPair (𝓡 3) M (A, y)) (matrixPair (𝓡 3) M (A', y)) = 0)
    (h₂ : (R x).family.flow (matrixPair (𝓡 3) M (A, y')) (matrixPair (𝓡 3) M (A', y')) = 0)
    (h₃ : (R x).family.flow (matrixPair (𝓡 3) M (A', y)) (matrixPair (𝓡 3) M (A', y')) = p)
    (h₄ : (R x).family.flow (matrixPair (𝓡 3) M (0, y)) (matrixPair (𝓡 3) M (0, y')) = q) :
    matrixDefect (R x) A y' - matrixDefect (R x) A y = p - q := by
  rw [matrixDefect_sub, h₄]
  have a1 := (R x).family.flow_add_flow (matrixPair (𝓡 3) M (A, y)) (matrixPair (𝓡 3) M (A', y))
    (matrixPair (𝓡 3) M (A', y'))
  have a2 := (R x).family.flow_add_flow (matrixPair (𝓡 3) M (A, y)) (matrixPair (𝓡 3) M (A, y'))
    (matrixPair (𝓡 3) M (A', y'))
  linarith

include hz hc hβ in
/-- **The cost of a slide.** -/
theorem eventually_slide_eq {u : Fin 3 → ℕ} {m : ℕ} (hm : m ≤ 1)
    {G₁ : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    {A : skewHermitianForms (𝓡 3) M}
    (hG₁ : IsPantsFrame α β a b (lineInt α fun i => ((u i : ℤ) + m, -(u i : ℤ))) G₁)
    (hD : IsFibreConstant α β (lineInt α fun i => ((u i : ℤ) + m, -(u i : ℤ)))
      (fun _ => (m : ℝ) / 2) D)
    (hA : HasReading B G₁ D A.1) (k : Fin 3 → ℤ × ℤ) (G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (f f' : skewHermitianForms (𝓡 3) M) (hG : IsPantsFrame α β a b (lineInt α k) G)
    (hf : HasReading B G (lineForm α β (lineInt α k) fun _ => (2 * (m : ℝ) - 1) / 4) f.1)
    (hf' : HasReading B G (lineForm α β (lineInt α k)
      ((fun _ => (2 * (m : ℝ) - 1) / 4) - ![1, 0])) f'.1) :
    ∀ᶠ x in l, matrixDefect (R x) A f' - matrixDefect (R x) A f =
      2 * ∑ i, slideStep (β i) (-α i) (u i) m (k i).1 := by
  set n₁ := lineInt α fun i => ((u i : ℤ) + m, -(u i : ℤ)) with hn₁
  obtain ⟨A', hA'⟩ := exists_hasReading_lineForm (B := B) hβ hG₁ fun _ => (m : ℝ) / 2
  obtain ⟨z, -, hzr, -⟩ := exists_scalarForm (B := B) hβ 0
  have hz0 : z = 0 := Subtype.ext <| HasReading.unique hβ hzr (g := fun _ => 1) (fun p hp v => by
    simp [gaugeForm_apply, lineForm_zero_const]) z.2.1 Manifold.isSmoothForm_zero
  subst hz0
  -- the connection may be replaced by the configuration of its lines
  have hmove : ∀ {d : Fin 2 → ℝ} {y : skewHermitianForms (𝓡 3) M},
      HasReading B G (lineForm α β (lineInt α k) d) y.1 → (∀ j (k' : ℤ), (m : ℝ) / 2 - d j ≠ k') →
      ∀ᶠ x in l, (R x).family.flow (matrixPair (𝓡 3) M (A, y)) (matrixPair (𝓡 3) M (A', y)) = 0 :=
    fun {d y} hy hne => by
      refine hz n₁ _ G₁ G _ _ _ _ (fun _ => (m : ℝ) / 2) (fun _ => (m : ℝ) / 2) d d A A' y y
        hG₁ hG hA hA' hy hy
        (fun p hp => ⟨hD.fibre p hp, lineForm_fibre p, lineForm_fibre p, lineForm_fibre p⟩)
        (fun t => ⟨IsFibreFlat.of_isFibreConstant hG₁
          (hD.segment (isFibreConstant_lineForm _ _) t) (hA.segment hA' t),
          by simpa using IsFibreFlat.of_lineForm hG hy⟩) fun t _ i j k' => ?_
      simpa using hne j k'
  have hint : ∀ {r : ℝ}, 0 < r → r < 1 → ∀ k' : ℤ, r ≠ k' := fun h0 h1 k' he => by
    rw [he] at h0 h1
    norm_cast at h0 h1
    omega
  set c₀ : ℝ := (2 * (m : ℝ) - 1) / 4 with hc₀
  have hq : ∀ k' : ℤ, (m : ℝ) / 2 - c₀ ≠ k' := fun k' => by
    rw [show (m : ℝ) / 2 - c₀ = 1 / 4 by rw [hc₀]; ring]
    exact hint (by norm_num) (by norm_num) k'
  have ec : ((fun _ => c₀) : Fin 2 → ℝ) = ![c₀ - 0, c₀] := by
    funext j; fin_cases j <;> simp
  have ec' : ((fun _ => c₀) - ![1, 0] : Fin 2 → ℝ) = ![c₀ - 1, c₀] := by
    funext j; fin_cases j <;> simp
  have hq' : ∀ j (k' : ℤ), (m : ℝ) / 2 - ![c₀ - 1, c₀] j ≠ k' := fun j k' he => by
    fin_cases j
    · refine hq (k' - 1) ?_
      simp at he
      push_cast
      linarith
    · exact hq k' (by simpa using he)
  rw [ec'] at hf'
  have hf0 := ec ▸ hf
  obtain ⟨τ, k₀, hτ, hk₀, hk₀', harith⟩ : ∃ (τ : ℝ) (k₀ : ℤ), τ ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
      (0 : ℝ) - (c₀ - τ) = k₀ ∧ (∀ k' : ℤ, (0 : ℝ) - c₀ ≠ k') ∧
      ∀ v : ℤ, k₀ * v = (1 - (m : ℤ)) * v := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · exact ⟨3 / 4, 1, by norm_num, by norm_num [hc₀], fun k' => by
        rw [show (0 : ℝ) - c₀ = 1 / 4 by norm_num [hc₀]]
        exact hint (by norm_num) (by norm_num) k', fun v => by simp⟩
    · exact ⟨1 / 4, 0, by norm_num, by norm_num [hc₀], fun k' he =>
        hint (r := (1 : ℝ) / 4) (by norm_num) (by norm_num) (-k')
          (by norm_num [hc₀] at he; push_cast; linarith), fun v => by simp⟩
  filter_upwards [hmove hf (fun _ => hq), hmove hf' hq',
    eventually_flow_slide hz hc hβ hG₁ hG (τ := 3 / 4) (k := 1) (by norm_num)
      (by rw [hc₀]; push_cast; ring) hq hA' hf0 hf',
    eventually_flow_slide hz hc hβ IsPantsFrame.one hG hτ hk₀ hk₀' hzr hf0 hf']
    with x h1 h2 h3 h4
  rw [matrixDefect_sub_of_flows h1 h2 h3 h4, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => ?_)
  simp [Fin.sum_univ_two, slideStep, hn₁, lineInt, harith, -floorCeil_neg]
  ring_nf

end Gauge.SeifertFlow

end
