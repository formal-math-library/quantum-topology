/-
Resolutions of singular long knots along isotopies.
-/
import Canon.GaussDiagram.Formula.LongKnot
import Canon.Lemmas.GaussDiagram.Descending.Heights
import Canon.Lemmas.Analysis.CrossGermMatch
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Resolutions along isotopies of singular long knots

A resolution of a singular long knot is a long knot with the same projection that has the same
order of heights at every other coincidence of the projection and a chosen upper branch at each
double point.  Two such are isotopic.  They exist for a whole family at once: small bumps of the
height at the first parameters of the double points serve all members.  So an invariant of long
knots takes the same value on the corresponding resolutions of isotopic singular long knots.

## Main definitions and results

* `Descending.IsResolved`: resolutions.
* `Descending.apply_eq_of_isotopic`: invariance of the values on resolutions.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Descending

/-- A point of the plane as a point of Euclidean two-space. -/
def toPlane (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x.1, x.2]

/-- The map `toPlane` is injective. -/
theorem toPlane_injective : Function.Injective toPlane := fun x y h => by
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
  exact Prod.ext (by simpa [toPlane] using h0) (by simpa [toPlane] using h1)

/-- The point over `x` at the height `h`. -/
def toSpace (x : ℝ × ℝ) (h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x.1, x.2, h]

/-- A smooth point of the plane and a smooth height give a smooth point of space. -/
theorem contDiff_toSpace {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {f : α → ℝ × ℝ}
    {h : α → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun a => toSpace (f a) (h a) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [toSpace] using hf.fst
  · simpa [toSpace] using hf.snd
  · simpa [toSpace] using hh

/-- The vertical projection of `toSpace x h` is `toPlane x`. -/
theorem proj_toSpace (x : ℝ × ℝ) (h : ℝ) : Diagram.vertProj (toSpace x h) = toPlane x := by
  ext i; fin_cases i <;> simp [toSpace, toPlane, Diagram.vertProj]

variable {k : ℕ} {ε : Fin k → ℝ} {M : ℝ}

/-- The long knot `K` resolves `γ`, the first branch of the double point `i` being upper exactly if
`ov i` holds. -/
structure IsResolved (γ : LongCurve k) (ov : Fin k → Bool) (K : Knot.LongKnot) : Prop where
  /-- The projection is that of the singular knot. -/
  proj_eq : ∀ t, K.proj t = toPlane (γ.proj t)
  /-- The upper branch at a double point. -/
  pair : ∀ i, if ov i then K (γ.times.R i) 2 < K (γ.times.L i) 2
    else K (γ.times.L i) 2 < K (γ.times.R i) 2
  /-- The order of the heights elsewhere. -/
  lt_of_lt : ∀ t s, γ.proj t = γ.proj s → γ.height t < γ.height s → K t 2 < K s 2
  /-- Where the projection stops the height moves in the same direction. -/
  deriv_mul_pos : ∀ t, deriv γ.proj t = 0 → 0 < deriv γ.height t * deriv (fun u => K u 2) t

/-- The conditions on a height to give a resolution of the given kind. -/
structure IsResolvingHeight (γ : LongCurve k) (ov : Fin k → Bool) (h : ℝ → ℝ) : Prop where
  /-- The upper branch at a double point. -/
  pair : ∀ i, if ov i then h (γ.times.R i) < h (γ.times.L i)
    else h (γ.times.L i) < h (γ.times.R i)
  /-- The order of the heights elsewhere. -/
  lt_of_lt : ∀ t s, γ.proj t = γ.proj s → γ.height t < γ.height s → h t < h s
  /-- Where the projection stops the height moves in the same direction. -/
  deriv_mul_pos : ∀ t, deriv γ.proj t = 0 → 0 < deriv γ.height t * deriv h t

variable {γ : LongCurve k} {ov : Fin k → Bool}

/-- A resolving height separates all points. -/
theorem IsResolvingHeight.injective (hγ : IsSingularLong ε M γ) {h : ℝ → ℝ}
    (hh : IsResolvingHeight γ ov h) {t s : ℝ} (hp : γ.proj t = γ.proj s) (he : h t = h s) :
    t = s := by
  rcases lt_trichotomy (γ.height t) (γ.height s) with hz | hz | hz
  · exact absurd he (hh.lt_of_lt t s hp hz).ne
  · rcases hγ.unique t s hp hz with h' | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact h'
    all_goals
      have h3 := hh.pair i
      split_ifs at h3 <;> rw [h1, h2] at he <;> linarith
  · exact absurd he.symm (hh.lt_of_lt s t hp.symm hz).ne

/-- The curve over the projection with a resolving height is immersed. -/
theorem IsResolvingHeight.deriv_toSpace_ne_zero (hγ : IsSingularLong ε M γ) {h : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ h) (hh : IsResolvingHeight γ ov h) (t : ℝ) :
    deriv (fun u => toSpace (γ.proj u) (h u)) t ≠ 0 := by
  intro h0
  have hf := ((contDiff_toSpace hγ.contDiff_proj hs).differentiable (by simp) t).hasDerivAt
  rw [h0] at hf
  have hc : ∀ i : Fin 3, HasDerivAt (fun u => toSpace (γ.proj u) (h u) i) 0 t := fun i => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf
    rw [map_zero] at this
    exact this
  have e0 : HasDerivAt (fun u => (γ.proj u).1) 0 t := by simpa [toSpace] using hc 0
  have e1 : HasDerivAt (fun u => (γ.proj u).2) 0 t := by simpa [toSpace] using hc 1
  have e2 : HasDerivAt h 0 t := by simpa [toSpace] using hc 2
  have hp : deriv γ.proj t = 0 := (e0.prodMk e1).deriv
  have h4 := hh.deriv_mul_pos t hp
  rw [e2.deriv, mul_zero] at h4
  exact h4.false

/-- A smooth resolving height that vanishes far out gives a resolution. -/
theorem IsResolvingHeight.exists_isResolved (hγ : IsSingularLong ε M γ) {h : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ h) (hh : IsResolvingHeight γ ov h) (hM : ∀ t, M ≤ |t| → h t = 0) :
    ∃ K, IsResolved γ ov K ∧ ∀ t, K t = toSpace (γ.proj t) (h t) := by
  refine ⟨⟨fun t => toSpace (γ.proj t) (h t), contDiff_toSpace hγ.contDiff_proj hs,
    hh.deriv_toSpace_ne_zero hγ hs, fun t s e => ?_, M, fun t ht => ?_⟩, ?_, fun t => rfl⟩
  · refine hh.injective hγ (toPlane_injective ?_) ?_
    · dsimp only at e
      rw [← proj_toSpace (γ.proj t) (h t), e, proj_toSpace]
    · simpa [toSpace] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) e
  · rw [(hγ.eq_axis t ht).1, hM t ht]
    rfl
  · refine ⟨fun t => proj_toSpace _ _, fun i => ?_, fun t s hp hz => ?_, fun t ht => ?_⟩
    · simpa [toSpace] using hh.pair i
    · simpa [toSpace] using hh.lt_of_lt t s hp hz
    · simpa [toSpace] using hh.deriv_mul_pos t ht

/-- A resolution is determined up to isotopy. -/
theorem IsResolved.isotopic (hγ : IsSingularLong ε M γ) {K K' : Knot.LongKnot}
    (h : IsResolved γ ov K) (h' : IsResolved γ ov K') : K.Isotopic K' := by
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  set H : ℝ → ℝ → ℝ := fun u t => (1 - σ u) * K t 2 + σ u * K' t 2 with hH
  have h0 : ∀ u, 0 ≤ σ u := Real.smoothTransition.nonneg
  have h1 : ∀ u, 0 ≤ 1 - σ u := fun u => sub_nonneg.2 (Real.smoothTransition.le_one u)
  have hK2 : ∀ L : Knot.LongKnot, ContDiff ℝ ∞ fun t => L t 2 := fun L =>
    contDiff_euclidean.1 L.contDiff' 2
  have hHs : ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 x.2 :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      ((hK2 K).comp contDiff_snd)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul ((hK2 K').comp contDiff_snd))
  have key : ∀ u a b a' b', a < b → a' < b' →
      (1 - σ u) * a + σ u * a' < (1 - σ u) * b + σ u * b' := by
    intro u a b a' b' hab hab'
    rcases (h0 u).eq_or_lt with he | hlt
    · rw [← he]; simpa using hab
    · have h4 := mul_lt_mul_of_pos_left hab' hlt
      have h5 := mul_le_mul_of_nonneg_left hab.le (h1 u)
      linarith
  have hHu : ∀ u, ContDiff ℝ ∞ (H u) := fun u =>
    hHs.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (u, t)))
  have hres : ∀ u, IsResolvingHeight γ ov (H u) := fun u => by
    refine ⟨fun i => ?_, fun t s hp hz => key u _ _ _ _ (h.lt_of_lt t s hp hz)
      (h'.lt_of_lt t s hp hz), fun t ht => ?_⟩
    · have a := h.pair i
      have b := h'.pair i
      cases hb : ov i <;> simp only [hb, Bool.false_eq_true, if_true, if_false] at a b ⊢ <;>
        exact key u _ _ _ _ a b
    · have hd : HasDerivAt (H u)
          ((1 - σ u) * deriv (fun t => K t 2) t + σ u * deriv (fun t => K' t 2) t) t :=
        (((hK2 K).differentiable (by simp) t).hasDerivAt.const_mul _).add
          (((hK2 K').differentiable (by simp) t).hasDerivAt.const_mul _)
      rw [hd.deriv]
      have h4 := key u _ _ _ _ (h.deriv_mul_pos t ht) (h'.deriv_mul_pos t ht)
      linarith
  obtain ⟨R, hR⟩ := K.eq_line'
  obtain ⟨R', hR'⟩ := K'.eq_line'
  set B := max M (max R R') with hB
  have hB1 : M ≤ B := le_max_left _ _
  have hB2 : R ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB3 : R' ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hγB : IsSingularLong ε B γ :=
    { hγ with within := hγ.within.mono hB1, eq_axis := fun t ht => hγ.eq_axis t (hB1.trans ht) }
  have hline : ∀ u t, B ≤ |t| → H u t = 0 := fun u t ht => by
    simp [hH, hR t (hB2.trans ht), hR' t (hB3.trans ht), Knot.LongKnot.line]
  choose F hF hFeq using fun u => (hres u).exists_isResolved hγB (hHu u) (hline u)
  have hends : ∀ (L : Knot.LongKnot), IsResolved γ ov L → ∀ t,
      L t = toSpace (γ.proj t) (L t 2) := fun L hL t => by
    have e := hL.proj_eq t
    ext i
    fin_cases i
    · simpa [toSpace, toPlane, Knot.LongKnot.proj, Diagram.vertProj] using congrArg (fun w => w 0) e
    · simpa [toSpace, toPlane, Knot.LongKnot.proj, Diagram.vertProj] using congrArg (fun w => w 1) e
    · simp [toSpace]
  refine ⟨F, ?_, ⟨B, fun u t ht => ?_⟩, ?_, ?_⟩
  · simp only [hFeq]
    exact contDiff_toSpace (hγ.contDiff_proj.comp contDiff_snd) hHs
  · rw [hFeq, (hγB.eq_axis t ht).1, hline u t ht]
    rfl
  · ext1 t
    rw [hFeq, hends K h t]
    simp [hH, hσ, Real.smoothTransition.zero_of_nonpos le_rfl]
  · ext1 t
    rw [hFeq, hends K' h' t]
    simp [hH, hσ]

/-- The velocities of a family form a continuous function. -/
theorem continuous_family_deriv {H : ℝ → ℝ → ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 x.2) :
    Continuous fun x : ℝ × ℝ => deriv (H x.1) x.2 := by
  have h : ∀ x : ℝ × ℝ, deriv (H x.1) x.2 = fderiv ℝ (fun x : ℝ × ℝ => H x.1 x.2) x (0, 1) :=
    fun x => by
      have h1 : HasDerivAt (fun t : ℝ => ((x.1, t) : ℝ × ℝ)) (0, 1) x.2 :=
        (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
      exact ((hH.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.2 h1).deriv
  simp only [h]
  exact (hH.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The mean value theorem for a plane curve seen by a linear functional. -/
theorem exists_apply_sub_eq {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (ℓ : ℝ × ℝ →L[ℝ] ℝ) {a t r : ℝ}
    {u : ℝ} (ht : |t - a| ≤ r) (hu : |u - a| ≤ r) :
    ∃ c, |c - a| ≤ r ∧ ℓ (f t) - ℓ (f u) = (t - u) * ℓ (deriv f c) := by
  have hd : ∀ x, HasDerivAt (fun x => ℓ (f x)) (ℓ (deriv f x)) x := fun x =>
    ℓ.hasFDerivAt.comp_hasDerivAt x (hf.differentiable (by simp) x).hasDerivAt
  have ht' := abs_le.1 ht
  have hu' := abs_le.1 hu
  rcases lt_trichotomy u t with h | h | h
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope _ _ h
      (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x _ => hd x
    refine ⟨c, abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩, ?_⟩
    rw [he]
    field_simp [(sub_pos.2 h).ne']
  · exact ⟨a, by simp [(abs_nonneg _).trans ht], by simp [h]⟩
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope _ _ h
      (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x _ => hd x
    refine ⟨c, abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩, ?_⟩
    rw [he]
    have := (sub_pos.2 h).ne'
    field_simp
    ring

/-- `det2` with the second vector fixed. -/
def det2Left (w : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  w.2 • ContinuousLinearMap.fst ℝ ℝ ℝ - w.1 • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The map `det2Left w` sends `v` to `det2 v w`. -/
theorem det2Left_apply (w v : ℝ × ℝ) : det2Left w v = det2 v w := by
  simp [det2Left, det2]
  ring

/-- The determinant of two vectors of the plane changes sign when they are exchanged. -/
theorem det2_swap (v w : ℝ × ℝ) : det2 w v = -det2 v w := by
  simp [det2]
  ring

/-- The determinant of two continuously varying vectors varies continuously. -/
theorem continuous_det2 {α : Type*} [TopologicalSpace α] {f g : α → ℝ × ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a => det2 (f a) (g a) :=
  (hf.fst.mul hg.snd).sub (hf.snd.mul hg.fst)

/-- Near the first parameter of a double point, uniformly in a family: the projection is injective
and immersed, it meets the second branch at the double point only, and the other chord ends are
away. -/
theorem exists_window {Γ : ℝ → LongCurve k} (h : IsLongFamily ε M Γ) (i : Fin k) :
    ∃ r > 0, ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ t, |t - (Γ s).times.L i| ≤ r → deriv (Γ s).proj t ≠ 0) ∧
      (∀ t u, |t - (Γ s).times.L i| ≤ r → |u - (Γ s).times.L i| ≤ r →
        (Γ s).proj t = (Γ s).proj u → t = u) ∧
      (∀ t u, |t - (Γ s).times.L i| ≤ r → |u - (Γ s).times.R i| ≤ r →
        (Γ s).proj t = (Γ s).proj u → t = (Γ s).times.L i ∧ u = (Γ s).times.R i) ∧
      (∀ e ∈ (Γ s).times.ends, |e - (Γ s).times.L i| ≤ r → e = (Γ s).times.L i) ∧
      -M < (Γ s).times.L i - r ∧ (Γ s).times.L i + r < M := by
  set D : ℝ × ℝ → ℝ × ℝ := fun x => deriv (Γ x.1).proj x.2 with hD
  have hDc : Continuous D := continuous_family_deriv (H := fun s => (Γ s).proj) h.contDiff_proj
  have hL := (h.contDiff_L i).continuous
  have hR := (h.contDiff_R i).continuous
  set V := fun s => D (s, (Γ s).times.L i) with hV
  set W := fun s => D (s, (Γ s).times.R i) with hW
  have hVc : Continuous V := hDc.comp (continuous_id.prodMk hL)
  have hWc : Continuous W := hDc.comp (continuous_id.prodMk hR)
  have hne : ∀ s, det2 (V s) (W s) ≠ 0 := fun s => by
    have := (h.isSingularLong s).sign_pos i
    intro h0
    simp only [hV, hW, hD] at h0
    rw [h0, mul_zero] at this
    exact this.false
  obtain ⟨s₀, -, hs₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) (continuous_det2 hVc hWc).abs.continuousOn
  set c := |det2 (V s₀) (W s₀)| / 4 with hc
  have hcpos : 0 < c := by
    have := abs_pos.2 (hne s₀)
    linarith
  -- the conditions on the deviation from the chord ends
  let P : ℝ → ℝ → Prop := fun a s =>
    3 * c < |det2 (D (s, (Γ s).times.L i + a)) (W s)| ∧
    |det2 (D (s, (Γ s).times.R i + a)) (W s)| < c ∧
    |det2 (V s) (D (s, (Γ s).times.L i + a))| < c ∧
    3 * c < |det2 (V s) (D (s, (Γ s).times.R i + a))| ∧
    -M < (Γ s).times.L i + a ∧ (Γ s).times.L i + a < M ∧
    ∀ j, (j ≠ i → (Γ s).times.L j ≠ (Γ s).times.L i + a) ∧
      (Γ s).times.R j ≠ (Γ s).times.L i + a
  have hev : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (0, s), P z.1 z.2 := by
    intro s hs
    have hL' : Continuous fun z : ℝ × ℝ => (Γ z.2).times.L i + z.1 :=
      (hL.comp continuous_snd).add continuous_fst
    have hR' : Continuous fun z : ℝ × ℝ => (Γ z.2).times.R i + z.1 :=
      (hR.comp continuous_snd).add continuous_fst
    have hDL : Continuous fun z : ℝ × ℝ => D (z.2, (Γ z.2).times.L i + z.1) :=
      hDc.comp (continuous_snd.prodMk hL')
    have hDR : Continuous fun z : ℝ × ℝ => D (z.2, (Γ z.2).times.R i + z.1) :=
      hDc.comp (continuous_snd.prodMk hR')
    have hVW : 4 * c ≤ |det2 (V s) (W s)| := by
      have : |det2 (V s₀) (W s₀)| ≤ |det2 (V s) (W s)| := hs₀ hs
      rw [hc]; linarith
    have hw := (h.isSingularLong s).within
    refine (continuous_det2 hDL (hWc.comp continuous_snd)).abs.continuousAt.eventually
      (eventually_gt_nhds ?_) |>.and ?_
    · simp only [add_zero, Function.comp_apply]
      simp only [hV] at hVW
      linarith
    refine ((continuous_det2 hDR (hWc.comp continuous_snd)).abs.continuousAt.eventually
      (eventually_lt_nhds ?_)).and ?_
    · simp [hW, det2_self, hcpos]
    refine ((continuous_det2 (hVc.comp continuous_snd) hDL).abs.continuousAt.eventually
      (eventually_lt_nhds ?_)).and ?_
    · simp [hV, det2_self, hcpos]
    refine ((continuous_det2 (hVc.comp continuous_snd) hDR).abs.continuousAt.eventually
      (eventually_gt_nhds ?_)).and ?_
    · simp only [add_zero, Function.comp_apply]
      simp only [hW] at hVW ⊢
      linarith
    refine (hL'.continuousAt.eventually (eventually_gt_nhds ?_)).and ?_
    · simpa using (hw.2 i).1
    refine (hL'.continuousAt.eventually (eventually_lt_nhds ?_)).and ?_
    · simpa using ((Γ s).times.lt i).trans (hw.2 i).2
    refine eventually_all.2 fun j => Filter.Eventually.and ?_ ?_
    · by_cases hji : j = i
      · exact Eventually.of_forall fun _ h' => absurd hji h'
      · have hne' : (Γ s).times.L j ≠ (Γ s).times.L i + 0 := by
          simpa using (Γ s).times.mono.injective.ne hji
        filter_upwards [((((h.contDiff_L j).continuous.comp continuous_snd).sub
          hL').continuousAt (x := ((0 : ℝ), s))).eventually_ne (sub_ne_zero.2 hne')] with z hz _
        exact sub_ne_zero.1 hz
    · have hne' : (Γ s).times.R j ≠ (Γ s).times.L i + 0 := by
        simpa using (Γ s).times.R_ne_L j i
      filter_upwards [((((h.contDiff_R j).continuous.comp continuous_snd).sub
        hL').continuousAt (x := ((0 : ℝ), s))).eventually_ne (sub_ne_zero.2 hne')] with z hz
      exact sub_ne_zero.1 hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (isCompact_Icc.eventually_forall_of_forall_eventually hev)
  refine ⟨r / 2, half_pos hr, fun s hs => ?_⟩
  set L := (Γ s).times.L i
  set R := (Γ s).times.R i
  have hPa : ∀ a, |a| ≤ r / 2 → P a s := fun a ha =>
    hball (by rw [Real.dist_eq, sub_zero]; linarith) s hs
  have hPt : ∀ t x : ℝ, |t - x| ≤ r / 2 → P (t - x) s := fun t x => hPa (t - x)
  have hf := (h.isSingularLong s).contDiff_proj
  refine ⟨fun t ht h0 => ?_, fun t u ht hu he => ?_, fun t u ht hu he => ?_,
    fun e he hel => ?_, ?_, ?_⟩
  · have h1 := (hPt t L ht).1
    simp only [hD, L, add_sub_cancel] at h1
    simp [h0, det2] at h1
    linarith
  · obtain ⟨x, hx, he'⟩ := exists_apply_sub_eq hf (det2Left (W s)) ht hu
    rw [he, sub_self, det2Left_apply] at he'
    have h1 := (hPt x L hx).1
    simp only [hD, L, add_sub_cancel] at h1
    rcases mul_eq_zero.1 he'.symm with h2 | h2
    · exact sub_eq_zero.1 h2
    · rw [h2, abs_zero] at h1
      linarith
  · have hLR : (Γ s).proj L = (Γ s).proj R := ((h.isSingularLong s).eq_pair i).1
    have hrr : |L - L| ≤ r / 2 ∧ |R - R| ≤ r / 2 := by simp [(half_pos hr).le]
    obtain ⟨x, hx, hx'⟩ := exists_apply_sub_eq hf (det2Left (W s)) ht hrr.1
    obtain ⟨y, hy, hy'⟩ := exists_apply_sub_eq hf (det2Left (W s)) hu hrr.2
    obtain ⟨x₂, hx₂, hx₂'⟩ := exists_apply_sub_eq hf (det2Left (V s)) ht hrr.1
    obtain ⟨y₂, hy₂, hy₂'⟩ := exists_apply_sub_eq hf (det2Left (V s)) hu hrr.2
    rw [he, hLR] at hx' hx₂'
    rw [hy', det2Left_apply, det2Left_apply] at hx'
    rw [hy₂', det2Left_apply, det2Left_apply, det2_swap (V s), det2_swap (V s)] at hx₂'
    have b1 := (hPt x L hx).1
    have b2 := (hPt y R hy).2.1
    have b3 := (hPt x₂ L hx₂).2.2.1
    have b4 := (hPt y₂ R hy₂).2.2.2.1
    simp only [hD, L, R, add_sub_cancel] at b1 b2 b3 b4
    have e1 := congrArg abs hx'
    have e2 := congrArg abs hx₂'
    rw [abs_mul, abs_mul] at e1
    rw [abs_mul, abs_mul, abs_neg, abs_neg] at e2
    have i1 : 3 * c * |t - L| ≤ c * |u - R| := by
      refine (mul_le_mul_of_nonneg_right b1.le (abs_nonneg _)).trans ?_
      rw [mul_comm, ← e1, mul_comm c]
      exact mul_le_mul_of_nonneg_left b2.le (abs_nonneg _)
    have i2 : 3 * c * |u - R| ≤ c * |t - L| := by
      refine (mul_le_mul_of_nonneg_right b4.le (abs_nonneg _)).trans ?_
      rw [mul_comm, e2, mul_comm c]
      exact mul_le_mul_of_nonneg_left b3.le (abs_nonneg _)
    have h5 : |t - L| = 0 := by nlinarith [abs_nonneg (t - L), abs_nonneg (u - R)]
    have h6 : |u - R| = 0 := by nlinarith [abs_nonneg (t - L), abs_nonneg (u - R)]
    exact ⟨sub_eq_zero.1 (abs_eq_zero.1 h5), sub_eq_zero.1 (abs_eq_zero.1 h6)⟩
  · obtain ⟨-, -, -, -, -, -, h7⟩ := hPt e L hel
    obtain ⟨j, hj | hj⟩ := (Γ s).times.mem_ends.1 he
    · by_contra hne'
      refine (h7 j).1 (fun hji => hne' (by rw [hj, hji])) ?_
      simp [L, hj]
    · refine absurd ?_ (h7 j).2
      simp [L, hj]
  · have h1 := (hPa (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)])).2.2.2.2.1
    linarith
  · have h1 := (hPa (r / 2) (by rw [abs_of_pos (half_pos hr)])).2.2.2.2.2.1
    linarith

/-- Uniformly in a family, the heights over a small window about a first parameter differ from
those over all other parameters with the same point of the plane by a definite amount. -/
theorem exists_gap {Γ : ℝ → LongCurve k} (h : IsLongFamily ε M Γ) (i : Fin k) :
    ∃ r g : ℝ, 0 < r ∧ 0 < g ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ e ∈ (Γ s).times.ends, |e - (Γ s).times.L i| ≤ r → e = (Γ s).times.L i) ∧
      (∀ t, |t - (Γ s).times.L i| ≤ r →
        deriv (Γ s).proj t ≠ 0 ∧ |t| < M) ∧
      ∀ t u, |t - (Γ s).times.L i| ≤ r → (Γ s).proj t = (Γ s).proj u →
        (Γ s).height t ≠ (Γ s).height u → g ≤ |(Γ s).height t - (Γ s).height u| := by
  obtain ⟨r₁, hr₁, hwin⟩ := exists_window h i
  set r := r₁ / 2 with hr
  have hp : Continuous fun x : ℝ × ℝ => (Γ x.1).proj x.2 := h.contDiff_proj.continuous
  have hz : Continuous fun x : ℝ × ℝ => (Γ x.1).height x.2 := h.contDiff_height.continuous
  have hL := (h.contDiff_L i).continuous
  have hR := (h.contDiff_R i).continuous
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -M) (b := M))).image hp |>.isBounded.exists_norm_le
  set S : Set (ℝ × ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M ×ˢ Icc (-(max M B)) (max M B)) ∩
    ({x | |x.2.1 - (Γ x.1).times.L i| ≤ r} ∩ {x | r₁ ≤ |x.2.2 - (Γ x.1).times.L i|} ∩
      {x | r₁ ≤ |x.2.2 - (Γ x.1).times.R i|} ∩
      {x | (Γ x.1).proj x.2.1 = (Γ x.1).proj x.2.2}) with hS
  have hSc : IsCompact S := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
    refine ((IsClosed.inter (IsClosed.inter ?_ ?_) ?_).inter ?_)
    · exact isClosed_le ((continuous_snd.fst.sub (hL.comp continuous_fst)).abs) continuous_const
    · exact isClosed_le continuous_const ((continuous_snd.snd.sub (hL.comp continuous_fst)).abs)
    · exact isClosed_le continuous_const ((continuous_snd.snd.sub (hR.comp continuous_fst)).abs)
    · exact isClosed_eq (hp.comp (continuous_fst.prodMk continuous_snd.fst))
        (hp.comp (continuous_fst.prodMk continuous_snd.snd))
  set φ := fun x : ℝ × ℝ × ℝ => |(Γ x.1).height x.2.1 - (Γ x.1).height x.2.2| with hφ
  have hφpos : ∀ x ∈ S, 0 < φ x := by
    rintro ⟨s, t, u⟩ ⟨⟨hs, -, -⟩, ⟨⟨ht, hu1⟩, hu2⟩, he⟩
    simp only [mem_ofPred_eq] at ht hu1 hu2 he
    refine abs_pos.2 (sub_ne_zero.2 fun he' => ?_)
    rcases (h.isSingularLong s).unique t u he he' with rfl | ⟨j, hj⟩
    · linarith
    · have hte : t ∈ (Γ s).times.ends := by
        rcases hj with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact (Γ s).times.mem_ends.2 ⟨j, Or.inl h1⟩
        · exact (Γ s).times.mem_ends.2 ⟨j, Or.inr h1⟩
      have htL := (hwin s hs).2.2.2.1 t hte (by linarith)
      rcases hj with ⟨h1, h2⟩ | ⟨h1, -⟩
      · obtain rfl := (Γ s).times.mono.injective (h1.symm.trans htL)
        rw [h2] at hu2
        simp at hu2
        linarith
      · exact (Γ s).times.R_ne_L j i (h1.symm.trans htL)
  obtain ⟨g, hg, hgS⟩ : ∃ g > 0, ∀ x ∈ S, g ≤ φ x := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hSc.exists_isMinOn hne
        (((hz.comp (continuous_fst.prodMk continuous_snd.fst)).sub
          (hz.comp (continuous_fst.prodMk continuous_snd.snd))).abs.continuousOn (s := S))
      exact ⟨φ x₀, hφpos x₀ hx₀, fun x hx => hmin hx⟩
  refine ⟨r, g, half_pos hr₁, hg, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hwin s hs
  refine ⟨fun e he hel => h4 e he (by linarith), fun t ht => ⟨h1 t (by linarith), ?_⟩,
    fun t u ht he hne => ?_⟩
  · obtain ⟨ha, hb⟩ := abs_le.1 ht
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · by_cases hu1 : |u - (Γ s).times.L i| < r₁
    · exact absurd (by rw [h2 t u (by linarith) hu1.le he]) hne
    by_cases hu2 : |u - (Γ s).times.R i| < r₁
    · obtain ⟨ha, hb⟩ := h3 t u (by linarith) hu2.le he
      exact absurd (by rw [ha, hb]; exact ((h.isSingularLong s).eq_pair i).2) hne
    have htM : t ∈ Icc (-M) M := by
      obtain ⟨ha, hb⟩ := abs_le.1 ht
      exact ⟨by linarith, by linarith⟩
    have huB : |u| ≤ max M B := by
      rcases le_or_gt |u| M with h' | h'
      · exact h'.trans (le_max_left _ _)
      · have h7 := hB _ ⟨(s, t), ⟨hs, htM⟩, rfl⟩
        dsimp only at h7
        rw [he, ((h.isSingularLong s).eq_axis u h'.le).1, Prod.norm_def] at h7
        exact ((le_max_left _ _).trans h7).trans (le_max_right _ _)
    exact hgS (s, t, u)
      ⟨⟨hs, htM, abs_le.1 huB⟩, ⟨⟨ht, not_lt.1 hu1⟩, not_lt.1 hu2⟩, he⟩

/-- **Resolutions of a whole family.**  A family of singular long knots has a family of heights
that resolve all its members. -/
theorem exists_resolvingFamily {Γ : ℝ → LongCurve k} (h : IsLongFamily ε M Γ)
    (ov : Fin k → Bool) :
    ∃ Z : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun x : ℝ × ℝ => Z x.1 x.2) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, IsResolvingHeight (Γ s) ov (Z s) ∧ ∀ t, M ≤ |t| → Z s t = 0 := by
  choose r g hr hg hgap using exists_gap h
  obtain ⟨r₀, hr₀, hr₀le⟩ : ∃ r₀ > 0, ∀ i, r₀ ≤ r i ∧ r₀ ≤ g i := by
    refine ⟨(insert 1 (Finset.univ.image fun i => min (r i) (g i))).min'
      (Finset.insert_nonempty _ _), (Finset.lt_min'_iff _ _).2 ?_, fun i => ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact one_pos
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact lt_min (hr i) (hg i)
    · exact le_min_iff.1 (Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  -- the bumps are disjoint once the radius is half of the radius of the windows
  set δ := r₀ / (4 * (k + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set b : Fin k → ℝ → ℝ → ℝ := fun i s t => CrossGerm.window ((t - (Γ s).times.L i) / r₀) with hb
  set P : ℝ → ℝ → ℝ := fun s t => ∑ i, (if ov i then δ else -δ) * b i s t with hP
  have hbs : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => b i x.1 x.2 := fun i =>
    CrossGerm.contDiff_window.comp
      ((contDiff_snd.sub ((h.contDiff_L i).comp contDiff_fst)).div_const r₀)
  have hPs : ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 x.2 :=
    ContDiff.sum fun i _ => contDiff_const.mul (hbs i)
  have hb0 : ∀ i s t, r i < |t - (Γ s).times.L i| → b i s t = 0 := fun i s t ht => by
    refine CrossGerm.window_eq_zero ?_
    rw [abs_div, abs_of_pos hr₀, le_div_iff₀ hr₀, one_mul]
    exact ((hr₀le i).1.trans_lt ht).le
  have habs : ∀ s t, |P s t| ≤ r₀ / 4 := fun s t => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ δ fun i _ => ?_).trans ?_
    · rw [abs_mul]
      have h1 := CrossGerm.window_mem ((t - (Γ s).times.L i) / r₀)
      have h2 : |if ov i then δ else -δ| = δ := by
        split_ifs <;> simp [abs_of_pos hδ0]
      rw [h2, abs_of_nonneg h1.1]
      exact mul_le_of_le_one_right hδ0.le h1.2
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδ]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  have hzero : ∀ s t, (∀ i, r i < |t - (Γ s).times.L i|) → P s t = 0 := fun s t ht =>
    Finset.sum_eq_zero fun i _ => by rw [hb0 i s t (ht i), mul_zero]
  refine ⟨fun s t => (Γ s).height t + P s t, h.contDiff_height.add hPs, fun s hs => ?_⟩
  have hγ := h.isSingularLong s
  have hL : ∀ i, P s ((Γ s).times.L i) = if ov i then δ else -δ := fun i => by
    rw [hP]
    dsimp only
    rw [Finset.sum_eq_single i]
    · have h1 : b i s ((Γ s).times.L i) = 1 :=
        CrossGerm.window_eq_one (by simp)
      rw [h1, mul_one]
    · intro j _ hji
      rw [hb0 j s _ ?_, mul_zero]
      by_contra hle
      exact hji (((Γ s).times.mono.injective
        ((hgap j s hs).1 _ ((Γ s).times.mem_ends.2 ⟨i, Or.inl rfl⟩) (not_lt.1 hle))).symm)
    · exact fun h' => absurd (Finset.mem_univ i) h'
  have hR : ∀ i, P s ((Γ s).times.R i) = 0 := fun i => hzero s _ fun j => by
    by_contra hle
    exact (Γ s).times.R_ne_L i j
      ((hgap j s hs).1 _ ((Γ s).times.mem_ends.2 ⟨i, Or.inr rfl⟩) (not_lt.1 hle))
  refine ⟨⟨fun i => ?_, fun t u he hlt => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · simp only [hL, hR, (hγ.eq_pair i).2]
    split_ifs <;> linarith
  · show (Γ s).height t + P s t < (Γ s).height u + P s u
    by_cases hw : ∃ i, |t - (Γ s).times.L i| ≤ r i ∨ |u - (Γ s).times.L i| ≤ r i
    · obtain ⟨i, hi⟩ := hw
      have hg' : g i ≤ (Γ s).height u - (Γ s).height t := by
        rcases hi with hi | hi
        · have := (hgap i s hs).2.2 t u hi he hlt.ne
          rwa [abs_of_neg (sub_neg.2 hlt), neg_sub] at this
        · have := (hgap i s hs).2.2 u t hi he.symm hlt.ne'
          rwa [abs_of_pos (sub_pos.2 hlt)] at this
      have h1 := abs_le.1 (habs s t)
      have h2 := abs_le.1 (habs s u)
      have h3 := (hr₀le i).2
      linarith
    · push Not at hw
      rw [hzero s t fun i => (hw i).1, hzero s u fun i => (hw i).2]
      linarith
  · have hfar : ∀ i, r i < |t - (Γ s).times.L i| := fun i => by
      by_contra hle
      exact ((hgap i s hs).2.1 t (not_lt.1 hle)).1 ht
    have hloc : (fun u => (Γ s).height u + P s u) =ᶠ[𝓝 t] (Γ s).height := by
      have : ∀ᶠ u in 𝓝 t, ∀ i, r i < |u - (Γ s).times.L i| := eventually_all.2 fun i =>
        ((continuous_id.sub continuous_const).abs.continuousAt).eventually
          (eventually_gt_nhds (hfar i))
      filter_upwards [this] with u hu
      rw [hzero s u hu, add_zero]
    rw [hloc.deriv_eq]
    exact mul_self_pos.2 ((hγ.deriv_ne_zero t).resolve_left (not_not.2 ht))
  · show (Γ s).height t + P s t = 0
    rw [(hγ.eq_axis t ht).2, hzero s t, add_zero]
    intro i
    by_contra hle
    exact absurd ((hgap i s hs).2.1 t (not_lt.1 hle)).2 (not_lt.2 ht)

/-- The resolutions at the ends of a family of singular long knots exist and are isotopic. -/
theorem exists_resolved_of_longJoined {γ γ' : LongCurve k} (h : LongJoined ε γ γ')
    (ov : Fin k → Bool) :
    ∃ K K', IsResolved γ ov K ∧ IsResolved γ' ov K' ∧ K.Isotopic K' := by
  obtain ⟨M, Γ, hΓ, rfl, rfl⟩ := h
  obtain ⟨Z, hZ, hres⟩ := exists_resolvingFamily hΓ ov
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hZs : ∀ s, ContDiff ℝ ∞ (Z s) := fun s =>
    hZ.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (s, t)))
  choose F hF hFeq using fun u => (hres (σ u) (hσI u)).1.exists_isResolved
    (hΓ.isSingularLong (σ u)) (hZs (σ u)) (hres (σ u) (hσI u)).2
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  have hF0 := hF 0
  have hF1 := hF 1
  rw [hσ0] at hF0
  rw [hσ1] at hF1
  refine ⟨F 0, F 1, hF0, hF1, F, ?_, ⟨M, fun u t ht => ?_⟩, rfl, rfl⟩
  · simp only [hFeq]
    have hσs : ContDiff ℝ ∞ fun x : ℝ × ℝ => (σ x.1, x.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact contDiff_toSpace (hΓ.contDiff_proj.comp hσs) (hZ.comp hσs)
  · rw [hFeq, ((hΓ.isSingularLong _).eq_axis t ht).1, (hres (σ u) (hσI u)).2 t ht]
    rfl

/-- A singular long knot has resolutions of every kind. -/
theorem exists_isResolved (h : IsSingularLong ε M γ) (ov : Fin k → Bool) :
    ∃ K, IsResolved γ ov K := by
  obtain ⟨K, -, hK, -⟩ := exists_resolved_of_longJoined (ε := ε) (γ := γ) (γ' := γ)
    ⟨M, fun _ => γ, ⟨h.contDiff_proj.comp contDiff_snd, h.contDiff_height.comp contDiff_snd,
      fun _ => contDiff_const, fun _ => contDiff_const, fun _ => h⟩, rfl, rfl⟩ ov
  exact ⟨K, hK⟩

/-- An invariant of long knots takes the same value on the resolutions, with the same upper
branches, of isotopic singular long knots. -/
theorem apply_eq_of_isotopic {A : Type*} {v : Knot.LongKnot → A}
    (hv : ∀ K K' : Knot.LongKnot, K.Isotopic K' → v K = v K') {γ γ' : LongCurve k}
    (h : Isotopic ε γ γ') :
    ((∃ M, IsSingularLong ε M γ) ↔ ∃ M, IsSingularLong ε M γ') ∧
      ∀ M, IsSingularLong ε M γ → ∀ ov K K', IsResolved γ ov K → IsResolved γ' ov K' →
        v K = v K' := by
  induction h with
  | rel γ γ' h =>
    obtain ⟨M₀, Γ, hΓ, h0, h1⟩ := h
    have hs := h0 ▸ hΓ.isSingularLong 0
    have hs' := h1 ▸ hΓ.isSingularLong 1
    refine ⟨⟨fun _ => ⟨M₀, hs'⟩, fun _ => ⟨M₀, hs⟩⟩, fun M _ ov K K' hK hK' => ?_⟩
    obtain ⟨L, L', hL, hL', hiso⟩ := exists_resolved_of_longJoined ⟨M₀, Γ, hΓ, h0, h1⟩ ov
    exact ((hv _ _ (hK.isotopic hs hL)).trans (hv _ _ hiso)).trans (hv _ _ (hL'.isotopic hs' hK'))
  | refl γ =>
    exact ⟨Iff.rfl, fun M hM ov K K' hK hK' => hv _ _ (hK.isotopic hM hK')⟩
  | symm γ γ' _ ih =>
    refine ⟨ih.1.symm, fun M hM ov K K' hK hK' => ?_⟩
    obtain ⟨N, hN⟩ := ih.1.2 ⟨M, hM⟩
    exact (ih.2 N hN ov K' K hK' hK).symm
  | trans γ γ' γ'' _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun M hM ov K K' hK hK' => ?_⟩
    obtain ⟨N, hN⟩ := ih₁.1.1 ⟨M, hM⟩
    -- a resolution in the middle
    obtain ⟨L, hL⟩ := exists_isResolved hN ov
    exact (ih₁.2 M hM ov K L hK hL).trans (ih₂.2 N hN ov L K' hL hK')

end Descending
