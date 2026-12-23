/-
Uniqueness of the connected sum of knots up to isotopy.
-/
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.SumGluing
import Canon.Lemmas.Knot.SumUnique.Moebius
import Canon.Lemmas.Knot.SumUnique.Normalise

/-!
# Uniqueness of the connected sum

The relation `Knot.IsConnectedSum K₁ K₂ K` asks for representatives of the three isotopy classes
in sum position.  This file proves that the choice of the representatives does not matter: two
connected sums of the same two knots are isotopic, so the connected sum is a well defined
operation on isotopy classes of knots in `ℝ³`.

## Main results

* `Knot.IsConnectedSum.isotopic`: two connected sums of the same two knots are isotopic.
* `Knot.IsConnectedSum.isotopic_of_isotopic`: connected sums of isotopic knots are isotopic.
* `Knot.IsConnectedSum.iff_isotopic`: the connected sums of two knots form one isotopy class.
* `Knot.isConnectedSum_unknot_right_iff`, `Knot.isConnectedSum_unknot_left_iff`: the connected
  sums of a knot and the trivial knot are the knots isotopic to it.
* `Knot.not_isConnectedSum_unknot_unknot_leftTrefoil`: the left-handed trefoil is not a connected
  sum of two trivial knots.
* `Knot.IsIteratedConnectedSum.isotopic`: the connected sum of a list of knots is unique up to
  isotopy.

## The proof

By the half turn that exchanges the two summands it is enough to move the first summand: if
`k₁` and `k₁'` are isotopic right-capped knots and `k₂` is a left-capped knot, then the sum of
`k₁` and `k₂` is isotopic to the sum of `k₁'` and `k₂`.  An isotopy from `k₁` to `k₁'` does not
respect the caps, so it cannot be glued with `k₂` directly.  It is replaced by three *capped
families* (`Knot.SumUnique.CapIsotopic`), families of knots that all contain the same arc of the
unit circle around its right half and keep their other points in the half-space `x < 0`; a
capped family glues with `k₂` to an isotopy of the sums (`Knot.SumUnique.CapIsotopic.exists_sum`).

* The isotopy is first changed so that all its members pass through `(1, 0, 0)` with velocity
  `(0, 1, 0)` at the parameter `0` (a family of linear maps, `Knot.SumUnique.exists_jetNormal`)
  and then so that they all run along the unit circle near that parameter (an interpolation
  with the circle, `Knot.SumUnique.exists_standard_near_zero`).  A ball around `(1, 0, 0)` then
  meets all members only in this common arc (`Knot.SumUnique.exists_pos_le_dist_base`).
* A Möbius map `Knot.SumUnique.push l` that preserves the unit circle, with `l` close to `1`,
  sends the complement of the ball into the half-space `x < 0`; composed with the matching
  reparametrisation of the circle it turns the family into a capped family
  (`Knot.SumUnique.capIsotopic_push_of_ball`).
* The two ends of this capped family are the images of `k₁` and `k₁'` under the Möbius map, and
  each of them is joined to its original by the capped family of the maps `push (s * l)`,
  `0 ≤ s ≤ 1` (`Knot.SumUnique.capIsotopic_push`).
-/

open scoped ContDiff Manifold

namespace Knot

namespace SumUnique

/-- Two curves in `ℝ³` are joined by a *capped family*: a jointly smooth family of knots that all
run along the unit circle at the parameters with `cos t > c`, for one constant `c < 0`, and all
lie in the half-space `x < 0` at the parameters with `cos t < 0`. -/
def CapIsotopic (k k' : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ), c < 0 ∧
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => Γ p.1 p.2) ∧
    (∀ u, Function.Periodic (Γ u) (2 * Real.pi)) ∧ (∀ u t, deriv (Γ u) t ≠ 0) ∧
    (∀ u s t, Γ u s = Γ u t → ∃ n : ℤ, s - t = n * (2 * Real.pi)) ∧
    (∀ u t, c < Real.cos t → Γ u t = unknotCurve t) ∧
    (∀ u t, Real.cos t < 0 → Γ u t 0 < 0) ∧ Γ 0 = k ∧ Γ 1 = k'

/-- The push of a family of knots by a family of Möbius maps, reparametrised to keep the unit
circle pointwise fixed, is a capped family as soon as the knots run along the circle where
`cos s > η` and the Möbius maps send their other points into `x < 0`. -/
theorem capIsotopic_push_of_family (H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (l : ℝ → ℝ)
    {η c : ℝ} (hH : ContDiff ℝ ∞ (fun p : ℝ × ℝ => H p.1 p.2)) (hl : ContDiff ℝ ∞ l)
    (hl0 : ∀ u, 0 ≤ l u) (hl1 : ∀ u, l u < 1)
    (hper : ∀ u, Function.Periodic (H u) (2 * Real.pi)) (hderiv : ∀ u t, deriv (H u) t ≠ 0)
    (hinj : ∀ u s t, H u s = H u t → ∃ n : ℤ, s - t = n * (2 * Real.pi))
    (hcap : ∀ u s, η < Real.cos s → H u s = unknotCurve s)
    (hfar : ∀ u s, Real.cos s ≤ η → 0 < den (l u) (H u s) ∧ push (l u) (H u s) 0 < 0)
    (hc : c < 0) (hcη : ∀ u t, c < Real.cos t → η < Real.cos (angle (l u) t)) :
    CapIsotopic (fun t => push (l 0) (H 0 (angle (l 0) t)))
      (fun t => push (l 1) (H 1 (angle (l 1) t))) := by
  have habs : ∀ u, |l u| < 1 := fun u => abs_lt.2 ⟨by linarith [hl0 u], hl1 u⟩
  have hsq : ∀ u, l u ^ 2 ≠ 1 := by
    intro u h
    nlinarith [hl0 u, hl1 u]
  have hden : ∀ u s, 0 < den (l u) (H u s) := by
    intro u s
    rcases lt_or_ge η (Real.cos s) with h | h
    · rw [hcap u s h]
      exact den_unknotCurve_pos (habs u) s
    · exact (hfar u s h).1
  have hcurve : ∀ u, ContDiff ℝ ∞ (H u) := fun u =>
    hH.comp (contDiff_const.prodMk contDiff_id)
  have hcircle : ∀ u t, η < Real.cos (angle (l u) t) →
      push (l u) (H u (angle (l u) t)) = unknotCurve t := by
    intro u t h
    rw [hcap u _ h, push_unknotCurve_angle (habs u)]
  refine ⟨fun u t => push (l u) (H u (angle (l u) t)), c, hc, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · -- smoothness
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => angle (l p.1) p.2 :=
      contDiff_angle_comp (hl.comp contDiff_fst) contDiff_snd (fun p => habs p.1)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 (angle (l p.1) p.2) :=
      hH.comp (contDiff_fst.prodMk h1)
    exact contDiff_push_comp (hl.comp contDiff_fst) h2 (fun p => (hden p.1 _).ne')
  · -- periodicity
    intro u t
    show push (l u) (H u (angle (l u) (t + 2 * Real.pi))) = push (l u) (H u (angle (l u) t))
    rw [angle_add_two_pi, hper u]
  · -- velocity
    intro u t
    have hd1 : DifferentiableAt ℝ (H u) (angle (l u) t) :=
      (hcurve u).differentiable (by simp) _
    have hd2 : DifferentiableAt ℝ (fun s => push (l u) (H u s)) (angle (l u) t) :=
      (differentiableAt_push (hden u _).ne').comp _ hd1
    have h3 := deriv_push_comp_ne_zero (hsq u) hd1 (hderiv u _) (hden u _).ne'
    have h4 : HasDerivAt (fun t => push (l u) (H u (angle (l u) t)))
        (((1 - l u ^ 2) / (1 + 2 * l u * Real.cos t + l u ^ 2)) •
          deriv (fun s => push (l u) (H u s)) (angle (l u) t)) t :=
      hd2.hasDerivAt.scomp t (hasDerivAt_angle (habs u) t)
    rw [h4.deriv]
    have h5 : 0 < (1 - l u ^ 2) / (1 + 2 * l u * Real.cos t + l u ^ 2) := by
      have := deriv_angle_pos (habs u) t
      rwa [(hasDerivAt_angle (habs u) t).deriv] at this
    exact smul_ne_zero h5.ne' h3
  · -- injectivity
    intro u s t h
    have h1 := congrArg (push (-(l u))) h
    simp only [] at h1
    rw [push_neg_push (hden u _).ne' (hsq u), push_neg_push (hden u _).ne' (hsq u)] at h1
    obtain ⟨n, hn⟩ := hinj u _ _ h1
    exact ⟨n, sub_eq_of_angle_sub_eq (habs u) hn⟩
  · -- the cap
    intro u t ht
    exact hcircle u t (hcη u t ht)
  · -- the rest
    intro u t ht
    rcases lt_or_ge η (Real.cos (angle (l u) t)) with h | h
    · show push (l u) (H u (angle (l u) t)) 0 < 0
      rw [hcircle u t h]
      exact ht
    · exact (hfar u _ h).2

/-- A right-capped knot is joined by a capped family to its push by any of the Möbius maps
`push l` with `0 ≤ l < 1`, reparametrised by `angle l`. -/
theorem capIsotopic_push (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hk : IsRightCapped (k 0)) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) :
    CapIsotopic (k 0) (fun t => push l (k 0 (angle l t))) := by
  obtain ⟨c, hc, hcap, hrest⟩ := hk
  have hl0' : ∀ u, 0 ≤ l * Real.smoothTransition u := fun u =>
    mul_nonneg hl0 (Real.smoothTransition.nonneg u)
  have hl1' : ∀ u, l * Real.smoothTransition u < 1 := fun u =>
    lt_of_le_of_lt (mul_le_of_le_one_right hl0 (Real.smoothTransition.le_one u)) hl1
  have h := capIsotopic_push_of_family (fun _ => k 0) (fun u => l * Real.smoothTransition u)
    (η := c) (c := c) ((k.contDiff 0).comp contDiff_snd)
    (contDiff_const.mul Real.smoothTransition.contDiff) hl0' hl1'
    (fun _ => k.periodic 0) (fun _ t => k.deriv_ne_zero 0 t)
    (fun _ s t h => (k.injective h).2) (fun _ s hs => hcap s hs)
    (fun u s hs => ⟨den_pos_of_apply_zero_neg (hl0' u) (hrest s (by linarith)),
      push_apply_zero_neg (hl0' u) (hrest s (by linarith))⟩)
    hc (fun u t ht => lt_of_lt_of_le ht (cos_le_cos_angle (hl0' u) (hl1' u) t))
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, mul_zero, mul_one, push_zero,
    angle_zero_left] at h
  exact h

/-- The squared distance from a point to the point `(1, 0, 0)` of the unit circle. -/
theorem dist_unknotCurve_zero_sq (v : EuclideanSpace ℝ (Fin 3)) :
    dist v (unknotCurve 0) ^ 2 = (v 0 - 1) ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp [unknotCurve, Real.dist_eq]

/-- A family of knots that all run along the unit circle where `cos t > η` and stay at distance
at least `ρ` from the point `(1, 0, 0)` elsewhere becomes a capped family under a Möbius map
`push l` with `l` close enough to `1`. -/
theorem capIsotopic_push_of_ball (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) {η ρ l : ℝ}
    (hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2))
    (hper : ∀ u, Function.Periodic (G u) (2 * Real.pi))
    (hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, deriv (G u) t ≠ 0)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, G u s = G u t → ∃ n : ℤ, s - t = n * (2 * Real.pi))
    (hcap : ∀ u t, η < Real.cos t → G u t = unknotCurve t)
    (hfar : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, Real.cos t ≤ η → ρ ≤ dist (G u t) (G u 0))
    (hη : η < 1) (hρ : 0 < ρ) (hl0 : 0 < l) (hl1 : l < 1) (h1 : η * (1 + l ^ 2) < 2 * l)
    (h2 : (1 - l) ^ 2 * (1 + ρ) < l * ρ ^ 2) (h3 : 1 - l < l * ρ) :
    CapIsotopic (fun t => push l (G 0 (angle l t))) (fun t => push l (G 1 (angle l t))) := by
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have habs : |l| < 1 := abs_lt.2 ⟨by linarith, hl1⟩
  have hD : 0 < (1 + l ^ 2) - 2 * l * η := by nlinarith [sq_nonneg (1 - l)]
  have h := capIsotopic_push_of_family (fun u t => G (Real.smoothTransition u) t) (fun _ => l)
    (η := η) (c := (η * (1 + l ^ 2) - 2 * l) / ((1 + l ^ 2) - 2 * l * η))
    (hG.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
    contDiff_const (fun _ => hl0.le) (fun _ => hl1) (fun u => hper _)
    (fun u t => hderiv _ (hσ u) t) (fun u s t h => hinj _ (hσ u) s t h)
    (fun u s hs => hcap _ s hs) ?_ (div_neg_of_neg_of_pos (by linarith) hD) ?_
  · simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at h
    exact h
  · intro u s hs
    have hb : G (Real.smoothTransition u) 0 = unknotCurve 0 :=
      hcap _ 0 (by rw [Real.cos_zero]; exact hη)
    have hd := hfar _ (hσ u) s hs
    rw [hb] at hd
    have hd2 : ρ ^ 2 ≤ dist (G (Real.smoothTransition u) s) (unknotCurve 0) ^ 2 :=
      pow_le_pow_left₀ hρ.le hd 2
    rw [dist_unknotCurve_zero_sq] at hd2
    exact push_apply_zero_neg_of_far hl0 hρ h2 h3 hd2
  · intro u t ht
    rw [cos_angle habs, lt_div_iff₀ (one_add_two_mul_cos_add_sq_pos habs t)]
    have := (div_lt_iff₀ hD).1 ht
    linarith

/-- A capped family glues with a left-capped knot: if `k` and `k'` are joined by a capped family,
`k₂` is a left-capped knot, and the knot `S` follows `k` where `cos t ≤ 0` and `k₂` elsewhere,
then the curve that follows `k'` where `cos t ≤ 0` and `k₂` elsewhere is a knot isotopic to
`S`. -/
theorem CapIsotopic.exists_sum {k k' : ℝ → EuclideanSpace ℝ (Fin 3)} (h : CapIsotopic k k')
    (k₂ S : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h₂ : IsLeftCapped (k₂ 0))
    (hS : ∀ t, S 0 t = if Real.cos t ≤ 0 then k t else k₂ 0 t) :
    ∃ S' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, S' 0 t = if Real.cos t ≤ 0 then k' t else k₂ 0 t) ∧ S.IsotopicB S' := by
  obtain ⟨Γ, c, hc, hΓ, hper, hderiv, hinj, hcap, hrest, rfl, rfl⟩ := h
  obtain ⟨c₂, hc₂, hcap₂, hrest₂⟩ := h₂
  obtain ⟨T, T', hT, hT', hiso⟩ := exists_isotopic_of_capped_families Γ (fun _ => k₂ 0) hc hc₂ hΓ
    ((k₂.contDiff 0).comp contDiff_snd) (fun u _ => hper u) (fun _ _ => k₂.periodic 0)
    (fun u _ => hcap u) (fun _ _ => hcap₂) (fun u _ => hrest u) (fun _ _ => hrest₂)
    (fun u _ t _ => hderiv u t) (fun _ _ t _ => k₂.deriv_ne_zero 0 t)
    (fun u _ s t _ _ h => hinj u s t h) (fun _ _ s t _ _ h => (k₂.injective h).2)
  have hTS : T = S := by
    ext i t
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [hT, hS]
  rw [hTS] at hiso
  exact ⟨T', hT', hiso⟩

/-- A right-capped curve passes through `(1, 0, 0)` at the parameter `0`. -/
theorem apply_zero_of_isRightCapped {k : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsRightCapped k) :
    k 0 = !₂[1, 0, 0] := by
  obtain ⟨c, hc, hcap, -⟩ := hk
  rw [hcap 0 (by rw [Real.cos_zero]; linarith), Real.cos_zero, Real.sin_zero]

/-- A right-capped curve has the velocity `(0, 1, 0)` at the parameter `0`. -/
theorem deriv_zero_of_isRightCapped {k : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsRightCapped k) :
    deriv k 0 = !₂[0, 1, 0] := by
  obtain ⟨c, hc, hcap, -⟩ := hk
  have he : k =ᶠ[nhds 0] unknotCurve := by
    have hopen : IsOpen {t : ℝ | c < Real.cos t} :=
      isOpen_lt continuous_const Real.continuous_cos
    filter_upwards [hopen.mem_nhds (by show c < Real.cos 0; rw [Real.cos_zero]; linarith)]
      with t ht
    exact hcap t ht
  rw [he.deriv_eq, (hasDerivAt_unknotCurve 0).deriv, Real.sin_zero, Real.cos_zero, neg_zero]

/-- There are parameters `l < 1` as close to `1` as the Möbius push of a family of knots
requires. -/
theorem exists_push_parameter {η ρ : ℝ} (hη : η < 1) (hρ : 0 < ρ) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ η * (1 + l ^ 2) < 2 * l ∧ (1 - l) ^ 2 * (1 + ρ) < l * ρ ^ 2 ∧
      1 - l < l * ρ := by
  have e0 : ∀ᶠ l : ℝ in nhds 1, 0 < l :=
    continuousAt_const.eventually_lt continuousAt_id (by norm_num)
  have e1 : ∀ᶠ l : ℝ in nhds 1, η * (1 + l ^ 2) < 2 * l := by
    have c1 : Continuous fun l : ℝ => η * (1 + l ^ 2) := by fun_prop
    have c2 : Continuous fun l : ℝ => 2 * l := by fun_prop
    exact c1.continuousAt.eventually_lt c2.continuousAt (by norm_num; linarith)
  have e2 : ∀ᶠ l : ℝ in nhds 1, (1 - l) ^ 2 * (1 + ρ) < l * ρ ^ 2 := by
    have c1 : Continuous fun l : ℝ => (1 - l) ^ 2 * (1 + ρ) := by fun_prop
    have c2 : Continuous fun l : ℝ => l * ρ ^ 2 := by fun_prop
    exact c1.continuousAt.eventually_lt c2.continuousAt (by norm_num; positivity)
  have e3 : ∀ᶠ l : ℝ in nhds 1, 1 - l < l * ρ := by
    have c1 : Continuous fun l : ℝ => 1 - l := by fun_prop
    have c2 : Continuous fun l : ℝ => l * ρ := by fun_prop
    exact c1.continuousAt.eventually_lt c2.continuousAt (by norm_num; exact hρ)
  have e : ∀ᶠ l : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < l ∧ l < 1 ∧ η * (1 + l ^ 2) < 2 * l ∧
      (1 - l) ^ 2 * (1 + ρ) < l * ρ ^ 2 ∧ 1 - l < l * ρ := by
    filter_upwards [nhdsWithin_le_nhds e0, nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2,
      nhdsWithin_le_nhds e3, self_mem_nhdsWithin] with l h0 h1 h2 h3 h4
    exact ⟨h0, h4, h1, h2, h3⟩
  exact e.exists

/-- Two isotopic right-capped knots are joined by a chain of three capped families. -/
theorem exists_capIsotopic_chain
    (k k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : k.IsotopicB k') (hk : IsRightCapped (k 0)) (hk' : IsRightCapped (k' 0)) :
    ∃ L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin 3),
      CapIsotopic (k 0) L₁ ∧ CapIsotopic L₁ L₂ ∧ CapIsotopic (k' 0) L₂ := by
  obtain ⟨Φ, hΦ, rfl, rfl⟩ := h
  have hσ0 := Real.smoothTransition.zero
  have hσ1 := Real.smoothTransition.one
  -- the isotopy, run through by a smooth monotone function with values in `[0, 1]`
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      f = fun u t => Φ (Real.smoothTransition u) 0 t := ⟨_, rfl⟩
  have hfu : ∀ u, f u = Φ (Real.smoothTransition u) 0 := fun u => by rw [hf]
  have hf0 : f 0 = Φ 0 0 := by rw [hfu, hσ0]
  have hf1 : f 1 = Φ 1 0 := by rw [hfu, hσ1]
  have hfs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) := by
    rw [hf]
    exact (Link.contMDiff_prod_iff_contDiff.1 (hΦ 0)).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  -- the velocity at the parameter `0`
  have hd : ∀ u t, HasDerivAt (f u) (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (u, t) (0, 1)) t := by
    intro u t
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (u, t)) (u, t) :=
      (hfs.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun t' : ℝ => (u, t')) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
    exact h1.comp_hasDerivAt t h2
  have hv : ContDiff ℝ ∞ fun u => deriv (f u) 0 := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2)) :=
      hfs.fderiv_right (m := ∞) (by simp)
    have h2 : ContDiff ℝ ∞ fun u : ℝ =>
        fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (u, 0) ((0 : ℝ), (1 : ℝ)) :=
      (h1.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
    have h3 : (fun u => deriv (f u) 0) = fun u : ℝ =>
        fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (u, 0) ((0 : ℝ), (1 : ℝ)) :=
      funext fun u => (hd u 0).deriv
    rw [h3]
    exact h2
  have hv0 : ∀ u, deriv (f u) 0 ≠ 0 := fun u => by
    rw [hfu]
    exact (Φ _).deriv_ne_zero 0 0
  have hv00 : deriv (f 0) 0 = !₂[0, 1, 0] := by rw [hf0]; exact deriv_zero_of_isRightCapped hk
  have hv01 : deriv (f 1) 0 = !₂[0, 1, 0] := by rw [hf1]; exact deriv_zero_of_isRightCapped hk'
  -- normalisation of the position and the velocity at the parameter `0`
  obtain ⟨A, hA, hAinj, hAv, hAid⟩ := exists_jetNormal (fun u => deriv (f u) 0) hv hv0 hv00
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      F = fun u t => !₂[1, 0, 0] + A u (f u t - f u 0) := ⟨_, rfl⟩
  have hFs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) := by
    rw [hF]
    exact contDiff_const.add (hA.comp (contDiff_fst.prodMk
      (hfs.sub (hfs.comp (contDiff_fst.prodMk contDiff_const)))))
  have hFper : ∀ u, Function.Periodic (F u) (2 * Real.pi) := by
    intro u t
    simp only [hF, hfu]
    rw [(Φ _).periodic 0 t]
  have hFd : ∀ u t, HasDerivAt (F u) (A u (deriv (f u) t)) t := by
    intro u t
    have h1 : HasDerivAt (fun s => f u s - f u 0) (deriv (f u) t) t := by
      have := (hd u t).sub_const (f u 0)
      rwa [← (hd u t).deriv] at this
    have h2 := ((A u).hasFDerivAt.comp_hasDerivAt t h1).const_add (!₂[1, 0, 0])
    rw [hF]
    exact h2
  have hFderiv : ∀ u t, deriv (F u) t ≠ 0 := by
    intro u t
    rw [(hFd u t).deriv]
    intro h0
    have h1 : deriv (f u) t = 0 := hAinj u (h0.trans (map_zero _).symm)
    rw [hfu] at h1
    exact (Φ _).deriv_ne_zero 0 t h1
  have hFinj : ∀ u s t, F u s = F u t → ∃ n : ℤ, s - t = n * (2 * Real.pi) := by
    intro u s t h
    simp only [hF] at h
    have h1 := hAinj u (add_left_cancel h)
    have h2 : f u s = f u t := by
      have := congrArg (fun x => x + f u 0) h1
      simpa using this
    rw [hfu] at h2
    exact ((Φ _).injective h2).2
  have hF0 : ∀ u, F u 0 = !₂[1, 0, 0] := by
    intro u
    simp only [hF, sub_self, map_zero, add_zero]
  have hF1 : ∀ u, deriv (F u) 0 = !₂[0, 1, 0] := fun u => by
    rw [(hFd u 0).deriv]
    exact hAv u
  have hFk : ∀ t, F 0 t = Φ 0 0 t := by
    intro t
    simp only [hF]
    rw [hAid 0 hv00, hf0, apply_zero_of_isRightCapped hk]
    simp
  have hFk' : ∀ t, F 1 t = Φ 1 0 t := by
    intro t
    simp only [hF]
    rw [hAid 1 hv01, hf1, apply_zero_of_isRightCapped hk']
    simp
  -- a common standard arc around the parameter `0`
  obtain ⟨c₁, hc₁, hcap₁, -⟩ := id hk
  obtain ⟨c₁', hc₁', hcap₁', -⟩ := id hk'
  obtain ⟨G, η, hη, hGs, hGper, hGderiv, hGinj, hGcap, hGc, hGU⟩ :=
    exists_standard_near_zero F hFs hFper (fun u _ => hFderiv u) (fun u _ => hFinj u)
      (fun u _ => hF0 u) (fun u _ => hF1 u) (c := max c₁ c₁')
      (lt_trans (max_lt hc₁ hc₁') one_pos)
  have hG0 : G 0 = Φ 0 0 := by
    funext t
    rcases le_or_gt (Real.cos t) (max c₁ c₁') with h | h
    · rw [hGc 0 t h, hFk]
    · rw [hGU 0 t (by rw [hFk]; exact hcap₁ t (lt_of_le_of_lt (le_max_left _ _) h)), hFk]
  have hG1 : G 1 = Φ 1 0 := by
    funext t
    rcases le_or_gt (Real.cos t) (max c₁ c₁') with h | h
    · rw [hGc 1 t h, hFk']
    · rw [hGU 1 t (by rw [hFk']; exact hcap₁' t (lt_of_le_of_lt (le_max_right _ _) h)), hFk']
  -- a ball around `(1, 0, 0)` that the knots of the family only meet in the standard arc
  obtain ⟨ρ, hρ, hfar⟩ := exists_pos_le_dist_base G hGs.continuous hGper hGinj hη
  obtain ⟨l, hl0, hl1, h1, h2, h3⟩ := exists_push_parameter hη hρ
  have hmid := capIsotopic_push_of_ball G hGs hGper hGderiv hGinj hGcap hfar hη hρ hl0 hl1 h1 h2 h3
  rw [hG0, hG1] at hmid
  exact ⟨_, _, capIsotopic_push (Φ 0) hk hl0.le hl1, hmid, capIsotopic_push (Φ 1) hk' hl0.le hl1⟩

/-- In a sum position the sum follows the first summand where `cos t ≤ 0` and the second summand
elsewhere. -/
theorem eq_ite_of_isSumPosition
    {k₁ k₂ S : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSumPosition (k₁ 0) (k₂ 0) (S 0)) (t : ℝ) :
    S 0 t = if Real.cos t ≤ 0 then k₁ 0 t else k₂ 0 t := by
  obtain ⟨T, hT, hTs⟩ := exists_isSumPosition_of_capped k₁ k₂ h.1 h.2.1
  rw [← hTs.unique h, hT]

/-- The sum does not depend on the first summand up to isotopy: two sum positions with the same
second summand and isotopic first summands have isotopic sums. -/
theorem isotopic_of_isSumPosition_left
    {k₁ k₁' k₂ S S' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : k₁.IsotopicB k₁') (hS : IsSumPosition (k₁ 0) (k₂ 0) (S 0))
    (hS' : IsSumPosition (k₁' 0) (k₂ 0) (S' 0)) : S.IsotopicB S' := by
  obtain ⟨L₁, L₂, c1, c2, c3⟩ := exists_capIsotopic_chain k₁ k₁' h hS.1 hS'.1
  obtain ⟨S₁, hS₁, i1⟩ := c1.exists_sum k₂ S hS.2.1 (eq_ite_of_isSumPosition hS)
  obtain ⟨S₂, hS₂, i2⟩ := c2.exists_sum k₂ S₁ hS.2.1 hS₁
  obtain ⟨S₂', hS₂', i3⟩ := c3.exists_sum k₂ S' hS.2.1 (eq_ite_of_isSumPosition hS')
  have e : S₂ = S₂' := by
    ext i t
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [hS₂, hS₂']
  rw [← e] at i3
  exact i1.trans (i2.trans i3.symm)

/-- The sum does not depend on the summands up to isotopy: two sum positions with isotopic first
summands and isotopic second summands have isotopic sums. -/
theorem isotopic_of_isSumPosition
    {k₁ k₁' k₂ k₂' S S' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : k₁.IsotopicB k₁') (h₂ : k₂.IsotopicB k₂') (hS : IsSumPosition (k₁ 0) (k₂ 0) (S 0))
    (hS' : IsSumPosition (k₁' 0) (k₂' 0) (S' 0)) : S.IsotopicB S' := by
  obtain ⟨T, -, hT⟩ := exists_isSumPosition_of_capped k₁' k₂ hS'.1 hS.2.1
  have i1 : S.IsotopicB T := isotopic_of_isSumPosition_left h₁ hS hT
  have hT' : IsSumPosition (k₂.swapSides 0) (k₁'.swapSides 0) (T.swapSides 0) := hT.swap
  have hS'' : IsSumPosition (k₂'.swapSides 0) (k₁'.swapSides 0) (S'.swapSides 0) := hS'.swap
  have i2 : T.swapSides.IsotopicB S'.swapSides :=
    isotopic_of_isSumPosition_left
      (k₂.isotopic_swapSides.trans (h₂.trans k₂'.isotopic_swapSides.symm)) hT' hS''
  exact i1.trans (T.isotopic_swapSides.symm.trans (i2.trans S'.isotopic_swapSides))

end SumUnique

/-- The connected sum is unique up to isotopy: two connected sums of the same two knots are
isotopic. -/
theorem IsConnectedSum.isotopic
    {K₁ K₂ K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) (h' : IsConnectedSum K₁ K₂ K') : K.IsotopicB K' := by
  obtain ⟨k₁, k₂, k, i₁, i₂, i₃, hs⟩ := h
  obtain ⟨k₁', k₂', k', i₁', i₂', i₃', hs'⟩ := h'
  exact i₃.symm.trans ((SumUnique.isotopic_of_isSumPosition (i₁.trans i₁'.symm)
    (i₂.trans i₂'.symm) hs hs').trans i₃')

/-- Connected sums of isotopic knots are isotopic: the connected sum is a well defined operation
on isotopy classes of knots. -/
theorem IsConnectedSum.isotopic_of_isotopic
    {K₁ K₂ K K₁' K₂' K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) (h' : IsConnectedSum K₁' K₂' K') (h₁ : K₁.IsotopicB K₁')
    (h₂ : K₂.IsotopicB K₂') : K.IsotopicB K' :=
  h.isotopic (h'.congr h₁.symm h₂.symm (Link.IsotopicB.refl K'))

/-- Once one connected sum `K` of two knots is known, their connected sums are exactly the knots
isotopic to `K`. -/
theorem IsConnectedSum.iff_isotopic
    {K₁ K₂ K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) : IsConnectedSum K₁ K₂ K' ↔ K.IsotopicB K' :=
  ⟨h.isotopic, fun hi => h.congr (Link.IsotopicB.refl K₁) (Link.IsotopicB.refl K₂) hi⟩

/-- The connected sums of a knot `K` and the trivial knot are exactly the knots isotopic to
`K`. -/
theorem isConnectedSum_unknot_right_iff
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsConnectedSum K unknot K' ↔ K.IsotopicB K' :=
  (isConnectedSum_unknot_right K).iff_isotopic

/-- The connected sums of the trivial knot and a knot `K` are exactly the knots isotopic to
`K`. -/
theorem isConnectedSum_unknot_left_iff
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsConnectedSum unknot K K' ↔ K.IsotopicB K' :=
  (isConnectedSum_unknot_left K).iff_isotopic

/-- The left-handed trefoil is not a connected sum of two trivial knots. -/
theorem not_isConnectedSum_unknot_unknot_leftTrefoil :
    ¬IsConnectedSum unknot unknot leftTrefoil := fun h =>
  not_isotopic_leftTrefoil_unknot (isConnectedSum_unknot_right_iff.1 h).symm

/-- The connected sum of a finite list of knots is unique up to isotopy. -/
theorem IsIteratedConnectedSum.isotopic :
    ∀ {Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}
      {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1},
      IsIteratedConnectedSum Ps K → IsIteratedConnectedSum Ps K' → K.IsotopicB K'
  | [], _, _, h, h' => Link.IsotopicB.trans h (Link.IsotopicB.symm h')
  | [_], _, _, h, h' => Link.IsotopicB.trans h (Link.IsotopicB.symm h')
  | _ :: _ :: _, _, _, ⟨_, h₁, h₂⟩, ⟨_, h₁', h₂'⟩ =>
    h₂.isotopic_of_isotopic h₂' (Link.IsotopicB.refl _) (IsIteratedConnectedSum.isotopic h₁ h₁')

end Knot
