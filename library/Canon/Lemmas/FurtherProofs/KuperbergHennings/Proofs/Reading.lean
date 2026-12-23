/-
The rotational Gauss code of a plane diagram with one underpass arc and one overpass arc on every
component.
-/
import Canon.Lemmas.Diagram.PlaneMoveWrithe
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.Assembly

/-!
# Reading a diagram with one overpass arc on every component

Let every component of a plane diagram pass under its crossings first and over them afterwards, from
its base point on.  The rotational Gauss code of the diagram lists the underpasses and then the
overpasses.  At a crossing the difference of the numbers of half-turns is the difference of the
angles of the two tangents, in half-turns and rounded up, and the Boolean of the crossing is the
rest.

## Main results

* `FurtherProofs.KuperbergHennings.isRotationalGaussCode_of_arcs`: the code.
* `FurtherProofs.KuperbergHennings.HasMatchingDiagrams.of_angles`: matching diagrams of a
  3-manifold, from the angles of the link diagram.
-/

open scoped Manifold ContDiff
open Real Set Diagram Kuperberg

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- The difference of two numbers, rounded up, from their integral and fractional parts. -/
theorem ceil_sub_eq (a b : ℝ) :
    ⌈a - b⌉ = ⌊a⌋ - ⌊b⌋ + if Int.fract b < Int.fract a then 1 else 0 := by
  have ha := Int.floor_add_fract a
  have hb := Int.floor_add_fract b
  have ha0 := Int.fract_nonneg a
  have hb0 := Int.fract_nonneg b
  have ha1 := Int.fract_lt_one a
  have hb1 := Int.fract_lt_one b
  rw [Int.ceil_eq_iff]
  split_ifs with h <;> push_cast <;> constructor <;> linarith

/-- The sign of the sine of a difference of angles, from their half-turns. -/
theorem sin_sub_pos_iff {a b : ℝ} (h : sin (π * a - π * b) ≠ 0) :
    0 < sin (π * a - π * b) ↔ (Even (⌊a⌋ + ⌊b⌋) ↔ Int.fract b < Int.fract a) := by
  have ha := Int.floor_add_fract a
  have hb := Int.floor_add_fract b
  have ha0 := Int.fract_nonneg a
  have hb0 := Int.fract_nonneg b
  have ha1 := Int.fract_lt_one a
  have hb1 := Int.fract_lt_one b
  have hpi := pi_pos
  have he : sin (π * a - π * b) =
      (-1) ^ (⌊a⌋ - ⌊b⌋) * sin (π * (Int.fract a - Int.fract b)) := by
    rw [← sin_add_int_mul_pi]
    congr 1
    push_cast
    linear_combination π * (hb - ha)
  have hs : 0 < sin (π * (Int.fract a - Int.fract b)) ↔ Int.fract b < Int.fract a := by
    constructor
    · intro hpos
      by_contra hle
      exact absurd hpos (not_lt.2 (sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)))
    · exact fun hlt => sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  rw [he] at h ⊢
  rcases Int.even_or_odd (⌊a⌋ + ⌊b⌋) with hev | hodd
  · have hev' : Even (⌊a⌋ - ⌊b⌋) := Int.even_sub.2 (Int.even_add.1 hev)
    rw [hev'.neg_one_zpow, one_mul, hs]
    exact ⟨fun hx => ⟨fun _ => hx, fun _ => hev⟩, fun hx => hx.1 hev⟩
  · have hodd' : Odd (⌊a⌋ - ⌊b⌋) := Int.odd_sub.2 (Int.odd_add.1 hodd)
    have hne : ¬ Even (⌊a⌋ + ⌊b⌋) := Int.not_even_iff_odd.2 hodd
    rw [hodd'.neg_one_zpow] at h ⊢
    rw [neg_one_mul, neg_pos, ← not_le, le_iff_lt_or_eq, hs]
    have h0 : (0 : ℝ) ≠ sin (π * (Int.fract a - Int.fract b)) := fun h' => h <| by
      rw [← h', mul_zero]
    simp only [h0, or_false, hne, false_iff]

/-- The determinant of two vectors with given angles. -/
theorem planeDet_polar (r r' a b : ℝ) :
    planeDet (r • !₂[cos b, sin b]) (r' • !₂[cos a, sin a]) = r * r' * sin (a - b) := by
  simp only [planeDet, PiLp.smul_apply, smul_eq_mul, sin_sub]
  simp
  ring

/-- The numbers of one label in a list of labels with numbers. -/
theorem sum_filter_map {m : ℕ} {l : List (Fin m)} (hl : l.Nodup) (c : Bool) (g : Fin m → ℤ)
    (x : Fin m) :
    (((l.map fun y => (y, c, g y)).filter fun p => p.1 = x).map fun p => p.2.2).sum =
      if x ∈ l then g x else 0 := by
  have h1 : (l.map fun y => (y, c, g y)).filter (fun p => decide (p.1 = x)) =
      (l.filter fun y => decide (y = x)).map fun y => (y, c, g y) := by
    rw [List.filter_map]
    rfl
  rw [h1, List.map_map, List.filter_eq, List.map_replicate, List.sum_replicate]
  split_ifs with h
  · rw [List.count_eq_one_of_mem hl h, one_smul]
    rfl
  · rw [List.count_eq_zero_of_not_mem h, zero_smul]

/-- A parameter within one turn is determined by the point of the circle. -/
theorem eq_of_sameParam {n : ℕ} {i j : Fin n} {c v w : ℝ} (h : SameParam i j v w)
    (hv : v ∈ Ico c (c + 2 * π)) (hw : w ∈ Ico c (c + 2 * π)) : v = w := by
  obtain ⟨-, k, hk⟩ := h
  have hpi := pi_pos
  have h4 : (-1 : ℝ) < k := by
    by_contra hle
    nlinarith [not_lt.1 hle, hv.1, hw.2]
  have h5 : (k : ℝ) < 1 := by
    by_contra hle
    nlinarith [not_lt.1 hle, hv.2, hw.1]
  have h6 : -1 < k := by exact_mod_cast h4
  have h7 : k < 1 := by exact_mod_cast h5
  obtain rfl : k = 0 := by omega
  linarith [show v - w = 0 by simpa using hk]

section Reading

variable {n m : ℕ} {D : PlaneDiagram n} {b : Fin n → ℝ} {o u : Fin m → Fin n} {s r : Fin m → ℝ}
  {θ : Fin n → ℝ → ℝ} {W : Fin n → ℤ}

/-- **The rotational Gauss code of a diagram with one underpass arc and one overpass arc on every
component.**  The crossing `x` is on the component `o x` at the parameter `s x`, which passes over,
and on the component `u x` at the parameter `r x`. -/
theorem isRotationalGaussCode_of_arcs (hs : ∀ x, s x ∈ Ico (b (o x)) (b (o x) + 2 * π))
    (hr : ∀ x, r x ∈ Ico (b (u x)) (b (u x) + 2 * π)) (hrs : ∀ x y, u x = o y → r x < s y)
    (hD : ∀ x, D (o x) (s x) = D (u x) (r x)) (hover : ∀ x, D.IsOver (o x) (s x))
    (hinj : Function.Injective fun x => D (o x) (s x))
    (hrange : ∀ p ∈ D.crossings, ∃ x, D (o x) (s x) = p)
    (hθ : ∀ i, Hennings.IsTangentAngle (D i) (θ i) ∧ 0 ≤ θ i (b i) ∧ θ i (b i) < 2 * π ∧
      θ i (b i + 2 * π) - θ i (b i) = 2 * π * W i) {U O : Fin n → List (Fin m)}
    (hU : ∀ i, (U i).Pairwise (fun x y => r x < r y) ∧ ∀ x, x ∈ U i ↔ u x = i)
    (hO : ∀ i, (O i).Pairwise (fun x y => s x < s y) ∧ ∀ x, x ∈ O i ↔ o x = i) :
    Hennings.IsRotationalGaussCode D b
      (fun x => decide (Int.fract (θ (o x) (s x) / π) < Int.fract (θ (u x) (r x) / π))) W fun i =>
        ((U i).map fun x => (x, false, ⌊θ (u x) (r x) / π⌋)) ++
          (O i).map fun x => (x, true, ⌊θ (o x) (s x) / π⌋) := by
  have hne : ∀ x, ¬ SameParam (o x) (u x) (s x) (r x) := fun x h =>
    (hrs x x h.1.symm).ne' (eq_of_sameParam h (hs x) (h.1 ▸ hr x))
  have hcross : ∀ x, D (o x) (s x) ∈ D.crossings := fun x =>
    ⟨o x, u x, s x, r x, rfl, (hD x).symm, hne x⟩
  have hlow : ∀ x, ¬ D.IsOver (u x) (r x) := fun x => (D.isOver_xor (hD x) (hne x)).1 (hover x)
  refine ⟨θ, fun x => D (o x) (s x), fun i => (U i).map r ++ (O i).map s, hθ, hinj, ?_,
    fun i => ⟨?_, fun v => ?_, ?_⟩, fun x => ?_⟩
  · refine Subset.antisymm ?_ fun p hp => hrange p hp
    rintro _ ⟨x, rfl⟩
    exact hcross x
  · rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨(hU i).1, (hO i).1, ?_⟩
    simp only [List.mem_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hrs x y ((((hU i).2 x).1 hx).trans (((hO i).2 y).1 hy).symm)
  · rw [List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain rfl := ((hU i).2 x).1 hx
        exact ⟨(hr x).1, (hr x).2, hD x ▸ hcross x⟩
      · obtain rfl := ((hO i).2 x).1 hx
        exact ⟨(hs x).1, (hs x).2, hcross x⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨x, hx⟩ := hrange _ h3
      rcases D.no_triple hx.symm (hD x) with h | h | h
      · obtain rfl := h.1
        exact Or.inr ⟨x, ((hO _).2 x).2 rfl, (eq_of_sameParam h ⟨h1, h2⟩ (hs x)).symm⟩
      · exact absurd h (hne x)
      · obtain rfl := h.1
        exact Or.inl ⟨x, ((hU _).2 x).2 rfl, (eq_of_sameParam h ⟨h1, h2⟩ (hr x)).symm⟩
  · refine List.rel_append ?_ ?_ <;>
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] <;>
      intro x hx
    · obtain rfl := ((hU i).2 x).1 hx
      exact ⟨(hD x).symm, by simpa using hlow x, rfl⟩
    · obtain rfl := ((hO i).2 x).1 hx
      exact ⟨rfl, by simpa using hover x, rfl⟩
  · have hsum : ∑ i, (((((U i).map fun x => (x, false, ⌊θ (u x) (r x) / π⌋)) ++
        (O i).map fun x => (x, true, ⌊θ (o x) (s x) / π⌋)).filter fun p => p.1 = x).map
          fun p => p.2.2).sum = ⌊θ (u x) (r x) / π⌋ + ⌊θ (o x) (s x) / π⌋ := by
      simp_rw [List.filter_append, List.map_append, List.sum_append]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_congr rfl fun i _ => sum_filter_map ((hU i).1.imp fun h => ?_) _ _ x]
        · simp [(hU _).2]
        · rintro rfl
          exact lt_irrefl _ h
      · rw [Finset.sum_congr rfl fun i _ => sum_filter_map ((hO i).1.imp fun h => ?_) _ _ x]
        · simp [(hO _).2]
        · rintro rfl
          exact lt_irrefl _ h
    have hdet : planeDet (deriv (D (o x)) (s x)) (deriv (D (u x)) (r x)) =
        ‖deriv (D (o x)) (s x)‖ * ‖deriv (D (u x)) (r x)‖ *
          sin (π * (θ (u x) (r x) / π) - π * (θ (o x) (s x) / π)) := by
      conv_lhs => rw [(hθ (o x)).1.2 (s x), (hθ (u x)).1.2 (r x), planeDet_polar]
      rw [mul_div_cancel₀ _ pi_ne_zero, mul_div_cancel₀ _ pi_ne_zero]
    have h0 := D.planeDet_deriv_ne_zero (hD x) (hne x)
    have hw : D.localWrithe (D (o x) (s x)) = 1 ↔
        0 < sin (π * (θ (u x) (r x) / π) - π * (θ (o x) (s x) / π)) := by
      have hpos : 0 < ‖deriv (D (o x)) (s x)‖ * ‖deriv (D (u x)) (r x)‖ :=
        mul_pos (norm_pos_iff.2 (D.deriv_ne_zero _ _)) (norm_pos_iff.2 (D.deriv_ne_zero _ _))
      rw [← mul_pos_iff_of_pos_left hpos, ← hdet,
        D.localWrithe_of_over (hD x) (hne x) (hover x)]
      split_ifs with h <;> simp [h]
    rw [hsum, decide_eq_true_eq, hw, sin_sub_pos_iff fun h => h0 (by rw [hdet, h, mul_zero])]
    tauto

end Reading

/-- A tangent angle can be chosen between `0` and `2π` at a given parameter. -/
theorem exists_isTangentAngle_sub {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    (h : Hennings.IsTangentAngle γ θ) (b : ℝ) :
    ∃ z : ℤ, Hennings.IsTangentAngle γ (fun t => θ t - 2 * π * z) ∧ 0 ≤ θ b - 2 * π * z ∧
      θ b - 2 * π * z < 2 * π := by
  have h2 : (0 : ℝ) < 2 * π := two_pi_pos
  refine ⟨⌊θ b / (2 * π)⌋, ⟨h.1.sub continuous_const, fun t => ?_⟩, ?_, ?_⟩
  · rw [mul_comm (2 * π), cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
    exact h.2 t
  · have := (le_div_iff₀ h2).1 (Int.floor_le (θ b / (2 * π)))
    linarith
  · have := (div_lt_iff₀ h2).1 (Int.lt_floor_add_one (θ b / (2 * π)))
    linarith

section Matching

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o o' : Manifold.Orientation (𝓡∂ 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) p} {n m : ℕ}
  {H₁ H₂ : Set M} {α γ : Fin n → Circle → M} {W : Fin n → ℤ} {lower upper : Fin n → List (Fin m)}
  {N T : Fin m → ℤ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {D : PlaneDiagram n}
  {b : Fin n → ℝ} {i j : Fin m → Fin n} {s r : Fin m → ℝ} {θ : Fin n → ℝ → ℝ}

/-- **Matching diagrams from the angles of the link diagram.**  Every component of the diagram `D`
passes under its crossings first and over them afterwards; the crossing `x` is passed over by the
component `i x` at the parameter `s x` and under by the component `j x` at the parameter `r x`.  The
number `N x` of the Heegaard diagram is the difference of the angles of the two tangents, in
half-turns. -/
theorem HasMatchingDiagrams.of_angles (hF : Manifold.IsFraming o F)
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α γ (fun i => ((W i : ℝ) / 2, lower i))
      (fun i => ((W i : ℝ) / 2, upper i)) N T)
    (hpres : Integrals.IsFramedValue.IsPresented o F H₁ H₂ α γ)
    (hL : Kirby.IsSurgery L M o') (hLK : L.toLink.IsotopicB K.toSphere) (hD : D.IsProjectionOf K)
    (hw : ∀ i, D.selfWrithe i = L.framing i) (hs : ∀ x, s x ∈ Ico (b (i x)) (b (i x) + 2 * π))
    (hr : ∀ x, r x ∈ Ico (b (j x)) (b (j x) + 2 * π)) (hrs : ∀ x y, j x = i y → r x < s y)
    (hsr : ∀ x, D (i x) (s x) = D (j x) (r x)) (hover : ∀ x, D.IsOver (i x) (s x))
    (hinj : Function.Injective fun x => D (i x) (s x))
    (hrange : ∀ p ∈ D.crossings, ∃ x, D (i x) (s x) = p)
    (hθ : ∀ i, Hennings.IsTangentAngle (D i) (θ i) ∧ θ i (b i + 2 * π) - θ i (b i) = 2 * π * W i)
    (hW : ∀ i, Odd (W i))
    (hlower : ∀ k, (lower k).Pairwise (fun x y => s y < s x) ∧ ∀ x, x ∈ lower k ↔ i x = k)
    (hupper : ∀ k, (upper k).Pairwise (fun x y => r y < r x) ∧ ∀ x, x ∈ upper k ↔ j x = k)
    (c c' e e' : Fin n → ℤ)
    (hN : ∀ x, N x + 1 = ⌈(θ (j x) (r x) - θ (i x) (s x)) / π⌉ + 2 * (c (i x) + c' (j x)))
    (hT : ∀ x, T x = e (i x) + e' (j x)) : HasMatchingDiagrams o o' := by
  choose z hz using fun k => exists_isTangentAngle_sub (hθ k).1 (b k)
  have hcode' := isRotationalGaussCode_of_arcs (θ := fun k t => θ k t - 2 * π * z k) (W := W)
    (U := fun k => (upper k).reverse) (O := fun k => (lower k).reverse) hs hr hrs hsr hover hinj
    hrange (fun k => ⟨(hz k).1, (hz k).2.1, (hz k).2.2, by rw [← (hθ k).2]; ring⟩)
    (fun k => ⟨List.pairwise_reverse.2 (hupper k).1, by simpa using (hupper k).2⟩)
    (fun k => ⟨List.pairwise_reverse.2 (hlower k).1, by simpa using (hlower k).2⟩)
  refine ⟨F, hF, n, m, H₁, H₂, α, γ, N, T, W,
    fun k => (upper k).reverse.map fun x => (x, ⌊(θ (j x) (r x) - 2 * π * z (j x)) / π⌋),
    fun k => (lower k).reverse.map fun x => (x, ⌊(θ (i x) (s x) - 2 * π * z (i x)) / π⌋), ?_, hpres,
    L, K, D, b, fun x => decide (Int.fract ((θ (i x) (s x) - 2 * π * z (i x)) / π) <
      Int.fract ((θ (j x) (r x) - 2 * π * z (j x)) / π)), hL, hLK, hD, hw, ?_, hW,
    fun k => c k - z k, fun k => c' k + z k, e, e', ?_⟩
  · simpa [Function.comp_def] using hcode
  · simpa [Function.comp_def] using hcode'
  · intro k l x h h' hk hl
    simp only [List.mem_map, List.mem_reverse, Prod.mk.injEq] at hk hl
    obtain ⟨_, hk, rfl, rfl⟩ := hk
    obtain ⟨y, hl, rfl, rfl⟩ := hl
    obtain rfl := ((hlower k).2 y).1 hk
    obtain rfl := ((hupper l).2 y).1 hl
    have h1 : (θ (j y) (r y) - 2 * π * z (j y)) / π - (θ (i y) (s y) - 2 * π * z (i y)) / π =
        (θ (j y) (r y) - θ (i y) (s y)) / π + ((2 * (z (i y) - z (j y)) : ℤ) : ℝ) := by
      push_cast
      field_simp
      ring
    have h2 := ceil_sub_eq ((θ (j y) (r y) - 2 * π * z (j y)) / π)
      ((θ (i y) (s y) - 2 * π * z (i y)) / π)
    rw [h1, Int.ceil_add_intCast] at h2
    simp only [decide_eq_true_eq]
    exact ⟨by rw [hN]; linear_combination h2, hT y⟩

end Matching

end FurtherProofs.KuperbergHennings
