/-
Ambient isotopies of the product of the plane with the line that move every point within its
vertical line or within its horizontal plane.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Knot.AmbientIsotopic
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.OrderClosed

/-!
# Vertical and horizontal ambient isotopies

The space is written `ℂ × ℝ`: a plane of complex numbers times a line of heights.

* `Knot.ambientIsotopic_of_injOn_fst`: two compact sets with the same projection to the plane,
  each met at most once by every vertical line, are ambient isotopic, by an isotopy that moves
  points vertically.
* `Knot.twoStrand A B`: the union of the two strands `z ↦ (A z, z)` and `z ↦ (B z, z)` over the
  heights `-1 ≤ z ≤ 1`.
* `Knot.ambientIsotopic_twoStrand`: if `B z - A z = (1 - z ^ 2) * Q z` with `Q` continuous and
  without zeros, the two strands are ambient isotopic to the standard pair
  `Knot.twoStrand 0 fun z => 1 - z ^ 2`, by an isotopy that moves points horizontally.
* `Knot.exists_quotient`: such a `Q` exists as soon as `B - A` is continuous, does not vanish
  between the heights `-1` and `1`, and is linear near both of them.
* `Knot.ambientIsotopic_planeCircle_twoStrand`: the unit circle of the plane of height `0` is
  ambient isotopic to the standard pair of strands.
* `Knot.ambientIsotopic_twoStrand_of_injOn_polygonPath`: so is every compact set that projects
  injectively onto a simple closed polygon of the plane.
* `Knot.ambientIsotopic_of_injOn_shadow`, `Knot.ambientIsotopic_circle_of_injOn_shadow`: hence
  all closed polygons of Euclidean `3`-space with injective vertical projection are ambient
  isotopic to each other and to the unit circle of the horizontal plane.
-/

open Set

namespace Knot

section Shear

variable {X : Type*} [TopologicalSpace X] [NormalSpace X] [T2Space X]

/-- A compact subset of `X × ℝ` that every vertical line meets at most once lies on the graph of
a continuous function on `X`. -/
theorem exists_continuous_graph {K : Set (X × ℝ)} (hK : IsCompact K) (hinj : InjOn Prod.fst K) :
    ∃ F : C(X, ℝ), ∀ p ∈ K, F p.1 = p.2 := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have he : Topology.IsClosedEmbedding (fun p : K => p.1.1) :=
    (continuous_fst.comp continuous_subtype_val).isClosedEmbedding
      (fun p q h => Subtype.ext (hinj p.2 q.2 h))
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension' he
    ⟨fun p : K => p.1.2, continuous_snd.comp continuous_subtype_val⟩
  exact ⟨F, fun p hp => congrFun hF ⟨p, hp⟩⟩

/-- Two compact subsets of `X × ℝ` with the same projection to `X`, each met at most once by
every vertical line, are ambient isotopic: slide every vertical line along itself. -/
theorem ambientIsotopic_of_injOn_fst {K K' : Set (X × ℝ)} (hK : IsCompact K)
    (hK' : IsCompact K') (hinj : InjOn Prod.fst K) (hinj' : InjOn Prod.fst K')
    (himg : Prod.fst '' K = Prod.fst '' K') : AmbientIsotopic K K' := by
  obtain ⟨F, hF⟩ := exists_continuous_graph hK hinj
  obtain ⟨F', hF'⟩ := exists_continuous_graph hK' hinj'
  refine ⟨fun t =>
    { toFun := fun p => (p.1, p.2 + (t : ℝ) * (F' p.1 - F p.1))
      invFun := fun p => (p.1, p.2 - (t : ℝ) * (F' p.1 - F p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, ?_, ?_, ?_⟩
  · change Continuous fun p : unitInterval × (X × ℝ) =>
      (p.2.1, p.2.2 + (p.1 : ℝ) * (F' p.2.1 - F p.2.1))
    fun_prop
  · ext p <;> simp
  · have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨p', hp', hpp'⟩ : p.1 ∈ Prod.fst '' K' := himg ▸ mem_image_of_mem _ hp
      have e : (p.1, p.2 + ((1 : unitInterval) : ℝ) * (F' p.1 - F p.1)) = p' := by
        refine Prod.ext hpp'.symm ?_
        change p.2 + ((1 : unitInterval) : ℝ) * (F' p.1 - F p.1) = p'.2
        rw [h1, hF p hp, ← hpp', hF' p' hp']
        ring
      change (p.1, p.2 + ((1 : unitInterval) : ℝ) * (F' p.1 - F p.1)) ∈ K'
      rw [e]
      exact hp'
    · intro hq
      obtain ⟨p, hp, hpq⟩ : q.1 ∈ Prod.fst '' K := himg ▸ mem_image_of_mem _ hq
      refine ⟨p, hp, Prod.ext hpq ?_⟩
      change p.2 + ((1 : unitInterval) : ℝ) * (F' p.1 - F p.1) = q.2
      rw [h1, hF p hp, hpq, hF' q hq]
      ring

end Shear

/-- A continuous family of affine maps of the horizontal planes, one for every height and every
time, that starts at the identity moves every set to an ambient isotopic one. -/
theorem ambientIsotopic_fibrewise (α β : unitInterval × ℝ → ℂ) (hα : Continuous α)
    (hβ : Continuous β) (hα0 : ∀ p, α p ≠ 0) (h0α : ∀ z, α (0, z) = 1) (h0β : ∀ z, β (0, z) = 0)
    (K : Set (ℂ × ℝ)) :
    AmbientIsotopic K ((fun p : ℂ × ℝ => (α (1, p.2) * p.1 + β (1, p.2), p.2)) '' K) := by
  refine ⟨fun t =>
    { toFun := fun p => (α (t, p.2) * p.1 + β (t, p.2), p.2)
      invFun := fun p => ((p.1 - β (t, p.2)) / α (t, p.2), p.2)
      left_inv := fun p => by simp [hα0]
      right_inv := fun p => by
        refine Prod.ext ?_ rfl
        simp only
        field_simp [hα0 (t, p.2)]
        ring
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop) fun p => hα0 _)
          continuous_snd }, ?_, ?_, rfl⟩
  · change Continuous fun p : unitInterval × (ℂ × ℝ) =>
      (α (p.1, p.2.2) * p.2.1 + β (p.1, p.2.2), p.2.2)
    fun_prop
  · ext p <;> simp [h0α, h0β]

/-- The union of the two strands `z ↦ (A z, z)` and `z ↦ (B z, z)` over the heights
`-1 ≤ z ≤ 1`. -/
def twoStrand (A B : ℝ → ℂ) : Set (ℂ × ℝ) :=
  {p | |p.2| ≤ 1 ∧ (p.1 = A p.2 ∨ p.1 = B p.2)}

/-- The two strands of continuous functions form a compact set. -/
theorem isCompact_twoStrand {A B : ℝ → ℂ} (hA : Continuous A) (hB : Continuous B) :
    IsCompact (twoStrand A B) := by
  have e : twoStrand A B = (fun z : ℝ => (A z, z)) '' Icc (-1) 1 ∪
      (fun z : ℝ => (B z, z)) '' Icc (-1) 1 := by
    ext ⟨w, z⟩
    simp only [twoStrand, mem_ofPred_eq, abs_le, mem_union, mem_image, mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · exact Or.inl ⟨z, hz, rfl, rfl⟩
      · exact Or.inr ⟨z, hz, rfl, rfl⟩
    · rintro (⟨z', hz, rfl, rfl⟩ | ⟨z', hz, rfl, rfl⟩)
      · exact ⟨hz, Or.inl rfl⟩
      · exact ⟨hz, Or.inr rfl⟩
  rw [e]
  exact (isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop))

/-- Two strands whose difference is `(1 - z ^ 2) * Q z`, with `Q` continuous and without zeros,
are ambient isotopic to the standard pair of strands: translate the first strand to the axis,
then turn and stretch every horizontal plane by the factor `1 / Q z`. -/
theorem ambientIsotopic_twoStrand {A B Q : ℝ → ℂ} (hA : Continuous A) (hQ : Continuous Q)
    (hQ0 : ∀ z, Q z ≠ 0) (hBA : ∀ z : ℝ, |z| ≤ 1 → B z - A z = (1 - (z : ℂ) ^ 2) * Q z) :
    AmbientIsotopic (twoStrand A B) (twoStrand 0 fun z => 1 - (z : ℂ) ^ 2) := by
  have hexp : Complex.exp (Complex.log (Q 0)) = Q 0 := Complex.exp_log (hQ0 0)
  have h := ambientIsotopic_fibrewise
    (fun p => Q 0 / Q (p.1 * p.2) * Complex.exp (-(p.1 : ℝ) * Complex.log (Q 0)))
    (fun p => -((p.1 : ℝ) : ℂ) * A p.2 *
      (Q 0 / Q (p.1 * p.2) * Complex.exp (-(p.1 : ℝ) * Complex.log (Q 0))))
    ?_ ?_ ?_ ?_ ?_ (twoStrand A B)
  · convert h using 1
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    have hα1 : ∀ z : ℝ, Q 0 / Q (((1 : unitInterval) : ℝ) * z) *
        Complex.exp (-(((1 : unitInterval) : ℝ) : ℂ) * Complex.log (Q 0)) = 1 / Q z := by
      intro z
      rw [h1, one_mul, Complex.ofReal_one, neg_one_mul, Complex.exp_neg, hexp]
      field_simp [hQ0 0, hQ0 z]
    ext ⟨w, z⟩
    constructor
    · rintro ⟨hz, hw | hw⟩
      · refine ⟨(A z, z), ⟨hz, Or.inl rfl⟩, Prod.ext ?_ rfl⟩
        change Q 0 / Q (((1 : unitInterval) : ℝ) * z) *
          Complex.exp (-(((1 : unitInterval) : ℝ) : ℂ) * Complex.log (Q 0)) * A z +
          -(((1 : unitInterval) : ℝ) : ℂ) * A z * (Q 0 / Q (((1 : unitInterval) : ℝ) * z) *
          Complex.exp (-(((1 : unitInterval) : ℝ) : ℂ) * Complex.log (Q 0))) = w
        have hw0 : w = 0 := hw
        rw [hα1, h1, Complex.ofReal_one, hw0]
        ring
      · refine ⟨(B z, z), ⟨hz, Or.inr rfl⟩, Prod.ext ?_ rfl⟩
        change Q 0 / Q (((1 : unitInterval) : ℝ) * z) *
          Complex.exp (-(((1 : unitInterval) : ℝ) : ℂ) * Complex.log (Q 0)) * B z +
          -(((1 : unitInterval) : ℝ) : ℂ) * A z * (Q 0 / Q (((1 : unitInterval) : ℝ) * z) *
          Complex.exp (-(((1 : unitInterval) : ℝ) : ℂ) * Complex.log (Q 0))) = w
        have hw1 : w = 1 - (z : ℂ) ^ 2 := hw
        rw [hα1, h1, Complex.ofReal_one, hw1]
        have := hBA z hz
        have hq := hQ0 z
        field_simp
        linear_combination this
    · rintro ⟨⟨w', z'⟩, ⟨hz, hw⟩, he⟩
      obtain rfl : z' = z := congrArg Prod.snd he
      have hw' : Q 0 / Q (((1 : unitInterval) : ℝ) * z') *
          Complex.exp (-(((1 : unitInterval) : ℝ) : ℂ) * Complex.log (Q 0)) * w' +
          -(((1 : unitInterval) : ℝ) : ℂ) * A z' * (Q 0 / Q (((1 : unitInterval) : ℝ) * z') *
          Complex.exp (-(((1 : unitInterval) : ℝ) : ℂ) * Complex.log (Q 0))) = w :=
        congrArg Prod.fst he
      rw [hα1, h1, Complex.ofReal_one] at hw'
      refine ⟨hz, ?_⟩
      change w = (0 : ℝ → ℂ) z' ∨ w = 1 - (z' : ℂ) ^ 2
      rw [← hw']
      rcases hw with hw | hw
      · left
        change w' = A z' at hw
        rw [hw]
        change _ = (0 : ℂ)
        ring
      · right
        change w' = B z' at hw
        rw [hw]
        have := hBA z' hz
        have hq := hQ0 z'
        field_simp
        linear_combination this
  · refine Continuous.mul (Continuous.div continuous_const (hQ.comp (by fun_prop)) fun p => hQ0 _)
      (by fun_prop)
  · refine Continuous.mul (Continuous.mul (by fun_prop) (hA.comp continuous_snd))
      (Continuous.mul (Continuous.div continuous_const (hQ.comp (by fun_prop)) fun p => hQ0 _)
        (by fun_prop))
  · intro p
    exact mul_ne_zero (div_ne_zero (hQ0 0) (hQ0 _)) (Complex.exp_ne_zero _)
  · intro z
    simp [hQ0 0]
  · intro z
    simp

/-- A continuous function `D` on the line that does not vanish between `-1` and `1` and is linear
near both of them, `D z = (1 - z) * a` near `1` and `D z = (1 + z) * b` near `-1`, is the product
of `1 - z ^ 2` and a continuous function without zeros, at the heights `-1 ≤ z ≤ 1`. -/
theorem exists_quotient {D : ℝ → ℂ} (hD : Continuous D) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {a b : ℂ} (htop : ∀ z ∈ Icc (1 - δ) 1, D z = (1 - (z : ℂ)) * a)
    (hbot : ∀ z ∈ Icc (-1) (-1 + δ), D z = (1 + (z : ℂ)) * b)
    (hne : ∀ z ∈ Ioo (-1 : ℝ) 1, D z ≠ 0) :
    ∃ Q : ℝ → ℂ, Continuous Q ∧ (∀ z, Q z ≠ 0) ∧
      ∀ z : ℝ, |z| ≤ 1 → D z = (1 - (z : ℂ) ^ 2) * Q z := by
  have ha : a ≠ 0 := by
    intro h
    have h1 := htop (1 - δ / 2) ⟨by linarith, by linarith⟩
    rw [h, mul_zero] at h1
    exact hne (1 - δ / 2) ⟨by linarith, by linarith⟩ h1
  have hb : b ≠ 0 := by
    intro h
    have h1 := hbot (-1 + δ / 2) ⟨by linarith, by linarith⟩
    rw [h, mul_zero] at h1
    exact hne (-1 + δ / 2) ⟨by linarith, by linarith⟩ h1
  -- the three pieces, each continuous on the whole line
  let c : ℝ → ℝ := fun z => max (-1 + δ) (min (1 - δ) z)
  have hc1 : ∀ z, -1 + δ ≤ c z := fun z => le_max_left _ _
  have hc2 : ∀ z, c z ≤ 1 - δ := fun z => max_le (by linarith) (min_le_left _ _)
  have hcc : Continuous c := by fun_prop
  have hcid : ∀ z, -1 + δ ≤ z → z ≤ 1 - δ → c z = z := by
    intro z h1 h2
    change max (-1 + δ) (min (1 - δ) z) = z
    rw [min_eq_right h2, max_eq_right h1]
  have hden1 : ∀ z : ℝ, (0 : ℝ) < 1 - min z 0 := fun z => by
    have := min_le_right z 0
    linarith
  have hden2 : ∀ z : ℝ, (0 : ℝ) < 1 - c z ^ 2 := fun z => by
    nlinarith [hc1 z, hc2 z]
  have hden3 : ∀ z : ℝ, (0 : ℝ) < 1 + max z 0 := fun z => by
    have := le_max_right z 0
    linarith
  let Q1 : ℝ → ℂ := fun z => b / ((1 - min z 0 : ℝ) : ℂ)
  let Q2 : ℝ → ℂ := fun z => D (c z) / ((1 - c z ^ 2 : ℝ) : ℂ)
  let Q3 : ℝ → ℂ := fun z => a / ((1 + max z 0 : ℝ) : ℂ)
  have hQ1 : Continuous Q1 :=
    Continuous.div continuous_const (Complex.continuous_ofReal.comp (by fun_prop))
      fun z => Complex.ofReal_ne_zero.2 (hden1 z).ne'
  have hQ2 : Continuous Q2 :=
    Continuous.div (hD.comp hcc) (Complex.continuous_ofReal.comp (by fun_prop))
      fun z => Complex.ofReal_ne_zero.2 (hden2 z).ne'
  have hQ3 : Continuous Q3 :=
    Continuous.div continuous_const (Complex.continuous_ofReal.comp (by fun_prop))
      fun z => Complex.ofReal_ne_zero.2 (hden3 z).ne'
  -- the values of the middle piece at its two ends
  have hδ2 : (2 - δ : ℝ) ≠ 0 := by
    have : (0 : ℝ) < 2 - δ := by linarith
    exact this.ne'
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hδ2c : (2 - (δ : ℂ)) ≠ 0 := by
    have := Complex.ofReal_ne_zero.2 hδ2
    push_cast at this
    exact this
  have e23 : Q2 (1 - δ) = Q3 (1 - δ) := by
    change D (c (1 - δ)) / ((1 - c (1 - δ) ^ 2 : ℝ) : ℂ) = a / ((1 + max (1 - δ) 0 : ℝ) : ℂ)
    rw [hcid (1 - δ) (by linarith) le_rfl, htop (1 - δ) ⟨le_rfl, by linarith⟩,
      max_eq_left (by linarith : (0 : ℝ) ≤ 1 - δ)]
    push_cast
    have h1 : (1 : ℂ) - (1 - (δ : ℂ)) ^ 2 = δ * (2 - δ) := by ring
    have h2 : (1 : ℂ) + (1 - (δ : ℂ)) = 2 - δ := by ring
    have h3 : (1 : ℂ) - (1 - (δ : ℂ)) = δ := by ring
    rw [h1, h2, h3]
    field_simp
  have e12 : Q1 (-1 + δ) = Q2 (-1 + δ) := by
    change b / ((1 - min (-1 + δ) 0 : ℝ) : ℂ) = D (c (-1 + δ)) / ((1 - c (-1 + δ) ^ 2 : ℝ) : ℂ)
    rw [hcid (-1 + δ) le_rfl (by linarith), hbot (-1 + δ) ⟨by linarith, le_rfl⟩,
      min_eq_left (by linarith : -1 + δ ≤ (0 : ℝ))]
    push_cast
    have h1 : (1 : ℂ) - (-1 + (δ : ℂ)) ^ 2 = δ * (2 - δ) := by ring
    have h2 : (1 : ℂ) - (-1 + (δ : ℂ)) = 2 - δ := by ring
    have h3 : (1 : ℂ) + (-1 + (δ : ℂ)) = δ := by ring
    rw [h1, h2, h3]
    field_simp
  refine ⟨fun z => if z ≤ -1 + δ then Q1 z else if z ≤ 1 - δ then Q2 z else Q3 z, ?_, ?_, ?_⟩
  · refine Continuous.if_le hQ1 (Continuous.if_le hQ2 hQ3 continuous_id continuous_const ?_)
      continuous_id continuous_const ?_
    · intro z hz
      change z = 1 - δ at hz
      rw [hz]
      exact e23
    · intro z hz
      change z = -1 + δ at hz
      rw [hz, if_pos (by linarith : -1 + δ ≤ 1 - δ)]
      exact e12
  · intro z
    change (if z ≤ -1 + δ then Q1 z else if z ≤ 1 - δ then Q2 z else Q3 z) ≠ 0
    split_ifs with h1 h2
    · exact div_ne_zero hb (Complex.ofReal_ne_zero.2 (hden1 z).ne')
    · refine div_ne_zero ?_ (Complex.ofReal_ne_zero.2 (hden2 z).ne')
      rw [hcid z (not_le.1 h1).le h2]
      exact hne z ⟨by linarith [not_le.1 h1], by linarith⟩
    · exact div_ne_zero ha (Complex.ofReal_ne_zero.2 (hden3 z).ne')
  · intro z hz
    rw [abs_le] at hz
    change D z = (1 - (z : ℂ) ^ 2) * (if z ≤ -1 + δ then Q1 z else if z ≤ 1 - δ then Q2 z else Q3 z)
    split_ifs with h1 h2
    · change D z = (1 - (z : ℂ) ^ 2) * (b / ((1 - min z 0 : ℝ) : ℂ))
      rw [hbot z ⟨hz.1, h1⟩, min_eq_left (by linarith : z ≤ 0)]
      have hz1 : ((1 - z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith : (1 - z : ℝ) ≠ 0)
      push_cast at hz1 ⊢
      field_simp
      ring
    · change D z = (1 - (z : ℂ) ^ 2) * (D (c z) / ((1 - c z ^ 2 : ℝ) : ℂ))
      have hzc := hcid z (not_le.1 h1).le h2
      have hz2 := Complex.ofReal_ne_zero.2 (hden2 z).ne'
      rw [hzc] at hz2 ⊢
      push_cast at hz2 ⊢
      field_simp
    · change D z = (1 - (z : ℂ) ^ 2) * (a / ((1 + max z 0 : ℝ) : ℂ))
      have hz0 : 0 ≤ z := by linarith [not_le.1 h2]
      rw [htop z ⟨(not_le.1 h2).le, hz.2⟩, max_eq_left hz0]
      have hz1 : ((1 + z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith : (1 + z : ℝ) ≠ 0)
      push_cast at hz1 ⊢
      field_simp
      ring

/-- The unit circle of the plane of height `0` is ambient isotopic to the standard pair of
strands.  A vertical isotopy lifts the point `x + i y` of the circle to the height `z` with
`z * √(2 - z ^ 2) = x`; the lifted circle consists of the two strands
`z ↦ z * √(2 - z ^ 2) ± i (1 - z ^ 2)`, whose difference is `(1 - z ^ 2) * 2 i`. -/
theorem ambientIsotopic_planeCircle_twoStrand :
    AmbientIsotopic {p : ℂ × ℝ | ‖p.1‖ = 1 ∧ p.2 = 0} (twoStrand 0 fun z => 1 - (z : ℂ) ^ 2) := by
  have hsq : ∀ z : ℝ, |z| ≤ 1 → √(2 - z ^ 2) ^ 2 = 2 - z ^ 2 := fun z hz =>
    Real.sq_sqrt (by nlinarith [abs_le.1 hz])
  have hpos : ∀ z : ℝ, |z| ≤ 1 → 0 < √(2 - z ^ 2) := fun z hz =>
    Real.sqrt_pos.2 (by nlinarith [abs_le.1 hz])
  let A : ℝ → ℂ := fun z => ((z * √(2 - z ^ 2) : ℝ) : ℂ) - ((1 - z ^ 2 : ℝ) : ℂ) * Complex.I
  let B : ℝ → ℂ := fun z => ((z * √(2 - z ^ 2) : ℝ) : ℂ) + ((1 - z ^ 2 : ℝ) : ℂ) * Complex.I
  have hA : Continuous A := by fun_prop
  have hB : Continuous B := by fun_prop
  have hAre : ∀ z, (A z).re = z * √(2 - z ^ 2) := fun z => by
    simp [A, -Complex.ofReal_pow]
  have hAim : ∀ z, (A z).im = -(1 - z ^ 2) := fun z => by
    simp [A, -Complex.ofReal_pow]
  have hBre : ∀ z, (B z).re = z * √(2 - z ^ 2) := fun z => by
    simp [B, -Complex.ofReal_pow]
  have hBim : ∀ z, (B z).im = 1 - z ^ 2 := fun z => by
    simp [B, -Complex.ofReal_pow]
  have h2 : AmbientIsotopic (twoStrand A B) (twoStrand 0 fun z => 1 - (z : ℂ) ^ 2) := by
    refine ambientIsotopic_twoStrand (Q := fun _ => 2 * Complex.I) hA continuous_const
      (fun _ => by simp) ?_
    intro z _
    simp only [A, B]
    push_cast
    ring
  -- the strands lie over the unit circle
  have hnorm : ∀ z : ℝ, |z| ≤ 1 → ∀ w : ℂ, w = A z ∨ w = B z → ‖w‖ = 1 := by
    intro z hz w hw
    have key : w.re * w.re + w.im * w.im = 1 := by
      rcases hw with rfl | rfl
      · rw [hAre, hAim]
        linear_combination z ^ 2 * hsq z hz
      · rw [hBre, hBim]
        linear_combination z ^ 2 * hsq z hz
    rw [Complex.norm_def, Complex.normSq_apply, key, Real.sqrt_one]
  refine AmbientIsotopic.trans
    (ambientIsotopic_of_injOn_fst ?_ (isCompact_twoStrand hA hB) ?_ ?_ ?_) h2
  · have e : {p : ℂ × ℝ | ‖p.1‖ = 1 ∧ p.2 = 0} =
        (fun w : ℂ => (w, (0 : ℝ))) '' Metric.sphere 0 1 := by
      ext ⟨w, z⟩
      constructor
      · rintro ⟨hw, hz⟩
        exact ⟨w, by simpa using hw, Prod.ext rfl hz.symm⟩
      · rintro ⟨w', hw', he⟩
        obtain rfl : w' = w := congrArg Prod.fst he
        exact ⟨by simpa using hw', (congrArg Prod.snd he).symm⟩
    rw [e]
    exact (isCompact_sphere 0 1).image (by fun_prop)
  · rintro ⟨w, z⟩ ⟨-, hz⟩ ⟨w', z'⟩ ⟨-, hz'⟩ h
    exact Prod.ext h (hz.trans hz'.symm)
  · rintro ⟨w, z⟩ ⟨hz, hw⟩ ⟨w', z'⟩ ⟨hz', hw'⟩ h
    obtain rfl : w = w' := h
    change |z| ≤ 1 at hz
    change |z'| ≤ 1 at hz'
    change w = A z ∨ w = B z at hw
    change w = A z' ∨ w = B z' at hw'
    have hre : z * √(2 - z ^ 2) = z' * √(2 - z' ^ 2) := by
      have e1 : w.re = z * √(2 - z ^ 2) := by
        rcases hw with rfl | rfl
        · exact hAre z
        · exact hBre z
      have e2 : w.re = z' * √(2 - z' ^ 2) := by
        rcases hw' with rfl | rfl
        · exact hAre z'
        · exact hBre z'
      exact e1.symm.trans e2
    have hz2 : z ^ 2 ≤ 1 := by nlinarith [abs_le.1 hz]
    have hz2' : z' ^ 2 ≤ 1 := by nlinarith [abs_le.1 hz']
    have e3 : z ^ 2 * (2 - z ^ 2) = z' ^ 2 * (2 - z' ^ 2) := by
      have := congrArg (fun t => t ^ 2) hre
      simp only [mul_pow] at this
      rwa [hsq z hz, hsq z' hz'] at this
    have e4 : (z ^ 2 - z' ^ 2) * (2 - z ^ 2 - z' ^ 2) = 0 := by linear_combination e3
    have e5 : z ^ 2 = z' ^ 2 := by
      rcases mul_eq_zero.1 e4 with h | h <;> linarith
    rw [e5] at hre
    exact Prod.ext rfl (mul_right_cancel₀ (hpos z' hz').ne' hre)
  · ext w
    constructor
    · rintro ⟨⟨w', z⟩, ⟨hw, -⟩, rfl⟩
      change ‖w'‖ = 1 at hw
      have hxy : w'.re * w'.re + w'.im * w'.im = 1 := by
        have h1 := Complex.sq_norm w'
        rw [hw, Complex.normSq_apply] at h1
        linarith
      have hy1 : |w'.im| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith
      have hr0 : (0 : ℝ) ≤ 1 - |w'.im| := by linarith
      have hr2 : √(1 - |w'.im|) ^ 2 = 1 - |w'.im| := Real.sq_sqrt hr0
      have hr1 : √(1 - |w'.im|) ≤ 1 := Real.sqrt_le_one.2 (by linarith [abs_nonneg w'.im])
      have hprod : √(1 - |w'.im|) * √(2 - √(1 - |w'.im|) ^ 2) = |w'.re| := by
        have h1 : 2 - √(1 - |w'.im|) ^ 2 = 1 + |w'.im| := by
          rw [hr2]
          ring
        have h2 : (1 - |w'.im|) * (1 + |w'.im|) = w'.re ^ 2 := by
          have := sq_abs w'.im
          nlinarith
        rw [h1, ← Real.sqrt_mul hr0, h2]
        exact Real.sqrt_sq_eq_abs _
      by_cases hx : 0 ≤ w'.re
      · -- the height is the positive root
        have hz : |√(1 - |w'.im|)| ≤ 1 := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hr1
        have hre : √(1 - |w'.im|) * √(2 - √(1 - |w'.im|) ^ 2) = w'.re := by
          rw [hprod, abs_of_nonneg hx]
        refine ⟨(w', √(1 - |w'.im|)), ⟨hz, ?_⟩, rfl⟩
        by_cases hy : 0 ≤ w'.im
        · right
          apply Complex.ext
          · rw [hBre, hre]
          · rw [hBim, hr2, abs_of_nonneg hy]
            ring
        · left
          apply Complex.ext
          · rw [hAre, hre]
          · rw [hAim, hr2, abs_of_neg (not_le.1 hy)]
            ring
      · -- the height is the negative root
        have hz : |-√(1 - |w'.im|)| ≤ 1 := by
          rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hr1
        have hre : -√(1 - |w'.im|) * √(2 - (-√(1 - |w'.im|)) ^ 2) = w'.re := by
          rw [neg_sq, neg_mul, hprod, abs_of_neg (not_le.1 hx)]
          ring
        refine ⟨(w', -√(1 - |w'.im|)), ⟨hz, ?_⟩, rfl⟩
        by_cases hy : 0 ≤ w'.im
        · right
          apply Complex.ext
          · rw [hBre, hre]
          · rw [hBim, neg_sq, hr2, abs_of_nonneg hy]
            ring
        · left
          apply Complex.ext
          · rw [hAre, hre]
          · rw [hAim, neg_sq, hr2, abs_of_neg (not_le.1 hy)]
            ring
    · rintro ⟨⟨w', z⟩, ⟨hz, hw⟩, rfl⟩
      exact ⟨(w', 0), ⟨hnorm z hz w' hw, rfl⟩, rfl⟩

/-! ### Simple closed polygons of the plane -/

section Polygon

variable {n : ℕ}

/-- The index after the residue of `j` is the residue of `j + 1`. -/
theorem fin_ofNat_succ (j : ℕ) : Fin.ofNat (n + 1) (j + 1) = Fin.ofNat (n + 1) j + 1 := by
  apply Fin.ext
  simp [Fin.val_add, Nat.add_mod]

/-- The closed polygon through the points `p 0, …, p n` of the plane, run through at unit speed:
the number `j + s`, with `0 ≤ s ≤ 1`, is sent to the point at position `s` of the `j`-th edge. -/
noncomputable def polygonTrack (p : Fin (n + 1) → ℂ) (x : ℝ) : ℂ :=
  p 0 + ∑ i ∈ Finset.range (n + 1),
    max 0 (min 1 (x - i)) • (p (Fin.ofNat (n + 1) (i + 1)) - p (Fin.ofNat (n + 1) i))

/-- The track of a polygon is continuous. -/
theorem continuous_polygonTrack (p : Fin (n + 1) → ℂ) : Continuous (polygonTrack p) := by
  unfold polygonTrack
  fun_prop

/-- On its `j`-th unit interval the track of a polygon runs through the `j`-th edge. -/
theorem polygonTrack_add (p : Fin (n + 1) → ℂ) {j : ℕ} (hj : j ≤ n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    polygonTrack p (j + s) = polygonPath p (Fin.ofNat (n + 1) j, s) := by
  unfold polygonTrack
  rw [← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ n + 1 by omega), Finset.sum_range_succ]
  have h1 : ∀ i ∈ Finset.range j, max 0 (min 1 ((j : ℝ) + s - i)) •
      (p (Fin.ofNat (n + 1) (i + 1)) - p (Fin.ofNat (n + 1) i)) =
      p (Fin.ofNat (n + 1) (i + 1)) - p (Fin.ofNat (n + 1) i) := by
    intro i hi
    have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.1 hi
    rw [min_eq_left (by linarith [hs.1]), max_eq_right zero_le_one, one_smul]
  have h2 : ∀ i ∈ Finset.Ico (j + 1) (n + 1), max 0 (min 1 ((j : ℝ) + s - i)) •
      (p (Fin.ofNat (n + 1) (i + 1)) - p (Fin.ofNat (n + 1) i)) = 0 := by
    intro i hi
    have hij : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    rw [min_eq_right (by linarith [hs.2]), max_eq_left (by linarith [hs.2]), zero_smul]
  have h3 : max 0 (min 1 ((j : ℝ) + s - j)) = s := by
    rw [add_sub_cancel_left, min_eq_right hs.2, max_eq_right hs.1]
  rw [Finset.sum_congr rfl h1, Finset.sum_eq_zero h2,
    Finset.sum_range_sub (fun i : ℕ => p (Fin.ofNat (n + 1) i)), h3, fin_ofNat_succ]
  simp only [polygonPath, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Fin.ofNat_zero,
    add_zero]
  ring

/-- The track of a polygon starts at the first vertex. -/
theorem polygonTrack_zero (p : Fin (n + 1) → ℂ) : polygonTrack p 0 = p 0 := by
  have h := polygonTrack_add p (Nat.zero_le n) (left_mem_Icc.2 zero_le_one)
  simpa [polygonPath] using h

/-- The track of a polygon returns to the first vertex. -/
theorem polygonTrack_top (p : Fin (n + 1) → ℂ) : polygonTrack p (n + 1) = p 0 := by
  have h := polygonTrack_add p (le_refl n) (right_mem_Icc.2 zero_le_one)
  rw [h]
  simp [polygonPath]

/-- Every place of the half-open interval of length `n + 1` is the sum of a whole number at most
`n` and of a position in `[0, 1)`. -/
theorem exists_nat_add_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (n + 1)) :
    ∃ j : ℕ, j ≤ n ∧ ∃ s ∈ Ico (0 : ℝ) 1, x = j + s := by
  refine ⟨⌊x⌋₊, ?_, x - ⌊x⌋₊, ⟨?_, ?_⟩, by ring⟩
  · have : ⌊x⌋₊ < n + 1 := (Nat.floor_lt hx.1).2 (by exact_mod_cast hx.2)
    omega
  · linarith [Nat.floor_le hx.1]
  · linarith [Nat.lt_floor_add_one x]

/-- The track of a simple closed polygon passes through no point twice before it closes up. -/
theorem polygonTrack_injOn {p : Fin (n + 1) → ℂ}
    (h : InjOn (polygonPath p) (univ ×ˢ Ico (0 : ℝ) 1)) :
    InjOn (polygonTrack p) (Ico (0 : ℝ) (n + 1)) := by
  intro x hx y hy hxy
  obtain ⟨j, hj, s, hs, rfl⟩ := exists_nat_add_of_mem_Ico hx
  obtain ⟨j', hj', s', hs', rfl⟩ := exists_nat_add_of_mem_Ico hy
  rw [polygonTrack_add p hj (Ico_subset_Icc_self hs),
    polygonTrack_add p hj' (Ico_subset_Icc_self hs')] at hxy
  have key := h ⟨mem_univ _, hs⟩ ⟨mem_univ _, hs'⟩ hxy
  have e1 : Fin.ofNat (n + 1) j = Fin.ofNat (n + 1) j' := congrArg Prod.fst key
  have e2 : s = s' := congrArg Prod.snd key
  have e3 := congrArg Fin.val e1
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e3
  rw [e2, e3]

/-- Two places of the closed interval of length `n + 1` at which the track of a simple closed
polygon passes through the same point are equal, or are the two ends of the interval. -/
theorem polygonTrack_eq_imp {p : Fin (n + 1) → ℂ}
    (h : InjOn (polygonPath p) (univ ×ˢ Ico (0 : ℝ) 1)) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (n + 1)) (hy : y ∈ Icc (0 : ℝ) (n + 1))
    (hxy : polygonTrack p x = polygonTrack p y) :
    x = y ∨ (x = 0 ∧ y = n + 1) ∨ (x = n + 1 ∧ y = 0) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) (n + 1) := ⟨le_rfl, hn⟩
  rcases eq_or_lt_of_le hx.2 with hx1 | hx1 <;> rcases eq_or_lt_of_le hy.2 with hy1 | hy1
  · exact Or.inl (hx1.trans hy1.symm)
  · right
    right
    refine ⟨hx1, ?_⟩
    rw [hx1, polygonTrack_top, ← polygonTrack_zero p] at hxy
    exact (polygonTrack_injOn h h0 ⟨hy.1, hy1⟩ hxy).symm
  · right
    left
    refine ⟨?_, hy1⟩
    rw [hy1, polygonTrack_top, ← polygonTrack_zero p] at hxy
    exact polygonTrack_injOn h ⟨hx.1, hx1⟩ h0 hxy
  · exact Or.inl (polygonTrack_injOn h ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ hxy)

/-- The track of a polygon runs through the union of its edges. -/
theorem polygonTrack_image (p : Fin (n + 1) → ℂ) :
    polygonTrack p '' Icc (0 : ℝ) (n + 1) = polygonPath p '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · refine ⟨(0, 0), ⟨mem_univ _, left_mem_Ico.2 zero_lt_one⟩, ?_⟩
      rw [hx1, polygonTrack_top]
      simp [polygonPath]
    · obtain ⟨j, hj, s, hs, rfl⟩ := exists_nat_add_of_mem_Ico ⟨hx.1, hx1⟩
      exact ⟨(_, s), ⟨mem_univ _, hs⟩, (polygonTrack_add p hj (Ico_subset_Icc_self hs)).symm⟩
  · rintro ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩
    have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.2
    have hiR : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    refine ⟨(i : ℕ) + s,
      ⟨by linarith [hs.1, Nat.cast_nonneg (α := ℝ) (i : ℕ)], by linarith [hs.2]⟩, ?_⟩
    rw [polygonTrack_add p hi (Ico_subset_Icc_self hs), Fin.ofNat_val_eq_self]

/-- A compact set that projects injectively onto a simple closed polygon of the plane is ambient
isotopic to the standard pair of strands.  A vertical isotopy gives it the height `1` at the
first vertex and the height `-1` at the second, falling along the first edge and rising along
the other edges; then the first edge and the chain of the other edges are two strands, and their
difference is linear near both ends. -/
theorem ambientIsotopic_twoStrand_of_injOn_polygonPath {p : Fin (n + 1) → ℂ}
    (h : InjOn (polygonPath p) (univ ×ˢ Ico (0 : ℝ) 1)) {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hinj : InjOn Prod.fst K) (himg : Prod.fst '' K = polygonPath p '' (univ ×ˢ Ico (0 : ℝ) 1)) :
    AmbientIsotopic K (twoStrand 0 fun z => 1 - (z : ℂ) ^ 2) := by
  have hn : 2 ≤ n := two_le_of_injOn_polygonPath h
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let A : ℝ → ℂ := fun z => polygonTrack p ((1 - z) / 2)
  let B : ℝ → ℂ := fun z => polygonTrack p (1 + n * (z + 1) / 2)
  have hA : Continuous A := (continuous_polygonTrack p).comp (by fun_prop)
  have hB : Continuous B := (continuous_polygonTrack p).comp (by fun_prop)
  -- the places of the two strands
  have hxA : ∀ z : ℝ, |z| ≤ 1 → (1 - z) / 2 ∈ Icc (0 : ℝ) 1 := fun z hz => by
    rw [abs_le] at hz
    constructor <;> linarith
  have hyB : ∀ z : ℝ, |z| ≤ 1 → 1 + n * (z + 1) / 2 ∈ Icc (1 : ℝ) (n + 1) := fun z hz => by
    rw [abs_le] at hz
    constructor
    · nlinarith
    · nlinarith
  have hsub1 : Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) (n + 1) := Icc_subset_Icc le_rfl (by linarith)
  have hsub2 : Icc (1 : ℝ) (n + 1) ⊆ Icc (0 : ℝ) (n + 1) := Icc_subset_Icc zero_le_one le_rfl
  -- the edges at the first and at the second vertex
  have hedge0 : ∀ x ∈ Icc (0 : ℝ) 1, polygonTrack p x = p 0 + (x : ℂ) * (p 1 - p 0) := by
    intro x hx
    have e := polygonTrack_add p (Nat.zero_le n) hx
    rw [Nat.cast_zero, zero_add] at e
    rw [e]
    simp [polygonPath, AffineMap.lineMap_apply]
    ring
  have hedge1 : ∀ s ∈ Icc (0 : ℝ) 1, polygonTrack p (1 + s) = p 1 + (s : ℂ) * (p 2 - p 1) := by
    intro s hs
    have e := polygonTrack_add p (show 1 ≤ n by omega) hs
    rw [Nat.cast_one] at e
    rw [e]
    have h1 : Fin.ofNat (n + 1) 1 = (1 : Fin (n + 1)) := rfl
    have h2 : Fin.ofNat (n + 1) 1 + 1 = (2 : Fin (n + 1)) := (fin_ofNat_succ 1).symm
    change AffineMap.lineMap (p (Fin.ofNat (n + 1) 1)) (p (Fin.ofNat (n + 1) 1 + 1)) s = _
    rw [h2, h1, AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, Complex.real_smul]
    ring
  have hedgen : ∀ s ∈ Icc (0 : ℝ) 1,
      polygonTrack p (n + s) = p (Fin.ofNat (n + 1) n) + (s : ℂ) * (p 0 - p (Fin.ofNat (n + 1) n)) := by
    intro s hs
    have e := polygonTrack_add p (le_refl n) hs
    rw [e]
    have h1 : Fin.ofNat (n + 1) n + 1 = 0 := by
      rw [← fin_ofNat_succ]
      exact Fin.ofNat_self
    change AffineMap.lineMap (p (Fin.ofNat (n + 1) n)) (p (Fin.ofNat (n + 1) n + 1)) s = _
    rw [h1, AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, Complex.real_smul]
    ring
  -- near the height `1`
  have htop : ∀ z ∈ Icc (1 - 2 / (n : ℝ)) 1, B z - A z =
      (1 - (z : ℂ)) * ((n : ℂ) / 2 * (p (Fin.ofNat (n + 1) n) - p 0) - 1 / 2 * (p 1 - p 0)) := by
    intro z hz
    have hz1 : z ≤ 1 := hz.2
    have hz2 : 1 - 2 / (n : ℝ) ≤ z := hz.1
    have hs : 1 - n * (1 - z) / 2 ∈ Icc (0 : ℝ) 1 := by
      have h3 : n * (1 - z) ≤ 2 := by
        have h4 : (1 - z) ≤ 2 / n := by linarith
        calc (n : ℝ) * (1 - z) ≤ n * (2 / n) := by gcongr
          _ = 2 := by field_simp
      constructor
      · linarith
      · nlinarith
    have hx : (1 - z) / 2 ∈ Icc (0 : ℝ) 1 := by
      constructor
      · linarith
      · have : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact hnR
        linarith
    have eB : B z = polygonTrack p (n + (1 - n * (1 - z) / 2)) := by
      change polygonTrack p (1 + n * (z + 1) / 2) = _
      congr 1
      ring
    change B z - A z = _
    rw [eB, hedgen _ hs]
    change _ - polygonTrack p ((1 - z) / 2) = _
    rw [hedge0 _ hx]
    push_cast
    ring
  -- near the height `-1`
  have hbot : ∀ z ∈ Icc (-1 : ℝ) (-1 + 2 / (n : ℝ)), B z - A z =
      (1 + (z : ℂ)) * ((n : ℂ) / 2 * (p 2 - p 1) + 1 / 2 * (p 1 - p 0)) := by
    intro z hz
    have hz1 : -1 ≤ z := hz.1
    have hz2 : z ≤ -1 + 2 / (n : ℝ) := hz.2
    have hs : n * (z + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
      have h3 : n * (z + 1) ≤ 2 := by
        have h4 : (z + 1) ≤ 2 / n := by linarith
        calc (n : ℝ) * (z + 1) ≤ n * (2 / n) := by gcongr
          _ = 2 := by field_simp
      constructor
      · have : 0 ≤ (n : ℝ) * (z + 1) := by nlinarith
        linarith
      · linarith
    have hx : (1 - z) / 2 ∈ Icc (0 : ℝ) 1 := by
      constructor
      · have : (0 : ℝ) < 2 / n := by positivity
        have : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact hnR
        linarith
      · linarith
    change polygonTrack p (1 + n * (z + 1) / 2) - polygonTrack p ((1 - z) / 2) = _
    rw [hedge1 _ hs, hedge0 _ hx]
    push_cast
    ring
  -- between the heights `-1` and `1` the strands are disjoint
  have hmid : ∀ z ∈ Ioo (-1 : ℝ) 1, B z - A z ≠ 0 := by
    intro z hz hD
    have hzabs : |z| ≤ 1 := abs_le.2 ⟨hz.1.le, hz.2.le⟩
    have e : polygonTrack p (1 + n * (z + 1) / 2) = polygonTrack p ((1 - z) / 2) :=
      sub_eq_zero.1 hD
    have hy1 : 1 < 1 + n * (z + 1) / 2 := by
      have : 0 < (n : ℝ) * (z + 1) := mul_pos hn0 (by linarith [hz.1])
      linarith
    have hx1 : (1 - z) / 2 < 1 := by linarith [hz.1]
    rcases polygonTrack_eq_imp h (hsub2 (hyB z hzabs)) (hsub1 (hxA z hzabs)) e with h1 | h1 | h1
    · linarith
    · linarith [h1.1]
    · have : 0 < (1 - z) / 2 := by linarith [hz.2]
      linarith [h1.2]
  -- the difference of the strands is a multiple of `1 - z ^ 2`
  obtain ⟨Q, hQ, hQ0, hQD⟩ := exists_quotient (D := fun z => B z - A z) (hB.sub hA)
    (δ := 2 / n) (by positivity) (by rw [div_le_one hn0]; exact hnR) htop hbot hmid
  refine (ambientIsotopic_of_injOn_fst hK (isCompact_twoStrand hA hB) hinj ?_ ?_).trans
    (ambientIsotopic_twoStrand hA hQ hQ0 hQD)
  · -- every vertical line meets the two strands at most once
    rintro ⟨w, z⟩ ⟨hz, hw⟩ ⟨w', z'⟩ ⟨hz', hw'⟩ hww
    obtain rfl : w = w' := hww
    change |z| ≤ 1 at hz
    change |z'| ≤ 1 at hz'
    change w = A z ∨ w = B z at hw
    change w = A z' ∨ w = B z' at hw'
    have hz1 := abs_le.1 hz
    have hz1' := abs_le.1 hz'
    refine Prod.ext rfl ?_
    change z = z'
    rcases hw with rfl | rfl <;> rcases hw' with e | e
    · rcases polygonTrack_eq_imp h (hsub1 (hxA z hz)) (hsub1 (hxA z' hz')) e with h1 | h1 | h1
      · linarith
      · linarith [h1.1, h1.2]
      · linarith [h1.1, h1.2]
    · rcases polygonTrack_eq_imp h (hsub1 (hxA z hz)) (hsub2 (hyB z' hz')) e with h1 | h1 | h1
      · have h2 := (hxA z hz).2
        have h3 := (hyB z' hz').1
        have h4 : n * (z' + 1) / 2 = 0 := by linarith
        have h5 : z' + 1 = 0 := by
          rcases mul_eq_zero.1 (by linarith : (n : ℝ) * (z' + 1) = 0) with h6 | h6
          · linarith
          · exact h6
        linarith
      · have h4 : n * (z' + 1) / 2 = n := by linarith [h1.2]
        have h5 : (n : ℝ) * (z' - 1) = 0 := by linarith
        rcases mul_eq_zero.1 h5 with h6 | h6
        · linarith
        · linarith [h1.1]
      · linarith [h1.2, (hyB z' hz').1]
    · rcases polygonTrack_eq_imp h (hsub2 (hyB z hz)) (hsub1 (hxA z' hz')) e with h1 | h1 | h1
      · have h2 := (hxA z' hz').2
        have h3 := (hyB z hz).1
        have h4 : n * (z + 1) / 2 = 0 := by linarith
        have h5 : z + 1 = 0 := by
          rcases mul_eq_zero.1 (by linarith : (n : ℝ) * (z + 1) = 0) with h6 | h6
          · linarith
          · exact h6
        linarith
      · linarith [h1.1, (hyB z hz).1]
      · have h4 : n * (z + 1) / 2 = n := by linarith [h1.1]
        have h5 : (n : ℝ) * (z - 1) = 0 := by linarith
        rcases mul_eq_zero.1 h5 with h6 | h6
        · linarith
        · linarith [h1.2]
    · rcases polygonTrack_eq_imp h (hsub2 (hyB z hz)) (hsub2 (hyB z' hz')) e with h1 | h1 | h1
      · have h5 : (n : ℝ) * (z - z') = 0 := by linarith
        rcases mul_eq_zero.1 h5 with h6 | h6
        · linarith
        · linarith
      · linarith [h1.1, (hyB z hz).1]
      · linarith [h1.2, (hyB z' hz').1]
  · -- the two strands project onto the polygon
    rw [himg, ← polygonTrack_image]
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hx1 : x ≤ 1
      · refine ⟨(polygonTrack p x, 1 - 2 * x), ⟨?_, Or.inl ?_⟩, rfl⟩
        · change |1 - 2 * x| ≤ 1
          rw [abs_le]
          constructor <;> linarith [hx.1]
        · change polygonTrack p x = polygonTrack p ((1 - (1 - 2 * x)) / 2)
          congr 1
          ring
      · have hx1' : 1 < x := not_le.1 hx1
        refine ⟨(polygonTrack p x, 2 * (x - 1) / n - 1), ⟨?_, Or.inr ?_⟩, rfl⟩
        · change |2 * (x - 1) / n - 1| ≤ 1
          rw [abs_le]
          constructor
          · have : 0 ≤ 2 * (x - 1) / n := by positivity
            linarith
          · have : 2 * (x - 1) / n ≤ 2 := by
              rw [div_le_iff₀ hn0]
              linarith [hx.2]
            linarith
        · change polygonTrack p x = polygonTrack p (1 + n * (2 * (x - 1) / n - 1 + 1) / 2)
          congr 1
          field_simp
          ring
    · rintro ⟨⟨w', z⟩, ⟨hz, hw⟩, rfl⟩
      change |z| ≤ 1 at hz
      rcases hw with hw | hw
      · exact ⟨(1 - z) / 2, hsub1 (hxA z hz), hw.symm⟩
      · exact ⟨1 + n * (z + 1) / 2, hsub2 (hyB z hz), hw.symm⟩

end Polygon

/-! ### Closed polygons of space with injective shadow -/

section Space

variable {n n' : ℕ}

/-- Euclidean `3`-space as the product of the plane of the complex numbers `x + i y` with the
line of the heights `z`. -/
noncomputable def spaceComplexReal : EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × ℝ where
  toFun x := ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I, x 2)
  invFun p := !₂[p.1.re, p.1.im, p.2]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    apply Prod.ext
    · apply Complex.ext <;> simp
    · simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The coordinates of a point of space: the complex number of its first two coordinates and its
third coordinate. -/
theorem spaceComplexReal_apply (x : EuclideanSpace ℝ (Fin 3)) :
    spaceComplexReal x = ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I, x 2) := rfl

/-- The shadow of a polygonal path of space is the polygonal path through the shadows of its
vertices. -/
theorem spaceComplexReal_polygonPath_fst (v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (q : Fin (n + 1) × ℝ) :
    (spaceComplexReal (polygonPath v q)).1 =
      polygonPath (fun i => (spaceComplexReal (v i)).1) q := by
  simp only [spaceComplexReal_apply, polygonPath, AffineMap.lineMap_apply, vsub_eq_sub,
    vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- A closed polygon of space whose vertical projection to the plane is injective is ambient
isotopic, in the coordinates `spaceComplexReal`, to the standard pair of strands. -/
theorem ambientIsotopic_twoStrand_of_injOn_shadow {v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : InjOn (fun q => (polygonPath v q 0, polygonPath v q 1)) (univ ×ˢ Ico (0 : ℝ) 1)) :
    AmbientIsotopic (spaceComplexReal '' (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1)))
      (twoStrand 0 fun z => 1 - (z : ℂ) ^ 2) := by
  have hfst : ∀ q q' : Fin (n + 1) × ℝ,
      (spaceComplexReal (polygonPath v q)).1 = (spaceComplexReal (polygonPath v q')).1 →
        (polygonPath v q 0, polygonPath v q 1) = (polygonPath v q' 0, polygonPath v q' 1) := by
    intro q q' e
    rw [spaceComplexReal_apply, spaceComplexReal_apply] at e
    have e0 := congrArg Complex.re e
    have e1 := congrArg Complex.im e
    simp at e0 e1
    rw [e0, e1]
  have hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1) := fun q hq q' hq' e =>
    h hq hq' (by change (polygonPath v q 0, polygonPath v q 1) = _; rw [e])
  refine ambientIsotopic_twoStrand_of_injOn_polygonPath
    (p := fun i => (spaceComplexReal (v i)).1) ?_ ?_ ?_ ?_
  · intro q hq q' hq' e
    rw [← spaceComplexReal_polygonPath_fst, ← spaceComplexReal_polygonPath_fst] at e
    exact h hq hq' (hfst q q' e)
  · exact (IsPolygonal.isCompact ⟨n, v, hv, rfl⟩).image spaceComplexReal.continuous
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ _ ⟨_, ⟨q', hq', rfl⟩, rfl⟩ e
    rw [h hq hq' (hfst q q' e)]
  · rw [image_image, image_image]
    exact image_congr fun q _ => spaceComplexReal_polygonPath_fst v q

/-- Two closed polygons of space whose vertical projections to the plane are injective are ambient
isotopic. -/
theorem ambientIsotopic_of_injOn_shadow {v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)}
    {v' : Fin (n' + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : InjOn (fun q => (polygonPath v q 0, polygonPath v q 1)) (univ ×ˢ Ico (0 : ℝ) 1))
    (h' : InjOn (fun q => (polygonPath v' q 0, polygonPath v' q 1)) (univ ×ˢ Ico (0 : ℝ) 1)) :
    AmbientIsotopic (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1))
      (polygonPath v' '' (univ ×ˢ Ico (0 : ℝ) 1)) := by
  have key := ((ambientIsotopic_twoStrand_of_injOn_shadow h).trans
    (ambientIsotopic_twoStrand_of_injOn_shadow h').symm).image spaceComplexReal.symm
  simpa [image_image] using key

/-- A closed polygon of space whose vertical projection to the plane is injective is ambient
isotopic to the unit circle of the horizontal plane of height `0`. -/
theorem ambientIsotopic_circle_of_injOn_shadow {v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : InjOn (fun q => (polygonPath v q 0, polygonPath v q 1)) (univ ×ˢ Ico (0 : ℝ) 1)) :
    AmbientIsotopic (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1))
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
  have key := ((ambientIsotopic_twoStrand_of_injOn_shadow h).trans
    ambientIsotopic_planeCircle_twoStrand.symm).image spaceComplexReal.symm
  have e : spaceComplexReal.symm '' {p : ℂ × ℝ | ‖p.1‖ = 1 ∧ p.2 = 0} =
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
    rw [Homeomorph.image_symm]
    ext x
    simp only [mem_preimage, Set.mem_ofPred_eq, spaceComplexReal_apply]
    rw [Complex.norm_add_mul_I, Real.sqrt_eq_one]
  rw [e] at key
  simpa [image_image] using key

end Space

end Knot
