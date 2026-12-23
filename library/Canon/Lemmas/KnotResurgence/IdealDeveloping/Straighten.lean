/-
Truncated tetrahedra straightened onto decorated ideal tetrahedra.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.NullVector
import Canon.KnotResurgence.ShapeHolonomy
import Mathlib.Analysis.Convex.Contractible

/-!
# Straightening a truncated tetrahedron

Four null vectors of the future with positive pairings decorate an ideal tetrahedron.  The point
of the truncated tetrahedron with barycentric coordinates `x`, off the truncation triangles, goes
to the point of the sheet proportional to the combination with the weights `x a / (2/3 - x a)`,
which are infinite on the truncation triangles and vanish with the coordinates.  So the map
commutes with the linear maps that carry decorations to decorations, face by face.

## Main definitions

* `TuraevViro.IdealDeveloping.OpenTruncated`: a tetrahedron less its four truncation triangles.
* `TuraevViro.IdealDeveloping.straighten`: the straightening.

## Main results

* `TuraevViro.IdealDeveloping.straighten_map`: naturality.
* `TuraevViro.IdealDeveloping.map_eq_of_straighten`: a linear map that matches two straightened
  faces matches the decorations.
* `TuraevViro.IdealDeveloping.isClosedEmbedding_straighten`: the straightening is a closed
  embedding, onto the simplex (`exists_straighten_eq`).
-/

noncomputable section

open Matrix Set Topology Filter Finset
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_smul_left
  minkowskiPairing_smul_right minkowskiPairing_sum_left minkowskiPairing_sum_right)
open Hyperbolic Hyperbolic.UpperHalfSpace

namespace TuraevViro.IdealDeveloping

/-- The tetrahedron truncated at all four vertices, less the truncation triangles. -/
def openTruncated : Set (Fin 4 → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a < 2 / 3}

/-- The tetrahedron less its truncation triangles, as a space. -/
abbrev OpenTruncated : Type := ↥openTruncated

theorem convex_openTruncated : Convex ℝ openTruncated := by
  intro x hx y hy s t hs ht hst
  refine ⟨convex_stdSimplex ℝ _ hx.1 hy.1 hs ht hst, fun a => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simpa [show t = 1 by linarith] using hy.2 a
  · calc s * x a + t * y a < s * (2 / 3) + t * (2 / 3) :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx.2 a) hs')
          (mul_le_mul_of_nonneg_left (hy.2 a).le ht)
      _ = 2 / 3 := by rw [← add_mul, hst, one_mul]

/-- The side opposite to a vertex is preconnected. -/
theorem isPreconnected_side (a : Fin 4) : IsPreconnected {x : OpenTruncated | x.1 a = 0} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have : Subtype.val '' {x : OpenTruncated | x.1 a = 0} = openTruncated ∩ {x | x a = 0} := by
    ext p
    exact ⟨fun ⟨q, hq, e⟩ => e ▸ ⟨q.2, hq⟩, fun ⟨hp, hp'⟩ => ⟨⟨p, hp⟩, hp', rfl⟩⟩
  rw [this]
  exact (convex_openTruncated.inter
    (show Convex ℝ ((LinearMap.proj a : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) ⁻¹' {0}) from
      (convex_singleton 0).linear_preimage _)).isPreconnected

/-- The point with permuted coordinates. -/
def permTruncated (π : Equiv.Perm (Fin 4)) (x : OpenTruncated) : OpenTruncated :=
  ⟨x.1 ∘ π.symm, ⟨fun _ => x.2.1.1 _, (Equiv.sum_comp π.symm x.1).trans x.2.1.2⟩, fun _ => x.2.2 _⟩

@[simp] theorem permTruncated_apply (π : Equiv.Perm (Fin 4)) (x : OpenTruncated) (b : Fin 4) :
    (permTruncated π x).1 b = x.1 (π.symm b) := rfl

theorem continuous_permTruncated (π : Equiv.Perm (Fin 4)) : Continuous (permTruncated π) :=
  Continuous.subtype_mk (f := fun x : OpenTruncated => x.1 ∘ π.symm)
    (continuous_pi fun b => (continuous_apply (π.symm b)).comp continuous_subtype_val) _

/-- The weight of a vertex at a point. -/
def weight (x : OpenTruncated) (a : Fin 4) : ℝ :=
  x.1 a / (2 / 3 - x.1 a)

theorem weight_nonneg (x : OpenTruncated) (a : Fin 4) : 0 ≤ weight x a :=
  div_nonneg (x.2.1.1 a) (by linarith [x.2.2 a])

theorem weight_eq_zero_iff (x : OpenTruncated) (a : Fin 4) : weight x a = 0 ↔ x.1 a = 0 := by
  simp [weight, (show (2 : ℝ) / 3 - x.1 a ≠ 0 by linarith [x.2.2 a])]

theorem weight_pos_iff (x : OpenTruncated) (a : Fin 4) : 0 < weight x a ↔ 0 < x.1 a := by
  rw [(weight_nonneg x a).lt_iff_ne', (x.2.1.1 a).lt_iff_ne', Ne, Ne, weight_eq_zero_iff]

theorem weight_permTruncated (π : Equiv.Perm (Fin 4)) (x : OpenTruncated) (b : Fin 4) :
    weight (permTruncated π x) b = weight x (π.symm b) := rfl

theorem continuous_weight (a : Fin 4) : Continuous fun x : OpenTruncated => weight x a := by
  have : Continuous fun x : OpenTruncated => x.1 a :=
    (continuous_apply a).comp continuous_subtype_val
  exact this.div (continuous_const.sub this) fun x => by linarith [x.2.2 a]

/-- Two weights at least are positive. -/
theorem exists_two_weight_pos (x : OpenTruncated) :
    ∃ a b, a ≠ b ∧ 0 < weight x a ∧ 0 < weight x b := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ : ∃ a, 0 < x.1 a := by
    by_contra h'
    push Not at h'
    have := x.2.1.2
    rw [Finset.sum_eq_zero fun a _ => le_antisymm (h' a) (x.2.1.1 a)] at this
    exact zero_ne_one this
  have h0 : ∀ b ≠ a, x.1 b = 0 := fun b hb => by
    by_contra hb'
    have := h a b hb.symm ((weight_pos_iff x a).2 ha)
    exact absurd ((weight_pos_iff x b).2 ((x.2.1.1 b).lt_of_ne' hb')) (not_lt.2 this)
  have := x.2.1.2
  rw [Finset.sum_eq_single a (fun b _ hb => h0 b hb) (by simp)] at this
  linarith [x.2.2 a]

/-- A decoration: null vectors of the future with positive pairings. -/
structure IsDecoration (E : Fin 4 → Fin 4 → ℝ) : Prop where
  null : ∀ a, minkowskiPairing (E a) (E a) = 0
  future : ∀ a, 0 < E a 0
  pos : ∀ a b, a ≠ b → 0 < minkowskiPairing (E a) (E b)

/-- The square of a combination of a decoration. -/
theorem IsDecoration.sq_pos {E : Fin 4 → Fin 4 → ℝ} (hE : IsDecoration E) {c : Fin 4 → ℝ}
    (hc : ∀ a, 0 ≤ c a) {a b : Fin 4} (hab : a ≠ b) (ha : 0 < c a) (hb : 0 < c b) :
    0 < minkowskiPairing (∑ i, c i • E i) (∑ i, c i • E i) := by
  have hterm : ∀ i j, 0 ≤ c i * (c j * minkowskiPairing (E j) (E i)) := fun i j => by
    rcases eq_or_ne j i with rfl | hij
    · simp [hE.null]
    · exact mul_nonneg (hc i) (mul_nonneg (hc j) (hE.pos j i hij).le)
  simp only [minkowskiPairing_sum_left, minkowskiPairing_sum_right, minkowskiPairing_smul_left,
    minkowskiPairing_smul_right, Finset.mul_sum]
  exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hterm i j)
    ⟨a, Finset.mem_univ a, Finset.sum_pos' (fun j _ => hterm a j) ⟨b, Finset.mem_univ b,
      mul_pos ha (mul_pos hb (hE.pos b a hab.symm))⟩⟩

theorem IsDecoration.sum_zero_pos {E : Fin 4 → Fin 4 → ℝ} (hE : IsDecoration E) {c : Fin 4 → ℝ}
    (hc : ∀ a, 0 ≤ c a) {a : Fin 4} (ha : 0 < c a) : 0 < (∑ i, c i • E i) 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hc i) (hE.future i).le)
    ⟨a, Finset.mem_univ a, mul_pos ha (hE.future a)⟩

/-- The combination of a decoration by the weights of a point. -/
def combination (E : Fin 4 → Fin 4 → ℝ) (x : OpenTruncated) : Fin 4 → ℝ :=
  ∑ a, weight x a • E a

theorem combination_sq_pos {E : Fin 4 → Fin 4 → ℝ} (hE : IsDecoration E) (x : OpenTruncated) :
    0 < minkowskiPairing (combination E x) (combination E x) :=
  let ⟨_, _, hab, ha, hb⟩ := exists_two_weight_pos x
  hE.sq_pos (weight_nonneg x) hab ha hb

theorem exists_point {E : Fin 4 → Fin 4 → ℝ} (hE : IsDecoration E) (x : OpenTruncated) :
    ∃ X, sheetVector X = (√(minkowskiPairing (combination E x) (combination E x)))⁻¹ •
      combination E x := by
  have h := combination_sq_pos hE x
  obtain ⟨a, _, _, ha, _⟩ := exists_two_weight_pos x
  refine exists_sheetVector_eq ?_ ?_
  · rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right]
    field_simp
    rw [Real.sq_sqrt h.le]
  · exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 h)) (hE.sum_zero_pos (weight_nonneg x) ha)

/-- **The straightening** onto a decorated tetrahedron. -/
def straighten {E : Fin 4 → Fin 4 → ℝ} (hE : IsDecoration E) (x : OpenTruncated) :
    Hyperbolic.UpperHalfSpace :=
  (exists_point hE x).choose

theorem sheetVector_straighten {E : Fin 4 → Fin 4 → ℝ} (hE : IsDecoration E) (x : OpenTruncated) :
    sheetVector (straighten hE x) =
      (√(minkowskiPairing (combination E x) (combination E x)))⁻¹ • combination E x :=
  (exists_point hE x).choose_spec

theorem continuous_straighten {E : Fin 4 → Fin 4 → ℝ} (hE : IsDecoration E) :
    Continuous (straighten hE) := by
  refine continuous_of_continuous_sheetVector ?_
  simp only [sheetVector_straighten]
  have hc : Continuous (combination E) :=
    continuous_finsetSum _ fun a _ => (continuous_weight a).smul continuous_const
  have hp : Continuous fun x => minkowskiPairing (combination E x) (combination E x) := by
    simp only [minkowskiPairing]
    fun_prop
  exact ((Real.continuous_sqrt.comp hp).inv₀ fun x =>
    (Real.sqrt_pos.2 (combination_sq_pos hE x)).ne').smul hc

variable {E E' : Fin 4 → Fin 4 → ℝ} (hE : IsDecoration E) (hE' : IsDecoration E')

/-- **Naturality**: an isometry that carries the decoration at the vertices of the support of a
point carries the straightened point. -/
theorem straighten_map {f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {π : Equiv.Perm (Fin 4)} {x : OpenTruncated}
    (h : ∀ a, x.1 a ≠ 0 → linearOf f (E a) = E' (π a)) :
    f (straighten hE x) = straighten hE' (permTruncated π x) := by
  have hc : linearOf f (combination E x) = combination E' (permTruncated π x) := by
    simp only [combination, map_sum, map_smul]
    rw [← Equiv.sum_comp π fun b => weight (permTruncated π x) b • E' b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weight_permTruncated, Equiv.symm_apply_apply]
    rcases eq_or_ne (x.1 a) 0 with h0 | h0
    · simp [(weight_eq_zero_iff x a).2 h0]
    · rw [h a h0]
  refine sheetVector_injective ?_
  rw [← linearOf_sheetVector, sheetVector_straighten, sheetVector_straighten, map_smul, hc,
    ← hc, minkowskiPairing_linearOf]

/-- The middle of an edge. -/
def edgeMid {a b : Fin 4} (hab : a ≠ b) : OpenTruncated :=
  ⟨fun c => if c = a ∨ c = b then 1 / 2 else 0, ⟨fun c => by dsimp only; split_ifs <;> norm_num, by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      show (Finset.univ.filter fun c => c = a ∨ c = b) = {a, b} by ext; simp, card_pair hab]
    norm_num⟩, fun c => by dsimp only; split_ifs <;> norm_num⟩

theorem combination_edgeMid {a b : Fin 4} (hab : a ≠ b) :
    combination E (edgeMid hab) = (3 : ℝ) • (E a + E b) := by
  rw [combination, smul_add, ← Finset.sum_pair (f := fun c => (3 : ℝ) • E c) hab]
  refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_univ {a, b}) (fun c hc => ?_)
    fun c hc => ?_).symm
  · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and] at hc
    simp [weight, edgeMid, hc]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    simp [weight, edgeMid, hc]
    norm_num

/-- An isometry that carries a straightened side onto another carries the decorations at its
vertices, when these have the same pairings. -/
theorem map_eq_of_straighten {f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {π : Equiv.Perm (Fin 4)} {a : Fin 4}
    (hf : ∀ x : OpenTruncated, x.1 a = 0 →
      f (straighten hE x) = straighten hE' (permTruncated π x))
    (hp : ∀ b c, b ≠ a → c ≠ a →
      minkowskiPairing (E' (π b)) (E' (π c)) = minkowskiPairing (E b) (E c))
    {b : Fin 4} (hb : b ≠ a) : linearOf f (E b) = E' (π b) := by
  have key : ∀ b c, b ≠ a → c ≠ a → b ≠ c →
      linearOf f (E b) + linearOf f (E c) = E' (π b) + E' (π c) := by
    intro b c hb hc hbc
    have h0 : (edgeMid hbc).1 a = 0 := by simp [edgeMid, hb.symm, hc.symm]
    have hperm : permTruncated π (edgeMid hbc) = edgeMid (π.injective.ne hbc) := by
      refine Subtype.ext (funext fun d => ?_)
      simp [edgeMid, Equiv.symm_apply_eq]
    have h := congrArg sheetVector (hf (edgeMid hbc) h0)
    rw [← linearOf_sheetVector, sheetVector_straighten, sheetVector_straighten, hperm,
      combination_edgeMid, combination_edgeMid, map_smul, map_smul, map_add] at h
    have hq : minkowskiPairing ((3 : ℝ) • (E' (π b) + E' (π c))) ((3 : ℝ) • (E' (π b) + E' (π c))) =
        minkowskiPairing ((3 : ℝ) • (E b + E c)) ((3 : ℝ) • (E b + E c)) := by
      simp only [minkowskiPairing_smul_left, minkowskiPairing_smul_right,
        _root_.UpperHalfSpace.minkowskiPairing_add_left,
        _root_.UpperHalfSpace.minkowskiPairing_add_right, hE.null, hE'.null, hp b c hb hc,
        hp c b hc hb]
    have hpos : 0 < √(minkowskiPairing ((3 : ℝ) • (E b + E c)) ((3 : ℝ) • (E b + E c))) := by
      rw [Real.sqrt_pos, ← combination_edgeMid hbc]
      exact combination_sq_pos hE _
    rw [hq, smul_smul, smul_smul] at h
    exact smul_right_injective _ (mul_ne_zero (inv_ne_zero hpos.ne') three_ne_zero) h
  obtain ⟨c, d, hc, hd, hbc, hbd, hcd⟩ :
      ∃ c d : Fin 4, c ≠ a ∧ d ≠ a ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    revert hb
    clear hf hp key
    revert a b
    decide
  funext i
  have h1 := congrFun (key b c hb hc hbc) i
  have h2 := congrFun (key b d hb hd hbd) i
  have h3 := congrFun (key c d hc hd hcd) i
  simp only [Pi.add_apply] at h1 h2 h3
  linarith

/-- Summed coordinates with a common multiplier of the weights. -/
theorem sum_unweight_strictMono {c : Fin 4 → ℝ} (hc : ∀ a, 0 ≤ c a) {a : Fin 4} (ha : 0 < c a)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (h : μ < ν) :
    ∑ i, 2 / 3 * (μ * c i) / (1 + μ * c i) < ∑ i, 2 / 3 * (ν * c i) / (1 + ν * c i) := by
  have hν : 0 ≤ ν := hμ.trans h.le
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
  · rw [div_le_div_iff₀ (by nlinarith [hc i]) (by nlinarith [hc i])]
    nlinarith [hc i, mul_le_mul_of_nonneg_right h.le (hc i)]
  · rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_lt_mul_of_pos_right h ha]

/-- Coordinates from weights up to a common multiple. -/
theorem existsUnique_multiplier {c : Fin 4 → ℝ} (hc : ∀ a, 0 ≤ c a) {a b : Fin 4} (hab : a ≠ b)
    (ha : 0 < c a) (hb : 0 < c b) :
    ∃! μ : ℝ, 0 ≤ μ ∧ ∑ i, 2 / 3 * (μ * c i) / (1 + μ * c i) = 1 := by
  set F : ℝ → ℝ := fun μ => ∑ i, 2 / 3 * (μ * c i) / (1 + μ * c i)
  have hcont : ContinuousOn F (Ici 0) := continuousOn_finsetSum _ fun i _ => by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun μ hμ => ?_
    nlinarith [hc i, mem_Ici.1 hμ]
  set N := (4 : ℝ) / c a + 4 / c b
  have hN : 0 ≤ N := by positivity
  have hbig : 1 ≤ F N := by
    have h4a : 4 ≤ N * c a := by
      rw [show N * c a = 4 + 4 / c b * c a by simp [N, add_mul, div_mul_cancel₀ _ ha.ne']]
      linarith [show 0 ≤ 4 / c b * c a by positivity]
    have h4b : 4 ≤ N * c b := by
      rw [show N * c b = 4 / c a * c b + 4 by simp [N, add_mul, div_mul_cancel₀ _ hb.ne']]
      linarith [show 0 ≤ 4 / c a * c b by positivity]
    have hge : ∀ i, 4 ≤ N * c i → 1 / 2 ≤ 2 / 3 * (N * c i) / (1 + N * c i) := fun i hi => by
      rw [le_div_iff₀ (by linarith)]
      linarith
    calc (1 : ℝ) ≤ ∑ i ∈ {a, b}, 2 / 3 * (N * c i) / (1 + N * c i) := by
          rw [Finset.sum_pair hab]
          linarith [hge a h4a, hge b h4b]
      _ ≤ F N := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          div_nonneg (by nlinarith [hc i]) (by nlinarith [hc i])
  obtain ⟨μ, hμ, hFμ⟩ := intermediate_value_Icc hN (hcont.mono Icc_subset_Ici_self)
    (show (1 : ℝ) ∈ Icc (F 0) (F N) from ⟨by simp [F], hbig⟩)
  refine ⟨μ, ⟨hμ.1, hFμ⟩, fun ν ⟨hν, hFν⟩ => ?_⟩
  rcases lt_trichotomy ν μ with h | h | h
  · exact absurd (hFν.trans hFμ.symm) (sum_unweight_strictMono hc ha hν h).ne
  · exact h
  · exact absurd (hFν.trans hFμ.symm) (sum_unweight_strictMono hc ha hμ.1 h).ne'

/-- Every nonnegative combination with two positive coefficients is a multiple of that of one
point's weights. -/
theorem exists_weight_eq {c : Fin 4 → ℝ} (hc : ∀ a, 0 ≤ c a) {a b : Fin 4} (hab : a ≠ b)
    (ha : 0 < c a) (hb : 0 < c b) : ∃ (x : OpenTruncated) (μ : ℝ), 0 < μ ∧
      ∀ i, weight x i = μ * c i := by
  obtain ⟨μ, ⟨hμ, hsum⟩, -⟩ := existsUnique_multiplier hc hab ha hb
  have hμ' : 0 < μ := hμ.lt_of_ne fun h => by simp [← h] at hsum
  refine ⟨⟨fun i => 2 / 3 * (μ * c i) / (1 + μ * c i), ⟨fun i => ?_, hsum⟩, fun i => ?_⟩, μ, hμ',
    fun i => ?_⟩
  · exact div_nonneg (by nlinarith [hc i]) (by nlinarith [hc i])
  · rw [div_lt_iff₀ (by nlinarith [hc i])]
    nlinarith [hc i]
  · have : 1 + μ * c i ≠ 0 := by nlinarith [hc i]
    simp only [weight]
    field_simp
    ring

/-- The coordinates in terms of the weights. -/
theorem apply_eq_unweight (x : OpenTruncated) (i : Fin 4) :
    x.1 i = 2 / 3 * weight x i / (1 + weight x i) := by
  have : (2 : ℝ) / 3 - x.1 i ≠ 0 := by linarith [x.2.2 i]
  have h1 : 1 + weight x i = (2 / 3) / (2 / 3 - x.1 i) := by
    simp only [weight]
    rw [eq_div_iff this, add_mul, div_mul_cancel₀ _ this]
    ring
  rw [h1, weight, ← mul_div_assoc, div_div_div_cancel_right₀ this]
  ring

/-- The weights determine the point up to a multiple. -/
theorem eq_of_weight_eq_mul {x y : OpenTruncated} {μ : ℝ} (hμ : 0 ≤ μ)
    (h : ∀ i, weight x i = μ * weight y i) : x = y := by
  have hx := apply_eq_unweight
  obtain ⟨a, b, hab, ha, hb⟩ := exists_two_weight_pos y
  have h1 : ∑ i, 2 / 3 * (μ * weight y i) / (1 + μ * weight y i) = 1 := by
    simp only [← h, ← hx]
    exact x.2.1.2
  have h2 : ∑ i, 2 / 3 * (1 * weight y i) / (1 + 1 * weight y i) = 1 := by
    simp only [one_mul, ← hx]
    exact y.2.1.2
  have hμ1 : μ = 1 := (existsUnique_multiplier (weight_nonneg y) hab ha hb).unique
    ⟨hμ, h1⟩ ⟨zero_le_one, h2⟩
  refine Subtype.ext (funext fun i => ?_)
  rw [hx x, hx y, h i, hμ1, one_mul]

/-- The straightening is injective on independent decorations. -/
theorem straighten_injective (hli : LinearIndependent ℝ E) :
    Function.Injective (straighten hE) := by
  intro x y h
  have h' := congrArg sheetVector h
  rw [sheetVector_straighten, sheetVector_straighten] at h'
  set p := (√(minkowskiPairing (combination E x) (combination E x)))⁻¹
  set q := (√(minkowskiPairing (combination E y) (combination E y)))⁻¹
  have hp : 0 < p := inv_pos.2 (Real.sqrt_pos.2 (combination_sq_pos hE x))
  have hq : 0 < q := inv_pos.2 (Real.sqrt_pos.2 (combination_sq_pos hE y))
  have hzero : ∑ i, (p * weight x i - q * weight y i) • E i = 0 := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    exact sub_eq_zero.2 h'
  refine eq_of_weight_eq_mul (μ := q / p) (by positivity) fun i => ?_
  have := Fintype.linearIndependent_iff.1 hli _ hzero i
  field_simp
  linarith

/-- The points of the sheet in the cone of the decoration are straightened points. -/
theorem exists_straighten_eq (hE : IsDecoration E) {X : Hyperbolic.UpperHalfSpace}
    {c : Fin 4 → ℝ} (hc : ∀ a, 0 ≤ c a) (hX : sheetVector X = ∑ a, c a • E a) :
    ∃ x : OpenTruncated, straighten hE x = X ∧ ∀ a, x.1 a = 0 ↔ c a = 0 := by
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a ≠ b ∧ 0 < c a ∧ 0 < c b := by
    have hself : minkowskiPairing (sheetVector X) (sheetVector X) = 1 := sheetVector_self X
    by_contra h
    push Not at h
    rw [hX] at hself
    simp only [minkowskiPairing_sum_left, minkowskiPairing_sum_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, Finset.mul_sum] at hself
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_] at hself
    · exact zero_ne_one hself
    rcases eq_or_ne i j with rfl | hij
    · simp [hE.null]
    · rcases eq_or_lt_of_le (hc i) with h0 | h0
      · simp [← h0]
      · simp [le_antisymm (h i j hij h0) (hc j)]
  obtain ⟨x, μ, hμ, hx⟩ := exists_weight_eq hc hab ha hb
  refine ⟨x, sheetVector_injective ?_, fun i => ?_⟩
  · have hcomb : combination E x = μ • sheetVector X := by
      simp only [combination, hX, Finset.smul_sum, smul_smul, hx]
    rw [sheetVector_straighten, hcomb, minkowskiPairing_smul_left, minkowskiPairing_smul_right,
      sheetVector_self, mul_one, Real.sqrt_mul_self hμ.le, smul_smul, inv_mul_cancel₀ hμ.ne',
      one_smul]
  · rw [← weight_eq_zero_iff, hx, mul_eq_zero]
    simp [hμ.ne']

/-- **The straightening of an independent decoration is a closed embedding.** -/
theorem isClosedEmbedding_straighten (hli : LinearIndependent ℝ E) :
    IsClosedEmbedding (straighten hE) := by
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hB : ∀ a, B a = E a := fun a => by simp [B]
  let c : Hyperbolic.UpperHalfSpace → Fin 4 → ℝ := fun X a => B.equivFun (sheetVector X) a
  have hc : ∀ a, Continuous fun X => c X a := fun a =>
    (continuous_apply a).comp
      ((LinearMap.continuous_of_finiteDimensional B.equivFun.toLinearMap).comp
        continuous_sheetVector)
  have hsum : ∀ X, sheetVector X = ∑ a, c X a • E a := fun X => by
    simp only [c, ← hB]
    exact (B.sum_equivFun (sheetVector X)).symm
  have hcs : ∀ x a, c (straighten hE x) a =
      (√(minkowskiPairing (combination E x) (combination E x)))⁻¹ * weight x a := fun x a => by
    simp only [c]
    rw [sheetVector_straighten, map_smul, combination]
    simp only [← hB, map_sum, map_smul, Module.Basis.equivFun_self, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    simp
  have hrange : range (straighten hE) = {X | ∀ a, 0 ≤ c X a} := by
    ext X
    constructor
    · rintro ⟨x, rfl⟩ a
      rw [hcs]
      exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (weight_nonneg x a)
    · intro hX
      obtain ⟨x, hx, -⟩ := exists_straighten_eq hE hX (hsum X)
      exact ⟨x, hx⟩
  have hclosed : IsClosed (range (straighten hE)) := by
    rw [hrange]
    simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le continuous_const (hc a)
  have hpre : ∀ X : range (straighten hE), ∃ x, straighten hE x = X.1 := fun X => X.2
  choose inv hinv using hpre
  let mult : range (straighten hE) → ℝ := fun X =>
    √(minkowskiPairing (combination E (inv X)) (combination E (inv X)))
  have hmult : ∀ X, 0 < mult X := fun X => Real.sqrt_pos.2 (combination_sq_pos hE _)
  have hw : ∀ X a, weight (inv X) a = mult X * c X.1 a := fun X a => by
    rw [← hinv X, hcs, ← mul_assoc, mul_inv_cancel₀ (hmult X).ne', one_mul]
  have hpt : ∀ X a, (inv X).1 a = 2 / 3 * (mult X * c X.1 a) / (1 + mult X * c X.1 a) :=
      fun X a => by
    rw [← hw]
    exact apply_eq_unweight _ a
  have hF : ∀ X, ∑ a, 2 / 3 * (mult X * c X.1 a) / (1 + mult X * c X.1 a) = 1 := fun X => by
    simp only [← hpt]
    exact (inv X).2.1.2
  have hnn : ∀ (X : range (straighten hE)) a, 0 ≤ c X.1 a := fun X => hrange.subset X.2
  have hex : ∀ X : range (straighten hE), ∃ a, 0 < c X.1 a := fun X => by
    obtain ⟨a, -, -, ha, -⟩ := exists_two_weight_pos (inv X)
    rw [hw] at ha
    exact ⟨a, pos_of_mul_pos_right ha (hmult X).le⟩
  have hFc : ∀ r : ℝ, 0 ≤ r → Continuous fun X : range (straighten hE) =>
      ∑ a, 2 / 3 * (r * c X.1 a) / (1 + r * c X.1 a) := fun r hr =>
    continuous_finsetSum _ fun a _ => (continuous_const.mul
      (continuous_const.mul ((hc a).comp continuous_subtype_val))).div
        (continuous_const.add (continuous_const.mul ((hc a).comp continuous_subtype_val)))
        fun X => (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr (hnn X a))).ne'
  have hmc : Continuous mult := by
    refine continuous_iff_continuousAt.2 fun X₀ => tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    · rcases lt_or_ge r 0 with h | h
      · exact Eventually.of_forall fun X => h.trans (hmult X)
      obtain ⟨a, ha⟩ := hex X₀
      filter_upwards [((hFc r h).tendsto X₀).eventually_lt_const
        ((sum_unweight_strictMono (hnn X₀) ha h hr).trans_eq (hF X₀))] with X hX
      refine lt_of_not_ge fun hge => ?_
      obtain ⟨b, hb⟩ := hex X
      rcases hge.eq_or_lt with he | hlt
      · exact hX.ne (by rw [← he]; exact hF X)
      · exact absurd ((hF X).symm.trans_lt
          (sum_unweight_strictMono (hnn X) hb (hmult X).le hlt)) (not_lt.2 hX.le)
    · obtain ⟨a, ha⟩ := hex X₀
      have hr0 : 0 ≤ r := (hmult X₀).le.trans hr.le
      filter_upwards [((hFc r hr0).tendsto X₀).eventually_const_lt
        ((hF X₀).symm.trans_lt (sum_unweight_strictMono (hnn X₀) ha (hmult X₀).le hr))] with X hX
      refine lt_of_not_ge fun hge => ?_
      obtain ⟨b, hb⟩ := hex X
      rcases hge.eq_or_lt with he | hlt
      · exact hX.ne' (by rw [he]; exact hF X)
      · exact absurd ((sum_unweight_strictMono (hnn X) hb hr0 hlt).trans_eq (hF X))
          (not_lt.2 hX.le)
  have hic : Continuous inv := by
    refine continuous_induced_rng.2 (continuous_pi fun a => ?_)
    simp only [Function.comp_apply, hpt]
    exact (continuous_const.mul (hmc.mul ((hc a).comp continuous_subtype_val))).div
      (continuous_const.add (hmc.mul ((hc a).comp continuous_subtype_val))) fun X =>
        (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hmult X).le (hnn X a))).ne'
  refine .of_continuous_injective_isClosedMap (continuous_straighten hE)
    (straighten_injective hE hli) fun C hC => ?_
  have : straighten hE '' C = Subtype.val '' (inv ⁻¹' C) := by
    ext X
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨_, x, rfl⟩, by
        rwa [Set.mem_preimage, straighten_injective hE hli (hinv ⟨_, x, rfl⟩)], rfl⟩
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨inv Y, hY, hinv Y⟩
  rw [this]
  exact hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hic)

end TuraevViro.IdealDeveloping
