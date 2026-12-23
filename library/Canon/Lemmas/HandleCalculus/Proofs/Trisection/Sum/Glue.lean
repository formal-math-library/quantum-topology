/-
The sum of two capped domains.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Cap
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Sums of capped domains

Two domains of which half charts are caps are added by keeping the upper half of the first and the
reflected upper half of the second.  Maps of the two domains which read in the half charts as one
map of the half space compose with the gluing of a connected sum to a map of the sum.

## Main definitions

* `HandleCalculus.capSum e R R₀`: the sum of the domains.
* `HandleCalculus.IsCappedPiece e K φ f P R a G`: a map of a domain which is `φ ∘ K` in a half
  chart, the domain being capped by `G`.
* `HandleCalculus.IsGluing j j₀ φ ψ`: the gluing of a connected sum.
* `HandleCalculus.sumMap`: the map of the sum.

## Main results

* `HandleCalculus.IsCappedPiece.sumMap_spec`: it is continuous and injective, with image the
  pieces of the connected sum.
* `HandleCalculus.fderiv_blend`: two maps equal on the ball are blended near it.
-/

open Set Function Filter Metric Manifold Module EuclideanGeometry
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace HandleCalculus

variable {E V M N L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e : E}

/-- The upper half of a domain and the reflected upper half of another. -/
def capSum (e : E) (R R₀ : Set E) : Set E :=
  {y | y ∈ R ∧ 0 ≤ ⟪e, y⟫} ∪ {y | equatorReflection e y ∈ R₀ ∧ ⟪e, y⟫ ≤ 0}

/-- The inversion of a half space in the unit sphere. -/
theorem inversion_zero_one_eq (x : E) : inversion (0 : E) 1 x = (‖x‖ ^ 2)⁻¹ • x := by
  simp [inversion]

/-- The inversion keeps the half space. -/
theorem inner_inversion_nonneg {x : E} (hx : 0 ≤ ⟪e, x⟫) :
    0 ≤ ⟪e, inversion (0 : E) 1 x⟫ := by
  rw [inversion_zero_one_eq, inner_smul_right]
  exact mul_nonneg (inv_nonneg.2 (sq_nonneg _)) hx

/-- The inversion inverts the length. -/
theorem norm_inversion_zero_one (x : E) : ‖inversion (0 : E) 1 x‖ = ‖x‖⁻¹ := by
  rw [inversion_zero_one_eq, norm_smul, norm_inv, norm_pow, norm_norm]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · field_simp

/-- Points of the half space avoid the pole. -/
theorem ne_neg_of_inner_nonneg (he : ‖e‖ = 1) {x : E} (hx : 0 ≤ ⟪e, x⟫) : x ≠ -e := fun h => by
  rw [h, inner_neg_right, real_inner_self_eq_norm_sq, he] at hx
  norm_num at hx

/-- A point of the ball other than the north pole is a value at the half space. -/
theorem exists_cap_eq (he : ‖e‖ = 1) {y : E} (hy : ‖y‖ ≤ 1) (hye : y ≠ e) :
    ∃ x, 0 ≤ ⟪e, x⟫ ∧ cap e x = y := by
  have hne : -y ≠ -e := fun h => hye (neg_injective h)
  have hcap : cap e (-cap e (-y)) = y := by rw [cap_neg_cap hne, neg_neg]
  refine ⟨-cap e (-y), ?_, hcap⟩
  rw [← norm_cap_le_one_iff he (neg_cap_ne hne), hcap]
  exact hy

/-- The sign of the height of a value. -/
theorem inner_cap_neg_iff (he : ‖e‖ = 1) {x : E} (hx : x ≠ -e) :
    ⟪e, cap e x⟫ < 0 ↔ ‖x‖ < 1 := by
  rw [inner_cap he hx, div_neg_iff]
  have hd := norm_add_sq_pos hx
  rw [← sq_lt_one_iff₀ (norm_nonneg x)]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith
  · intro h
    exact Or.inr ⟨by linarith, hd⟩

/-- A value on the equator comes from the unit sphere. -/
theorem norm_eq_one_of_inner_cap_eq_zero (he : ‖e‖ = 1) {x : E} (hx : x ≠ -e)
    (h : ⟪e, cap e x⟫ = 0) : ‖x‖ = 1 := by
  rw [inner_cap he hx, div_eq_zero_iff] at h
  rcases h with h | h
  · exact (sq_eq_one_iff.1 (by linarith)).resolve_right fun h' => by
      linarith [norm_nonneg x]
  · exact absurd h (norm_add_sq_pos hx).ne'

/-- Values near the equator come from the middle of the half space. -/
theorem norm_mem_of_abs_inner_cap (he : ‖e‖ = 1) {x : E} (hx : x ≠ -e)
    (h : |⟪e, cap e x⟫| ≤ 1 / 4) : ‖x‖ ∈ Icc (1 / 2 : ℝ) 2 := by
  have hd := norm_add_sq_pos hx
  rw [inner_cap he hx, abs_le, le_div_iff₀ hd, div_le_iff₀ hd] at h
  have hle : ‖x + e‖ ≤ ‖x‖ + 1 := (norm_add_le x e).trans (by rw [he])
  have hsq : ‖x + e‖ ^ 2 ≤ (‖x‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  constructor <;> nlinarith [norm_nonneg x]

/-- A map of a domain which reads in a half chart as a map `φ ∘ K` of the half space, the domain
being capped by `G`. -/
structure IsCappedPiece [FiniteDimensional ℝ E] [TopologicalSpace M] (e : E) (K : E → V)
    (φ : V → M) (f : E → M) (P R : Set E) (a : E → E) (G : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) :
    Prop where
  /-- The half chart. -/
  isHalfChart : IsHalfChart (innerSL ℝ e) P a
  /-- The cap domain. -/
  isCapDomain : IsCapDomain e R
  /-- The cap. -/
  image_eq : G '' P = R
  /-- The chart becomes the cap. -/
  cap_eq : ∀ x, -(1 / 4) ≤ ⟪e, x⟫ → ‖x‖ ≤ 2 → G (a x) = cap e x
  /-- The map is continuous. -/
  continuousOn : ContinuousOn f P
  /-- The map is injective. -/
  injOn : InjOn f P
  /-- In the chart the map is `φ ∘ K`. -/
  apply_eq : ∀ x, 0 ≤ ⟪e, x⟫ → f (a x) = φ (K x)
  /-- The map meets the image of `φ` in that of the half space only. -/
  exists_of_mem : ∀ v, φ v ∈ f '' P → ∃ x, 0 ≤ ⟪e, x⟫ ∧ K x = v
  /-- The image of `φ` is faithful. -/
  injective : Injective φ
  /-- On the half space `K` is injective. -/
  injOn_K : InjOn K {x | 0 ≤ ⟪e, x⟫}
  /-- The origin goes to the origin. -/
  map_zero : K 0 = 0
  /-- `K` commutes with the inversion. -/
  map_inversion : ∀ x, 0 ≤ ⟪e, x⟫ → x ≠ 0 → K (inversion 0 1 x) = inversion 0 1 (K x)

/-- The gluing of a connected sum at the centres of two balls. -/
structure IsGluing [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L] (j : M → L)
    (j₀ : N → L) (φ : V → M) (ψ : V → N) : Prop where
  /-- The first map is continuous off the centre. -/
  continuousOn : ContinuousOn j {φ 0}ᶜ
  /-- The first map is injective off the centre. -/
  injOn : InjOn j {φ 0}ᶜ
  /-- The second map is continuous off the centre. -/
  continuousOn₀ : ContinuousOn j₀ {ψ 0}ᶜ
  /-- The second map is injective off the centre. -/
  injOn₀ : InjOn j₀ {ψ 0}ᶜ
  /-- On the punctured balls they are glued by the inversion. -/
  glue : ∀ v, v ≠ 0 → j (φ v) = j₀ (ψ (inversion 0 1 v))
  /-- They meet on the punctured balls only. -/
  exists_of_eq : ∀ x, x ≠ φ 0 → ∀ y, y ≠ ψ 0 → j x = j₀ y →
    ∃ v, v ≠ 0 ∧ x = φ v ∧ y = ψ (inversion 0 1 v)

variable [FiniteDimensional ℝ E] [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
  {K : E → V} {φ : V → M} {ψ : V → N} {f : E → M} {f₀ : E → N} {P P₀ R R₀ : Set E} {a a₀ : E → E}
  {G G₀ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E} {j : M → L} {j₀ : N → L}

/-- The map of the sum: the first map above the equator, the second below. -/
def sumMap (e : E) (j : M → L) (j₀ : N → L) (f : E → M) (f₀ : E → N)
    (G G₀ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (y : E) : L :=
  if 0 ≤ ⟪e, y⟫ then j (f (G.symm y)) else j₀ (f₀ (G₀.symm (equatorReflection e y)))

namespace IsCappedPiece

/-- The points of the cap domain come from the piece. -/
theorem symm_mem (h : IsCappedPiece e K φ f P R a G) {y : E} (hy : y ∈ R) : G.symm y ∈ P := by
  obtain ⟨p, hp, rfl⟩ := h.image_eq.ge hy
  rwa [G.symm_apply_apply]

/-- The points of the piece go to the cap domain. -/
theorem apply_mem (h : IsCappedPiece e K φ f P R a G) {u : E} (hu : u ∈ P) : G u ∈ R :=
  h.image_eq ▸ mem_image_of_mem G hu

/-- A point of the cap domain below height `1 / 4` is a value of the cap. -/
theorem exists_cap (h : IsCappedPiece e K φ f P R a G) (he : ‖e‖ = 1) {y : E} (hy : y ∈ R)
    (hle : ⟪e, y⟫ ≤ 1 / 4) : ∃ x, 0 ≤ ⟪e, x⟫ ∧ cap e x = y :=
  exists_cap_eq he ((h.isCapDomain.mem_iff y (hle.trans (by norm_num))).1 hy) fun hye => by
    rw [hye, real_inner_self_eq_norm_sq, he] at hle
    norm_num at hle

/-- In the chart the lower half is the unit half ball. -/
theorem inner_apply_neg_iff (h : IsCappedPiece e K φ f P R a G) (he : ‖e‖ = 1) {x : E}
    (hx : 0 ≤ ⟪e, x⟫) : ⟪e, G (a x)⟫ < 0 ↔ ‖x‖ < 1 := by
  constructor
  · intro hlt
    obtain ⟨z, hz, hzy⟩ := h.exists_cap he (h.apply_mem ((h.isHalfChart.mem_iff x).2 hx))
      (hlt.le.trans (by norm_num))
    rw [← hzy, inner_cap_neg_iff he (ne_neg_of_inner_nonneg he hz)] at hlt
    rw [← h.cap_eq z (le_trans (by norm_num) hz) (by linarith)] at hzy
    rwa [← h.isHalfChart.injective (G.injective hzy)]
  · intro hlt
    rw [h.cap_eq x (le_trans (by norm_num) hx) (by linarith),
      inner_cap_neg_iff he (ne_neg_of_inner_nonneg he hx)]
    exact hlt

/-- Only the centre of the chart goes to the centre of the ball. -/
theorem apply_symm_ne (h : IsCappedPiece e K φ f P R a G) (he : ‖e‖ = 1) {y : E} (hy : y ∈ R)
    (hne : y ≠ -e) : f (G.symm y) ≠ φ 0 := by
  intro hf
  rw [← h.map_zero, ← h.apply_eq 0 (by simp)] at hf
  have := h.injOn (h.symm_mem hy) ((h.isHalfChart.mem_iff 0).2 (by simp)) hf
  apply hne
  rw [← G.apply_symm_apply y, this, h.cap_eq 0 (by simp) (by simp), cap_zero he]

/-- Near the equator the piece is read in the ball. -/
theorem exists_of_abs_inner_le (h : IsCappedPiece e K φ f P R a G) (he : ‖e‖ = 1) {y : E}
    (hy : y ∈ R) (hle : |⟪e, y⟫| ≤ 1 / 4) : ∃ x, 0 ≤ ⟪e, x⟫ ∧ ‖x‖ ∈ Icc (1 / 2 : ℝ) 2 ∧
      cap e x = y ∧ G.symm y = a x ∧ f (G.symm y) = φ (K x) := by
  obtain ⟨x, hx, rfl⟩ := h.exists_cap he hy (abs_le.1 hle).2
  have hn := norm_mem_of_abs_inner_cap he (ne_neg_of_inner_nonneg he hx) hle
  have hG : G.symm (cap e x) = a x := by
    rw [← h.cap_eq x (le_trans (by norm_num) hx) hn.2, G.symm_apply_apply]
  exact ⟨x, hx, hn, rfl, hG, hG ▸ h.apply_eq x hx⟩

/-- Near the equator both pieces are read in the balls at inverse points. -/
theorem exists_band (h : IsCappedPiece e K φ f P R a G)
    (h₀ : IsCappedPiece e K ψ f₀ P₀ R₀ a₀ G₀) (he : ‖e‖ = 1) {y : E}
    (hy : y ∈ R) (hle : |⟪e, y⟫| ≤ 1 / 4) :
    ∃ x, K x ≠ 0 ∧ f (G.symm y) = φ (K x) ∧
      f₀ (G₀.symm (equatorReflection e y)) = ψ (inversion 0 1 (K x)) := by
  obtain ⟨x, hx, hn, rfl, -, hf⟩ := h.exists_of_abs_inner_le he hy hle
  have hx0 : x ≠ 0 := fun h0 => by norm_num [h0] at hn
  have hK : K x ≠ 0 := fun h0 => hx0 (h.injOn_K hx (by simp) (h0.trans h.map_zero.symm))
  have hx' : 0 ≤ ⟪e, inversion (0 : E) 1 x⟫ := inner_inversion_nonneg hx
  have hn' : ‖inversion (0 : E) 1 x‖ ≤ 2 := by
    rw [norm_inversion_zero_one]
    exact inv_le_of_inv_le₀ two_pos (by linarith [hn.1])
  refine ⟨x, hK, hf, ?_⟩
  rw [← h.map_inversion x hx hx0, ← h₀.apply_eq _ hx',
    ← cap_inv_smul he hx0 (ne_neg_of_inner_nonneg he hx), ← inversion_zero_one_eq,
    ← h₀.cap_eq _ (le_trans (by norm_num) hx') hn', G₀.symm_apply_apply]

/-- The two formulas agree near the equator. -/
theorem apply_eq_of_abs_inner_le (h : IsCappedPiece e K φ f P R a G)
    (h₀ : IsCappedPiece e K ψ f₀ P₀ R₀ a₀ G₀) (hj : IsGluing j j₀ φ ψ) (he : ‖e‖ = 1) {y : E}
    (hy : y ∈ R) (hle : |⟪e, y⟫| ≤ 1 / 4) :
    j (f (G.symm y)) = j₀ (f₀ (G₀.symm (equatorReflection e y))) := by
  obtain ⟨x, hK, hf, hf₀⟩ := h.exists_band h₀ he hy hle
  rw [hf, hf₀, hj.glue _ hK]

/-- Below the equator the sum map is the second map. -/
theorem sumMap_of_nonpos (h : IsCappedPiece e K φ f P R a G)
    (h₀ : IsCappedPiece e K ψ f₀ P₀ R₀ a₀ G₀) (hj : IsGluing j j₀ φ ψ) (he : ‖e‖ = 1) {y : E}
    (hy : equatorReflection e y ∈ R₀) (hle : ⟪e, y⟫ ≤ 0) :
    sumMap e j j₀ f f₀ G G₀ y = j₀ (f₀ (G₀.symm (equatorReflection e y))) := by
  rcases hle.lt_or_eq with hlt | h0
  · rw [sumMap, if_neg (not_le.2 hlt)]
  · have hfix : equatorReflection e y = y := by simp [equatorReflection_apply he, h0]
    rw [hfix] at hy
    have hR : y ∈ R := (h.isCapDomain.mem_iff y (h0.le.trans (by norm_num))).2
      ((h₀.isCapDomain.mem_iff y (h0.le.trans (by norm_num))).1 hy)
    rw [sumMap, if_pos h0.ge]
    exact h.apply_eq_of_abs_inner_le h₀ hj he hR (by simp [h0])

/-- **The sum of two maps**: it is continuous and injective, with the image of the connected
sum. -/
theorem sumMap_spec (h : IsCappedPiece e K φ f P R a G)
    (h₀ : IsCappedPiece e K ψ f₀ P₀ R₀ a₀ G₀) (hj : IsGluing j j₀ φ ψ) (he : ‖e‖ = 1)
    (hRc : IsClosed R) (hR₀c : IsClosed R₀) :
    ContinuousOn (sumMap e j j₀ f f₀ G G₀) (capSum e R R₀) ∧
      InjOn (sumMap e j j₀ f f₀ G G₀) (capSum e R R₀) ∧
      sumMap e j j₀ f f₀ G G₀ '' capSum e R R₀ =
        j '' (f '' P \ {φ 0}) ∪ j₀ '' (f₀ '' P₀ \ {ψ 0}) := by
  set g := sumMap e j j₀ f f₀ G G₀
  have hpole : ∀ {y : E}, 0 ≤ ⟪e, y⟫ → y ≠ -e := ne_neg_of_inner_nonneg he
  have hrefl : ∀ {y : E}, ⟪e, y⟫ ≤ 0 → 0 ≤ ⟪e, equatorReflection e y⟫ := fun {y} hy => by
    rw [inner_equatorReflection he]
    linarith
  have hU : ∀ y, y ∈ R → 0 ≤ ⟪e, y⟫ → g y = j (f (G.symm y)) ∧ G.symm y ∈ P ∧
      f (G.symm y) ≠ φ 0 := fun y hy h0 =>
    ⟨if_pos h0, h.symm_mem hy, h.apply_symm_ne he hy (hpole h0)⟩
  have hD : ∀ y, equatorReflection e y ∈ R₀ → ⟪e, y⟫ ≤ 0 →
      g y = j₀ (f₀ (G₀.symm (equatorReflection e y))) ∧
        G₀.symm (equatorReflection e y) ∈ P₀ ∧
        f₀ (G₀.symm (equatorReflection e y)) ≠ ψ 0 := fun y hy h0 =>
    ⟨h.sumMap_of_nonpos h₀ hj he hy h0, h₀.symm_mem hy,
      h₀.apply_symm_ne he hy (hpole (hrefl h0))⟩
  refine ⟨?_, ?_, ?_⟩
  · have hi : Continuous fun y : E => ⟪e, y⟫ := continuous_const.inner continuous_id
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hRc.inter (isClosed_le continuous_const hi))
      ((hR₀c.preimage (equatorReflection e).continuous).inter (isClosed_le hi continuous_const))
    · refine ContinuousOn.congr ?_ fun y hy => (hU y hy.1 hy.2).1
      refine hj.continuousOn.comp ((h.continuousOn.comp G.symm.continuous.continuousOn
        fun y hy => (hU y hy.1 hy.2).2.1)) fun y hy => (hU y hy.1 hy.2).2.2
    · refine ContinuousOn.congr ?_ fun y hy => (hD y hy.1 hy.2).1
      refine hj.continuousOn₀.comp ((h₀.continuousOn.comp
        (G₀.symm.continuous.comp (equatorReflection e).continuous).continuousOn
        fun y hy => (hD y hy.1 hy.2).2.1)) fun y hy => (hD y hy.1 hy.2).2.2
  · -- a point above the equator and one strictly below never meet
    have hmix : ∀ y y', y ∈ R → 0 ≤ ⟪e, y⟫ → equatorReflection e y' ∈ R₀ → ⟪e, y'⟫ < 0 →
        g y ≠ g y' := by
      intro y y' hy h0 hy' h0' hg
      obtain ⟨e1, hu, hne⟩ := hU y hy h0
      obtain ⟨e2, hu', hne'⟩ := hD y' hy' h0'.le
      rw [e1, e2] at hg
      obtain ⟨v, hv, hfv, hfv'⟩ := hj.exists_of_eq _ hne _ hne' hg
      obtain ⟨x, hx, hxv⟩ := h.exists_of_mem v ⟨_, hu, hfv⟩
      have hx0 : x ≠ 0 := fun h0 => hv (by rw [← hxv, h0, h.map_zero])
      obtain ⟨x', hx', hxv'⟩ := h₀.exists_of_mem _ ⟨_, hu', hfv'⟩
      have hinv : x' = inversion 0 1 x := h₀.injOn_K hx' (inner_inversion_nonneg hx)
        (by rw [hxv', ← hxv, h₀.map_inversion x hx hx0])
      have hua : G.symm y = a x := h.injOn hu ((h.isHalfChart.mem_iff x).2 hx)
        (by rw [hfv, h.apply_eq x hx, hxv])
      have hua' : G₀.symm (equatorReflection e y') = a₀ x' :=
        h₀.injOn hu' ((h₀.isHalfChart.mem_iff x').2 hx') (by rw [hfv', h₀.apply_eq x' hx', hxv'])
      have h1 : 1 ≤ ‖x‖ := by
        by_contra hlt
        have := (h.inner_apply_neg_iff he hx).2 (not_le.1 hlt)
        rw [← hua, G.apply_symm_apply] at this
        linarith
      have h2 : 1 < ‖x'‖ := by
        by_contra hle
        have hGa := h₀.cap_eq x' (le_trans (by norm_num) hx') (by linarith [not_lt.1 hle])
        rw [← hua', G₀.apply_symm_apply] at hGa
        have hpos : 0 < ⟪e, cap e x'⟫ := by
          rw [← hGa, inner_equatorReflection he]
          linarith
        rw [inner_cap he (hpole hx')] at hpos
        have := (div_pos_iff_of_pos_right (norm_add_sq_pos (hpole hx'))).1 hpos
        nlinarith [norm_nonneg x']
      rw [hinv, norm_inversion_zero_one] at h2
      exact h2.not_ge (inv_le_one_of_one_le₀ h1)
    rintro y hy y' hy' hg
    have hupper : ∀ {y : E}, y ∈ capSum e R R₀ → 0 ≤ ⟪e, y⟫ → y ∈ R := fun {y} hy h0 => by
      rcases hy with hy | ⟨hy, hle⟩
      · exact hy.1
      · have h00 : ⟪e, y⟫ = 0 := le_antisymm hle h0
        simp only [equatorReflection_apply he, h00, mul_zero, zero_smul, sub_zero] at hy
        exact (h.isCapDomain.mem_iff y (by rw [h00]; norm_num)).2
          ((h₀.isCapDomain.mem_iff y (by rw [h00]; norm_num)).1 hy)
    have hlower : ∀ {y : E}, y ∈ capSum e R R₀ → ⟪e, y⟫ < 0 → equatorReflection e y ∈ R₀ :=
      fun {y} hy h0 => hy.elim (fun h => absurd h.2 (not_le.2 h0)) fun h => h.1
    rcases le_or_gt 0 ⟪e, y⟫ with h0 | h0 <;> rcases le_or_gt 0 ⟪e, y'⟫ with h0' | h0'
    · obtain ⟨e1, hu, hne⟩ := hU y (hupper hy h0) h0
      obtain ⟨e2, hu', hne'⟩ := hU y' (hupper hy' h0') h0'
      rw [e1, e2] at hg
      exact G.symm.injective (h.injOn hu hu' (hj.injOn hne hne' hg))
    · exact absurd hg (hmix y y' (hupper hy h0) h0 (hlower hy' h0') h0')
    · exact absurd hg.symm (hmix y' y (hupper hy' h0') h0' (hlower hy h0) h0)
    · obtain ⟨e1, hu, hne⟩ := hD y (hlower hy h0) h0.le
      obtain ⟨e2, hu', hne'⟩ := hD y' (hlower hy' h0') h0'.le
      rw [e1, e2] at hg
      exact (equatorReflection e).injective
        (G₀.symm.injective (h₀.injOn hu hu' (hj.injOn₀ hne hne' hg)))
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy | hy, rfl⟩
      · obtain ⟨e1, hu, hne⟩ := hU y hy.1 hy.2
        exact Or.inl ⟨_, ⟨mem_image_of_mem f hu, hne⟩, e1.symm⟩
      · obtain ⟨e2, hu, hne⟩ := hD y hy.1 hy.2
        exact Or.inr ⟨_, ⟨mem_image_of_mem f₀ hu, hne⟩, e2.symm⟩
    rintro _ (⟨_, ⟨⟨u, hu, rfl⟩, hne⟩, rfl⟩ | ⟨_, ⟨⟨u, hu, rfl⟩, hne⟩, rfl⟩)
    · by_cases h0 : 0 ≤ ⟪e, G u⟫
      · refine ⟨G u, Or.inl ⟨h.apply_mem hu, h0⟩, ?_⟩
        rw [(hU _ (h.apply_mem hu) h0).1, G.symm_apply_apply]
      · push Not at h0
        obtain ⟨x, hx, hxu⟩ := h.exists_cap he (h.apply_mem hu) (h0.le.trans (by norm_num))
        have hn : ‖x‖ < 1 := (inner_cap_neg_iff he (hpole hx)).1 (hxu.symm ▸ h0)
        have hua : u = a x := G.injective
          (hxu.symm.trans (h.cap_eq x (le_trans (by norm_num) hx) (by linarith)).symm)
        subst hua
        have hx0 : x ≠ 0 := fun h0 => hne (by
          rw [mem_singleton_iff, h.apply_eq x hx, h0, h.map_zero])
        have hx' : 0 ≤ ⟪e, inversion (0 : E) 1 x⟫ := inner_inversion_nonneg hx
        have hn' : ¬ ⟪e, G₀ (a₀ (inversion 0 1 x))⟫ < 0 := fun hlt => by
          have := (h₀.inner_apply_neg_iff he hx').1 hlt
          rw [norm_inversion_zero_one] at this
          exact this.not_ge (one_le_inv₀ (norm_pos_iff.2 hx0) |>.2 hn.le)
        have hmem := h₀.apply_mem ((h₀.isHalfChart.mem_iff _).2 hx')
        set y := equatorReflection e (G₀ (a₀ (inversion 0 1 x))) with hy
        have hyy : equatorReflection e y = G₀ (a₀ (inversion 0 1 x)) := by
          rw [hy, equatorReflection, Submodule.reflection_reflection]
        have hy0 : ⟪e, y⟫ ≤ 0 := by
          rw [hy, inner_equatorReflection he]
          linarith
        refine ⟨y, Or.inr ⟨hyy ▸ hmem, hy0⟩, ?_⟩
        rw [(hD y (hyy ▸ hmem) hy0).1, hyy, G₀.symm_apply_apply, h₀.apply_eq _ hx',
          h₀.map_inversion x hx hx0, h.apply_eq x hx, hj.glue]
        exact fun h0 => hx0 (h.injOn_K hx (by simp) (h0.trans h.map_zero.symm))
    · by_cases h0 : 0 ≤ ⟪e, G₀ u⟫
      · have hyy : equatorReflection e (equatorReflection e (G₀ u)) = G₀ u := by
          rw [equatorReflection, Submodule.reflection_reflection]
        have hy0 : ⟪e, equatorReflection e (G₀ u)⟫ ≤ 0 := by
          rw [inner_equatorReflection he]
          linarith
        refine ⟨equatorReflection e (G₀ u), Or.inr ⟨hyy.symm ▸ h₀.apply_mem hu, hy0⟩, ?_⟩
        rw [(hD _ (hyy.symm ▸ h₀.apply_mem hu) hy0).1, hyy, G₀.symm_apply_apply]
      · push Not at h0
        obtain ⟨x', hx', hxu⟩ := h₀.exists_cap he (h₀.apply_mem hu) (h0.le.trans (by norm_num))
        have hn : ‖x'‖ < 1 := (inner_cap_neg_iff he (hpole hx')).1 (hxu.symm ▸ h0)
        have hua : u = a₀ x' := G₀.injective
          (hxu.symm.trans (h₀.cap_eq x' (le_trans (by norm_num) hx') (by linarith)).symm)
        subst hua
        have hx0 : x' ≠ 0 := fun h0 => hne (by
          rw [mem_singleton_iff, h₀.apply_eq x' hx', h0, h₀.map_zero])
        have hx : 0 ≤ ⟪e, inversion (0 : E) 1 x'⟫ := inner_inversion_nonneg hx'
        have hy0 : 0 ≤ ⟪e, G (a (inversion 0 1 x'))⟫ := not_lt.1 fun hlt => by
          have := (h.inner_apply_neg_iff he hx).1 hlt
          rw [norm_inversion_zero_one] at this
          exact this.not_ge (one_le_inv₀ (norm_pos_iff.2 hx0) |>.2 hn.le)
        have hmem := h.apply_mem ((h.isHalfChart.mem_iff _).2 hx)
        refine ⟨_, Or.inl ⟨hmem, hy0⟩, ?_⟩
        have hne' : K x' ≠ 0 := fun h0 =>
          hx0 (h.injOn_K hx' (by simp) (h0.trans h.map_zero.symm))
        rw [(hU _ hmem hy0).1, G.symm_apply_apply, h.apply_eq _ hx, h.map_inversion x' hx' hx0,
          hj.glue _ fun h0 => hne' ((inversion_eq_center one_ne_zero).1 h0),
          inversion_inversion 0 one_ne_zero, h₀.apply_eq x' hx']

end IsCappedPiece

omit [FiniteDimensional ℝ E] in
/-- **Blending.**  Two maps which agree on the closed unit ball near one of its points are
blended with a smooth weight to a map with the same differential there. -/
theorem fderiv_blend {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α β : E → V} {χ : E → ℝ} {y : E} (hy : ‖y‖ ≤ 1) (hα : ContDiffAt ℝ ∞ α y)
    (hβ : ContDiffAt ℝ ∞ β y) (hχ : ContDiff ℝ ∞ χ)
    (heq : ∀ᶠ z in 𝓝 y, ‖z‖ ≤ 1 → α z = β z) :
    fderiv ℝ (fun z => α z + χ z • (β z - α z)) y = fderiv ℝ α y := by
  have hd : ∀ᶠ z in 𝓝[ball 0 1] y, fderiv ℝ α z = fderiv ℝ β z := by
    filter_upwards [heq.eventually_nhds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z hz hz1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hz, isOpen_ball.mem_nhds hz1] with z' h h'
    exact h (mem_ball_zero_iff.1 h').le
  have hne : (𝓝[ball (0 : E) 1] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (by rw [closure_ball 0 one_ne_zero]; exact mem_closedBall_zero_iff.2 hy)
  have hcont : ∀ {u : E → V}, ContDiffAt ℝ ∞ u y →
      Tendsto (fderiv ℝ u) (𝓝[ball (0 : E) 1] y) (𝓝 (fderiv ℝ u y)) := fun hu =>
    (hu.continuousAt_fderiv (by simp)).mono_left nhdsWithin_le_nhds
  have heqd : fderiv ℝ α y = fderiv ℝ β y :=
    tendsto_nhds_unique ((hcont hα).congr' hd) (hcont hβ)
  have h0 : β y - α y = 0 := sub_eq_zero.2 (heq.self_of_nhds hy).symm
  have hα' := (hα.differentiableAt (by simp)).hasFDerivAt
  have hd' := hα'.add ((hχ.differentiable (by simp) y).hasFDerivAt.smul
    ((hβ.differentiableAt (by simp)).hasFDerivAt.sub hα'))
  rw [(show HasFDerivAt (fun z => α z + χ z • (β z - α z)) _ y from hd').fderiv]
  simp [h0, ← heqd]

end HandleCalculus

end
