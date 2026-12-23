/-
Cutting a dotted surface along the discs bounded by the circles of a slice.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.DiscChart
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Implant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Cutting along a slice

Let a dotted surface be, in a window, the product of a plane curve with an interval near the slice
at height `0`.  If a circle of the curve bounds a disc off the rest of the curve, then the surface
is a neck in a smaller window around this disc.  Cutting it leaves near the slice the product over
the rest of the curve, and changes the surface below and above in a way which depends only on the
curve.

## Main definitions

* `FurtherNotions.AnnularCobordism.IsProductNear e X δ W`: in the window `e` the surface `W` is near
  the slice the product with `X`, without dots.
* `FurtherNotions.AnnularCobordism.AgreeBelow e δ W V`: the surfaces agree except above the height `δ`
  in the window.

## Main results

* `FurtherNotions.AnnularCobordism.exists_discWindow`, `exists_neckWindow`: the window around the disc.
* `FurtherNotions.AnnularCobordism.exists_innermost`: an innermost circle.
* `FurtherNotions.AnnularCobordism.cls_mem_of_circles`: all circles of a slice may be cut.
-/

open Set TopologicalSpace Function Manifold Jordan
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {M : Opens ℂ} {C D : Curve M} {k : Type*} [CommRing k]

/-- In the window `e` the dotted surface `W` is, at the heights below `δ`, the product of the plane
set `X` with an interval, without dots. -/
def IsProductNear (e : ℂ × ℝ → ℂ × ℝ) (X : Set ℂ) (δ : ℝ) (W : DottedSurface C D) : Prop :=
  ∀ x s, |s| < δ → (e (x, s) ∈ W.carrier ↔ x ∈ X) ∧ e (x, s) ∉ W.dots

/-- The dotted surfaces `W` and `V` agree, except at the heights from `δ` on in the window `e`. -/
def AgreeBelow (e : ℂ × ℝ → ℂ × ℝ) (δ : ℝ) (W V : DottedSurface C D) : Prop :=
  ∀ p ∉ e '' {q | δ ≤ q.2}, (p ∈ W.carrier ↔ p ∈ V.carrier) ∧ (p ∈ W.dots ↔ p ∈ V.dots)

/-- The window around a disc of the slice: a chart of the plane, and the heights below `δ`. -/
def neckWindow (e : ℂ × ℝ → ℂ × ℝ) (φ : ℂ → ℂ) (δ : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  e (φ q.1, δ / 2 * Real.arctan q.2)

/-- The heights in the window around a disc stay below `δ`. -/
theorem abs_mul_arctan_lt {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : |δ / 2 * Real.arctan t| < δ := by
  have h1 : |Real.arctan t| < 2 := by
    have h2 := Real.arctan_lt_pi_div_two t
    have h3 := Real.neg_pi_div_two_lt_arctan t
    have h4 := Real.pi_lt_four
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos (half_pos hδ)]
  nlinarith

/-- The window around a disc is a window. -/
theorem isWindow_neckWindow {O : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow O e) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφi : Injective φ) (hφd : ∀ z, Bijective (fderiv ℝ φ z)) {δ : ℝ}
    (hδ : 0 < δ) : IsWindow O (neckWindow e φ δ) where
  contDiff := he.contDiff.comp ((hφ.comp contDiff_fst).prodMk
    (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd)))
  injective q q' h := by
    have h1 := Prod.mk.inj (he.injective h)
    exact Prod.ext (hφi h1.1)
      (Real.arctan_injective (mul_left_cancel₀ (half_pos hδ).ne' h1.2))
  bijective_fderiv q := by
    obtain ⟨z, t⟩ := q
    have h1 : HasFDerivAt (fun q : ℂ × ℝ => φ q.1)
        ((fderiv ℝ φ z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (z, t) :=
      (hφ.differentiable (by simp) z).hasFDerivAt.comp (z, t) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℂ × ℝ => δ / 2 * Real.arctan q.2)
        ((δ / 2 * (1 / (1 + t ^ 2))) • ContinuousLinearMap.snd ℝ ℂ ℝ) (z, t) := by
      have h3 : HasDerivAt (fun t => δ / 2 * Real.arctan t) (δ / 2 * (1 / (1 + t ^ 2))) t :=
        (Real.hasDerivAt_arctan t).const_mul _
      exact HasDerivAt.comp_hasFDerivAt (h₂ := fun t => δ / 2 * Real.arctan t) (f := Prod.snd)
        (z, t) h3 hasFDerivAt_snd
    have h4 := (he.contDiff.differentiable (by simp) (φ z, δ / 2 * Real.arctan t)
      ).hasFDerivAt.comp (z, t) (h1.prodMk h2)
    have h5 : δ / 2 * (1 / (1 + t ^ 2)) ≠ 0 := by positivity
    have h6 : Bijective (((fderiv ℝ φ z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
        ((δ / 2 * (1 / (1 + t ^ 2))) • ContinuousLinearMap.snd ℝ ℂ ℝ)) := by
      constructor
      · rintro ⟨v, r⟩ ⟨v', r'⟩ h
        have h7 : fderiv ℝ φ z v = fderiv ℝ φ z v' := congrArg Prod.fst h
        have h8 : δ / 2 * (1 / (1 + t ^ 2)) * r = δ / 2 * (1 / (1 + t ^ 2)) * r' :=
          congrArg Prod.snd h
        exact Prod.ext ((hφd z).1 h7) (mul_left_cancel₀ h5 h8)
      · rintro ⟨v, r⟩
        obtain ⟨v', rfl⟩ := (hφd z).2 v
        refine ⟨(v', r / (δ / 2 * (1 / (1 + t ^ 2)))), Prod.ext rfl ?_⟩
        show δ / 2 * (1 / (1 + t ^ 2)) * (r / (δ / 2 * (1 / (1 + t ^ 2)))) = r
        exact mul_div_cancel₀ r h5
    rw [show neckWindow e φ δ = e ∘ fun q : ℂ × ℝ => (φ q.1, δ / 2 * Real.arctan q.2) from rfl,
      h4.fderiv]
    exact (he.bijective_fderiv _).comp h6
  range_subset := by
    rintro _ ⟨q, rfl⟩
    exact he.range_subset (mem_range_self _)

/-- **The window around a disc of a slice.**  In it every surface that is near the slice the
product with the curve `Y ∪ K` is a neck, where the circle `K` bounds a disc off `Y`.  If a surface
looks in it like the two caps, and outside it like such a surface, then it is near the slice the
product with `Y`. -/
theorem exists_discWindow {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (slab M) e) {Y K : Set ℂ}
    (hY : IsClosed Y) (hK : IsSmoothCircle K) (hd : Disjoint (cell K) Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ : ℂ → ℂ) (η : ℝ), IsWindow (slab M) (neckWindow e φ δ) ∧ 0 < η ∧ η < δ ∧
      (∀ q, 1 / 8 ≤ q.2 → neckWindow e φ δ q ∈ e '' {q | η ≤ q.2}) ∧
      ∀ W : DottedSurface C D, IsProductNear e (Y ∪ K) δ W →
        W.LooksLike (neckWindow e φ δ) neck ∅ ∧ ∀ (W' : DottedSurface C D) (p : ℂ × ℝ),
          1 / 8 < |p.2| → W'.LooksLike (neckWindow e φ δ) caps {p} →
            W.AgreeOff (neckWindow e φ δ) W' → IsProductNear e Y η W' := by
  obtain ⟨φ, hφ, hφi, hφd, hKφ, hφK, hφY⟩ := exists_discChart hY hK hd
  have hmono : ∀ {s t : ℝ}, δ / 2 * Real.arctan s < δ / 2 * Real.arctan t ↔ s < t := fun {s t} => by
    rw [mul_lt_mul_iff_right₀ (half_pos hδ), Real.arctan_strictMono.lt_iff_lt]
  have hpos : 0 < δ / 2 * Real.arctan (1 / 8) := by
    have := hmono (s := 0) (t := 1 / 8)
    rw [Real.arctan_zero, mul_zero] at this
    exact this.2 (by norm_num)
  refine ⟨φ, δ / 2 * Real.arctan (1 / 8), isWindow_neckWindow he hφ hφi hφd hδ,
    hpos, (le_abs_self _).trans_lt (abs_mul_arctan_lt hδ _),
    fun q hq => ⟨_, ?_, rfl⟩, fun W hW => ⟨⟨?_, ?_⟩, fun W' p hp hW' hWW x s hs => ?_⟩⟩
  · rcases hq.eq_or_lt with h | h
    · show δ / 2 * Real.arctan (1 / 8) ≤ δ / 2 * Real.arctan q.2
      rw [h]
    · exact (hmono.2 h).le
  · ext q
    refine (hW _ _ (abs_mul_arctan_lt hδ q.2)).1.trans ?_
    rw [mem_union, hφK]
    exact or_iff_right (hφY _)
  · ext q
    exact iff_of_false (hW _ _ (abs_mul_arctan_lt hδ q.2)).2 (notMem_empty _)
  · have hsδ : |s| < δ := hs.trans ((le_abs_self _).trans_lt (abs_mul_arctan_lt hδ _))
    by_cases hx : e (x, s) ∈ range (neckWindow e φ δ)
    · obtain ⟨⟨z, t⟩, hq⟩ := hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he.injective hq)
      have ht : |t| < 1 / 8 := by
        have h1 := abs_lt.1 hs
        refine abs_lt.2 ⟨?_, hmono.1 h1.2⟩
        rw [← hmono, Real.arctan_neg, mul_neg]
        exact h1.1
      have h2 : (z, t) ∉ caps := fun h => by
        have h3 : ‖z‖ ^ 2 = capProfile t := h
        have h4 := abs_lt.1 ht
        have h5 : t ^ 2 < 1 / 64 := by nlinarith
        rw [capProfile_of_le (by linarith)] at h3
        nlinarith [sq_nonneg ‖z‖]
      constructor
      · exact iff_of_false (fun h => h2 (hW'.1 ▸ h)) (hφY z)
      · intro h
        have h3 : (z, t) ∈ ({p} : Set (ℂ × ℝ)) := hW'.2 ▸ h
        rw [mem_singleton_iff] at h3
        rw [← h3] at hp
        exact lt_asymm ht hp
    · have h1 : e (x, s) ∈ W'.carrier ↔ e (x, s) ∈ W.carrier := by
        have := Set.ext_iff.1 hWW.1 (e (x, s))
        simp only [mem_sdiff, hx, not_false_eq_true, and_true] at this
        exact this.symm
      have h2 : e (x, s) ∈ W'.dots ↔ e (x, s) ∈ W.dots := by
        have := Set.ext_iff.1 hWW.2 (e (x, s))
        simp only [mem_sdiff, hx, not_false_eq_true, and_true] at this
        exact this.symm
      rw [h1, h2, (hW x s hsδ).1]
      refine ⟨or_iff_left fun hxK => ?_, (hW x s hsδ).2⟩
      obtain ⟨z, rfl⟩ := hKφ hxK
      have h3 : |s / (δ / 2)| < Real.arctan (1 / 8) := by
        rw [abs_div, abs_of_pos (half_pos hδ), div_lt_iff₀ (half_pos hδ), mul_comm]
        exact hs
      have h4 := Real.arctan_lt_pi_div_two (1 / 8)
      have h5 := abs_lt.1 h3
      refine hx ⟨(z, Real.tan (s / (δ / 2))), ?_⟩
      show e (φ z, δ / 2 * Real.arctan (Real.tan (s / (δ / 2)))) = e (φ z, s)
      rw [Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ s (half_pos hδ).ne']

/-- The window around a disc of a slice, without its form. -/
theorem exists_neckWindow {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (slab M) e) {Y K : Set ℂ}
    (hY : IsClosed Y) (hK : IsSmoothCircle K) (hd : Disjoint (cell K) Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f : ℂ × ℝ → ℂ × ℝ) (η : ℝ), IsWindow (slab M) f ∧ range f ⊆ range e ∧ 0 < η ∧ η < δ ∧
      (∀ q, 1 / 8 ≤ q.2 → f q ∈ e '' {q | η ≤ q.2}) ∧
      ∀ W : DottedSurface C D, IsProductNear e (Y ∪ K) δ W → W.LooksLike f neck ∅ ∧
        ∀ (W' : DottedSurface C D) (p : ℂ × ℝ), 1 / 8 < |p.2| → W'.LooksLike f caps {p} →
          W.AgreeOff f W' → IsProductNear e Y η W' :=
  let ⟨φ, η, h, h'⟩ := exists_discWindow he hY hK hd hδ
  ⟨neckWindow e φ δ, η, h, range_comp_subset_range _ e, h'⟩

/-- **An innermost circle.**  One of finitely many disjoint smooth Jordan curves bounds a disc off
the others. -/
theorem exists_innermost {𝒞 : Set (Set ℂ)} (hf : 𝒞.Finite) (hne : 𝒞.Nonempty)
    (hd : 𝒞.PairwiseDisjoint id) (h : ∀ K ∈ 𝒞, IsSmoothCircle K) :
    ∃ K ∈ 𝒞, Disjoint (cell K) (⋃₀ (𝒞 \ {K})) := by
  obtain ⟨K, hK, hmin⟩ := hf.exists_minimalFor cell _ hne
  refine ⟨K, hK, disjoint_sUnion_right.2 fun L hL => disjoint_left.2 fun x hx hxL => ?_⟩
  have h1 : cell L ⊆ inside K :=
    (h K hK).1.cell_subset_inside_of_mem (h L hL.1).1 (hd hL.1 hK hL.2) hxL hx
  obtain ⟨z, hz⟩ := (h K hK).1.nonempty
  exact (disjoint_inside K).le_bot
    ⟨h1 (hmin hL.1 (h1.trans (inside_subset_cell K)) (subset_cell K hz)), hz⟩

/-- The centres of the two caps. -/
theorem capCentre_mem : ((0 : ℂ), (1 / 4 : ℝ)) ∈ caps ∧ ((0 : ℂ), (-1 / 4 : ℝ)) ∈ caps := by
  constructor
  · show ‖(0 : ℂ)‖ ^ 2 = capProfile (1 / 4)
    rw [capProfile_of_le (by norm_num)]
    norm_num
  · show ‖(0 : ℂ)‖ ^ 2 = capProfile (-1 / 4)
    rw [capProfile_of_le (by norm_num)]
    norm_num

/-- **All circles of a slice may be cut.**  If the classes of the surfaces that are near the slice
the product with the closed set `Y` lie in a submodule, then so do those of the surfaces that are
near the slice the product with the union of `Y` and finitely many circles around discs off `Y`. -/
theorem cls_mem_of_circles (S : Submodule k (Mor k C D)) {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsWindow (slab M) e) {Y : Set ℂ} (hY : IsClosed Y)
    (hS : ∀ (W : DottedSurface C D) (δ : ℝ), 0 < δ → IsProductNear e Y δ W → cls k W ∈ S)
    {𝒞 : Set (Set ℂ)} (hf : 𝒞.Finite) (hd : 𝒞.PairwiseDisjoint id)
    (h : ∀ K ∈ 𝒞, IsSmoothCircle K ∧ Disjoint (cell K) Y) (W : DottedSurface C D) {δ : ℝ}
    (hδ : 0 < δ) (hW : IsProductNear e (Y ∪ ⋃₀ 𝒞) δ W) : cls k W ∈ S := by
  induction hn : 𝒞.ncard generalizing 𝒞 W δ with
  | zero =>
    rw [(ncard_eq_zero hf).1 hn, sUnion_empty, union_empty] at hW
    exact hS W δ hδ hW
  | succ n ih =>
    obtain ⟨K, hK, hKd⟩ := exists_innermost hf (nonempty_of_ncard_ne_zero (by omega)) hd
      fun K hK => (h K hK).1
    have hcl : IsClosed (⋃₀ (𝒞 \ {K})) :=
      (isCurveAt_sUnion hf.sdiff (hd.subset sdiff_subset) fun L hL => (h L hL.1).1).1.isClosed
    have hU : Y ∪ ⋃₀ 𝒞 = Y ∪ ⋃₀ (𝒞 \ {K}) ∪ K := by
      rw [union_assoc, union_comm _ K, ← sUnion_insert K, insert_sdiff_singleton,
        insert_eq_of_mem hK]
    rw [hU] at hW
    obtain ⟨f, η, hf', -, hη, -, -, hfW⟩ := exists_neckWindow (C := C) (D := D) he (hY.union hcl)
      (h K hK).1 (disjoint_union_right.2 ⟨(h K hK).2, hKd⟩) hδ
    obtain ⟨hneck, hcut⟩ := hfW W hW
    obtain ⟨W₁, W₂, h₁, h₂, a₁, a₂, hsum⟩ := exists_neckCut (k := k) W hf' hneck capCentre_mem.1
      (by norm_num) capCentre_mem.2 (by norm_num)
    have hn' : (𝒞 \ {K}).ncard = n := by
      rw [ncard_sdiff_singleton_of_mem hK, hn, Nat.add_sub_cancel]
    rw [hsum]
    exact S.add_mem
      (ih hf.sdiff (hd.subset sdiff_subset) (fun L hL => h L hL.1) W₁ hη
        (hcut W₁ _ (by norm_num) h₁ a₁) hn')
      (ih hf.sdiff (hd.subset sdiff_subset) (fun L hL => h L hL.1) W₂ hη
        (hcut W₂ _ (by norm_num) h₂ a₂) hn')

end FurtherNotions.AnnularCobordism
