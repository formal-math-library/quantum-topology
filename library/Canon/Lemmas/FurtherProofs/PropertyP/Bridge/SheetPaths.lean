/-
Two sheets of holes are joined, or moved to different times.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MoveHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetFunctions
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetRegular

/-!
# Moving two sheets

Two sheets of holes in a collar which are joined next to their crossing are replaced by sheets which
are joined everywhere, and two sheets which cross at different times are moved to these times.  Only
a compact part of the cylinder is changed.

## Main results

* `FurtherProofs.PropertyP.IsSheetPair.path`: a path of functions of two sheets.
* `FurtherProofs.PropertyP.IsSheetPair.replaces_joinHole`,
  `FurtherProofs.PropertyP.IsSheetPair.replaces_passHole`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

theorem HoledCylinder.Replaces.congr {n : Counting} {C : HoledCylinder} [CompactSpace C]
    {F F' G G' : ℝ × C → ℂ} (h : C.Replaces n F F') (h0 : G = F) (h1 : G' = F') :
    C.Replaces n G G' := by
  subst h0 h1
  exact h

/-- Holes are moved in both directions. -/
theorem HoledCylinder.replaces_of_path_and_symm {n : Counting} {C : HoledCylinder} [CompactSpace C]
    (hn : IsInvariant n) (hC : (C.region : Set (ℝ × C)) = Ioo (-1 : ℝ) 1 ×ˢ univ)
    {F : ℝ × (ℝ × C) → ℂ} {K : Set (ℝ × C)}
    (hF : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ F) (hK : IsCompact K)
    (hKC : K ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, F (t, p) = 0 →
      Function.Surjective (mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun p => F (t, p)) p))
    (hoff : ∀ p ∉ K, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F (s, p) = 0 → F (t, p) = 0) :
    C.Replaces n (fun p => F (0, p)) (fun p => F (1, p)) ∧
      C.Replaces n (fun p => F (1, p)) fun p => F (0, p) := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have h2 : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × (ℝ × C) =>
      F (1 - q.1, q.2) := hF.comp ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨replaces_of_path hn hC hF.contMDiffOn hK hKC hreg fun p _ => hoff p, ?_⟩
  have h3 := replaces_of_path hn hC h2.contMDiffOn hK hKC (fun t ht => hreg _ (h1 t ht))
    fun p _ hp s hs t ht => hoff p hp _ (h1 s hs) _ (h1 t ht)
  simpa only [sub_zero, sub_self] using h3

section Sheets

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The part of the cylinder where the sheets are moved. -/
def sheetCore (J : S × ℝ → N) : Set (ℝ × N) :=
  Icc (3 / 10 : ℝ) (7 / 10) ×ˢ (J '' (univ ×ˢ Icc (-1) 1))

variable {ρ : ℝ} {g : S → ℂ} {J : S × ℝ → N} {B E : N → ℂ}

/-- **Paths of two sheets**: if the function is regular as a function of the angles, so are the
holes, and they only move in the middle of the collar. -/
theorem IsSheetPair.path [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 2) ∞ S]
    (h : IsSheetPair ρ g J B E) {b : S → ℂ} (hg : IsCrossing g b) {Φ : ℝ → ℝ → ℂ → ℂ → ℂ}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × (ℝ × N) =>
      Φ q.1 (q.2.1 - 1 / 2) (E q.2.2) (B q.2.2))
    (h1 : ∀ θ s w, Φ θ s (-1) w = 2 * fibreHole s w)
    (h2 : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s t β : ℝ,
      Φ θ s (Complex.exp (quickAngle t * Complex.I)) (Complex.exp (β * Complex.I)) = 0 →
      |s| ≤ 1 / 10 ∧ ∃ w w' : ℂ, HasDerivAt (fun u : ℝ => Φ θ (s + u)
          (Complex.exp (quickAngle t * Complex.I)) (Complex.exp (β * Complex.I))) w 0 ∧
        (HasDerivAt (fun u : ℝ => Φ θ s (Complex.exp (quickAngle (t + u) * Complex.I))
            (Complex.exp ((β + u : ℝ) * Complex.I))) w' 0 ∨
          Complex.exp (β * Complex.I) ≠ -Complex.exp (t * Complex.I) ∧
          HasDerivAt (fun u : ℝ => Φ θ s (Complex.exp (quickAngle t * Complex.I))
            (Complex.exp ((β + u : ℝ) * Complex.I))) w' 0) ∧ (w * conj w').im ≠ 0)
    {P : ℝ × N → ℂ} (hP : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ P)
    (hP0 : ∀ p, p.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10) → P p ≠ 0) :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × (ℝ × N) =>
      P q.2 * Φ q.1 (q.2.1 - 1 / 2) (E q.2.2) (B q.2.2)) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1, ∀ p ∈ sheetCore J, P p * Φ θ (p.1 - 1 / 2) (E p.2) (B p.2) = 0 →
      Function.Surjective (mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ)
        (fun p => P p * Φ θ (p.1 - 1 / 2) (E p.2) (B p.2)) p)) ∧
    ∀ p ∉ sheetCore J, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ θ' ∈ Icc (0 : ℝ) 1,
      P p * Φ θ (p.1 - 1 / 2) (E p.2) (B p.2) = 0 →
      P p * Φ θ' (p.1 - 1 / 2) (E p.2) (B p.2) = 0 := by
  have hB : ∀ y, ∃ β : ℝ, B y = Complex.exp (β * Complex.I) := fun y => ⟨(B y).arg, by
    simpa [h.right.norm_eq_one] using (Complex.norm_mul_exp_arg_mul_I (B y)).symm⟩
  have hF : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × (ℝ × N) =>
      P q.2 * Φ q.1 (q.2.1 - 1 / 2) (E q.2.2) (B q.2.2)) :=
    contMDiffOn_univ.1 (contMDiffOn_complex_mul (hP.comp contMDiff_snd).contMDiffOn hΦ.contMDiffOn)
  have h0 := h.one_lt
  refine ⟨hF, ?_, fun p hp θ hθ θ' _ h0 => ?_⟩
  · rintro θ hθ ⟨t₀, _⟩ ⟨ht₀, ⟨x, t⟩, ⟨-, ht⟩, rfl⟩ h0
    have ht' : t ∈ Ioo (-ρ) ρ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hp0 : P (t₀, J (x, t)) ≠ 0 := hP0 _ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    obtain ⟨β, hβ⟩ := hB (J (x, t))
    have h3 := (mul_eq_zero.1 h0).resolve_left hp0
    simp only [h.left_apply x ht', hβ] at h3
    obtain ⟨-, w, w', hw, hw', him⟩ := h2 θ hθ _ t β h3
    obtain ⟨s, rfl⟩ : ∃ s, t₀ = 1 / 2 + s := ⟨t₀ - 1 / 2, by ring⟩
    rw [show (1 / 2 + s, J (x, t)).1 - 1 / 2 = s by simp] at h3 hw hw'
    refine h.surjective_mfderiv hg (Φ := Φ θ) ht' ?_ ((hP _).mdifferentiableAt (by simp)) hp0
      (fun p => rfl) hβ h3 hw (hw'.imp_right fun hw' => ⟨fun hx => hw'.1 ?_, hw'.2⟩) him
    · exact ((hF.comp (contMDiff_const.prodMk contMDiff_id)) _).mdifferentiableAt (by simp)
    · rw [← hβ, h.right_apply x ht', hx, one_mul]
  · rcases mul_eq_zero.1 h0 with h0 | h0
    · rw [h0, zero_mul]
    rcases h.left_eq p.2 with h3 | ⟨x, t, ht, h3⟩
    · rw [h3, h1] at h0 ⊢
      rw [h0, mul_zero]
    · obtain ⟨β, hβ⟩ := hB p.2
      have ht' : t ∈ Ioo (-ρ) ρ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h4 : E p.2 = Complex.exp (quickAngle t * Complex.I) := h3 ▸ h.left_apply x ht'
      rw [h4, hβ] at h0
      have h5 := abs_le.1 (h2 θ hθ _ t β h0).1
      exact absurd ⟨⟨by linarith [h5.1], by linarith [h5.2]⟩, (x, t),
        ⟨mem_univ _, Ioo_subset_Icc_self ht⟩, h3⟩ hp

end Sheets

section Replace

variable {n : Counting} {C : HoledCylinder} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [CompactSpace S] {ρ : ℝ} {g : S → ℂ} {J : S × ℝ → C}
  {B E : C → ℂ} {P : ℝ × C → ℂ}

theorem IsSheetPair.isCompact_sheetCore (h : IsSheetPair ρ g J B E) : IsCompact (sheetCore J) :=
  isCompact_Icc.prod ((isCompact_univ.prod isCompact_Icc).image h.contMDiff.continuous)

variable [CompactSpace C] [IsManifold (𝓡 2) ∞ S] (hn : IsInvariant n)
  (hC : (C.region : Set (ℝ × C)) = Ioo (-1 : ℝ) 1 ×ˢ univ) (h : IsSheetPair ρ g J B E) {b : S → ℂ}
  (hg : IsCrossing g b) (hP : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ P)
  (hP0 : ∀ p, p.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10) → P p ≠ 0)

include hn hC h hg hP hP0

/-- **Two sheets which are joined** everywhere, or next to the crossing only. -/
theorem IsSheetPair.replaces_joinHole :
    C.Replaces n (fun p => P p * joinHole 0 (p.1 - 1 / 2) (E p.2) (B p.2))
      (fun p => P p * joinHole 1 (p.1 - 1 / 2) (E p.2) (B p.2)) ∧
    C.Replaces n (fun p => P p * joinHole 1 (p.1 - 1 / 2) (E p.2) (B p.2))
      fun p => P p * joinHole 0 (p.1 - 1 / 2) (E p.2) (B p.2) := by
  obtain ⟨k1, k2, k3⟩ := h.path hg (contMDiff_joinHole h.left h.right)
    (fun θ s w => joinHole_neg_one) (fun θ hθ s t β h0 => by
        obtain ⟨rfl, w, w', hw, hw', him⟩ := exists_deriv_joinHole hθ h0
        exact ⟨by norm_num, w, w', hw, .inl hw', him⟩) hP hP0
  exact HoledCylinder.replaces_of_path_and_symm hn hC k1 h.isCompact_sheetCore
    (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩) k2 k3

/-- **Two sheets which cross at different times**, everywhere or next to the crossing only. -/
theorem IsSheetPair.replaces_passHole {η : ℝ} (hη : η = 1 ∨ η = -1) :
    C.Replaces n (fun p => P p * passHole η 0 (p.1 - 1 / 2) (E p.2) (B p.2))
      (fun p => P p * passHole η 1 (p.1 - 1 / 2) (E p.2) (B p.2)) ∧
    C.Replaces n (fun p => P p * passHole η 1 (p.1 - 1 / 2) (E p.2) (B p.2))
      fun p => P p * passHole η 0 (p.1 - 1 / 2) (E p.2) (B p.2) := by
  obtain ⟨k1, k2, k3⟩ := h.path hg (contMDiff_passHole h.left h.right η)
    (fun θ s w => passHole_neg_one) (fun θ hθ s t β h0 => by
        obtain ⟨w, w', hw, hw', him⟩ := exists_deriv_passHole hη hθ h0
        exact ⟨abs_le_of_passHole_eq_zero hη hθ (Complex.norm_exp_ofReal_mul_I _)
          (Complex.norm_exp_ofReal_mul_I _) h0, w, w', hw, .inl hw', him⟩) hP hP0
  exact HoledCylinder.replaces_of_path_and_symm hn hC k1 h.isCompact_sheetCore
    (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩) k2 k3

end Replace

end FurtherProofs.PropertyP
