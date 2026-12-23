/-
The lines over the product of a closed surface and a torus.
-/
import Canon.Lemmas.Gauge.HalfTwistTorus.Group
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTensor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Surface
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedFunctions

/-!
# Lines over the product of a surface and a torus

A line `g` over the torus is translated along a map of a surface to the torus, and multiplied with a
line over the surface.  If the surface consists of two surfaces with holes, then such data on both
sides which are trivial near the holes make up data on the whole.

## Main results

* `FurtherProofs.InstantonKnot.IsLineField.tensor_translate`: the lines.
* `FurtherProofs.InstantonKnot.IsJoined.exists_lines`: data on a closed surface.
-/

open scoped Manifold ContDiff
open Set Manifold
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E H B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B]

/-- The line `g` over the torus, translated by `f` and multiplied with the line `Q`. -/
theorem IsLineField.tensor_translate {m k : ℕ} {Q : B → Matrix (Fin m) (Fin m) ℂ}
    (hQ : IsLineField I Q) {g : FlatTorus 2 → Matrix (Fin k) (Fin k) ℂ} (hg : IsLineField (𝓡 2) g)
    {f : B → FlatTorus 2} (hf : ContMDiff I (𝓡 2) ∞ f) :
    IsLineField (I.prod (𝓡 2)) fun p : B × FlatTorus 2 => tensorLine (Q p.1) (g (p.2 + f p.1)) :=
  (hQ.comp contMDiff_fst).tensor (hg.comp ((Gauge.HalfTwistTorus.contMDiff_add_torus 2).comp
    (contMDiff_snd.prodMk (hf.comp contMDiff_fst))))

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {m n : ℕ} {c : BoundaryCoordinates X m}
  {i : Fin m} {d : BoundaryCoordinates Y n} {j : Fin n} {r : ℝ} {S : HoledMetric c i r 1}
  {S' : HoledMetric d j r (-1)} {a : holedSurface c i → B} {a' : holedSurface d j → B}
  {γ : ℝ × FlatTorus 1 → B}

/-- **A line and a map to the torus on a closed surface** are given by those on its two sides, if
they are trivial near the hole. -/
theorem IsJoined.exists_lines
    (h : IsJoined I (fun _ : Unit => S.toEnd (one_mul 1)) (fun _ => S'.toEnd (by norm_num))
      (fun _ => .refl (FlatTorus 1)) a a' fun _ => γ)
    {Q₁ : holedSurface c i → Matrix (Fin 2) (Fin 2) ℂ} (hQ₁ : IsLineField 𝓘(ℝ, ℂ) Q₁)
    (h₁ : ∀ p, 0 < p.1 → Q₁ (S.map p) = .single 0 0 1)
    {Q₂ : holedSurface d j → Matrix (Fin 2) (Fin 2) ℂ} (hQ₂ : IsLineField 𝓘(ℝ, ℂ) Q₂)
    (h₂ : ∀ p, p.1 < 0 → Q₂ (S'.map p) = .single 0 0 1) {f₁ : holedSurface c i → FlatTorus 2}
    (hf₁ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ f₁) (h₁' : ∀ p, 0 < p.1 → f₁ (S.map p) = 0)
    {f₂ : holedSurface d j → FlatTorus 2} (hf₂ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ f₂)
    (h₂' : ∀ p, p.1 < 0 → f₂ (S'.map p) = 0) :
    ∃ (Q : B → Matrix (Fin 2) (Fin 2) ℂ) (f : B → FlatTorus 2), IsLineField I Q ∧
      ContMDiff I (𝓡 2) ∞ f ∧ (∀ x, Q (a x) = Q₁ x ∧ f (a x) = f₁ x) ∧
        (∀ x, Q (a' x) = Q₂ x ∧ f (a' x) = f₂ x) ∧
          ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, Q (γ (t, y)) = .single 0 0 1 ∧ f (γ (t, y)) = 0 := by
  have hp {p : ℝ × FlatTorus 1} (hp : p ∈ (S.toEnd (one_mul 1)).map.source) : 0 < p.1 := by
    have h3 : 0 < 1 * p.1 := ((S.toEnd (one_mul 1)).mem_source_map p).1 hp
    linarith
  have hp' {p : ℝ × FlatTorus 1} (hp : p ∈ (S'.toEnd (by norm_num)).map.source) : p.1 < 0 := by
    have h3 : 0 < -1 * p.1 := ((S'.toEnd (by norm_num)).mem_source_map p).1 hp
    linarith
  obtain ⟨Q, hQ, hQ', hQ0⟩ := h.exists_extension (φ := Q₁) (φ' := Q₂)
    (z := fun _ => .single 0 0 1) (fun _ p h => h₁ p (hp h)) fun _ p h => h₂ p (hp' h)
  obtain ⟨f, hf, hf', hf0⟩ := h.exists_extension (φ := f₁) (φ' := f₂) (z := fun _ => 0)
    (fun _ p h => h₁' p (hp h)) fun _ p h => h₂' p (hp' h)
  refine ⟨Q, f, ⟨fun b b' => ?_, fun x => ?_⟩, h.contMDiff_of_comp ?_ ?_ hf0,
    fun x => ⟨hQ x, hf x⟩, fun x => ⟨hQ' x, hf' x⟩, fun t ht y => ⟨hQ0 () t ht y, hf0 () t ht y⟩⟩
  · refine h.contMDiff_of_comp ?_ ?_ fun k t ht y =>
      congrArg (fun P : Matrix (Fin 2) (Fin 2) ℂ => P b b') (hQ0 k t ht y)
    · simpa only [hQ] using hQ₁.contMDiff b b'
    · simpa only [hQ'] using hQ₂.contMDiff b b'
  · by_cases hx : x ∈ range a ∪ range a'
    · rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact hQ y ▸ hQ₁.exists_projectsOnto y
      · exact hQ' y ▸ hQ₂.exists_projectsOnto y
    · obtain ⟨k, y, rfl⟩ := mem_iUnion.1 (h.compl_eq.le hx)
      rw [hQ0 k 0 ⟨by norm_num, one_pos⟩ y]
      exact ⟨_, projectsOnto_single 0⟩
  · simpa only [hf] using hf₁
  · simpa only [hf'] using hf₂

end FurtherProofs.InstantonKnot
