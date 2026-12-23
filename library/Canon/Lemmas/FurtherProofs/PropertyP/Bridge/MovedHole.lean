/-
Cylinders whose holes are moved.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Hole
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.MovedZeros

/-!
# Moving holes

The holes of a cylinder are the zeros of a function.  If the function is moved so that zero remains
a regular value and the zeros outside a compact set do not move, then the cylinder with the last
holes is the same as that with the first ones, by a map which is the identity off the compact set.
So holes are moved by formulas, without isotopies.

## Main definitions and results

* `FurtherProofs.PropertyP.HoledCylinder.withHole`: the same cylinder with other holes.
* `FurtherProofs.PropertyP.HoledCylinder.exists_isPart_withHole`: the holes are moved.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP.HoledCylinder

/-- The same cylinder with other holes. -/
def withHole (C : HoledCylinder) (F : ℝ × C → ℂ)
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region) : HoledCylinder :=
  { C with
    hole := F
    contMDiffOn_hole := hF }

variable {C : HoledCylinder} {F : ℝ × (ℝ × C) → ℂ} {F₀ F₁ : ℝ × C → ℂ} {K L U : Set (ℝ × C)}

/-- The cylinder with the first holes is mapped to that with the last ones. -/
theorem exists_isPart_of_path
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ F (univ ×ˢ C.region))
    (hF₀ : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F₀ C.region)
    (hF₁ : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F₁ C.region)
    (h0 : ∀ p ∈ C.region, F (0, p) = F₀ p) (h1 : ∀ p ∈ C.region, F (1, p) = F₁ p)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, F (t, p) = 0 →
      Function.Surjective (mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun p => F (t, p)) p))
    (hK : IsClosed K) (hKL : K ⊆ interior L) (hL : IsCompact L) (hLC : L ⊆ C.region)
    (hoff : ∀ p ∈ C.region, p ∉ K → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      F (s, p) = 0 → F (t, p) = 0) :
    ∃ m : (C.withHole F₀ hF₀).piece → (C.withHole F₁ hF₁).piece,
      Piece.IsPart m ∧ Function.Surjective m ∧
        (∀ x, ((C.withHole F₀ hF₀).base x ∉ L ∨ ∀ t ∈ Icc (0 : ℝ) 1,
            F (t, (C.withHole F₀ hF₀).base x) = F (0, (C.withHole F₀ hF₀).base x)) →
          (C.withHole F₁ hF₁).base (m x) = (C.withHole F₀ hF₀).base x) ∧
        (∀ x, (C.withHole F₀ hF₀).base x ∈ L → (C.withHole F₁ hF₁).base (m x) ∈ L) ∧
        ∀ v : ℝ × C → ℍ[ℝ], ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ v →
          (∀ p, v p * v p = -1) →
          Piece.CarriesField m (fun x => v ((C.withHole F₀ hF₀).base x))
            fun x => v ((C.withHole F₁ hF₁).base x) := by
  let P₀ : Opens (ℝ × C) := (C.withHole F₀ hF₀).part
  let P₁ : Opens (ℝ × C) := (C.withHole F₁ hF₁).part
  let A₀ : Fin 2 → ℝ × C → ℂ := (C.withHole F₀ hF₀).label
  let A₁ : Fin 2 → ℝ × C → ℂ := (C.withHole F₁ hF₁).label
  have hP₀ : IsLabelling (𝓘(ℝ).prod (𝓡 3)) A₀ P₀ := (C.withHole F₀ hF₀).isLabelling
  have hP₁ : IsLabelling (𝓘(ℝ).prod (𝓡 3)) A₁ P₁ := (C.withHole F₁ hF₁).isLabelling
  have h2 : ∀ p, p ∈ P₀ ↔ p ∈ (C.region : Set (ℝ × C)) ∧ F (0, p) ≠ 0 := fun p =>
    and_congr_right fun hp => by rw [h0 p hp]; rfl
  have h3 : ∀ p, p ∈ P₁ ↔ p ∈ (C.region : Set (ℝ × C)) ∧ F (1, p) ≠ 0 := fun p =>
    and_congr_right fun hp => by rw [h1 p hp]; rfl
  exact hP₀.exists_isPart_of_path (a := fun p => C.left p.2) (b := fun p => C.right p.2) hP₁
    finrank_cylinder (isLocalFrameOn_cylinderFrame C.isLocalFrameOn) C.region.isOpen
    (C.contMDiff_left.continuous.comp continuous_snd).continuousOn (fun p _ => C.left_ne_zero p.2)
    (C.contMDiff_right.continuous.comp continuous_snd).continuousOn (fun p _ => C.right_ne_zero p.2)
    hF h2 h3 (fun p hp => ⟨by rw [h0 p hp.1]; rfl, rfl⟩)
    (fun p hp => ⟨by rw [h1 p hp.1]; rfl, rfl⟩) hreg hK hKL hL hLC hoff

/-- **Moving holes.**  If the holes are moved and zero remains a regular value, and if outside a
compact set they do not move, then the cylinder with the last holes is that with the first ones. -/
theorem exists_isPart_withHole
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ F
      (univ ×ˢ (C.region : Set (ℝ × C))))
    (hF₁ : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F₁ C.region)
    (h0 : ∀ p ∈ C.region, F (0, p) = C.hole p) (h1 : ∀ p ∈ C.region, F (1, p) = F₁ p)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, F (t, p) = 0 →
      Function.Surjective (mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun p => F (t, p)) p))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hUC : U ⊆ C.region)
    (hoff : ∀ p ∈ C.region, p ∉ K → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      F (s, p) = 0 → F (t, p) = 0) :
    ∃ m : (C.withHole F₁ hF₁).piece → C.piece, Piece.IsPart m ∧ Function.Surjective m ∧
      (∀ x, (C.withHole F₁ hF₁).base x ∉ U → C.base (m x) = (C.withHole F₁ hF₁).base x) ∧
      (∀ x, C.base (m x) ∈ U ↔ (C.withHole F₁ hF₁).base x ∈ U) ∧
      ∀ v : C → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v → (∀ y, v y * v y = -1) →
        Piece.CarriesField m (fun x => v ((C.withHole F₁ hF₁).base x).2)
          fun x => v (C.base x).2 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := ℝ × C) (𝓘(ℝ).prod (𝓡 3))
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  obtain ⟨m, hm, hms, hmL, hmL', hmv⟩ := exists_isPart_of_path (F := fun q => F (1 - q.1, q.2))
    (F₀ := F₁) (F₁ := C.hole) (hF.comp (((contMDiff_const.sub contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn) fun q hq => ⟨mem_univ _, hq.2⟩) hF₁ C.contMDiffOn_hole
    (fun p hp => by rw [sub_zero, h1 p hp]) (fun p hp => by rw [sub_self, h0 p hp])
    (fun t ht => hreg _ (hI t ht)) hK.isClosed hKL hL (hLU.trans hUC)
    fun p hp hpK s hs t ht => hoff p hp hpK _ (hI s hs) _ (hI t ht)
  refine ⟨m, hm, hms, fun x hx => hmL x (.inl fun h => hx (hLU h)), fun x => ?_, fun v hv hv1 =>
    hmv (fun p => v p.2) (hv.comp contMDiff_snd) fun p => hv1 p.2⟩
  by_cases hx : (C.withHole F₁ hF₁).base x ∈ L
  · exact ⟨fun _ => hLU hx, fun _ => hLU (hmL' x hx)⟩
  · exact (congrArg (· ∈ U) (hmL x (.inl hx))).to_iff

end FurtherProofs.PropertyP.HoledCylinder
