/-
One system of orientations of the rectangles for all ends, normalised at the long necks.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.HeightConstant
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndSign

/-!
# The normalised system of orientations

For each four generic ends some system of orientations at all heights has the sign one of gluing
two triangles of a system of signs over one middle end.  When that sign does not depend on the
middle end, one choice for all ends has it over every middle end.  A sign of gluing a strip at an
infinite end that is the same at all heights is the one that long necks give.

## Main results

* `FloerTheory.RectangleSigns.exists_normalisedSystem`: one system for all ends.
* `FloerTheory.RectangleSigns.isVertexSign_of_eventually`: the sign of long necks at all heights.
-/

open Set Filter SingularInstanton FloerAnalysis.Orientation
open FarFloer.Signs (SignFunction IsTriangleModelSign)
open HeegaardFloer (StripBorder)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- **One system for all ends**: if a system with the sign one of gluing over one middle end has
it over all, some family of systems, one for each generic four ends, has the sign one over every
middle end. -/
theorem exists_normalisedSystem {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    (ht : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → IsTriangleModelSign a b c (t a b c))
    (hmid : ∀ (a b m m' c e : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m → IsGeneric m' →
      IsGeneric c → IsGeneric e → ∀ sgn, IsRectangleSignSystem (d := d) ![a, b, c, e] sgn →
      IsNeckSign a b m c e (t a b m) (t m c e)
        (fun T => sgn (2 * (T : ℝ)) (neckHeight_le T)) (fun _ => 1) →
      IsNeckSign a b m' c e (t a b m') (t m' c e)
        (fun T => sgn (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1) :
    ∃ sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
        (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ,
      (∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ)) ∧
      ∀ (a b m c e : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m → IsGeneric c →
        IsGeneric e → IsNeckSign a b m c e (t a b m) (t m c e)
          (fun T => sgn ![a, b, c, e] (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1 := by
  classical
  have hone : ∀ φ : Fin 4 → Fin d → ℝ, ∃ sgn : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ,
      IsGenericEnds φ → IsRectangleSignSystem φ sgn ∧ ∀ m, IsGeneric m →
        IsNeckSign (φ 0) (φ 1) m (φ 2) (φ 3) (t (φ 0) (φ 1) m) (t m (φ 2) (φ 3))
          (fun T => sgn (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1 := by
    intro φ
    by_cases hφ : IsGenericEnds φ
    · have g : ∀ k, IsGeneric (φ k) := hφ
      have e : (![φ 0, φ 1, φ 2, φ 3] : Fin 4 → Fin d → ℝ) = φ := by
        funext k
        fin_cases k <;> rfl
      have g₀ := isGeneric_halfPi (d := d)
      obtain ⟨sgn, hsys, hneck⟩ := exists_neckSignSystem_one (g 0) (g 1) g₀ (g 2) (g 3)
        (ht _ _ _ (g 0) (g 1) g₀) (ht _ _ _ g₀ (g 2) (g 3))
      exact ⟨sgn, fun _ => ⟨e ▸ hsys, fun m hm =>
        hmid _ _ _ m _ _ (g 0) (g 1) g₀ hm (g 2) (g 3) sgn hsys hneck⟩⟩
    · exact ⟨fun _ _ _ _ => 0, fun h => absurd h hφ⟩
  choose sgn hsgn using hone
  exact ⟨sgn, fun φ hφ => (hsgn φ hφ).1, fun a b m c e ha hb hm hc he =>
    (hsgn ![a, b, c, e] (isGenericEnds_vec ha hb hc he)).2 m hm⟩

/-- **The sign of long necks at all heights**: one sign of gluing at every height is the value
that every such sign has at the heights of long necks. -/
theorem isVertexSign_of_eventually {σ : ℤˣ} {φ φ' : Fin 4 → Fin d → ℝ} {e e' : Fin d → ℝ}
    {s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    {sgn sgn' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ} {κ : ℤ}
    (hall : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ H (hH : 1 / 5 ≤ H),
      IsVertexSign σ hH φ φ' e e' s (sgn H hH) (sgn' H hH) k)
    (hlong : ∀ᶠ T : NeckLength in atTop, ∀ k : ℤ, (k = 1 ∨ k = -1) →
      IsVertexSign σ (neckHeight_le T) φ φ' e e' s (sgn (2 * (T : ℝ)) (neckHeight_le T))
        (sgn' (2 * (T : ℝ)) (neckHeight_le T)) k → k = κ) :
    ∀ H (hH : 1 / 5 ≤ H), IsVertexSign σ hH φ φ' e e' s (sgn H hH) (sgn' H hH) κ := by
  obtain ⟨k, hk, hks⟩ := hall
  obtain ⟨T, hT⟩ := hlong.exists
  obtain rfl := hT k hk (hks _ _)
  exact hks

end FloerTheory.RectangleSigns

end
