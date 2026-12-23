/-
The signs of gluing at both infinite ends for the normalised system.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.MiddleEnd
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.FirstVertex
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.LastVertex
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.System
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndHeight

/-!
# The normalised system at the infinite ends

One system of orientations of the rectangles for all ends has the sign one of gluing two triangles
over every middle end.  Then a strip glued at the last vertex gives the sign one at every height,
and one glued at the first the parity of the product of the two indices, the sign of moving it
before the rectangle (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, §8.4.3, with signs).

## Main results

* `FloerTheory.RectangleSigns.exists_normalisedEnds`: **the system and its signs at both ends**.
-/

open Set Filter SingularInstanton FloerAnalysis.Orientation
open FarFloer.Signs (SignFunction IsTriangleSignSystem endParity)
open HeegaardFloer (StripBorder)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- **The normalised system**: one family of systems with the sign one over every middle end, the
parity of the indices at the first vertex and one at the last, at every height. -/
theorem exists_normalisedEnds {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} (hs : IsSignSystem s)
    (ht : IsTriangleSignSystem s t) :
    ∃ sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
        (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ,
      (∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ)) ∧
      (∀ (a b m c e : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m → IsGeneric c →
        IsGeneric e → IsNeckSign a b m c e (t a b m) (t m c e)
          (fun T => sgn ![a, b, c, e] (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1) ∧
      (∀ (a' a b c e : Fin d → ℝ), IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
        IsGeneric e → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign (-1) hH ![a, b, c, e] ![a', b, c, e] a' a
          (s a' a) (sgn ![a, b, c, e] H hH) (sgn ![a', b, c, e] H hH)
          ((-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
            (endParity a' + endParity a)).val)) ∧
      ∀ (a b c e e' : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e →
        IsGeneric e' → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign 1 hH ![a, b, c, e] ![a, b, c, e'] e e'
          (s e e') (sgn ![a, b, c, e] H hH) (sgn ![a, b, c, e'] H hH) 1 := by
  obtain ⟨sgn, hsys, hneck⟩ := exists_normalisedSystem ht.isModelSign
    fun a b m m' c e ha hb hm hm' hc he _ hr h =>
      isNeckSign_middle ht ha hb hm hm' hc he (fun T => hr.model _ (neckHeight_le T)) h
  have g₀ := isGeneric_halfPi (d := d)
  refine ⟨sgn, hsys, hneck, fun a' a b c e ha' ha hb hc he => ?_,
    fun a b c e e' ha hb hc he he' => ?_⟩
  · have hφ := isGenericEnds_vec ha hb hc he
    have hφ' := isGenericEnds_vec ha' hb hc he
    refine isVertexSign_of_eventually
      (exists_isVertexSign_heights (hs.isModelSign a' a ha' ha) (hsys _ hφ) (hsys _ hφ') hφ hφ'
        ⟨fun k hk => ?_, by simp [endIndex], by simp [endIndex]⟩)
      ((eventually_firstVertexSign_eq ht ha' ha hb g₀ hc he (hsys _ hφ')
        (hneck a b _ c e ha hb g₀ hc he) (hneck a' b _ c e ha' hb g₀ hc he)).mono
        fun T h κ _ hκ => h κ hκ)
    fin_cases k <;> simp [endIndex] at hk ⊢
  · have hφ := isGenericEnds_vec ha hb hc he
    have hφ' := isGenericEnds_vec ha hb hc he'
    refine isVertexSign_of_eventually
      (exists_isVertexSign_heights (hs.isModelSign e e' he he') (hsys _ hφ) (hsys _ hφ') hφ hφ'
        ⟨fun k hk => ?_, by simp [endIndex], by simp [endIndex]⟩)
      ((eventually_lastVertexSign_eq_one ha hb g₀ hc he he'
        (ht.isModelSign a b _ ha hb g₀) (ht.isModelSign _ c e g₀ hc he)
        (ht.outgoing _ c e e' g₀ hc he he') (fun T => (hsys _ hφ').model _ (neckHeight_le T))
        (hneck a b _ c e ha hb g₀ hc he) (hneck a b _ c e' ha hb g₀ hc he')).mono
        fun T h κ _ hκ => h κ hκ)
    fin_cases k <;> simp [endIndex] at hk ⊢

end FloerTheory.RectangleSigns

end
