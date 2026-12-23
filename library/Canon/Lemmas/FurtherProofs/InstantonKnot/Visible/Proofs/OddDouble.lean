/-
Closed curves in the double of the complement of a fibre.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.CrossingParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CurvePieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.OddCurve

/-!
# Odd curves in doubles

The double of the complement of a fibre is made of two copies of the manifold.  Two copies of a
closed curve become one in the double.  A curve in a level of the second copy is added to it if a
given map to the circle, which crosses that level, would not be odd on the curve otherwise.

## Main results

* `FurtherProofs.InstantonKnot.exists_isOdd_double`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {E : N → ℂ} {r : ℝ}

/-- The angle of the double is constant along a curve over a level of the collar. -/
theorem angle_eq_of_arg_eq (H : IsFold 3 E r) {c : ℝ → H.Double} (hc : Continuous c) {t₀ : ℝ}
    (h : ∀ t, arg (-E (H.proj (c t))) = t₀) (t : ℝ) : H.angle (c t) = H.angle (c 0) := by
  have h1 : ∀ t, (H.angle (c t)).im = t₀ / r := fun t => by
    show arg (-E (H.proj (c t))) / r = _
    rw [h]
  have h2 : ∀ t, (H.angle (c t)).re ^ 2 = 1 - (t₀ / r) ^ 2 := fun t => by
    have h3 := Complex.sq_norm (H.angle (c t))
    rw [H.norm_angle, normSq_apply, h1] at h3
    linarith
  refine Complex.ext ?_ ((h1 t).trans (h1 0).symm)
  have h3 : Continuous fun t => (H.angle (c t)).re :=
    continuous_re.comp (H.contMDiff_angle.continuous.comp hc)
  have h4 : ∀ t, (H.angle (c t)).re ∈ ({(H.angle (c 0)).re, -(H.angle (c 0)).re} : Set ℝ) :=
    fun t => sq_eq_sq_iff_eq_or_eq_neg.1 ((h2 t).trans (h2 0).symm)
  exact isPreconnected_univ.constant_of_mapsTo (Set.toFinite _).isDiscrete h3.continuousOn
    (fun t _ => h4 t) (mem_univ t) (mem_univ 0)

variable [T2Space N] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  {J : S × ℝ → N} {ρ : ℝ}

/-- **An odd curve in the double.** -/
theorem exists_isOdd_double {H : IsFold 3 E r} {Ψ : N ⊕ N ≃ H.Double} {v : Set N} {t₀ : ℝ}
    (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi) (ht₀ : t₀ ∈ Ioo (-ρ) 0)
    (hv : {s | J (s, t₀) ∈ v}.Finite) (hΨ : ∀ s, H.proj (Ψ (.inr (J (s, t₀)))) = J (s, t₀) ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x => Ψ (.inr x)) (J (s, t₀)))
    {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, H.Double⟯}
    (hc : IsCircles (Ψ '' (Sum.inl '' v ∪ Sum.inr '' v)) c) {g b : S → ℂ} (hg : IsCrossing g b)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) {G : H.Double → ℂ} {l : ℕ}
    (hG : IsCircleMap G)
    (hGJ : ∀ y s, ∀ t ∈ Ioo (-ρ) 0, H.proj y = J (s, t) → G y = g s * H.angle y ^ (2 * l + 1)) :
    ∃ (β : Set N) (m : ℕ) (b : Fin m → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯), IsCircles β b ∧ Disjoint v β ∧
      (β ⊆ range fun s => J (s, t₀)) ∧ IsOdd (Ψ '' (Sum.inl '' v ∪ Sum.inr '' (v ∪ β))) G := by
  choose m hm using fun k => exists_hasDegree_circle hG (c k)
  by_cases hodd : Odd (∑ k, m k)
  · exact ⟨∅, 0, Fin.elim0, ⟨fun k => k.elim0, fun k => k.elim0, by simp, fun k => k.elim0⟩,
      disjoint_empty v, empty_subset _, n, c, m, by rwa [union_empty], hm, hodd⟩
  have ht₁ : t₀ ∈ Ioo (-ρ) ρ := ⟨ht₀.1, ht₀.2.trans hJ.pos⟩
  obtain ⟨n', b', β, m', hβ, hb', hodd', hs⟩ := exists_odd_curve hJ hρ hg hb hb1 hv ht₁
  have hvβ : Disjoint v ((fun s => J (s, t₀)) '' β) := by
    refine disjoint_right.2 ?_
    rintro _ ⟨s, hs, rfl⟩ h
    exact disjoint_left.1 hβ hs h
  have hi : Injective fun x => Ψ (.inr x) := Ψ.injective.comp Sum.inr_injective
  obtain ⟨c', hc'b, hc'⟩ := hb'.exists_image (φ := fun x => Ψ (.inr x)) (by
    rintro _ ⟨s, -, rfl⟩
    exact (hΨ s).2) hi.injOn
  refine ⟨_, n', b', hb', hvβ, image_subset_range _ _, n + n', Fin.append c c', Fin.append m m', ?_,
    fun k => ?_, ?_⟩
  · convert hc.union hc' ?_ using 1
    · rw [image_union Sum.inr, ← union_assoc, image_union Ψ, image_image Ψ]
    · refine disjoint_right.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, h⟩
      obtain rfl := Ψ.injective h
      exact disjoint_right.1 hvβ hx (by simpa using hz)
  · induction k using Fin.addCases with
    | left k =>
      rw [Fin.append_left, Fin.append_left]
      exact hm k
    | right k =>
      rw [Fin.append_right, Fin.append_right]
      obtain ⟨s, -, hsb, θ, hθ, hθ1, hθg⟩ := hs k
      have h1 : ∀ t : ℝ, c' k (Circle.exp (2 * Real.pi * t)) = Ψ (.inr (J (s t, t₀))) := fun t => by
        rw [hc'b, hsb]
      have h2 := angle_eq_of_arg_eq H (continuous_circle (c' k)) (t₀ := arg (-exp (t₀ * I)))
        fun t => by rw [h1, (hΨ _).1, hJ.apply_eq _ _ ht₁]
      obtain ⟨a, ha⟩ : ∃ a : ℝ,
          exp (a * I) = H.angle (c' k (Circle.exp (2 * Real.pi * 0))) ^ (2 * l + 1) := by
        refine ⟨arg (H.angle (c' k (Circle.exp (2 * Real.pi * 0))) ^ (2 * l + 1)), ?_⟩
        conv_rhs => rw [← norm_mul_exp_arg_mul_I (_ ^ _), norm_pow, H.norm_angle, one_pow,
          ofReal_one, one_mul]
      refine ⟨fun t => θ t + a / (2 * Real.pi), hθ.add continuous_const, fun t => ?_, fun t => ?_⟩
      · simp only [hθ1]
        ring
      · rw [hGJ _ (s t) t₀ ht₀ ((congrArg H.proj (h1 t)).trans (hΨ _).1), h2 t, hθg, ← ha,
          ← exp_add]
        push_cast
        field_simp
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact (Int.not_odd_iff_even.1 hodd).add_odd hodd'

end FurtherProofs.InstantonKnot

end
