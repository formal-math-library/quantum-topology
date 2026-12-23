import Canon.Lemmas.FurtherTheorems.SurgeryNumber.Conjugate
import Canon.Lemmas.FurtherTheorems.SurgeryNumber.ZeroSurgery
import Canon.FurtherTheorems.SurgeryNumber

/-!
# The structure with a given number

The spinᶜ structure with the number `b` has the Chern class `2 b C`, for the new core `C`, and its
conjugate has the number `-b`.  On `S¹ × S²` every structure has at most one number, and different
structures have different ones.

## Main results

* `FurtherTheorems.SurgeryNumber.IsSurgeryNumber.exists_isEulerChernClass`
* `FurtherTheorems.SurgeryNumber.IsSurgeryNumber.conj`
* `FurtherTheorems.SurgeryNumber.exists_number_greatCircle_zero`
-/

open AlgebraicTopology FurtherTheory FurtherTheory.ChargeChern Knot.Tube
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheorems.SurgeryNumber

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r : ℕ}
  {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}



/-- **The Chern class of the structure with the number `b`** is `2 b` times the new core, of which
the meridian of the knot is `r` times. -/
theorem IsSurgeryNumber.exists_isEulerChernClass [TopologicalSpace.MetrizableSpace M] {p : ℤ}
    {σ : SmoothEulerStructure (𝓡 3) M} {b : ℚ} (h : IsSurgeryNumber K p r o ψ σ b)
    {T : Knot.Tube K} (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {μ : C(stdSimplex ℝ (Fin 2), M)}
    (hμ : ∀ x, μ x = ψ (T 0 (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1)))) {N : ℤ}
    (hN : (N : ℚ) = 2 * b) :
    ∃ c, (r : ℤ) • c =
        cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 μ) ∧
      IsEulerChernClass o σ (N • c) := by
  obtain ⟨U, m, C, V, ε, a, a', u, u₀, u₁, G, hG, hm, hψ, ⟨x, y, hd, hV⟩, hu, hu₀,
    ⟨k, l, W, s, w, -, hk, hs, hw, hl, hW⟩, hgl, rfl, n, rfl⟩ := h
  obtain ⟨c, hc, h⟩ := exists_isEulerChernClass_fillingTube hψ hd hV hu hu₀ hs hw hl hW hgl hG hT hμ
  refine ⟨c, hc, Eq.subst (motive := fun h => IsEulerChernClass o _ h) ?_ h⟩
  have hN' : N = (2 * a + ε) * r + k + 2 * n * p := by
    have h3 : (N : ℚ) = (((2 * a + ε) * r + k + 2 * n * p : ℤ) : ℚ) := by
      rw [hN]
      push_cast
      rw [hk]
      ring
    exact_mod_cast h3
  have h4 := zsmul_eq_zero_of_isSurgeryMap hψ c
  rw [hm, sub_add_cancel] at h4
  have key : ∀ {A : Type} [AddCommGroup A] (c : A), p • c = 0 →
      ((2 * a + ε) * r + k) • c = N • c := fun c hc => by
    have h5 : N • c = ((2 * a + ε) * r + k) • c + (2 * n) • p • c := by
      rw [hN']
      module
    rw [h5, hc, smul_zero, add_zero]
  exact key c h4

/-- **Conjugation is negation of the numbers.** -/
theorem IsSurgeryNumber.conj [TopologicalSpace.MetrizableSpace M] {p : ℤ}
    {σ : SmoothEulerStructure (𝓡 3) M} {b : ℚ} (h : IsSurgeryNumber K p r o ψ σ b) :
    IsSurgeryNumber K p r o ψ σ.conj (-b) := by
  obtain ⟨U, m, C, V, ε, a, a', u, u₀, u₁, G, hG, hm, hψ, ⟨x, y, hd, hV⟩, hu, hu₀,
    ⟨k, l, W, s, w, hk, hk', hs, hw, hl, hW⟩, hgl, rfl, n, rfl⟩ := h
  obtain ⟨v, v₀, v₁, H, hH, W', hv, hv₀, hW', hglH, hconj⟩ :=
    exists_conj_fillingTube hψ hd hV hu hu₀ hW hgl hG
  refine ⟨U, m, C, V, -ε, -a, -a', v, v₀, v₁, H, hH, hm, hψ, ⟨x, y, hd, hV⟩, ?_, hv₀,
    ⟨-k, l.reverse, W', fun t => s (-t), fun t => w (-t), hk.neg, ?_, by fun_prop, by fun_prop,
      fun t => ⟨(hl (-t)).1, ?_⟩, hW'⟩, hglH, hconj, -n, ?_⟩
  · rw [IsExteriorField]
    convert hv using 2
    push_cast
    ring
  · push_cast
    linear_combination -hk'
  · have h := (hl (-t - 2 * Real.pi)).2
    rw [sub_add_cancel] at h
    show s (-(t + 2 * Real.pi)) = s (-t) + ((-k : ℤ) : ℝ) * (2 * Real.pi)
    rw [neg_add, ← sub_eq_add_neg, h]
    push_cast
    ring
  · push_cast
    ring

/-- **The numbers of the structures of `S¹ × S²`.** -/
theorem exists_number_greatCircle_zero [TopologicalSpace.MetrizableSpace M]
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) 0 1 o ψ) :
    ∃ D : SmoothEulerStructure (𝓡 3) M → ℤ, Function.Injective D ∧ (∀ σ, D σ.conj = -D σ) ∧
      ∀ σ b, IsSurgeryNumber Knot.SphereTube.greatCircle 0 1 o ψ σ b → b = D σ := by
  obtain ⟨D, hinj, hconj, hD⟩ := exists_degree_greatCircle_zero hψ
  refine ⟨D, hinj, hconj, ?_⟩
  rintro σ b ⟨U, m, C, V, ε, a, a', u, u₀, u₁, G, hG, -, hU, ⟨x, y, hd, hV⟩, hu, hu₀,
    ⟨k, l, W, s, w, -, hk, hs, hw, hl, hW⟩, hgl, rfl, n, rfl⟩
  
  
  have h : (2 * a + ε + k : ℤ) = 2 * D (SmoothEulerStructure.mk G hG) := by
    first
    | exact hD 1 U m x y _ k C l V W s w u u₀ u₁ G hG (by simpa using hU) (by simpa using hd)
        (by simpa using hV) hu hu₀ hs hw hl hW hgl
    | exact hD U m x y _ k C l V W s w u u₀ u₁ G hG (by simpa using hU) (by simpa using hd)
        (by simpa using hV) hu hu₀ hs hw hl hW hgl
  have h1 : ((2 * a + ε + k : ℤ) : ℚ) = ((2 * D (SmoothEulerStructure.mk G hG) : ℤ) : ℚ) :=
    congrArg _ h
  push_cast at h1 hk ⊢
  linarith

end FurtherTheorems.SurgeryNumber
