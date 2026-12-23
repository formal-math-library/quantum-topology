/-
The frozen segments of a tangency of two families with one shadow.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.EventSegment

/-!
# A tangency of twins

Two families of links with one shadow are frozen by one bump at a tangency of the projection of the
first.  The two frozen families have one shadow; along the lower edge both rest outside one disc,
where the first makes or removes a pair of crossings, the right edge is regular, near the tangency
it keeps still at the end of the motion, and the diagonals are the two motions up to isotopy.

## Main definitions

* `KhovanovStudies.LasagnaBraid.IsTwinTangency`: two frozen families at a tangency.

## Main results

* `KhovanovStudies.LasagnaBraid.exists_twinTangency`: **the two frozen families.**
-/

noncomputable section

open FoamCat Knot Set Metric
open Diagram (PlaneDiagram vertProj IsBumpAt IsTangencyTime)
open FoamCat.DrawingCode (IsDouble)
open FurtherProofs.LasagnaBraid
open scoped Manifold ContDiff RealInnerProductSpace

namespace KhovanovStudies.LasagnaBraid

variable {n : ℕ}

/-- The families `K` and `K'` of two parameters are the families `Q` and `R` between the times `s`
and `t`, frozen at a tangency in the disc about `c` of radius `r`: they have one shadow, the lower
edges rest outside the disc and are generic but for one time, that of `K` changes a pair over the
disc, the right edges are regular and keep at time `t` what lies within `ρ` of the tangency at the
time `e`. -/
structure IsTwinTangency (Q R : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (e s t : ℝ)
    (K K' : ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (c : EuclideanSpace ℝ (Fin 2))
    (ρ r : ℝ) : Prop where
  start : K (0, 0) = Q s
  start' : K' (0, 0) = R s
  finish : K (1, 1) = Q t
  finish' : K' (1, 1) = R t
  radius_le : 4 * ρ ≤ r
  shadow : ∀ w ∈ Icc (0 : ℝ) 1, ∀ v i θ, planeProj (K' (w, v) i θ) = planeProj (K (w, v) i θ)
  generic : ∃ t₀, ∀ w ∈ Icc (0 : ℝ) 1, w ≠ t₀ →
    ∃ D : PlaneDiagram n, D.IsProjectionOf (K (w, 0))
  rest : ∀ w ∈ Icc (0 : ℝ) 1, ∀ i θ, (vertProj (K (w, 0) i θ) ∉ closedBall c r ∨
    vertProj (K (0, 0) i θ) ∉ closedBall c r) → K (w, 0) i θ = K (0, 0) i θ
  rest' : ∀ w ∈ Icc (0 : ℝ) 1, ∀ i θ, (vertProj (K' (w, 0) i θ) ∉ closedBall c r ∨
    vertProj (K' (0, 0) i θ) ∉ closedBall c r) → K' (w, 0) i θ = K' (0, 0) i θ
  regular : ∀ v ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (K (1, v))
  still : ∀ i θ, vertProj (Q e i θ) ∈ closedBall c ρ →
    ∀ v, K (1, v) i θ = Q t i θ ∧ K' (1, v) i θ = R t i θ
  makesPair : MakesPairOver (Q s) (K (1, 0)) c r ∨ MakesPairOver (K (1, 0)) (Q s) c r
  parallel : MakesParallelPair (Q s) (K (1, 0)) c r ∨ MakesParallelPair (K (1, 0)) (Q s) c r

variable {Q R : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Generic times of a family are those of every family with the same shadow. -/
theorem IsTwinTangency.generic' {e s t : ℝ}
    {K K' : ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {c : EuclideanSpace ℝ (Fin 2)}
    {ρ r : ℝ} (h : IsTwinTangency Q R e s t K K' c ρ r) :
    ∃ t₀, ∀ w ∈ Icc (0 : ℝ) 1, w ≠ t₀ → ∃ D : PlaneDiagram n, D.IsProjectionOf (K' (w, 0)) := by
  obtain ⟨t₀, ht₀⟩ := h.generic
  exact ⟨t₀, fun w hw hne =>
    let ⟨_, hD⟩ := ht₀ w hw hne
    exists_isProjectionOf_of_shadow hD fun i θ => h.shadow w hw 0 i θ⟩

/-- **The two frozen families at a tangency of parallel branches.** -/
theorem exists_twinTangency (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R)
    (hsh : ∀ u i θ, planeProj (R u i θ) = planeProj (Q u i θ)) {e : ℝ} {i j : Fin n} {σ τ : ℝ}
    (he : IsTangencyTime (fun u i t => vertProj (Q u i t)) e i j σ τ)
    (hh : Q e j τ 2 < Q e i σ 2)
    (hpar : 0 < ⟪deriv (fun θ => vertProj (Q e i θ)) σ, deriv (fun θ => vertProj (Q e j θ)) τ⟫) :
    ∃ ρ > 0, ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
      (∀ u ∈ Icc s t, u ≠ e → ∃ D : PlaneDiagram n, D.IsProjectionOf (Q u)) →
      ∃ (K K' : ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hK : Link.IsLinkFamily K)
        (hK' : Link.IsLinkFamily K') (r : ℝ)
        (h : IsTwinTangency Q R e s t K K' (vertProj (Q e i σ)) ρ r),
        (Link.Isotopy.alongTo hK h.start h.finish).IsIsotopic
            (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t)) ∧
          (Link.Isotopy.alongTo hK' h.start' h.finish').IsIsotopic
            (Link.Isotopy.alongTo hR (rfl : R s = R s) (rfl : R t = R t)) := by
  have hv : ∀ u l θ, vertProj (R u l θ) = vertProj (Q u l θ) := fun u l θ =>
    (vertProj_eq_iff _ _).2 (hsh u l θ)
  have he' : IsTangencyTime (fun u i t => vertProj (R u i t)) e i j σ τ := by simpa only [hv]
  obtain ⟨ρ₁, hρ₁, hQseg⟩ := exists_eventSegment hQ he hh
  obtain ⟨ρ₂, hρ₂, hRseg⟩ := exists_frozenSegment hR (x := vertProj (Q e i σ))
    (Or.inr (Or.inl ⟨i, j, σ, τ, he', hv e i σ⟩))
  set ρ := min ρ₁ ρ₂ with hρdef
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  obtain ⟨χ, hχ⟩ := Diagram.exists_isBumpAt (vertProj (Q e i σ)) hρ
  obtain ⟨δ₁, hδ₁, hQseg⟩ := hQseg ρ hρ (min_le_left _ _) χ hχ
  obtain ⟨δ₂, hδ₂, hRseg⟩ := hRseg ρ hρ (min_le_right _ _) χ hχ
  refine ⟨ρ / 2, half_pos hρ, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s t hs hse het ht hgen => ?_⟩
  have h₁ := min_le_left δ₁ δ₂
  have h₂ := min_le_right δ₁ δ₂
  have hgenR : ∀ u ∈ Icc s t, u ≠ e → ∃ D : PlaneDiagram n, D.IsProjectionOf (R u) :=
    fun u hu hne =>
      let ⟨_, hD⟩ := hgen u hu hne
      exists_isProjectionOf_of_shadow hD (hsh u)
  obtain ⟨K, hK, k₀, k₁, r, hr, hseg, hpair, -, hparallel, hreg, hval, hiso⟩ :=
    hQseg s t (by linarith) hse het (by linarith) hgen
  obtain ⟨K', hK', k₀', k₁', hval', -, -, hrest', hiso'⟩ :=
    hRseg s t (by linarith) hse het (by linarith) hgenR
  have hshK : ∀ w ∈ Icc (0 : ℝ) 1, ∀ v l θ,
      planeProj (K' (w, v) l θ) = planeProj (K (w, v) l θ) := fun w hw v l θ => by
    rw [hval w hw, hval' w hw]
    simp only [Diagram.freeze, hv]
    exact hsh _ l θ
  refine ⟨K, K', hK, hK', r, ⟨k₀, k₀', k₁, k₁', by linarith, hshK, ?_, fun w hw l θ hout => ?_,
    fun w hw l θ hout => ?_, hreg, fun l θ hin v => ?_, hpair, hparallel hpar⟩, hiso, hiso'⟩
  · obtain ⟨t₀, ht₀⟩ := hseg.generic
    exact ⟨t₀, fun w hw hne => by simpa using ht₀ w hw hne⟩
  · refine hseg.rests (w, 0) ?_ l θ hout
    rw [segment_eq_image']
    exact ⟨w, hw, by simp⟩
  · rw [k₀'] at hout ⊢
    exact hrest' r hr w hw l θ hout
  · have hone : χ (vertProj (Q e l θ)) = 1 := hχ.eq_one _ hin
    exact ⟨by rw [hval 1 (right_mem_Icc.2 zero_le_one), Diagram.freeze_of_eq_one hone]; simp,
      by rw [hval' 1 (right_mem_Icc.2 zero_le_one),
        Diagram.freeze_of_eq_one (by rw [hv]; exact hone)]; simp⟩

end KhovanovStudies.LasagnaBraid

end
