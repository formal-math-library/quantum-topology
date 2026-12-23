/-
The parity of the circle tube about the reversed core of an annular chart.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ChartParity
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ReversedChart
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnFrames

/-!
# Reversed annular charts

If both directions of an annular chart of a surface are reversed, the circle tube about its core has
the same parity: its frames are those of the first chart along the reversed core, turned by half a
turn.

## Main results

* `HandleCalculus.Gompf.tubeParity_annulusTube_reverse`: the parity.
-/

open Set Function Filter Topology Module Canon
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {M : ClosedFour}
  {t : S × EuclideanSpace ℝ (Fin 2) → M.carrier} {P : Circle × ℝ → S}

/-- The frames of a reversed chart along its core are those of the chart, turned by half a turn. -/
theorem homotopic_chartFrame_reverse (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t)
    (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t) {c : Circle}
    {P' : Circle × ℝ → S} (hPP' : ∀ p, P' p = P (c * p.1⁻¹, -p.2))
    (hP : ∀ θ, (θ, 0) ∈ chartSet o P) (hP' : ∀ θ, (θ, 0) ∈ chartSet o P') :
    ((chartFrame ht hto P').comp ((coreCurve hP').prodMk (.const _ 1))).Homotopic
      ((chartFrame ht hto P).comp (((coreCurve hP).comp ⟨fun θ => c * θ⁻¹, by fun_prop⟩).prodMk
        (.const _ (-1)))) := by
  refine homotopic_of_isMixable fun θ => ?_
  obtain ⟨γ, rfl⟩ := Circle.exp_surjective c
  obtain ⟨s, rfl⟩ := Circle.exp_surjective θ
  refine isMixable_chartFrame ht hto (α := fun x => s + x) (β := fun _ => 0)
    (α' := fun x => γ - (s + x)) (β' := fun _ => 0) one_pos one_pos ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa using (hasDerivAt_id (0 : ℝ)).const_add s
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa using ((hasDerivAt_id (0 : ℝ)).const_add s).const_sub γ
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simp [coreCurve]
  · simp [coreCurve, Circle.exp_sub, div_eq_mul_inv]
  · exact .of_forall fun x => by simp [hPP', Circle.exp_sub, div_eq_mul_inv]

/-- **The parity does not change if the chart is reversed.** -/
theorem tubeParity_annulusTube_reverse [ConnectedSpace M.carrier] [ConnectedSpace S]
    (hM : ∀ x : M.carrier, ¬TurnBounds univ x)
    (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t) (hti : Injective t)
    (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t)
    (hn : ∀ γ : C(Circle, M.carrier), (∀ θ, γ θ ∈ range fun p => t (p, 0)) → γ.Nullhomotopic)
    (hP : ∀ θ, (θ, 0) ∈ chartSet o P) (hPi : Injective fun θ => P (θ, 0)) (c : Circle) :
    tubeParity (annulusTube t fun p => P (c * p.1⁻¹, -p.2)) = tubeParity (annulusTube t P) := by
  obtain ⟨w, -, hw⟩ := exists_turnClass_range hM ht hti hn
  have hP' : ∀ θ : Circle, (θ, (0 : ℝ)) ∈ chartSet o fun p => P (c * p.1⁻¹, -p.2) := fun θ => by
    have h : (c * θ⁻¹, -(0 : ℝ)) ∈ chartSet o P := by
      rw [neg_zero]
      exact hP _
    exact mem_chartSet_comp (isPositive_reverse c) h.1 h.2
  have hPi' : Injective fun θ : Circle => P (c * θ⁻¹, -0) := fun θ θ' h => by
    rw [neg_zero] at h
    exact inv_injective (mul_left_cancel (hPi h))
  rw [tubeParity_annulusTube_eq ht hto hti hn hw hP hPi,
    tubeParity_annulusTube_eq ht hto hti hn hw hP' hPi']
  congr 1
  let ρ : C(Circle, Circle) := ⟨fun θ => c * θ⁻¹, by fun_prop⟩
  have hρ : Circle.degree ρ = -1 := by
    obtain ⟨γ, rfl⟩ := Circle.exp_surjective c
    refine Circle.degree_eq_of_lift (F := fun s => γ - s) (t := 0) (by fun_prop) (fun s => ?_) ?_
    · exact (Circle.exp_sub _ _).trans (div_eq_mul_inv _ _)
    · push_cast
      ring
  have h0 : (ContinuousMap.const Circle (-1 : Circle)).Homotopic (.const Circle 1) :=
    ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined _ _)
  have h1 : (((coreCurve hP).comp ρ).prodMk (.const Circle (-1 : Circle))).Homotopic
      (((coreCurve hP).prodMk (.const _ 1)).comp ρ) := ⟨.prodMk (.refl _) h0.some⟩
  have h2 := (homotopic_chartFrame_reverse ht hto (fun _ => rfl) hP hP').trans
    (.comp (.refl (chartFrame ht hto P)) h1)
  rw [closedCurveClass_eq_of_homotopic h2, ← ContinuousMap.comp_assoc, apply_comp_circle, hρ,
    Int.cast_neg, Int.cast_one, ZMod.neg_eq_self_mod_two, one_mul]

end HandleCalculus.Gompf
