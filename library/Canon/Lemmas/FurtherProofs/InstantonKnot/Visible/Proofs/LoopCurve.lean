/-
The parity of maps to the circle on a loop is that on an embedded closed curve.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopLocal
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CharacterLoop
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.PushOff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.ArcKnot
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.SingleCrossing
import Canon.Lemmas.Skein.Homotopy.Dense

/-!
# Embedded closed curves next to a loop

A loop in a three-manifold is homotopic to an embedded smooth one.  So the maps to the circle that
are odd on the loop are odd on one closed curve.

## Main results

* `FurtherProofs.InstantonKnot.exists_isCircles_of_isCoreSystem`: embedded curves are circles.
* `FurtherProofs.InstantonKnot.exists_isCircles_homotopic`: a smooth circle homotopic to a loop.
* `FurtherProofs.InstantonKnot.exists_subset_forall_isOdd`: next to the loop.
* `FurtherProofs.InstantonKnot.exists_forall_isOdd`
-/

noncomputable section

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

/-- A closed curve is a loop on the circle. -/
theorem exists_circle_of_isClosedCurve {X : Type*} [TopologicalSpace X] {c : ℝ → X}
    (hc : IsClosedCurve univ c) :
    ∃ γ : C(Circle, X), ∀ t, γ (Circle.exp (2 * Real.pi * t)) = c t := by
  have hp : Periodic (fun t => c (t / (2 * Real.pi))) (2 * Real.pi) := fun t => by
    beta_reduce
    rw [add_div, div_self Real.two_pi_pos.ne', hc.periodic]
  refine ⟨⟨Manifold.circleDescent fun t => c (t / (2 * Real.pi)),
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2
      ((hc.continuous.comp (continuous_id.div_const _)).congr fun t =>
        (Manifold.circleDescent_exp hp t).symm)⟩, fun t => ?_⟩
  refine (Manifold.circleDescent_exp hp _).trans ?_
  rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {c : ℝ → N}

/-- A loop that is a smooth embedded curve of period one is a smooth circle. -/
theorem exists_isCircles_of_isCoreSystem {κ : C(Circle, N)} (hκ : Skein.Fibred.IsCoreSystem (𝓡 3)
      fun (_ : Fin 1) t => κ (Circle.exp (2 * Real.pi * t))) :
    ∃ e : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯, IsCircles (range e) (fun _ : Fin 1 => e) ∧
      (e : C(Circle, N)) = κ := by
  obtain ⟨K, hK⟩ := exists_link_of_isCoreSystem hκ
  let e : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯ :=
    ⟨_, Manifold.contMDiff_circleDescent (K.contMDiff 0) (K.periodic 0)⟩
  refine ⟨e, ⟨fun _ => (e.contMDiff.continuous.isClosedEmbedding fun z z' h =>
    congrArg Prod.snd (injective_circleDescent K (a₁ := (0, z)) (a₂ := (0, z')) h)).isEmbedding,
    fun i j h => absurd (Subsingleton.elim i j) h, (iUnion_const _).symm, fun _ t h => ?_⟩,
    ContinuousMap.ext fun z => ?_⟩
  · rw [show (fun s : ℝ => e (Circle.exp s)) = K 0 from
      funext (Manifold.circleDescent_exp (K.periodic 0))] at h
    exact K.mfderiv_ne_zero 0 t (ContinuousLinearMap.ext_ring h)
  · change Manifold.circleDescent (K 0) z = κ z
    rw [Manifold.circleDescent, hK, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

/-- **A smooth circle homotopic to a loop**, in a given open set around the loop and off given
smooth circles. -/
theorem exists_isCircles_homotopic (γ : C(Circle, N)) {O : Set N} (hO : IsOpen O)
    (hγO : range γ ⊆ O) {n : ℕ} (b : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) :
    ∃ e : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯, IsCircles (range e) (fun _ : Fin 1 => e) ∧ range e ⊆ O ∧
      (∀ k, Disjoint (range e) (range (b k))) ∧ (e : C(Circle, N)).Homotopic γ := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨U, hU, hγU, h1⟩ := exists_isOpen_forall_homotopic
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) N) γ
  obtain ⟨k, κ, hk, hκk, ⟨hκ, hκO⟩, hkb⟩ := Skein.Homotopy.exists_knot_mem_forall_ne (I := 𝓡 3)
    (by simp) γ (fun _ => BoundarylessManifold.isInteriorPoint)
    (hU.inter (ContinuousMap.isOpen_setOfPred_range_subset hO)) ⟨hγU, hγO⟩
    (fun j t => b j (Circle.exp t)) fun j => (b j).contMDiff.comp contMDiff_circleExp
  obtain ⟨e, he, rfl⟩ := exists_isCircles_of_isCoreSystem (κ := κ) (by simpa only [hκk] using hk)
  refine ⟨e, he, hκO, fun j => ?_, h1 _ hκ⟩
  rw [disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨z', h⟩
  refine hkb j (Complex.arg z') (Complex.arg z / (2 * Real.pi)) ?_
  rw [← hκk, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg, Circle.exp_arg]
  exact h.symm

/-- **A smooth circle in the class of a loop**, in a given open set around the loop. -/
theorem exists_subset_forall_isOdd (hc : IsClosedCurve univ c) {O : Set N} (hO : IsOpen O)
    (hcO : ∀ t, c t ∈ O) : ∃ w ⊆ O,
      (∃ e : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯, IsCircles w fun _ : Fin 1 => e) ∧
      ∀ {η : N → ℂ} {m : ℤ}, IsCircleMap η → HasDegree η c m → Odd m → IsOdd w η := by
  obtain ⟨γ, hγ⟩ := exists_circle_of_isClosedCurve hc
  obtain ⟨e, he, heO, -, ⟨F⟩⟩ := exists_isCircles_homotopic γ hO (range_subset_iff.2 fun z => by
    rw [← Circle.exp_arg z, ← mul_div_cancel₀ (Complex.arg z) Real.two_pi_pos.ne', hγ]
    exact hcO _) Fin.elim0
  refine ⟨range e, heO, ⟨e, he⟩, fun {η m} hη hm ho => ?_⟩
  obtain ⟨ρ, hρ, h⟩ := exists_isOdd_iff hη
  refine (h he).2 ⟨1, fun _ => e, he.isEmbedding, he.pairwise_disjoint, he.eq_iUnion, ?_⟩
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, ← ho.neg_one_zpow,
    ρ.toFun_circleLoop_eq_of_homotopic F]
  exact hρ (by simpa only [hγ] using hm)

/-- **A closed curve in the class of a loop.** -/
theorem exists_forall_isOdd (hc : IsClosedCurve univ c) : ∃ w, ∀ {η : N → ℂ} {m : ℤ},
    IsCircleMap η → HasDegree η c m → Odd m → IsOdd w η := by
  obtain ⟨w, -, -, h⟩ := exists_subset_forall_isOdd hc isOpen_univ fun _ => trivial
  exact ⟨w, h⟩

end FurtherProofs.InstantonKnot

end
