/-
The parity of the example of three changes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Lowest
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Graph
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.OddInside
import Canon.Lemmas.FurtherProofs.SkeinTriangle.StepStrata
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSteps

/-!
# The example as a bordism

The bundle of three changes in the quotient of the flat three-torus has cylindrical ends.  There is
a path of metrics with one solution of low energy for each flat connection, so the bordism has the
parity one.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleStep.exists_isPart_hasParity`
-/

open scoped Manifold ContDiff Quaternion
open Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace Bordism SliceType

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {κ : Type}
  {U : κ → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : κ → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations} {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
  {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
  {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}

/-- Slices before and after the changes are walls. -/
private theorem IsTripleStep.exists_wall (hG : IsTripleStep Q B S τ G j)
    (c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))) {a : ℝ}
    (ha : a + 10 ≤ τ 2 ∨ τ 0 + 1 ≤ a - 10) :
    ∃ K : Wall (G.remodel c₀) torusFloer.datum (5 - 4),
      (∀ p : ℝ × CircleSphere, K.map p = (a + p.1, p.2)) ∧
      (∀ x : ℝ × CircleSphere, K.place x = x.1 - a) ∧
      ∀ x : ℝ × CircleSphere, x ∈ K.core → |x.1 - a| ≤ 3 / 2 * 5 := by
  have h1 (p : ℝ × CircleSphere) (hp : |p.1 - a| < 2 * 5) : p ∈ j.source := by
    rw [hG.source_eq]
    rw [abs_lt] at hp
    rintro ⟨h2, h3⟩
    rcases ha with ha | ha <;> linarith
  have h2 := hG.isIdentification.trans (G.isIdentification_remodel c₀)
  have h3 (p : ℝ × CircleSphere) (hp : |p.1 - a| < 2 * 5) :
      p ∈ (j.trans (.refl (ConeManifold D))).target :=
    ⟨trivial, (congrArg (· ∈ j.target) (hG.apply_eq p)).mp (j.map_source (h1 p hp))⟩
  obtain ⟨K, h4, h5, h6⟩ := Orbifold.exists_wall (N := torusFloer.datum) (h := fun _ => a) h2
    contMDiff_const (τ := fun x : ℝ × CircleSphere => x.1 - a) (by fun_prop)
    (fun p _ => congrArg (fun x : ℝ × CircleSphere => x.1 - a) (hG.apply_eq p)) (d := 5)
    (by norm_num) (fun p hp => ⟨h1 p hp, trivial⟩) h3
  exact ⟨K, fun p => (h6 p).trans (hG.apply_eq _), congrFun h4, h5⟩

/-- **The example as a bordism.**  Its parity is odd. -/
theorem IsTripleStep.exists_isPart_hasParity (hG : IsTripleStep Q B S τ G j)
    (hQ : IsAngular h U f Q) (hB : IsTorusBall B)
    (hBQ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
    (hS : S.IsOriented torusOrientation) (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0)
    (c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))) :
    ∃ b₀, ∀ b ≥ b₀, ∃ (Y : Bordism (fun _ : Unit => torusFloer) fun _ : Unit => torusFloer)
      (e : OpenPartialHomeomorph Y.Space (ConeManifold D)) (V : Y.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      Y.IsPart G univ (fun _ p => (p.1 - b, p.2)) (fun _ p => (p.1 + b, p.2))
        (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) e V ∧
      (∀ p, p.1 < 0 → e (Y.incoming () p) = (p.1 - b, p.2)) ∧
      (∀ p, 0 < p.1 → e (Y.outgoing () p) = (p.1 + b, p.2)) ∧ Y.HasParity 1 := by
  borelize (Remodel c₀ (ConeManifold D))
  have h1 := hG.exists_wall c₀ (a := τ 2 - 10) (.inl (by linarith))
  have h2 := hG.exists_wall c₀ (a := τ 0 + 11) (.inr (by linarith))
  obtain ⟨K, hK, hKp, hKc⟩ := h1
  obtain ⟨K', hK', hKp', hKc'⟩ := h2
  have hKK : K.AreApart K' 1 1 := by
    refine ⟨disjoint_left.2 fun x hx hx' => ?_, fun {x} hx => ?_, fun {x} hx => ?_,
      fun {x} hx => ?_, fun {x} hx => ?_⟩
    · linarith [(abs_le.1 (hKc x hx)).2, (abs_le.1 (hKc' x hx')).1]
    · linarith [hKp x, hKp' x]
    · linarith [hKp x, hKp' x]
    · linarith [(abs_le.1 (hKc x hx)).2, hKp' x]
    · linarith [(abs_le.1 (hKc' x hx)).1, hKp x]
  have hK1 (p : ℝ × CircleSphere) : K.map p = (τ 2 - 10 + 1 * p.1, p.2) := by rw [hK, one_mul]
  have hK1' (p : ℝ × CircleSphere) : K'.map p = (τ 0 + 11 + 1 * p.1, p.2) := by rw [hK', one_mul]
  have hKp1 (x : ℝ × CircleSphere) : K.place x = (x.1 - (τ 2 - 10)) / 1 := by rw [hKp, div_one]
  have hKp1' (x : ℝ × CircleSphere) : K'.place x = (x.1 - (τ 0 + 11)) / 1 := by rw [hKp', div_one]
  obtain ⟨X⟩ := hG.nonempty_passage hB h₁ h₀ (K := K) (K' := K') (by norm_num) (s := 1) one_pos
    hKp1 hKp1' hKK
  refine ⟨max (|τ 2 - 10| + 6) (|τ 0 + 11| + 6), fun b hb => ?_⟩
  have h1 := (le_max_left _ _).trans hb
  have h2 := (le_max_right _ _).trans hb
  have hF := MetricBundle.AgreesAlong.refl (G.remodel c₀).toMetricBundle
  have h3 := hG.exists_isEquivalence hF.isPositive (fun _ _ _ => rfl) hF.isCovered (by norm_num)
    one_pos (by linarith) (by linarith) hK1 hKp1 hK1' hKp1' (fun _ _ => rfl) X (b := b - 1)
    (by linarith) (by linarith)
  have h4 := hG.exists_isLowestPath hQ hB hBQ hS h₁ h₀ hF.isPositive (fun _ _ _ => rfl) hF.isCovered
    (by norm_num) one_pos (by linarith) (by linarith) hK1 hKp1 hK1' hKp1' (fun _ _ => rfl) X
  obtain ⟨e, V, C, he, hC, -, hel, her, -⟩ := h3
  obtain ⟨_, -, -, -, h4⟩ := h4
  obtain ⟨b', h4⟩ := h4 (C := fun _ => ∅) (Z := fun _ => ∅) (fun _ => isCompact_empty)
    (fun _ => isCompact_empty) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
    fun _ h => h.elim
  obtain ⟨_, -, s, P, hP⟩ := h4 0
  obtain ⟨W, hW, hWt, hWl, -, hWP⟩ := X.ends.exists_later zero_le_one
  have hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) :=
    ConeManifold.isLocallyDouble (D := D)
  have hWs : X.ends.IsShift W := ⟨fun _ => 1, 0, fun k p _ => hW k p.1 p.2⟩
  let Y : Bordism (fun _ : Unit => torusFloer) fun _ : Unit => torusFloer :=
    W.toBordism (hM.hasIndexStep.openPart X.part) (hWs.exists_time_pos X.exists_time_pos)
  have hin (p : ℝ × CircleSphere) (hp : p.1 < 0) : e (Y.incoming () p) = (p.1 - b, p.2) := by
    refine (congrArg e (hW (.inl ()) p.1 p.2)).trans ((hel _ _ ?_).trans ?_)
    · simp only [endSign, Sum.elim_inl]
      linarith
    · simp only [endSign, Sum.elim_inl]
      exact Prod.ext (by ring) rfl
  have hout (p : ℝ × CircleSphere) (hp : 0 < p.1) : e (Y.outgoing () p) = (p.1 + b, p.2) := by
    refine (congrArg e (hW (.inr ()) p.1 p.2)).trans ((her _ _ ?_).trans ?_)
    · simp only [endSign, Sum.elim_inr]
      linarith
    · simp only [endSign, Sum.elim_inr]
      exact Prod.ext (by ring) rfl
  have hV {x : X.part} (hx : 0 < W.time x) : V x = .refl ℝ ℍ[ℝ] := he.lift_eq fun h => by
    have h1 := hC x h
    rw [hWt] at hx
    linarith
  have hinV (p : ℝ × CircleSphere) (hp : p.1 < -1) : V (Y.incoming () p) = .refl ℝ ℍ[ℝ] := by
    have h5 : 0 < endSign Unit Unit (.inl ()) * p.1 := by
      simp only [endSign, Sum.elim_inl]
      linarith
    exact hV (h5.trans_eq (W.time_map (.inl ()) h5).symm)
  have houtV (p : ℝ × CircleSphere) (hp : 1 < p.1) : V (Y.outgoing () p) = .refl ℝ ℍ[ℝ] := by
    have h5 : 0 < endSign Unit Unit (.inr ()) * p.1 := by
      simp only [endSign, Sum.elim_inr]
      linarith
    exact hV (h5.trans_eq (W.time_map (.inr ()) h5).symm)
  refine ⟨Y, e, V, ⟨he.source_eq, he.target_eq, he.isPositive, he.map_mul, he.isCovered,
    fun _ p hp => hin p (by linarith), fun _ p hp => hout p (by linarith),
    fun _ p _ hp => hinV _ hp, fun _ p _ hp => houtV _ hp⟩, hin, hout, ?_⟩
  obtain ⟨c, hc⟩ := Y.exists_hasParity
  have h5 := (hP.hasLowest.of_withLimits_eq hWl).parity_eq
    (QuaternionBundle.Ends.hasParity_of_toBordism hc (hWP P hP.isIn.toIsCylindrical))
    ⟨Classical.arbitrary _, rfl⟩
  replace h5 : c + (torusFloer.degree (Classical.arbitrary _) +
      torusFloer.degree (s (Classical.arbitrary _))) = 1 := by
    simpa [limits] using h5
  rw [degree_torusFloer (s _), CharTwo.add_self_eq_zero, add_zero] at h5
  exact h5 ▸ hc

end FurtherProofs.SkeinTriangle
