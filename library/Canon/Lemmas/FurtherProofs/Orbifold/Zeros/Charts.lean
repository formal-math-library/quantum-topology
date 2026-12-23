/-
The zeros of sections over linear charts of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LinearFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Equivariant

/-!
# The zeros of sections over linear charts

The points of a linear chart which all moves keep form a linear space.  The zeros of a section of a
quaternionic bundle on this space can be moved, if the moves keep a space of values of at least the
same dimension.

## Main result

* `FurtherProofs.Orbifold.IsLinearFrame.exists_ne_zero`
-/

open scoped Manifold ContDiff Topology Quaternion
open Filter Metric Module Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {k : T.cover.Index}
  {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k} {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)}
  {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
  {F : QuaternionBundle T} {G : EuclideanSpace ℝ (Fin n) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {C : Move I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The zeros of a section at the points which all moves keep** are moved to a point `b` among
them.  The section is changed on a compact set, and no such zeros appear in the closed set `A`. -/
theorem IsLinearFrame.exists_ne_zero (hF : IsLinearFrame F p R s L G C)
    (h : IsLinearChart T k p r R θ s L)
    (hLC : finrank ℝ (⨅ m : s, LinearMap.eqLocus (L m).toLinearIsometry.toLinearMap .id :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤
      finrank ℝ (⨅ m : s, LinearMap.eqLocus (C m).toLinearIsometry.toLinearMap .id :
        Submodule ℝ ℍ[ℝ]))
    {b : EuclideanSpace ℝ (Fin n)} (hb : b ∈ ball 0 (R / 4)) (hbL : ∀ m ∈ s, L m b = b) {N : Set X}
    (hN : N ∈ 𝓝 (proj (p b : Cover I X))) {f : X → ℍ[ℝ]}
    (hf : ∀ a ∈ ball 0 R, F.IsSmoothAt f (proj (p a : Cover I X))) {A : Set X} (hA : IsClosed A)
    (hfA : ∀ a ∈ ball 0 R, (∀ m ∈ s, L m a = a) → proj (p a : Cover I X) ∈ A →
      f (proj (p a : Cover I X)) ≠ 0) :
    ∃ (f' : X → ℍ[ℝ]) (D : Set X), IsCompact D ∧
      D ⊆ (fun a => proj (p a : Cover I X)) '' ball 0 R ∧ EqOn f' f Dᶜ ∧
      (∀ a ∈ ball 0 R, F.IsSmoothAt f' (proj (p a : Cover I X))) ∧
      ∀ a ∈ ball 0 R, (∀ m ∈ s, L m a = a) → proj (p a : Cover I X) ∈ A ∨ a ∈ ball 0 (R / 4) →
        proj (p a : Cover I X) ∉ N → f' (proj (p a : Cover I X)) ≠ 0 := by
  let P (a : EuclideanSpace ℝ (Fin n)) : X := proj (p a : Cover I X)
  have hP {a} (ha : a ∈ ball 0 R) : ContinuousAt P a :=
    continuous_proj.continuousAt.comp (h.contMDiffAt_val ha).continuousAt
  have hLb {a} (ha : a ∈ ball 0 R) (m) : L m a ∈ ball 0 R := by simpa using ha
  have hPL {a} (ha : a ∈ ball 0 R) {m} (hm : m ∈ s) : P (L m a) = P a := by
    show proj (p (L m a) : Cover I X) = _
    rw [h.apply_isometry hm ha, proj_move _ (h.isUniformized.subset_source hm ⟨a, ha, rfl⟩)]
  have hbR : b ∈ ball 0 R := ball_subset_ball (by linarith [h.pos]) hb
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 ((hP hbR) hN)
  have hA' {a} (ha : a ∈ closure {a ∈ ball 0 R | P a ∈ A}) (haR : a ∈ ball 0 R) : P a ∈ A :=
    hA.closure_subset_iff.2 (image_subset_iff.2 fun a ha => ha.2)
      ((hP haR).continuousWithinAt.mem_closure_image ha)
  obtain ⟨f', ρ, hρ, hf', hfL, hff, h0⟩ := exists_equivariant_ne_zero
    (A := fun m : s => (L m).toLinearIsometry)
    (B := fun m : s => ((C m).toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) hLC (R := R)
    (r := fun a => G a (f (P a)))
    (fun a ha => ((hF.isSmoothAt_iff ha).1 (hf a ha)).contDiffWithinAt)
    (fun m a ha => (congrArg (fun x => G (L m a) (f x)) (hPL ha m.2)).trans
      (hF.apply_section ha h (hf a ha).isDiffAt m.2))
    isClosed_closure (fun a ha haL => (map_ne_zero_iff _ (G a).injective).2
      (hfA a ha.2 (fun m hm => haL ⟨m, hm⟩) (hA' ha.1 ha.2)))
    (fun m => hbL m m.2) (mem_ball_zero_iff.1 hb) hε
  obtain ⟨f'', h1, h2⟩ := hF.exists_section f' f
  replace h1 {a} (ha : a ∈ ball 0 R) : G a (f'' (P a)) = f' a :=
    h1 a ha fun m hm => hfL ⟨m, hm⟩ a ha
  have hρR : closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ ball 0 R := closedBall_subset_ball hρ
  refine ⟨f'', P '' closedBall 0 ρ, (isCompact_closedBall 0 ρ).image_of_continuousOn fun a ha =>
    (hP (hρR ha)).continuousWithinAt, image_mono hρR, fun x hx => ?_, fun a ha => ?_,
    fun a ha haL haA haN => ?_⟩
  · by_cases hxR : x ∈ P '' ball 0 R
    · obtain ⟨a, ha, rfl⟩ := hxR
      refine (G a).injective ((h1 ha).trans (hff a (not_lt.1 fun h3 => hx ⟨a, ?_, rfl⟩)))
      exact mem_closedBall_zero_iff.2 h3.le
    · exact h2 x hxR
  · refine (hF.isSmoothAt_iff ha).2
      ((hf'.contDiffAt (isOpen_ball.mem_nhds ha)).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ball.mem_nhds ha] with a ha using h1 ha
  · refine (map_ne_zero_iff _ (G a).injective).1 ((h1 ha).trans_ne (h0 a ha (haA.imp (fun h3 =>
      subset_closure ⟨ha, h3⟩) fun h3 => (mem_ball_zero_iff.1 h3).le) (fun m => haL m m.2)
        (not_lt.1 fun h3 => haN (hεN ?_))))
    rwa [mem_ball, dist_eq_norm]

end FurtherProofs.Orbifold
