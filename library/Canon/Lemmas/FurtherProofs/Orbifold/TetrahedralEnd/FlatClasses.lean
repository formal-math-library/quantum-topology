/-
Flat connections over quotients by three signs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CoverConjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Static
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.FlatSections

/-!
# Flat connections over quotients by three signs

On the bundle over the quotient of a simply connected manifold by three signs all connections are
irreducible, and automorphisms of the bundle carry the flat connections to each other.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEightfold.eq_zero`: there are no parallel sections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEightfold.isGaugeEquivalent`: equivalent connections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEightfold.exists_carry_eq`: the automorphisms.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsEightfold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {m : ℤˣ × ℤˣ × ℤˣ → Move I X} {t : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {v w : Cover I X}
  {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (h : F.IsEightfold m t v w)
include h

/-- **Smooth sections are real at the vertex.** -/
theorem exists_eq_coe {f : X → ℍ[ℝ]} (hf : F.IsSmooth f) : ∃ r : ℝ, f (proj v) = r := by
  have h1 := h.continuous hf
  have h2 (a b : ℤˣ) : signTurn a b (t v (f (proj v))) = t v (f (proj v)) := by
    have h3 := congrFun (Continuous.ext_on dense_regular (h1.comp (h.continuous_move (1, a, b)))
      ((signTurn a b).continuous.comp h1) fun y hy => ?_) v
    · simp only [Function.comp_apply, h.move_left] at h3
      exact h3.symm
    · simp only [Function.comp_apply, h.turn_move (1, a, b) _ hy,
        proj_move _ (h.subset_source _ (mem_univ y))]
  refine ⟨(t v (f (proj v))).re, (t v).injective ((eq_coe_re_of_signTurn h2).trans ?_)⟩
  rw [← mul_one (Quaternion.coe _), Quaternion.coe_mul_eq_smul, map_smul, h.map_one]

omit [I.Boundaryless] in
/-- At the regular points parallel sections are unique up to the sign. -/
private theorem apply_move {σ : Cover I X → ℍ[ℝ]} {ε : ℝ} {g : ℤˣ × ℤˣ × ℤˣ} {y : Cover I X}
    (hσ : t (move (m g) y) (σ (move (m g) y)) = ε • signTurn g.2.1 g.2.2 (t y (σ y)))
    (hy : y ∈ regular) : σ (move (m g) y) = ε • σ y := by
  refine (t (move (m g) y)).injective (hσ.trans ?_)
  rw [map_smul, h.turn_move g _ hy]

/-- **All connections are irreducible.** -/
theorem eq_zero (hA : F.IsConnection A) {f : X → ℍ[ℝ]} (hf : F.IsSmooth f) (h0 : ∀ x, (f x).re = 0)
    (hfA : F.covForm A f = 0) : f = 0 := by
  have := h.simplyConnectedSpace
  obtain ⟨r, hr⟩ := h.exists_eq_coe hf
  have h1 : f (proj v) = 0 := by
    have h1 := h0 (proj v)
    rw [hr, Quaternion.re_coe] at h1
    rw [hr, h1, Quaternion.coe_zero]
  have h2 : F.defect A A f = 0 := by
    rw [← hfA]
    funext x
    ext i : 1
    rw [defect_apply, covForm_apply, Ring.lie_def, add_sub_assoc]
  have h3 : (F.between hA hA).IsSmooth f := hf
  refine (isOpenQuotientMap_proj I X).surjective.injective_comp_right (funext fun y => ?_)
  refine norm_eq_zero.1 ((InstantonKnot.MetricBundle.norm_eq_of_deriv_eq_zero
    (F := (F.between hA hA).cover) isOpen_univ isPreconnected_univ
      (fun z _ => InstantonKnot.MetricBundle.IsSmooth.isDiffAt h3 z) (fun z _ i => ?_) (mem_univ y)
        (mem_univ v)).trans ?_)
  · have h4 : (F.between hA hA).cover.gradient (f ∘ proj) z = 0 := by
      rw [← h3.gradient_comp_proj, gradient_between, h2]
      rfl
    exact congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) h4
  · exact (congrArg norm h1).trans norm_zero

/-- **Connections are gauge equivalent** if there is a parallel section which the signs keep. -/
theorem isGaugeEquivalent (hA : F.IsConnection A) (hB : F.IsConnection B)
    {σ : (F.between hA hB).parallelSections} (h1 : ∀ y, ‖σ.1 y‖ = 1)
    (hσ : ∀ g y, t (move (m g) y) (σ.1 (move (m g) y)) = signTurn g.2.1 g.2.2 (t y (σ.1 y))) :
    F.IsGaugeEquivalent A B := by
  obtain ⟨f, hf, hfσ⟩ := MetricBundle.exists_isSmooth_of_dense (F := F.between hA hB) dense_regular
    (MetricBundle.isSmooth_parallel σ) fun y hy z hyz => by
      obtain ⟨g, rfl⟩ := h.exists_move hyz
      exact ((h.apply_move ((hσ g y).trans (one_smul ℝ _).symm) hy).trans (one_smul _ _)).symm
  have hp := (isOpenQuotientMap_proj I X).surjective
  have h2 (x : X) : ‖f x‖ = 1 := by
    obtain ⟨y, rfl⟩ := hp x
    exact (congrArg norm (congrFun hfσ y)).trans (h1 y)
  have h3 : F.defect A B f = 0 := by
    rw [← gradient_between hA hB]
    refine hp.injective_comp_right ?_
    beta_reduce
    rw [hf.gradient_comp_proj, hfσ]
    exact funext fun y => (σ.2 y).2
  refine ⟨f, ⟨hf, h2⟩, funext fun x => PiLp.ext fun i => sub_eq_zero.1 ?_⟩
  rw [gaugeTransform_sub_apply (norm_ne_zero_iff.1 (by simp [h2])), h3]
  exact mul_zero _

variable (hA : F.IsConnection A) (hA0 : ∀ i j x, F.curvature A i j x = 0) (hB : F.IsConnection B)
  (hB0 : ∀ i j x, F.curvature B i j x = 0)
include hA hA0 hB hB0

/-- **Flat connections are carried to each other** by automorphisms. -/
theorem exists_carry_eq [CompactSpace X] [T2Space X] : ∃ U ∈ F.automorphisms, ∃ b,
    ∃ hU : F.IsTurn F U b, hU.carry A = B := by
  obtain ⟨σ, -, hσ1, ε, hε, hσ⟩ := h.exists_parallel (K := F.between hA hB) (fun _ h => h)
    (fun i j x => ContinuousLinearMap.ext fun p => by simp [curvatureMap_between, hA0, hB0])
  obtain ⟨U, hU, hUσ⟩ := exists_mem_automorphisms_of_cover (F := F) hσ1
    (MetricBundle.isSmooth_parallel σ) fun y hy => by
      obtain ⟨g, hg⟩ := h.exists_move (y := y) (z := lift (proj y)) (proj_lift _).symm
      have h1 := h.apply_move (hσ g y) hy
      rw [hg] at h1
      split_ifs at h1
      · exact .inl (h1.trans (one_smul _ _))
      · obtain rfl | rfl := hε
        · exact .inl (h1.trans (one_smul _ _))
        · exact .inr (h1.trans (by simp))
  obtain ⟨b, hb⟩ := exists_isTurn hU
  exact ⟨U, hU, b, hb, hb.carry_eq_of_isParallelAt hσ1 σ.2 fun y hy => hUσ y (.inr hy)⟩

end FurtherProofs.Orbifold.QuaternionBundle.IsEightfold
