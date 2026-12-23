/-
Sheets of necks carried along a motion.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelStep

/-!
# Moved necks

A motion of one piece onto another inside a set where a map takes values on the circle carries a
sheet of necks in the class of that map back.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_necks_of_motion`
* `FurtherTheorems.ZeroSurgery.exists_angle_of_eqOn_edge`: the class of a map inside a piece depends on
  its values on the edge alone.
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A diffeomorphism pulls necks back. -/
theorem IsNeck.preimage {P : Piece N} {C : Set N} (h : IsNeck P C) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    IsNeck (P.comap e) (e ⁻¹' C) := by
  have q : (e ⁻¹' C : Set N) ≃ₜ C := e.toHomeomorph.subtype fun _ => Iff.rfl
  refine h.imp (fun ⟨⟨f⟩, hd⟩ => ⟨⟨q.trans f⟩, hd.preimage e⟩) fun ⟨⟨f⟩, hd⟩ => ⟨⟨q.trans f⟩, ?_⟩
  rw [comap_sutures, ← preimage_inter]
  exact (ncard_preimage_of_injective_subset_range (f := e) e.injective
    fun x _ => e.surjective x).trans hd

/-- In a simply connected manifold two maps to the circle that agree on the edge of a piece differ
inside by a continuous angle. -/
theorem exists_angle_of_eqOn_edge [SimplyConnectedSpace N] {P : Piece N} {φ ψ : N → ℂ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hφ1 : ∀ x ∈ P.side, ‖φ x‖ = 1)
    (hψ1 : ∀ x ∈ P.side, ‖ψ x‖ = 1) (h : EqOn φ ψ P.edge) :
    ∃ θ : N → ℝ, Continuous θ ∧ ∀ x ∈ P.side, φ x = ψ x * (Circle.exp (θ x) : ℂ) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hc : ∀ x ∈ P.side, ψ x * (starRingEnd ℂ) (ψ x) = 1 := fun x hx => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ1 x hx]
    simp
  set f : N → ℂ := fun x => if 0 ≤ P.height x then φ x * (starRingEnd ℂ) (ψ x) else 1
  have hf : Continuous f := Continuous.if_le (by fun_prop) continuous_const continuous_const
    P.continuous_height fun x hx => by
      rw [h hx.symm, hc x hx.le]
  have hf1 : ∀ x, f x ∈ sphere (0 : ℂ) 1 := fun x => mem_sphere_zero_iff_norm.2 <| by
    by_cases hx : 0 ≤ P.height x
    · simp only [f, if_pos hx, norm_mul, RCLike.norm_conj, hφ1 x hx, hψ1 x hx, mul_one]
    · simp only [f, if_neg hx, norm_one]
  obtain ⟨x₀⟩ : Nonempty N := inferInstance
  obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨f x₀, hf1 x₀⟩
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun x => ⟨f x, hf1 x⟩, hf.subtype_mk _⟩ : C(N, Circle)) x₀ t ht
  refine ⟨θ, θ.continuous, fun x hx => ?_⟩
  have h1 : (Circle.exp (θ x) : ℂ) = f x := congrArg Subtype.val (congrFun hθ x)
  rw [h1, show f x = φ x * (starRingEnd ℂ) (ψ x) from if_pos hx, mul_left_comm, hc x hx, mul_one]

variable [IsManifold (𝓡 3) ∞ N]

/-- **Moved necks.**  A motion from one piece to another in a set where a map takes values on the
circle carries a sheet of necks in the class of that map back to one. -/
theorem exists_necks_of_motion {P Q : Piece N} {φ : N → ℂ} (hφ : Continuous φ)
    {B : ℝ → (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)} (hB : Continuous fun p : ℝ × N => B p.1 p.2)
    (hB0 : ∀ x, B 0 x = x) (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, ‖φ (B t x)‖ = 1)
    (hs : P.HasSameSets (Q.comap (B 1))) {σ : N → ℂ} {θ : N → ℝ} (hσ : Q.IsSheet σ)
    (hθ : ContinuousOn θ Q.side) (hσθ : ∀ x ∈ Q.side, σ x = φ x * (Circle.exp (θ x) : ℂ))
    (hneck : ∀ x ∈ Q.sheet σ, IsNeck Q (connectedComponentIn (Q.sheet σ) x)) :
    ∃ (σ' : N → ℂ) (θ' : N → ℝ), P.IsSheet σ' ∧ ContinuousOn θ' P.side ∧
      (∀ x ∈ P.side, σ' x = φ x * (Circle.exp (θ' x) : ℂ)) ∧
      ∀ x ∈ P.sheet σ', IsNeck P (connectedComponentIn (P.sheet σ') x) := by
  obtain ⟨F, hF, hFφ, -⟩ := exists_angle_of_homotopy (Φ := fun t x => φ (B t x)) (E := ∅)
    (D := fun _ => 0) (hφ.comp hB) hn (empty_subset _) continuous_const (fun _ => rfl) (by simp)
  have hside : MapsTo (B 1) P.side Q.side := fun x hx => by
    rw [← hs.side_eq] at hx
    exact hx
  refine ⟨σ ∘ B 1, fun x => F x + θ (B 1 x), hs.symm.isSheet (hσ.comap (B 1)),
    hF.add (hθ.comp (B 1).continuous.continuousOn hside), fun x hx => ?_, fun x hx => ?_⟩
  · rw [comp_apply, hσθ _ (hside hx), hFφ x hx, hB0, Circle.exp_add, Circle.coe_mul, mul_assoc]
  · rw [← hs.sheet_eq, comap_sheet] at hx ⊢
    have h1 := (hneck _ hx).preimage (B 1)
    rw [connectedComponentIn_preimage]
    refine h1.imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩
    · rw [← hs.sutures_eq]
      exact h.2
    · rw [← hs.sutures_eq]
      exact h.2

end FurtherTheorems.ZeroSurgery

end
