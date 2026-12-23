import Canon.Lemmas.FurtherProofs.ThetaMetric.Velocity

/-!
# The pairing form and the trace form of a representation

The trace form of a unitary representation `V` of a compact group is a multiple of an invariant form
`B` on its Lie algebra.  So the cup product of two velocities of representations of a surface group,
paired by `B` and evaluated on the fundamental class, is the pairing of the velocities of their
composites with `V` on the relator.

## Main results

* `ThetaMetric.sum_prefix_eq_handleSum`: the pairing of two cocycles on the relator.
* `ThetaMetric.velocity_mul`: velocities are cocycles.
* `ThetaMetric.mul_cupPairing_eq`: the comparison.
-/

open FurtherTheory.Faithful FlatConnection Goldman LieGroup LieGroup.ChartCalculus QuantumRep.SUn
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace ThetaMetric

variable {g N : ℕ}

/-- **The pairing of two cocycles on the relator**, for an invariant symmetric form. -/
theorem sum_prefix_eq_handleSum {W : Type*} [AddCommGroup W] [Module ℝ W]
    {R : Representation ℝ (FreeGroup (Fin g × Fin 2)) W} {B : LinearMap.BilinForm ℝ W}
    (hB : ∀ w X Y, B (R w X) (R w Y) = B X Y) (hs : ∀ X Y, B X Y = B Y X)
    {c c' : FreeGroup (Fin g × Fin 2) → W} (hc : ∀ x y, c (x * y) = c x + R x (c y))
    (hc' : ∀ x y, c' (x * y) = c' x + R x (c' y)) (hR : c (FreeGroup.mk (surfaceWord g)) = 0) :
    let P := fun l => FreeGroup.mk ((surfaceWord g).take l)
    ∑ l ∈ Finset.range (surfaceWord g).length,
      (B (c (P l)) (c' (P (l + 1))) - B (c' (P l)) (c (P (l + 1)))) =
        2 * handleSum handleA handleB fun x y => B (c x) (R x (c' y)) := by
  intro P
  set f : FreeGroup (Fin g × Fin 2) → FreeGroup (Fin g × Fin 2) → ℝ := fun x y =>
    B (c x) (R x (c' y)) with hf
  set f' : FreeGroup (Fin g × Fin 2) → FreeGroup (Fin g × Fin 2) → ℝ := fun x y =>
    B (c' x) (R x (c y)) with hf'
  let t : FreeGroup (Fin g × Fin 2) → ℝ := fun x => B (c x) (c' x)
  -- the pairing in terms of the letters
  have h1 : ∑ l ∈ Finset.range (surfaceWord g).length,
      (B (c (P l)) (c' (P (l + 1))) - B (c' (P l)) (c (P (l + 1)))) =
        prefixSum f (surfaceWord g) - prefixSum f' (surfaceWord g) := by
    rw [prefixSum, prefixSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : P (l + 1) = P l * ((P l)⁻¹ * P (l + 1)) := (mul_inv_cancel_left _ _).symm
    have e1 := congrArg (B (c (P l))) (hc' (P l) ((P l)⁻¹ * P (l + 1)))
    have e2 := congrArg (B (c' (P l))) (hc (P l) ((P l)⁻¹ * P (l + 1)))
    rw [← e, map_add] at e1 e2
    rw [e1, e2, hs (c (P l)) (c' (P l)), hf, hf']
    ring
  -- the two cup products differ by a coboundary
  have h2 : prefixSum f (surfaceWord g) + prefixSum f' (surfaceWord g) =
      -prefixSum (fun _ y => t y) (surfaceWord g) := by
    have hs' : ∀ x y, f x y + f' x y = (t (x * y) - t x) - t y := fun x y => by
      simp only [f, f', t, hc, hc', map_add, LinearMap.add_apply, hB]
      rw [hs (R x (c y))]
      ring
    have h0 : c 1 = 0 := by simpa using hc 1 1
    have hsum := Finset.sum_range_sub (fun l => t (FreeGroup.mk ((surfaceWord g).take l)))
      (surfaceWord g).length
    rw [List.take_length, List.take_zero, ← FreeGroup.one_eq_mk] at hsum
    simp only [t, hR, h0, map_zero, LinearMap.zero_apply, sub_zero] at hsum
    simp only [prefixSum, ← Finset.sum_add_distrib, hs', Finset.sum_sub_distrib,
      mul_inv_cancel_left]
    simp only [← Finset.sum_sub_distrib, t]
    rw [Finset.sum_sub_distrib, hsum, zero_sub]
  have ht : ∀ x, t x⁻¹ = t x := fun x => by
    simp only [t, cocycle_inv hc, cocycle_inv hc', map_neg, LinearMap.neg_apply, neg_neg, hB]
  have hfi : ∀ x, f x x⁻¹ = -t x := fun x => by
    simp only [f, t, cocycle_inv hc', map_neg, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply]
  have h3 := prefixSum_surfaceWord f
  have h4 := prefixSum_surfaceWord fun (_ : FreeGroup (Fin g × Fin 2)) y => t y
  have h5 : handleSum handleA handleB (fun (_ : FreeGroup (Fin g × Fin 2)) y => t y) =
      ∑ i : Fin g, (t (handleA i) + t (handleB i)) :=
    Finset.sum_congr rfl fun i _ => by
      dsimp only
      rw [ht, ht]
      ring
  simp only [hfi, ht, ← neg_add, Finset.sum_neg_distrib] at h3 h4
  rw [h1, eq_sub_of_add_eq' h2, h4, h5, h3]
  ring

section Velocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [TopologicalSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type*} [Group π]

/-- The velocity of a curve of representations is a cocycle. -/
theorem velocity_mul {c : ℝ → (π →* G)} (hc : IsSmoothCurve 𝓘(ℝ, E) c) (x y : π) :
    Goldman.velocity 𝓘(ℝ, E) c (x * y) = Goldman.velocity 𝓘(ℝ, E) c x +
      LieGroup.adRepresentation 𝓘(ℝ, E) G (c 0 x) (Goldman.velocity 𝓘(ℝ, E) c y) := by
  have h := fun γ => hc.contMDiffAt γ
  have h1 := DFunLike.congr_fun (rightLogDeriv_mul 𝓘(ℝ, E) (h x) (h y)) 1
  simp only [← map_mul] at h1
  refine (velocity_eq_rightLogDeriv _ (h _)).trans (h1.trans ?_)
  exact congrArg₂ (fun u v : E => u + v) (velocity_eq_rightLogDeriv _ (h x)).symm
    ((congrArg (chartAd 𝓘(ℝ, E) (c 0 x)) (velocity_eq_rightLogDeriv _ (h y)).symm).trans
      (adRepresentation_apply _ _).symm)

end Velocity

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {x : S}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]
  {V : G →* Matrix.specialUnitaryGroup (Fin N) ℂ}
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} {m : ℕ}
  {e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g}

/-- **The pairing form of `B`** is that of the trace on `V`. -/
theorem mul_cupPairing_eq (hV : Continuous V) (hm : IsTraceForm V B m)
    (he : IsOppositeMarking oS e) {c} (hc : IsFundamentalGroupCycle oS x c)
    {a b : ℝ → (FundamentalGroup S x)ᵐᵒᵖ →* G} (hab : a 0 = b 0)
    (ha : IsSmoothCurve 𝓘(ℝ, E) a) (hb : IsSmoothCurve 𝓘(ℝ, E) b) :
    m * cupPairing 𝓘(ℝ, E) ((4 * Real.pi ^ 2)⁻¹ • B) (a 0) c (Goldman.velocity 𝓘(ℝ, E) a)
      (Goldman.velocity 𝓘(ℝ, E) b) =
        2 * relatorPairing (velocity (fun t => rep V e (a t)) 0 1)
          (velocity (fun t => rep V e (b t)) 0 1) := by
  set u := Goldman.velocity 𝓘(ℝ, E) a
  set v := Goldman.velocity 𝓘(ℝ, E) b
  set φ := a 0
  let ψ := (Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V
  let D : GroupLieAlgebra 𝓘(ℝ, E) G → Matrix (Fin N) (Fin N) ℂ := repDeriv (E := E) ψ
  let T : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := (m : ℝ) • B
  let Ad := LieGroup.adRepresentation 𝓘(ℝ, E) G
  have hψ : Continuous ψ := continuous_subtype_val.comp hV
  have hT : ∀ X Y, T X Y = -(D X * D Y).trace.re := fun X Y => by
    rw [show (D X * D Y).trace = _ from hm X Y, Complex.neg_re, neg_neg, Complex.ofReal_re]
    rfl
  have hTs : ∀ X Y, T X Y = T Y X := fun X Y => by
    rw [hT, hT, Matrix.trace_mul_comm]
  have hD : ∀ k X, D (Ad k X) = ψ k * D X * ψ k⁻¹ := fun k X =>
    (congrArg D (adRepresentation_apply k X)).trans (LieGroup.repDeriv_chartAd (E := E) hψ k X)
  have hTi : ∀ k X Y, T (Ad k X) (Ad k Y) = T X Y := fun k X Y => by
    have h : ψ k⁻¹ * ψ k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hT, hT, hD, hD, show ψ k * D X * ψ k⁻¹ * (ψ k * D Y * ψ k⁻¹) =
      ψ k * (D X * (ψ k⁻¹ * ψ k) * D Y) * ψ k⁻¹ by simp only [mul_assoc], h, mul_one,
      Matrix.trace_mul_cycle, h, one_mul]
  have hu : ∀ x y, u (x * y) = u x + Ad (φ x) (u y) := velocity_mul ha
  have hv : ∀ x y, v (x * y) = v x + Ad (φ x) (v y) := by
    simp only [φ, hab]
    exact velocity_mul hb
  -- the cup product on the fundamental class
  let F : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ := fun y z =>
    (4 * Real.pi ^ 2)⁻¹ * T (u y) (Ad (φ y) (v z))
  have h1 : m * cupPairing 𝓘(ℝ, E) ((4 * Real.pi ^ 2)⁻¹ • B) φ c u v =
      Finsupp.linearCombination ℤ (fun ab => F ab.1 ab.2) c := by
    rw [cupPairing, Finsupp.linearCombination_apply, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun y _ => ?_
    rw [mul_smul_comm]
    congr 1
    simp only [F, T, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hF : ∀ p q r, F q r + F p (q * r) = F (p * q) r + F p q := fun p q r => by
    simp only [F, hu, hv, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply, hTi]
    ring
  have hu1 : u 1 = 0 := cocycle_one (ρ := Ad.comp φ) hu
  have hF1 : F 1 1 = 0 := by
    simp only [F, hu1, map_zero, LinearMap.zero_apply, mul_zero]
  rw [h1, he c hc F hF hF1]
  -- the pairing on the relator
  let q : FreeGroup (Fin g × Fin 2) →* (FundamentalGroup S x)ᵐᵒᵖ :=
    e.symm.toMonoidHom.comp (FreeGroup.lift (pairGenerator g))
  have hq : q (FreeGroup.mk (surfaceWord g)) = 1 :=
    (congrArg e.symm (lift_pairGenerator_surfaceWord g)).trans (map_one _)
  have h2 := sum_prefix_eq_handleSum (R := (Ad.comp φ).comp q) (B := T)
    (fun w X Y => hTi _ X Y) hTs (c := u ∘ q) (c' := v ∘ q) (fun y z => by simp [hu])
    (fun y z => by simp [hv]) ((congrArg u hq).trans hu1)
  have h3 : handleSum (surfaceA g) (surfaceB g) (fun y z => F (e.symm y) (e.symm z)) =
      handleSum handleA handleB fun y z => F (q y) (q z) := by
    have hA : ∀ i, q (handleA i) = e.symm (surfaceA g i) := fun i => by
      simp [q, handleA, pairGenerator]
    have hB : ∀ i, q (handleB i) = e.symm (surfaceB g i) := fun i => by
      simp [q, handleB, pairGenerator]
    have hP : ∀ n, q (commutatorPrefix handleA handleB n) =
        e.symm (commutatorPrefix (surfaceA g) (surfaceB g) n) := fun n => by
      rw [map_commutatorPrefix, show e.symm _ = _ from
        map_commutatorPrefix e.symm.toMonoidHom (surfaceA g) (surfaceB g) n]
      congr 1
    simp only [handleSum, map_mul, map_inv, hA, hB, hP]
  have h4 : ∀ y z : FreeGroup (Fin g × Fin 2), F (q y) (q z) = (4 * Real.pi ^ 2)⁻¹ *
      T ((u ∘ q) y) (((Ad.comp φ).comp q) y ((v ∘ q) z)) := fun y z => rfl
  have h5 : handleSum handleA handleB (fun y z => F (q y) (q z)) = (4 * Real.pi ^ 2)⁻¹ *
      handleSum handleA handleB fun y z =>
        T ((u ∘ q) y) (((Ad.comp φ).comp q) y ((v ∘ q) z)) := by
    simp only [h4, handleSum, Finset.mul_sum, mul_add, mul_sub]
  have h6 : ∀ y z, (D (u (q y)) * D (v (q z)) - D (v (q y)) * D (u (q z))).trace.re =
      -(T ((u ∘ q) y) ((v ∘ q) z) - T ((v ∘ q) y) ((u ∘ q) z)) := fun y z => by
    rw [Matrix.trace_sub, Complex.sub_re, hT, hT]
    simp only [Function.comp_apply]
    ring
  have hau : ∀ w, velocity (fun t => rep V e (a t)) 0 1 w = D (u (q w)) := velocity_rep hV ha
  have hbv : ∀ w, velocity (fun t => rep V e (b t)) 0 1 w = D (v (q w)) := velocity_rep hV hb
  rw [h3, h5, relatorPairing]
  simp only [hau, hbv, Complex.re_sum, h6, Finset.sum_neg_distrib, h2]
  field_simp
  ring

end ThetaMetric
