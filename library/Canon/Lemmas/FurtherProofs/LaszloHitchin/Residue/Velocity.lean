/-
Tangent vectors of families of representations that are smooth at one point.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Atlas
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Curves

/-!
# The velocity of a family of representations

A family of irreducible representations is smooth at one point.  There the derivative of its classes
in the moduli space is the tangent vector of a cocycle, the logarithmic derivative of its values.

## Main result

* `LaszloHitchin.exists_velocityCocycle`
-/

open Filter Topology Matrix FlatConnection QuantumRep.SUn FurtherTheory.Faithful
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace LaszloHitchin

variable {g n : ℕ} {d : ZMod n} {γ γ' : ℝ → IrreducibleRep g n d}

/-- The velocity of a curve is its logarithmic derivative. -/
theorem hasDerivAt_holonomy {w : FreeGroup (Fin g × Fin 2)}
    (hγ : ∀ i j, DifferentiableAt ℝ (fun t => (γ t).holonomy w i j) 0) :
    HasDerivAt (fun t => (γ t).holonomy w) (velocity γ w * (γ 0).holonomy w) 0 := by
  rw [velocity, mul_assoc, mul_eq_one_comm.1 ((γ 0).holonomy_mul_star w), mul_one]
  exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => (hγ i j).hasDerivAt

/-- The velocity of a curve of representations that is differentiable at time zero is a cocycle. -/
theorem velocity_mem_tangentCocycles
    (hγ : ∀ w i j, DifferentiableAt ℝ (fun t => (γ t).holonomy w i j) 0) :
    velocity γ ∈ (γ 0).tangentCocycles := by
  have hd := fun w i j => (hγ w i j).hasDerivAt
  refine ⟨fun w => Velocity.velocity_mem (M := fun t => (γ t).holonomy w)
    (D := Matrix.of fun i j => deriv (fun t => (γ t).holonomy w i j) 0) (hd w)
      (fun t => (γ t).holonomy_mul_star w) fun t => (γ t).det_holonomy w, fun v w => ?_, ?_⟩
  · have h1 : (Matrix.of fun i j => deriv (fun t => (γ t).holonomy (v * w) i j) 0) =
        (Matrix.of fun i j => deriv (fun t => (γ t).holonomy v i j) 0) * (γ 0).holonomy w +
          (γ 0).holonomy v * Matrix.of fun i j => deriv (fun t => (γ t).holonomy w i j) 0 := by
      ext i j
      simp only [IrreducibleRep.holonomy_mul]
      exact (Velocity.hasDerivAt_mul (A := fun t => (γ t).holonomy v)
        (B := fun t => (γ t).holonomy w) (hd v) (hd w) i j).deriv
    rw [velocity, velocity, velocity, h1, IrreducibleRep.holonomy_mul, StarMul.star_mul, add_mul,
      mul_assoc (Matrix.of _), ← mul_assoc ((γ 0).holonomy w), IrreducibleRep.holonomy_mul_star,
      one_mul]
    simp only [mul_assoc]
  · have h1 : (Matrix.of fun i j =>
        deriv (fun t => (γ t).holonomy (FreeGroup.mk (surfaceWord g)) i j) 0) = 0 := by
      ext i j
      simp only [Matrix.of_apply, IrreducibleRep.holonomy_relator, deriv_const, Matrix.zero_apply]
    rw [velocity, h1, zero_mul]

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]
  (hA : IsModuliAtlas g n d) (hg : 0 < g)

include hA hg

/-- The classes of two curves of representations with the same velocity have the same velocity. -/
theorem mfderiv_toModuli_congr (hγ : IsSmoothFamilyAt 𝓘(ℝ) γ 0) (hγ' : IsSmoothFamilyAt 𝓘(ℝ) γ' 0)
    (h0 : γ 0 = γ' 0) (hv : velocity γ = velocity γ') :
    (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin (moduliDim g n))) =
        mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ) := by
  obtain ⟨c, hc, -⟩ := exists_chart hg (γ 0)
  obtain ⟨κ, _, hκ, -, h1⟩ := c.exists_coord (γ 0) hc
  have h2 : κ (values (tuple (γ 0))) ∈ c.target := by
    rw [h1.self_of_nhds.1]
    exact c.map_source hc
  have h3 := ((hA.contMDiffAt_chart_symm c h2).comp _ hκ.contMDiffAt).mdifferentiableAt (by simp)
  let D : (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    mfderiv 𝓘(ℝ, Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) (𝓡 (moduliDim g n))
      (c.toOpenPartialHomeomorph.symm ∘ κ) (values (tuple (γ 0)))
  have h4 : ∀ {G : ℝ → IrreducibleRep g n d}, IsSmoothFamilyAt 𝓘(ℝ) G 0 → γ 0 = G 0 →
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (G t).toModuli) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin (moduliDim g n))) =
          D fun x => velocity G (FreeGroup.of x) * (γ 0).holonomy (FreeGroup.of x) :=
    fun {G} hG hG0 => by
    have h5 : (fun t => (G t).toModuli) =ᶠ[𝓝 0]
        (c.toOpenPartialHomeomorph.symm ∘ κ) ∘ fun t => values (tuple (G t)) := by
      have h6 := hG.continuousAt.tendsto
      rw [← hG0] at h6
      filter_upwards [h6.eventually h1, (isOpenQuotientMap_toModuli.continuous.tendsto _ |>.comp
        h6).eventually (c.open_source.mem_nhds hc)] with t ht ht'
      exact ((congrArg c.toOpenPartialHomeomorph.symm ht.1).trans (c.left_inv ht')).symm
    have h7 : HasDerivAt (fun t => values (tuple (G t)))
        (fun x => velocity G (FreeGroup.of x) * (γ 0).holonomy (FreeGroup.of x)) 0 :=
      hasDerivAt_pi.2 fun x => by
        simp only [values_tuple, hG0]
        exact hasDerivAt_holonomy fun i j => (hG x i j).contDiffAt.differentiableAt (by simp)
    have h8 := mfderiv_comp (0 : ℝ) (by rw [← hG0]; exact h3)
      h7.differentiableAt.mdifferentiableAt
    rw [← h5.mfderiv_eq, ← hG0] at h8
    exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => A 1) h8).trans
      (congrArg D ((congrArg (fun A : ℝ →L[ℝ] Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ => A 1)
        mfderiv_eq_fderiv).trans (fderiv_apply_one_eq_deriv.trans h7.deriv)))
  rw [h4 hγ rfl, h4 hγ' h0, hv]

/-- **The derivative of the classes of a family of representations** that is smooth at one point is
the tangent vector of a cocycle, the logarithmic derivative of the values of the family. -/
theorem exists_velocityCocycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → IrreducibleRep g n d} {p : E} (hF : IsSmoothFamilyAt 𝓘(ℝ, E) F p)
    {L : (F p).tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL : IsTangentMap (F p) L) (v : E) : ∃ k : (F p).tangentCocycles,
      (∀ x, HasDerivAt (fun τ : ℝ => (F (p + τ • v)).holonomy (FreeGroup.of x))
        (k.1 (FreeGroup.of x) * (F p).holonomy (FreeGroup.of x)) 0) ∧
      (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) p v :
        EuclideanSpace ℝ (Fin (moduliDim g n))) = L k := by
  have hc : HasDerivAt (fun τ : ℝ => p + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hp : p + (0 : ℝ) • v = p := by rw [zero_smul, add_zero]
  have hγ : IsSmoothFamilyAt 𝓘(ℝ) (fun τ : ℝ => F (p + τ • v)) 0 := IsSmoothFamilyAt.comp
    (I := 𝓘(ℝ, E)) (by rwa [hp]) (by fun_prop : ContDiffAt ℝ ∞ _ _).contMDiffAt
  have hd := fun w i j => ((hγ.contMDiffAt_holonomy w i j).contDiffAt.differentiableAt (by simp))
  have hk := velocity_mem_tangentCocycles hd
  have hR := fun x => hasDerivAt_holonomy (hd (FreeGroup.of x))
  rw [hp] at hk
  simp only [hp] at hR
  refine ⟨⟨_, hk⟩, hR, ?_⟩
  obtain ⟨γ', hγ', h0, hv⟩ := exists_curve (F p) ⟨_, hk⟩
  have h1 := hL.mfderiv_eq γ' hγ' h0
  rw [show hγ'.velocityCocycle h0 = ⟨_, hk⟩ from Subtype.ext hv] at h1
  refine Eq.trans ?_ h1
  have h2 := mfderiv_toModuli_congr hA hg hγ (isSmoothRepCurve_iff.1 hγ' 0)
    ((congrArg F hp).trans h0.symm) hv.symm
  refine Eq.trans ?_ h2
  have h3 := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, E)) (g := fun q => (F q).toModuli)
    (f := fun τ : ℝ => p + τ • v) (0 : ℝ)
    (by rw [hp]; exact (hA.contMDiffAt_toModuli hg hF).mdifferentiableAt (by simp))
    hc.differentiableAt.mdifferentiableAt
  rw [hp] at h3
  refine Eq.trans ?_ (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => A 1)
    h3).symm
  exact congrArg (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) p)
    ((congrArg (fun A : ℝ →L[ℝ] E => A 1) mfderiv_eq_fderiv).trans
      (fderiv_apply_one_eq_deriv.trans hc.deriv)).symm

end LaszloHitchin

end
