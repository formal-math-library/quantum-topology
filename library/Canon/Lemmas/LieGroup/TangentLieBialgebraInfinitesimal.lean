import Canon.Geometry.Manifold.LieGroup.TangentLieBialgebra
import Canon.Lemmas.LieGroup.TangentLieBialgebraUnique

/-!
# The cocommutator of the tangent Lie bialgebra is the linear part of the bracket

For a Poisson–Lie group `G` with tangent Lie bialgebra `(𝔤, δ)`, the bracket of two smooth
functions vanishes at the identity, and its differential there is the cocommutator:
`d_e{φ, ψ}(X) = ⟨d_eφ ⊗ d_eψ, δ(X)⟩`. So the transpose of `δ` is the infinitesimal part of the
Poisson bracket on `C^∞(G)`.
-/

open scoped Manifold ContDiff TensorProduct LieGroup

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] [T2Space G]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
  [T2Space G] in
/-- The chain rule for a smooth function composed with a right translation: the derivative at the
identity of `a ↦ φ (a * x)` is the derivative of `φ` at `x` after the derivative at the identity
of the right translation by `x`. -/
theorem mfderiv_comp_mul_right_one (φ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (x : G)
    (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun a : G => φ (a * x)) 1 v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v) := by
  have hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ ((fun a : G => a * x) 1) :=
    (φ.contMDiff.mdifferentiable (by simp)) _
  have hm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞) (a := x)).mdifferentiable (by simp)) 1
  have h := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ)) (1 : G) hφ hm
  have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun a : G => φ (a * x)) 1 v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ ((fun a : G => a * x) 1)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v) := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (⇑φ ∘ fun a : G => a * x) 1 v = _
    rw [h]
    rfl
  rw [h2]
  have key : ∀ (y : G) (_ : y = x) (w : E),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ y w = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x w := by
    rintro y rfl w
    rfl
  exact key _ (one_mul x) _

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space G] in
/-- For a smooth function `φ` on a Lie group and `v` in the Lie algebra, the derivative of `φ`
along the right-invariant vector field of `v` is a smooth function on the group. -/
theorem contMDiff_mfderiv_mul_right_one (φ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯)
    (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : G => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) := by
  intro x₀
  have hf : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun (x a : G) => φ (a * x)) :=
    φ.contMDiff.comp (contMDiff_snd.mul contMDiff_fst)
  have h1 := ContMDiffAt.mfderiv_apply (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E))
    (J' := 𝓘(ℝ, E)) (m := ∞) (n := ∞) (x₀ := x₀)
    (fun (x a : G) => φ (a * x)) (fun _ : G => (1 : G)) id (fun _ : G => (v : E))
    hf.contMDiffAt contMDiffAt_const contMDiffAt_id contMDiffAt_const le_rfl
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  have e := inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (fun _ : G => (1 : G))
    (fun x : G => φ (1 * x))
    (fun x : G => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun a : G => φ (a * x)) 1) (x₀ := x₀) (x := x)
    (mem_chart_source E (1 : G)) (by rw [chartAt_self_eq]; exact Set.mem_univ _)
  have e2 : (tangentBundleCore 𝓘(ℝ, E) G).coordChange (achart E (1 : G)) (achart E (1 : G)) 1 =
      ContinuousLinearMap.id ℝ E := by
    ext w
    exact (tangentBundleCore 𝓘(ℝ, E) G).coordChange_self (achart E (1 : G)) 1
      (mem_chart_source E (1 : G)) w
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v) =
    inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun _ : G => (1 : G)) (fun x : G => φ (1 * x))
      (fun x : G => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun a : G => φ (a * x)) 1) x₀ x v
  rw [← mfderiv_comp_mul_right_one φ x v, e, tangentBundleCore_coordChange_model_space, e2]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space G] in
/-- For a smooth function `φ` on a Lie group and `v` in the Lie algebra, the derivative of `φ`
along the right-invariant vector field of `v` is continuous at the identity. -/
theorem continuousAt_mfderiv_mul_right_one (φ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯)
    (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
    ContinuousAt (fun x : G => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) 1 :=
  (contMDiff_mfderiv_mul_right_one φ v).continuous.continuousAt

/-- The pairing of a pure tensor of two linear functionals with an element of the tensor square,
expanded in a basis: `⟨α ⊗ β, t⟩ = ∑ α(b_μ) β(b_ν) ⟨b^μ ⊗ b^ν, t⟩`. -/
private theorem dualDistrib_tmul_eq_sum {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (α β : Module.Dual ℝ V) (t : V ⊗[ℝ] V) :
    TensorProduct.dualDistrib ℝ V V (α ⊗ₜ β) t =
      ∑ p : ι × ι, (α (b p.1) * β (b p.2)) *
        TensorProduct.dualDistrib ℝ V V (b.coord p.1 ⊗ₜ b.coord p.2) t := by
  have hα : α = ∑ μ, α (b μ) • b.coord μ := (b.sum_dual_apply_smul_coord α).symm
  have hβ : β = ∑ ν, β (b ν) • b.coord ν := (b.sum_dual_apply_smul_coord β).symm
  conv_lhs => rw [hα, hβ]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The differential at the identity of the bracket of two smooth functions on a Poisson–Lie
group is given by the cocommutator of the tangent Lie bialgebra:
`d_e{φ, ψ}(X) = ⟨d_eφ ⊗ d_eψ, δ(X)⟩`; here `α = d_eφ` and `β = d_eψ` as functionals on `𝔤`. -/
theorem IsTangentLieBialgebra.mfderiv_bracket_one {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯}
    {B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} (h : IsTangentLieBialgebra P B)
    (φ ψ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hα : ∀ v, α v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ 1 v)
    (hβ : ∀ v, β v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ψ 1 v) (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (P.bracket φ ψ) 1 X =
      TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (B.cobracket X) := by
  obtain ⟨hmul, η, hηs, hηr, hηc⟩ := h
  -- the bracket vanishes at the identity
  have h0 : ∀ φ' ψ' : C^∞⟮𝓘(ℝ, E), G; ℝ⟯, P.bracket φ' ψ' 1 = 0 := by
    intro φ' ψ'
    have h1 := hmul φ' ψ' 1 1
    have eL : ∀ χ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯, χ.comp (𝑳 𝓘(ℝ, E) (1 : G)) = χ := fun χ => by
      ext a
      simp
    have eR : ∀ χ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯, χ.comp (𝑹 𝓘(ℝ, E) (1 : G)) = χ := fun χ => by
      ext a
      simp
    rw [eL, eL, eR, eR, mul_one] at h1
    linarith
  have hη1 : η 1 = 0 :=
    eq_zero_of_forall_dualDistrib_mfderiv_eq_zero 1 (η 1) fun φ' ψ' α' β' hα' hβ' => by
      rw [← hηr φ' ψ' 1 α' β' hα' hβ', h0]
  -- expansion in a basis of the Lie algebra
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let b := Module.finBasis ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)
  let c : Fin (Module.finrank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) ×
      Fin (Module.finrank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) → G → ℝ := fun p x =>
    TensorProduct.dualDistrib ℝ _ _ (b.coord p.1 ⊗ₜ b.coord p.2) (η x)
  let a : C^∞⟮𝓘(ℝ, E), G; ℝ⟯ → GroupLieAlgebra 𝓘(ℝ, E) G → G → ℝ := fun χ v x =>
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) χ x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)
  have hrep : ∀ x : G, P.bracket φ ψ x = ∑ p, (a φ (b p.1) x * a ψ (b p.2) x) * c p x := by
    intro x
    let αx : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x).toLinearMap ∘ₗ
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1).toLinearMap
    let βx : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ψ x).toLinearMap ∘ₗ
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1).toLinearMap
    rw [hηr φ ψ x αx βx (fun _ => rfl) (fun _ => rfl), dualDistrib_tmul_eq_sum b αx βx (η x)]
    rfl
  -- the derivative of each term
  let c' : Fin (Module.finrank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) ×
      Fin (Module.finrank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) → E →L[ℝ] ℝ := fun p =>
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (c p) 1
  have hc : ∀ p, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (c p) 1 (c' p) :=
    fun p => ((hηs (b.coord p.1) (b.coord p.2)).mdifferentiable (by simp) 1).hasMFDerivAt
  have hc1 : ∀ p, c p 1 = 0 := fun p => by simp [c, hη1]
  have ha : ∀ (χ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (v : GroupLieAlgebra 𝓘(ℝ, E) G),
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (a χ v) 1 := fun χ v =>
    ((contMDiff_mfderiv_mul_right_one χ v).mdifferentiable (by simp)) 1
  have hterm : ∀ p, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ((a φ (b p.1) * a ψ (b p.2)) * c p) 1
      ((a φ (b p.1) 1 * a ψ (b p.2) 1) • c' p) := fun p => by
    have h2 := (((ha φ (b p.1)).mul (ha ψ (b p.2))).hasMFDerivAt).mul (hc p)
    refine h2.congr_mfderiv ?_
    ext w
    show _ * _ + c p 1 * _ = _ * _
    rw [hc1 p, zero_mul, add_zero]
    rfl
  have hsum := HasMFDerivAt.sum (t := Finset.univ) fun p _ => hterm p
  have hfun : ⇑(P.bracket φ ψ) = ∑ p, (a φ (b p.1) * a ψ (b p.2)) * c p := by
    funext x
    rw [hrep x]
    simp [Finset.sum_apply]
  have hid : ∀ w : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * 1) 1 w = w := by
    intro w
    have e : (fun a : G => a * 1) = id := funext mul_one
    rw [e, mfderiv_id]
    rfl
  have hX : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (P.bracket φ ψ) 1 X =
      ∑ p, (a φ (b p.1) 1 * a ψ (b p.2) 1) * c' p X := by
    rw [hfun, hsum.mfderiv]
    exact (sum_apply Finset.univ (fun p => (a φ (b p.1) 1 * a ψ (b p.2) 1) • c' p) (X : E))
  rw [hX, dualDistrib_tmul_eq_sum b α β (B.cobracket X)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have ea : ∀ (χ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (v : GroupLieAlgebra 𝓘(ℝ, E) G),
      a χ v 1 = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) χ 1 v := fun χ v =>
    congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) χ 1) (hid v)
  rw [hηc (b.coord p.1) (b.coord p.2) X, hα, hβ, ea, ea]
  rfl

end LieGroup
