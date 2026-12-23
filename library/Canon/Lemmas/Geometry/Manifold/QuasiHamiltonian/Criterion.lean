import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Action
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Pointwise

/-!
# A criterion for quasi-Hamiltonian spaces

The moment map condition and the description of the kernel, written with the linear data of
`QuasiHamiltonian`: the two-form as a bilinear map, `a = θ ∘ dΦ` and the infinitesimal action.

## Main results

* `LieGroup.IsQuasiHamiltonian.moment`, `LieGroup.IsQuasiHamiltonian.kernel`: the axioms read
  pointwise.
* `LieGroup.isQuasiHamiltonian_of_disjoint`: a space with the moment map condition and with no
  kernel of the form inside the kernel of `dΦ` is quasi-Hamiltonian.
-/

open Set Function
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace ContinuousAlternatingMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- An alternating form of degree two as a bilinear map. -/
def toBilin (s : V [⋀^Fin 2]→L[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => s ![a, b])
    (fun a a' b => by simpa [LieGroup.update_zero_pair] using s.map_update_add ![a, b] 0 a a')
    (fun c a b => by simpa [LieGroup.update_zero_pair] using s.map_update_smul ![a, b] 0 c a)
    (fun a b b' => by simpa [LieGroup.update_one_pair] using s.map_update_add ![a, b] 1 b b')
    (fun c a b => by simpa [LieGroup.update_one_pair] using s.map_update_smul ![a, b] 1 c b)

/-- The bilinear map of a two-form on a pair of vectors. -/
@[simp] theorem toBilin_apply (s : V [⋀^Fin 2]→L[ℝ] ℝ) (a b : V) : s.toBilin a b = s ![a, b] :=
  rfl

/-- The bilinear map of a two-form is alternating. -/
theorem isAlt_toBilin (s : V [⋀^Fin 2]→L[ℝ] ℝ) : s.toBilin.IsAlt := fun a =>
  s.map_eq_zero_of_eq ![a, a] (show (![a, a] : Fin 2 → V) 0 = ![a, a] 1 from rfl) (by decide)

end ContinuousAlternatingMap

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M]

/-- The form of an orthogonal structure on the model space. -/
abbrev OrthogonalStructure.bilin (m : OrthogonalStructure I G) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := m.form

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The form is symmetric. -/
theorem OrthogonalStructure.bilin_comm (m : OrthogonalStructure I G) (X Y : E) :
    m.bilin X Y = m.bilin Y X :=
  m.isSymm.eq X Y

omit [FiniteDimensional ℝ E] in
/-- The adjoint action preserves the form. -/
theorem OrthogonalStructure.bilin_adjointEquiv (m : OrthogonalStructure I G) (g : G) (X Y : E) :
    m.bilin (adjointEquiv I g X) (adjointEquiv I g Y) = m.bilin X Y :=
  m.adjoint_invariant g X Y

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- A positive form is anisotropic. -/
theorem OrthogonalStructure.bilin_eq_zero (m : OrthogonalStructure I G)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (X : E) (h : m.bilin X X = 0) : X = 0 :=
  by_contra fun hX => (hm X hX).ne' h

omit [LieGroup I ∞ G] in
/-- The continuous bilinear map of an orthogonal structure has the values of the form. -/
@[simp] theorem OrthogonalStructure.formCLM_apply (m : OrthogonalStructure I G) (X Y : E) :
    m.formCLM X Y = m.bilin X Y :=
  rfl

variable (I J) in
/-- The map `a = θ ∘ dΦ` from the tangent space to the Lie algebra. -/
def momentDeriv (Φ : M → G) (x : M) : TangentSpace J x →ₗ[ℝ] E :=
  (mfderiv I I (fun h : G => (Φ x)⁻¹ * h) (Φ x) : E →L[ℝ] E).toLinearMap ∘ₗ
    (mfderiv J I Φ x : TangentSpace J x →L[ℝ] E).toLinearMap

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The map `a` is the pullback of the left Maurer–Cartan form. -/
theorem momentDeriv_apply (Φ : M → G) (x : M) (v : TangentSpace J x) :
    momentDeriv I J Φ x v = leftMaurerCartan I (Φ x) ![mfderiv J I Φ x v] :=
  rfl

variable [MulAction G M]

variable (I J) in
/-- The infinitesimal action at a point, as a linear map. -/
def infinitesimalAt (x : M) : E →ₗ[ℝ] TangentSpace J x :=
  (mfderiv I J (fun g : G => g • x) 1 : E →L[ℝ] TangentSpace J x).toLinearMap

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The infinitesimal action gives the generating fields. -/
theorem infinitesimalAt_apply (x : M) (ξ : E) :
    infinitesimalAt (G := G) I J x ξ = generatingVectorField I J (G := G) ξ x :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- For an equivariant map, `a (v ξ) = A⁻¹ ξ - ξ`. -/
theorem momentDeriv_infinitesimalAt [ContMDiffSMul I J ∞ G M] {Φ : M → G} {x : M}
    (hΦ : MDifferentiableAt J I Φ x) (heq : ∀ g : G, Φ (g • x) = g * Φ x * g⁻¹) (ξ : E) :
    momentDeriv I J Φ x (infinitesimalAt (G := G) I J x ξ) =
      (adjointEquiv I (Φ x)).symm ξ - ξ :=
  leftMaurerCartan_mfderiv_generatingVectorField hΦ heq ξ

variable [IsManifold J ∞ M] {m : OrthogonalStructure I G}
  {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [MulAction G M] in
/-- The pullback of `θ + θ̄` is `a + A a`. -/
theorem pullback_leftMaurerCartan_add_right (Φ : M → G) (x : M) (v : TangentSpace J x) :
    (Manifold.pullback J I Φ (leftMaurerCartan I + rightMaurerCartan I) x ![v] : E) =
      momentDeriv I J Φ x v + adjointEquiv I (Φ x) (momentDeriv I J Φ x v) := by
  have h1 : (fun i => mfderiv J I Φ x (![v] i)) = ![mfderiv J I Φ x v] :=
    funext fun i => by fin_cases i; rfl
  rw [Manifold.pullback_apply, h1]
  exact congrArg (fun z : E => momentDeriv I J Φ x v + z)
    (rightMaurerCartan_eq_adjointRep (Φ x) (mfderiv J I Φ x v))

/-- The moment map condition read pointwise. -/
theorem IsQuasiHamiltonian.moment (h : IsQuasiHamiltonian J m σ Φ) (x : M) (ξ : E)
    (w : TangentSpace J x) :
    (σ x).toBilin (infinitesimalAt (G := G) I J x ξ) w =
      2⁻¹ * m.bilin ξ (momentDeriv I J Φ x w + adjointEquiv I (Φ x) (momentDeriv I J Φ x w)) := by
  have h' := h.apply_generatingVectorField ξ x w
  rw [← one_div, m.bilin_comm, ← pullback_leftMaurerCartan_add_right]
  exact h'

/-- The kernel condition read pointwise. -/
theorem IsQuasiHamiltonian.kernel (h : IsQuasiHamiltonian J m σ Φ) (x : M)
    (u : TangentSpace J x) : (∀ w, (σ x).toBilin u w = 0) ↔
      ∃ ξ, adjointEquiv I (Φ x) ξ = -ξ ∧ infinitesimalAt (G := G) I J x ξ = u :=
  h.kernel_eq x u

/-- For a positive form, the kernel of the two-form meets the kernel of `dΦ` in zero. -/
theorem IsQuasiHamiltonian.disjoint (h : IsQuasiHamiltonian J m σ Φ) (x : M)
    {u : TangentSpace J x} (hu : ∀ w, (σ x).toBilin u w = 0)
    (hau : momentDeriv I J Φ x u = 0) : u = 0 :=
  letI := h.contMDiffSMul
  QuasiHamiltonian.disjoint_of_ker
    (momentDeriv_infinitesimalAt ((h.contMDiff_momentMap x).mdifferentiableAt (by simp))
      fun g => h.momentMap_smul g x)
    (fun u hu => (h.kernel x u).1 hu) hu hau

/-- A space with a positive form, the moment map condition and no kernel of the two-form inside
the kernel of `dΦ` is quasi-Hamiltonian. -/
theorem isQuasiHamiltonian_of_disjoint (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (hsmul : ContMDiffSMul I J ∞ G M) (hσ : Manifold.IsSmoothForm J σ)
    (hΦ : ContMDiff J I ∞ Φ) (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hinv : ∀ g : G, Manifold.pullback J J (fun x : M => g • x) σ = σ)
    (hd : Manifold.extDeriv J σ = -Manifold.pullback J I Φ m.cartanThreeForm)
    (hmom : ∀ (x : M) (ξ : E) (w : TangentSpace J x),
      (σ x).toBilin (infinitesimalAt (G := G) I J x ξ) w =
        2⁻¹ * m.bilin ξ (momentDeriv I J Φ x w + adjointEquiv I (Φ x) (momentDeriv I J Φ x w)))
    (hdis : ∀ (x : M) (u : TangentSpace J x), (∀ w, (σ x).toBilin u w = 0) →
      momentDeriv I J Φ x u = 0 → u = 0) :
    IsQuasiHamiltonian J m σ Φ where
  contMDiffSMul := hsmul
  isSmoothForm := hσ
  contMDiff_momentMap := hΦ
  momentMap_smul := heq
  pullback_smul := hinv
  extDeriv_eq := hd
  apply_generatingVectorField ξ x v := by
    refine (hmom x ξ v).trans ?_
    rw [one_div]
    refine congrArg (2⁻¹ * ·) ((m.bilin_comm _ _).trans ?_)
    exact congrArg (m.bilin · ξ) (pullback_leftMaurerCartan_add_right Φ x v).symm
  kernel_eq x v :=
    QuasiHamiltonian.ker_iff_of_disjoint (m.bilin_eq_zero hm) (m.bilin_adjointEquiv (Φ x))
      (σ x).isAlt_toBilin (hmom x)
      (letI := hsmul
       momentDeriv_infinitesimalAt ((hΦ x).mdifferentiableAt (by simp)) fun g => heq g x)
      (hdis x) v

end LieGroup

end
