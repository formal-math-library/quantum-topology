import Canon.Lemmas.Bordism.FlatDifferential
import Canon.Lemmas.Gauge.AdjointDeriv
import Canon.Lemmas.Gauge.CurvatureEquivariant

/-!
# The connections on a trivial bundle are the one-forms on the base

A connection on the trivial principal bundle `M × G` over a manifold is the same as a smooth
one-form on `M` with values in the Lie algebra of `G`: its restriction to the section `x ↦ (x, 1)`.
The same holds on every smooth principal bundle with a global section.

## Main results

* `PrincipalBundle.existsUnique_isConnection_section`: a form on the base is smooth if and only if
  it is the pull-back by the section of exactly one connection.
* `PrincipalBundle.existsUnique_isConnection_trivial`: the case of the trivial bundle.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace PrincipalBundle

section Section

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {Q : PrincipalBundle.{u} G B} [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]
  (hQ : Q.IsSmooth IB I IQ) {τ : Q.E → G}

include hQ

/-- Two connections with the same pull-back by a smooth section are equal. -/
theorem IsConnection.eq_of_section (hτ : ContMDiff IQ I ∞ τ)
    (hτg : ∀ (g : G) (x : Q.E), τ (op g • x) = τ x * g)
    {Θ Θ' : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Q.IsConnection I IQ hQ Θ) (hΘ' : Q.IsConnection I IQ hQ Θ')
    {s : B → Q.E} (hs : ContMDiff IB IQ ∞ s) (hsec : ∀ b, Q.proj (s b) = b)
    (hτs : ∀ b, τ (s b) = 1)
    (h : ∀ (b : B) (v : TangentSpace IB b),
      Θ (s b) (mfderiv IB IQ s b v) = Θ' (s b) (mfderiv IB IQ s b v)) : Θ = Θ' := by
  have h0 := isConnection_trivializationForm hQ hτ hτg
  have hmem : (Θ -ᵥ Θ') +ᵥ trivializationForm I IQ τ ∈ Q.connections I IQ hQ := by
    have := (Q.connections I IQ hQ).smul_vsub_vadd_mem 1 (p₁ := Θ) (p₂ := Θ') hΘ hΘ' h0
    rwa [one_smul] at this
  have e := eq_trivializationForm hQ hτ hτg hmem hs hsec hτs fun b v => by
    have h1 := trivializationForm_mfderiv_eq_zero hτ hτs
      ((hs.mdifferentiableAt (by simp)) : MDifferentiableAt IB IQ s b) v
    show Θ (s b) (mfderiv IB IQ s b v) - Θ' (s b) (mfderiv IB IQ s b v) +
      trivializationForm I IQ τ (s b) (mfderiv IB IQ s b v) = 0
    rw [h b v, sub_self, zero_add, h1]
  exact sub_eq_zero.1 (add_eq_right.1 e)

omit hQ in
/-- The form on the total space that a form `A` on the base gives: `Ad (τ p)⁻¹ (A (dπ v))`. -/
private def baseForm (τ : Q.E → G) (A : ∀ b : B, TangentSpace IB b →L[ℝ] GroupLieAlgebra I G)
    (p : Q.E) : TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G :=
  LieGroup.adjoint I G (τ p)⁻¹ ∘L A (Q.proj p) ∘L mfderiv IQ IB Q.proj p

/-- A smooth form on the base is the pull-back of a connection by the section. -/
private theorem isConnection_baseForm (hτ : ContMDiff IQ I ∞ τ)
    (hτg : ∀ (g : G) (x : Q.E), τ (op g • x) = τ x * g)
    {A : ∀ b : B, TangentSpace IB b →L[ℝ] GroupLieAlgebra I G}
    (hA : ContMDiff IB.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle IB B ↦ @id E (A v.1 v.2)) :
    Q.IsConnection I IQ hQ (trivializationForm I IQ τ + baseForm τ A) := by
  have h0 := isConnection_trivializationForm hQ hτ hτg
  have hπ : MDifferentiable IQ IB Q.proj := hQ.contMDiff_proj.mdifferentiable (by simp)
  have hA' : ∀ (b b' : B) (_ : b = b') (c : EB), (A b c : E) = A b' c := by
    rintro b _ rfl c
    rfl
  refine ⟨?_, fun g p v ↦ ?_, fun p ξ ↦ ?_⟩
  · refine h0.contMDiff.add ?_
    exact (LieGroup.contMDiff_adjoint_apply I).comp
      (((hτ.comp (Bundle.contMDiff_proj (TangentSpace IQ))).inv).prodMk
        (hA.comp (hQ.contMDiff_proj.contMDiff_tangentMap le_rfl)))
  · have hg : MDifferentiable IQ IQ (fun q : Q.E ↦ op g • q) :=
      (hQ.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
    have e1 := mfderiv_comp_apply_of_eq (g := Q.proj) (f := fun q : Q.E ↦ op g • q) p
      (hπ (op g • p)) (hg p) rfl v
    have e2 : (Q.proj ∘ fun q : Q.E ↦ op g • q) = Q.proj := funext fun q ↦ Q.proj_smul (op g) q
    rw [e2] at e1
    have e3 : baseForm (I := I) τ A (op g • p) (mfderiv IQ IQ (fun q : Q.E ↦ op g • q) p v) =
        LieGroup.adjoint I G g⁻¹ (baseForm τ A p v) := by
      show LieGroup.adjoint I G (τ (op g • p))⁻¹ (A (Q.proj (op g • p))
        (mfderiv IQ IB Q.proj (op g • p) (mfderiv IQ IQ (fun q : Q.E ↦ op g • q) p v))) =
        LieGroup.adjoint I G g⁻¹ (LieGroup.adjoint I G (τ p)⁻¹ (A (Q.proj p)
          (mfderiv IQ IB Q.proj p v)))
      rw [← LieGroup.adjoint_mul_apply, ← mul_inv_rev, ← hτg]
      exact congrArg (LieGroup.adjoint I G (τ (op g • p))⁻¹)
        ((hA' _ _ (Q.proj_smul (op g) p) _).trans
          (congrArg (fun c : EB ↦ (A (Q.proj p) c : E)) e1.symm))
    exact (congrArg₂ (· + ·) (h0.equivariant g p v) e3).trans (map_add _ _ _).symm
  · have ho : MDifferentiable I IQ (fun a : G ↦ op a • p) :=
      (hQ.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
    have e1 := mfderiv_comp_apply_of_eq (g := Q.proj) (f := fun a : G ↦ op a • p) 1
      (hπ p) (ho 1) (by simp) ξ
    have e2 : (Q.proj ∘ fun a : G ↦ op a • p) = fun _ ↦ Q.proj p :=
      funext fun a ↦ Q.proj_smul (op a) p
    rw [e2, mfderiv_const] at e1
    have e3 : baseForm (I := I) τ A p (mfderiv I IQ (fun a : G ↦ op a • p) 1 ξ) = 0 :=
      (congrArg (fun c : EB ↦ LieGroup.adjoint I G (τ p)⁻¹ (A (Q.proj p) c)) e1.symm).trans
        ((congrArg (LieGroup.adjoint I G (τ p)⁻¹) (map_zero (A (Q.proj p)))).trans (map_zero _))
    exact (congrArg₂ (· + ·) (h0.vertical p ξ) e3).trans (add_zero ξ)

/-- **Connections on a principal bundle with a section are the one-forms on the base.** Let `s` be
a smooth section of a smooth principal bundle and `τ` the coordinate in the group with `τ ∘ s = 1`.
A form on the base with values in the Lie algebra is smooth if and only if it is the pull-back by
`s` of a connection, and of one connection only. -/
theorem existsUnique_isConnection_section (hτ : ContMDiff IQ I ∞ τ)
    (hτg : ∀ (g : G) (x : Q.E), τ (op g • x) = τ x * g)
    {s : B → Q.E} (hs : ContMDiff IB IQ ∞ s) (hsec : ∀ b, Q.proj (s b) = b)
    (hτs : ∀ b, τ (s b) = 1) (A : ∀ b : B, TangentSpace IB b →L[ℝ] GroupLieAlgebra I G) :
    ContMDiff IB.tangent 𝓘(ℝ, E) ∞ (fun v : TangentBundle IB B ↦ @id E (A v.1 v.2)) ↔
      ∃! Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G,
        Q.IsConnection I IQ hQ Θ ∧
          ∀ (b : B) (v : TangentSpace IB b), Θ (s b) (mfderiv IB IQ s b v) = A b v := by
  have hsd : MDifferentiable IB IQ s := hs.mdifferentiable (by simp)
  constructor
  · intro hA
    have hΘ := isConnection_baseForm hQ hτ hτg hA
    have key : ∀ (b : B) (v : TangentSpace IB b),
        trivializationForm I IQ τ (s b) (mfderiv IB IQ s b v) +
          baseForm τ A (s b) (mfderiv IB IQ s b v) = A b v := by
      intro b v
      have hA' : ∀ (b b' : B) (_ : b = b') (c : EB), (A b c : E) = A b' c := by
        rintro b _ rfl c
        rfl
      have hA1 : ∀ c : GroupLieAlgebra I G, LieGroup.adjoint I G (τ (s b))⁻¹ c = c := by
        intro c
        have e : (fun h : G ↦ (τ (s b))⁻¹ * h * (τ (s b))⁻¹⁻¹) = id := by
          funext h
          simp [hτs]
        show mfderiv I I (fun h : G ↦ (τ (s b))⁻¹ * h * (τ (s b))⁻¹⁻¹) 1 c = c
        rw [e, mfderiv_id]
        rfl
      have e1 := mfderiv_comp_apply_of_eq (g := Q.proj) (f := s) b
        (hQ.contMDiff_proj.mdifferentiableAt (by simp)) (hsd b) rfl v
      rw [show Q.proj ∘ s = id from funext hsec, mfderiv_id] at e1
      have e2 : baseForm (I := I) τ A (s b) (mfderiv IB IQ s b v) = A b v :=
        (hA1 _).trans ((congrArg (fun c : EB ↦ (A (Q.proj (s b)) c : E)) e1.symm).trans
          (hA' _ _ (hsec b) v))
      exact (congrArg₂ (· + ·) (trivializationForm_mfderiv_eq_zero hτ hτs (hsd b) v) e2).trans
        (zero_add _)
    exact ⟨_, ⟨hΘ, key⟩, fun Θ' h' ↦ h'.1.eq_of_section hQ hτ hτg hΘ hs hsec hτs
      fun b v ↦ (h'.2 b v).trans (key b v).symm⟩
  · rintro ⟨Θ, ⟨hΘ, h⟩, -⟩
    exact (hΘ.contMDiff.comp (hs.contMDiff_tangentMap le_rfl)).congr fun v ↦ (h v.1 v.2).symm

end Section

section Trivial

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M G : Type u} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] [TopologicalSpace G] [ChartedSpace H G] [Group G] [ContinuousMul G]
  [LieGroup I ∞ G]

attribute [local instance] trivialChartedSpace isManifold_trivial

/-- **Connections on the trivial bundle are the one-forms on the base.** A one-form `A` on a
manifold `M` with values in the Lie algebra of a Lie group `G` is smooth if and only if there is
exactly one connection on the trivial bundle `M × G` whose value at `(x, 1)` on `(u, 0)` is
`A x u`. -/
theorem existsUnique_isConnection_trivial
    (A : ∀ x : M, TangentSpace IM x →L[ℝ] GroupLieAlgebra I G) :
    ContMDiff IM.tangent 𝓘(ℝ, E) ∞ (fun v : TangentBundle IM M ↦ @id E (A v.1 v.2)) ↔
      ∃! Θ : ∀ p : (trivial M G).E, TangentSpace (IM.prod I) p →L[ℝ] GroupLieAlgebra I G,
        (trivial M G).IsConnection I (IM.prod I) (isSmooth_trivial IM I M G) Θ ∧
          ∀ (x : M) (u : EM), Θ ((x, 1) : M × G) ((u, 0) : EM × E) = A x u := by
  have hs : ContMDiff IM (IM.prod I) ∞ fun x : M ↦ ((x, 1) : M × G) :=
    contMDiff_id.prodMk contMDiff_const
  have hd : ∀ (x : M) (u : TangentSpace IM x),
      (mfderiv IM (IM.prod I) (fun x : M ↦ ((x, 1) : M × G)) x u : EM × E) = (u, 0) := by
    intro x u
    have e := mfderiv_prodMk (I := IM) (I' := IM) (I'' := I) (f := fun x : M ↦ x)
      (g := fun _ : M ↦ (1 : G)) (x := x) mdifferentiableAt_id mdifferentiableAt_const
    refine (congrArg (fun L : EM →L[ℝ] EM × E ↦ L u) e).trans ?_
    exact Prod.ext (congrArg (fun L : EM →L[ℝ] EM ↦ L u) mfderiv_id)
      (congrArg (fun L : EM →L[ℝ] E ↦ L u) mfderiv_const)
  refine (existsUnique_isConnection_section (isSmooth_trivial IM I M G)
    (τ := fun p : M × G ↦ p.2) contMDiff_snd (fun _ _ ↦ rfl) (s := fun x : M ↦ ((x, 1) : M × G))
    hs (fun _ ↦ rfl) (fun _ ↦ rfl) A).trans (existsUnique_congr fun Θ ↦ and_congr_right fun _ ↦
      forall₂_congr fun x u ↦ ?_)
  exact Eq.congr_left (congrArg (fun c : EM × E ↦ (Θ ((x, 1) : M × G) c : E)) (hd x u))

end Trivial

end PrincipalBundle
