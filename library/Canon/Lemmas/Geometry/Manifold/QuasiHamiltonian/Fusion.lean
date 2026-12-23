import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.MomentDeriv
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Product
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Local

/-!
# The fusion form pointwise

The values of the fusion form, its invariance under the diagonal action and, for internal fusion,
the moment map condition and the non-degeneracy.

## Main results

* `LieGroup.fusionForm_toBilin`, `LieGroup.pullback_smul_fusionForm`.
* `LieGroup.fusion_infinitesimalAt`, `LieGroup.fusion_moment_apply`,
  `LieGroup.fusion_disjoint_apply`: internal fusion of a `G × G × G'`-space.
-/

open Set Function
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  {m : OrthogonalStructure I G} {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
  {Φ₁ Φ₂ : M → G}

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [LieGroup I ∞ G] in
/-- The pullback of the left Maurer–Cartan form on one vector. -/
theorem pullback_leftMaurerCartan_eq_momentDeriv (Φ : M → G) (x : M) (v : TangentSpace J x) :
    (Manifold.pullback J I Φ (leftMaurerCartan I) x ![v] : E) = momentDeriv I J Φ x v := by
  have h1 : (fun i => mfderiv J I Φ x (![v] i)) = ![mfderiv J I Φ x v] :=
    funext fun i => by fin_cases i; rfl
  rw [Manifold.pullback_apply, h1]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] in
/-- The pullback of the right Maurer–Cartan form on one vector. -/
theorem pullback_rightMaurerCartan_eq_adjointEquiv (Φ : M → G) (x : M) (v : TangentSpace J x) :
    (Manifold.pullback J I Φ (rightMaurerCartan I) x ![v] : E) =
      adjointEquiv I (Φ x) (momentDeriv I J Φ x v) := by
  have h1 : (fun i => mfderiv J I Φ x (![v] i)) = ![mfderiv J I Φ x v] :=
    funext fun i => by fin_cases i; rfl
  rw [Manifold.pullback_apply, h1]
  exact rightMaurerCartan_eq_adjointRep (Φ x) (mfderiv J I Φ x v)

/-- The fusion form on two vectors. -/
theorem fusionForm_toBilin (x : M) (u w : TangentSpace J x) :
    (m.fusionForm J σ Φ₁ Φ₂ x).toBilin u w = (σ x).toBilin u w +
      2⁻¹ * (m.bilin (momentDeriv I J Φ₁ x u) (adjointEquiv I (Φ₂ x) (momentDeriv I J Φ₂ x w)) -
        m.bilin (momentDeriv I J Φ₁ x w) (adjointEquiv I (Φ₂ x) (momentDeriv I J Φ₂ x u))) := by
  simp only [ContinuousAlternatingMap.toBilin_apply, OrthogonalStructure.fusionForm]
  rw [← one_div]
  show σ x ![u, w] + 1 / 2 * Manifold.wedgeOne J m.formCLM _ _ x ![u, w] = _
  rw [Manifold.wedgeOne_apply_one, OrthogonalStructure.formCLM_apply,
    OrthogonalStructure.formCLM_apply, pullback_leftMaurerCartan_eq_momentDeriv,
    pullback_leftMaurerCartan_eq_momentDeriv, pullback_rightMaurerCartan_eq_adjointEquiv,
    pullback_rightMaurerCartan_eq_adjointEquiv]

omit [IsManifold J ∞ M] in
/-- Two two-forms with the same bilinear map are equal. -/
theorem eq_of_toBilin_eq {s t : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ x u w, (s x).toBilin u w = (t x).toBilin u w) : s = t :=
  funext fun x => ContinuousAlternatingMap.ext_fin_two (h x)

omit [IsManifold J ∞ M] in
/-- The pullback of a two-form on two vectors. -/
theorem pullback_toBilin (f : M → M) (s : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (u w : TangentSpace J x) : (Manifold.pullback J J f s x).toBilin u w =
      (s (f x)).toBilin (mfderiv J J f x u) (mfderiv J J f x w) := by
  have h1 : (fun i => mfderiv J J f x (![u, w] i)) = ![mfderiv J J f x u, mfderiv J J f x w] :=
    funext fun i => by fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.toBilin_apply, Manifold.pullback_apply, h1]
  rfl

/-- For an action that conjugates both maps by the same element, the fusion form of an invariant
form is invariant. -/
theorem pullback_smul_fusionForm {g : G} {f : M → M}
    (hσ : Manifold.pullback J J f σ = σ) (hf : ∀ x, MDifferentiableAt J J f x)
    (hΦ₁ : ∀ x, MDifferentiableAt J I Φ₁ x) (hΦ₂ : ∀ x, MDifferentiableAt J I Φ₂ x)
    (h₁ : ∀ x, Φ₁ (f x) = g * Φ₁ x * g⁻¹) (h₂ : ∀ x, Φ₂ (f x) = g * Φ₂ x * g⁻¹) :
    Manifold.pullback J J f (m.fusionForm J σ Φ₁ Φ₂) = m.fusionForm J σ Φ₁ Φ₂ := by
  have key : ∀ {Φ : M → G}, (∀ x, MDifferentiableAt J I Φ x) → (∀ x, Φ (f x) = g * Φ x * g⁻¹) →
      ∀ x v, momentDeriv I J Φ (f x) (mfderiv J J f x v) =
        adjointEquiv I g (momentDeriv I J Φ x v) := fun {Φ} hd h x v => by
    rw [← momentDeriv_comp (hd _) (hf x) v, show Φ ∘ f = fun y => g * Φ y * g⁻¹ from funext h]
    have hc := momentDeriv_mul (J := J) (Φ := fun y => g * Φ y) (Ψ := fun _ => g⁻¹)
      ((mdifferentiableAt_const_mul g _).comp x (hd x)) mdifferentiableAt_const v
    have hc' := momentDeriv_mul (J := J) (Φ := fun _ => g) (Ψ := Φ) mdifferentiableAt_const
      (hd x) v
    rw [momentDeriv_const, map_zero, zero_add] at hc'
    rw [hc, hc', momentDeriv_const, add_zero, adjointEquiv_symm_apply, inv_inv]
    rfl
  refine eq_of_toBilin_eq fun x u w => ?_
  have hs := congrArg (fun s : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ =>
    (s x).toBilin u w) hσ
  simp only [pullback_toBilin] at hs
  rw [pullback_toBilin, fusionForm_toBilin, fusionForm_toBilin, key hΦ₁ h₁, key hΦ₁ h₁,
    key hΦ₂ h₂, key hΦ₂ h₂, hs, h₂ x]
  have hA : ∀ z : E, adjointEquiv I (g * Φ₂ x * g⁻¹) (adjointEquiv I g z) =
      adjointEquiv I g (adjointEquiv I (Φ₂ x) z) := fun z =>
    (adjointRep_mul (g * Φ₂ x * g⁻¹) g z).symm.trans
      ((congrArg (fun k : G => adjointRep I k z) (inv_mul_cancel_right _ _)).trans
        (adjointRep_mul g (Φ₂ x) z))
  rw [hA, hA, m.bilin_adjointEquiv, m.bilin_adjointEquiv]

section Internal

variable {E' H' G' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace G']
  [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  {m' : OrthogonalStructure I' G'} {Φ₃ : M → G'} [MulAction (G × G × G') M]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [FiniteDimensional ℝ E'] [LieGroup I' ∞ G'] in
variable (I I') in
/-- The homomorphism `(g, h) ↦ (g, g, h)` of internal fusion has derivative
`(X, Y) ↦ (X, X, Y)` at the identity. -/
theorem hasMFDerivAt_fusionHom :
    HasMFDerivAt (I.prod I') (I.prod (I.prod I'))
      ((MonoidHom.fst G G').prod ((MonoidHom.fst G G').prod (MonoidHom.snd G G'))) 1
      ((ContinuousLinearMap.fst ℝ E E').prod ((ContinuousLinearMap.fst ℝ E E').prod
        (ContinuousLinearMap.snd ℝ E E'))) :=
  (hasMFDerivAt_fst (I := I) (I' := I') 1).prodMk
    ((hasMFDerivAt_fst (I := I) (I' := I') 1).prodMk (hasMFDerivAt_snd (I := I) (I' := I') 1))

variable [ContMDiffSMul (I.prod (I.prod I')) J ∞ (G × G × G') M]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [FiniteDimensional ℝ E'] [LieGroup I' ∞ G']
  [IsManifold J ∞ M] in
variable (I I' J) in
/-- The generating field of the diagonal action as the sum over the three factors. -/
theorem fusion_infinitesimalAt (x : M) (X : E) (Y : E') :
    letI : MulAction (G × G') M := MulAction.compHom M
      ((MonoidHom.fst G G').prod ((MonoidHom.fst G G').prod (MonoidHom.snd G G')))
    infinitesimalAt (G := G × G') (I.prod I') J x (X, Y) =
      infinitesimalAt (G := G × G × G') (I.prod (I.prod I')) J x (X, 0, 0) +
        infinitesimalAt (G := G × G × G') (I.prod (I.prod I')) J x (0, X, 0) +
        infinitesimalAt (G := G × G × G') (I.prod (I.prod I')) J x (0, 0, Y) := by
  let _ : MulAction (G × G') M := MulAction.compHom M
    ((MonoidHom.fst G G').prod ((MonoidHom.fst G G').prod (MonoidHom.snd G G')))
  rw [← map_add, ← map_add, infinitesimalAt_apply, infinitesimalAt_apply,
    generatingVectorField_compHom _ (hasMFDerivAt_fusionHom I I').mdifferentiableAt,
    (hasMFDerivAt_fusionHom I I').mfderiv]
  congr 1
  show ((X, X, Y) : E × E × E') = _
  simp

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ M] [MulAction (G × G × G') M]
  [ContMDiffSMul (I.prod (I.prod I')) J ∞ (G × G × G') M] in
/-- The map `a` of the triple moment map. -/
theorem fusion_momentDeriv (hΦ₁ : ContMDiff J I ∞ Φ₁) (hΦ₂ : ContMDiff J I ∞ Φ₂)
    (hΦ₃ : ContMDiff J I' ∞ Φ₃) (x : M) (v : TangentSpace J x) :
    momentDeriv (I.prod (I.prod I')) J (fun x => (Φ₁ x, Φ₂ x, Φ₃ x)) x v =
      (momentDeriv I J Φ₁ x v, momentDeriv I J Φ₂ x v, momentDeriv I' J Φ₃ x v) := by
  have d₂ := (hΦ₂ x).mdifferentiableAt (n := ∞) (by simp)
  have d₃ := (hΦ₃ x).mdifferentiableAt (n := ∞) (by simp)
  rw [momentDeriv_prodMk ((hΦ₁ x).mdifferentiableAt (by simp)) (d₂.prodMk d₃),
    momentDeriv_prodMk d₂ d₃]

variable (h : IsQuasiHamiltonian J (m.prod (m.prod m')) σ (fun x => (Φ₁ x, Φ₂ x, Φ₃ x)))
  (hΦ₁ : ContMDiff J I ∞ Φ₁) (hΦ₂ : ContMDiff J I ∞ Φ₂) (hΦ₃ : ContMDiff J I' ∞ Φ₃)

include h hΦ₁ hΦ₂ hΦ₃

/-- The map `a` on the generating fields of the three factors. -/
theorem fusion_momentDeriv_infinitesimalAt (x : M) (X Y : E) (Z : E') :
    let u := infinitesimalAt (G := G × G × G') (I.prod (I.prod I')) J x (X, Y, Z)
    momentDeriv I J Φ₁ x u = (adjointEquiv I (Φ₁ x)).symm X - X ∧
      momentDeriv I J Φ₂ x u = (adjointEquiv I (Φ₂ x)).symm Y - Y ∧
      momentDeriv I' J Φ₃ x u = (adjointEquiv I' (Φ₃ x)).symm Z - Z := by
  intro u
  have h' := momentDeriv_infinitesimalAt (I := I.prod (I.prod I'))
    ((h.contMDiff_momentMap x).mdifferentiableAt (by simp))
    (fun g => h.momentMap_smul g x) ((X, Y, Z) : E × E × E')
  rw [fusion_momentDeriv hΦ₁ hΦ₂ hΦ₃, adjointEquiv_symm_apply] at h'
  have e := h'.trans (congrArg (fun z : E × E × E' => z - (X, Y, Z))
    ((adjointEquiv_prod ((Φ₁ x)⁻¹, (Φ₂ x)⁻¹, (Φ₃ x)⁻¹) (X, Y, Z)).trans
      (congrArg (Prod.mk _) (adjointEquiv_prod ((Φ₂ x)⁻¹, (Φ₃ x)⁻¹) (Y, Z)))))
  exact ⟨congrArg Prod.fst e, congrArg (fun z : E × E × E' => z.2.1) e,
    congrArg (fun z : E × E × E' => z.2.2) e⟩

omit [ContMDiffSMul (I.prod (I.prod I')) J ∞ (G × G × G') M] in
/-- The moment map condition of the three factors. -/
theorem fusion_moment_factors (x : M) (X Y : E) (Z : E') (w : TangentSpace J x) :
    (σ x).toBilin (infinitesimalAt (G := G × G × G') (I.prod (I.prod I')) J x (X, Y, Z)) w =
      2⁻¹ * (m.bilin X (momentDeriv I J Φ₁ x w + adjointEquiv I (Φ₁ x) (momentDeriv I J Φ₁ x w)) +
        (m.bilin Y (momentDeriv I J Φ₂ x w + adjointEquiv I (Φ₂ x) (momentDeriv I J Φ₂ x w)) +
          m'.bilin Z (momentDeriv I' J Φ₃ x w +
            adjointEquiv I' (Φ₃ x) (momentDeriv I' J Φ₃ x w)))) := by
  rw [h.moment x ((X, Y, Z) : E × E × E') w, fusion_momentDeriv hΦ₁ hΦ₂ hΦ₃,
    adjointEquiv_prod, adjointEquiv_prod]
  rfl

/-- The moment map condition for the diagonal action, the fusion form and `(Φ₁Φ₂, Φ₃)`. -/
theorem fusion_moment_apply (x : M) (ξ : E × E') (w : TangentSpace J x) :
    letI : MulAction (G × G') M := MulAction.compHom M
      ((MonoidHom.fst G G').prod ((MonoidHom.fst G G').prod (MonoidHom.snd G G')))
    (m.fusionForm J σ Φ₁ Φ₂ x).toBilin (infinitesimalAt (G := G × G') (I.prod I') J x ξ) w =
      2⁻¹ * (m.prod m').bilin ξ (momentDeriv (I.prod I') J (fun x => (Φ₁ x * Φ₂ x, Φ₃ x)) x w +
        adjointEquiv (I.prod I') (Φ₁ x * Φ₂ x, Φ₃ x)
          (momentDeriv (I.prod I') J (fun x => (Φ₁ x * Φ₂ x, Φ₃ x)) x w)) := by
  obtain ⟨X, Y⟩ := ξ
  have d₁ := (hΦ₁ x).mdifferentiableAt (n := ∞) (by simp)
  have d₂ := (hΦ₂ x).mdifferentiableAt (n := ∞) (by simp)
  have d₃ := (hΦ₃ x).mdifferentiableAt (n := ∞) (by simp)
  have d₁₂ : MDifferentiableAt J I (fun y => Φ₁ y * Φ₂ y) x :=
    ((hΦ₁ x).mul (hΦ₂ x)).mdifferentiableAt (by simp)
  let vv := infinitesimalAt (G := G × G × G') (I.prod (I.prod I')) J x
  let v₁ : E →ₗ[ℝ] TangentSpace J x := vv ∘ₗ LinearMap.inl ℝ E (E × E')
  let v₂ : E →ₗ[ℝ] TangentSpace J x :=
    vv ∘ₗ LinearMap.inr ℝ E (E × E') ∘ₗ LinearMap.inl ℝ E E'
  let v₃ : E' →ₗ[ℝ] TangentSpace J x :=
    vv ∘ₗ LinearMap.inr ℝ E (E × E') ∘ₗ LinearMap.inr ℝ E E'
  have ha := fun X Y Z => fusion_momentDeriv_infinitesimalAt h hΦ₁ hΦ₂ hΦ₃ x X Y Z
  have hb := fun X Y Z w => fusion_moment_factors h hΦ₁ hΦ₂ hΦ₃ x X Y Z w
  have e₁ := QuasiHamiltonian.fusion_moment (B := m.bilin) (v₁ := v₁) (v₂ := v₂)
    (a₁ := momentDeriv I J Φ₁ x) (a₂ := momentDeriv I J Φ₂ x) m.bilin_comm
    (m.bilin_adjointEquiv (Φ₁ x)) (m.bilin_adjointEquiv (Φ₂ x))
    (fun ξ w => (hb ξ 0 0 w).trans (by simp)) (fun ξ w => (hb 0 ξ 0 w).trans (by simp))
    (fun ξ => (ha ξ 0 0).1) (fun ξ => (ha 0 ξ 0).1.trans (by rw [map_zero, sub_zero]))
    (fun ξ => (ha ξ 0 0).2.1.trans (by rw [map_zero, sub_zero])) (fun ξ => (ha 0 ξ 0).2.1)
    (fusionForm_toBilin (m := m) (σ := σ) x) X w
  have e₃ := QuasiHamiltonian.fusion_moment_other (B := m.bilin) (C := m'.bilin) (v₃ := v₃)
    (A₃ := adjointEquiv I' (Φ₃ x)) (a₃ := momentDeriv I' J Φ₃ x) (A₂ := adjointEquiv I (Φ₂ x))
        (a₁ := momentDeriv I J Φ₁ x) (a₂ := momentDeriv I J Φ₂ x)
    (fun η w => (hb 0 0 η w).trans (by simp))
    (fun η => (ha 0 0 η).1.trans (by rw [map_zero, sub_zero]))
        (fun η => (ha 0 0 η).2.1.trans (by rw [map_zero, sub_zero]))
    (fusionForm_toBilin (m := m) (σ := σ) x) Y w
  rw [fusion_infinitesimalAt I J I', map_add, LinearMap.add_apply, momentDeriv_prodMk d₁₂ d₃,
    momentDeriv_mul d₁ d₂, adjointEquiv_prod, OrthogonalStructure.bilin_prod, mul_add]
  refine congrArg₂ (fun a b : ℝ => a + b) (e₁.trans ?_) e₃
  have hmul : ∀ z : E, adjointEquiv I (Φ₁ x * Φ₂ x) z =
      adjointEquiv I (Φ₁ x) (adjointEquiv I (Φ₂ x) z) := fun z => adjointRep_mul _ _ z
  simp only [hmul]
  rfl

/-- The fused form has no kernel inside the kernel of `d(Φ₁Φ₂, Φ₃)`. -/
theorem fusion_disjoint_apply (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (x : M) (u : TangentSpace J x) (hu : ∀ w, (m.fusionForm J σ Φ₁ Φ₂ x).toBilin u w = 0)
    (hau : momentDeriv (I.prod I') J (fun x => (Φ₁ x * Φ₂ x, Φ₃ x)) x u = 0) : u = 0 := by
  have d₁ := (hΦ₁ x).mdifferentiableAt (n := ∞) (by simp)
  have d₂ := (hΦ₂ x).mdifferentiableAt (n := ∞) (by simp)
  have d₃ := (hΦ₃ x).mdifferentiableAt (n := ∞) (by simp)
  have d₁₂ : MDifferentiableAt J I (fun y => Φ₁ y * Φ₂ y) x :=
    ((hΦ₁ x).mul (hΦ₂ x)).mdifferentiableAt (by simp)
  rw [momentDeriv_prodMk d₁₂ d₃, momentDeriv_mul d₁ d₂] at hau
  let vv := infinitesimalAt (G := G × G × G') (I.prod (I.prod I')) J x
  have ha := fun X Y Z => fusion_momentDeriv_infinitesimalAt h hΦ₁ hΦ₂ hΦ₃ x X Y Z
  have hb := fun X Y Z w => fusion_moment_factors h hΦ₁ hΦ₂ hΦ₃ x X Y Z w
  refine QuasiHamiltonian.fusion_disjoint (B := m.bilin) (A₁ := adjointEquiv I (Φ₁ x))
    (A₂ := adjointEquiv I (Φ₂ x)) (A₃ := adjointEquiv I' (Φ₃ x))
    (v₁ := vv ∘ₗ LinearMap.inl ℝ E (E × E'))
    (v₂ := vv ∘ₗ LinearMap.inr ℝ E (E × E') ∘ₗ LinearMap.inl ℝ E E')
    (v₃ := vv ∘ₗ LinearMap.inr ℝ E (E × E') ∘ₗ LinearMap.inr ℝ E E')
    (a₁ := momentDeriv I J Φ₁ x) (a₂ := momentDeriv I J Φ₂ x) (a₃ := momentDeriv I' J Φ₃ x)
    m.bilin_comm (m.bilin_eq_zero hm)
    (m.bilin_adjointEquiv (Φ₁ x)) (m.bilin_adjointEquiv (Φ₂ x)) (σ x).isAlt_toBilin
    (fun ξ w => (hb ξ 0 0 w).trans (by simp)) (fun ξ w => (hb 0 ξ 0 w).trans (by simp))
    (fun ξ => (ha ξ 0 0).1) (fun ξ => (ha 0 ξ 0).1.trans (by rw [map_zero, sub_zero]))
    (fun ξ => (ha ξ 0 0).2.1.trans (by rw [map_zero, sub_zero])) (fun ξ => (ha 0 ξ 0).2.1)
    (fun ξ => (ha ξ 0 0).2.2.trans (by rw [map_zero, sub_zero]))
        (fun ξ => (ha 0 ξ 0).2.2.trans (by rw [map_zero, sub_zero]))
    (fun η => (ha 0 0 η).2.2) (fun u hu => ?_) (fusionForm_toBilin (m := m) (σ := σ) x) hu
    (congrArg Prod.fst hau) (congrArg Prod.snd hau)
  obtain ⟨ξ, hξ, he⟩ := (h.kernel x u).1 hu
  obtain ⟨X, Y, Z⟩ := ξ
  have e := ((adjointEquiv_prod (Φ₁ x, Φ₂ x, Φ₃ x) (X, Y, Z)).trans
    (congrArg (Prod.mk _) (adjointEquiv_prod (Φ₂ x, Φ₃ x) (Y, Z)))).symm.trans hξ
  refine ⟨X, Y, Z, congrArg Prod.fst e, congrArg (fun z : E × E × E' => z.2.1) e,
    congrArg (fun z : E × E × E' => z.2.2) e, ?_⟩
  rw [← he]
  show vv (X, 0, 0) + vv (0, Y, 0) + vv (0, 0, Z) = _
  rw [← map_add, ← map_add]
  exact congrArg vv (by simp)

end Internal

end LieGroup

end
