/-
The Chern–Simons three-form of a connection without the integral over the segment.
-/
import Canon.Lemmas.ChernSimons.Universal.PrimitiveForm
import Canon.Lemmas.FurtherTheory.ChernSimons.TotalSpace
import Canon.Lemmas.Gauge.HyperplaneFlat

/-!
# The Chern–Simons three-form written out

The Chern–Simons three-form of a connection is an integral along a segment. Pulled back by a
smooth map to the total space it is `⟨A ∧ dA⟩ + ⅓ ⟨A ∧ [A ∧ A]⟩`, with `A` the pullback of the
connection.

## Main results

* `ChernSimons.Universal.primitiveForm_apply`: the values of `⟨A ∧ dA⟩ + ⅓ ⟨A ∧ [A ∧ A]⟩` through
  the curvature.
* `PrincipalBundle.pullback_chernSimonsForm_eq_primitiveForm`: the formula.
* `PrincipalBundle.isSmoothForm_pullback_chernSimonsForm`: the pullback is smooth.
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ F HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold J ∞ X]

/-- The form `dA + ⅓ [A ∧ A]` on two vectors, through the curvature. -/
theorem primitiveCurvature_eq (A : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v w : F) :
    primitiveCurvature J A x ![v, w] = @id E (LieGroup.curvatureForm I J A x v w) -
      (3 : ℝ)⁻¹ • LieGroup.lieBracketCLM I G (A x v) (A x w) := by
  have h1 : primitiveCurvature J A x ![v, w] =
      Manifold.extDeriv J (LieGroup.oneForm A) x ![v, w] + (3 : ℝ)⁻¹ •
        (LieGroup.lieBracketCLM I G (A x v) (A x w) -
          LieGroup.lieBracketCLM I G (A x w) (A x v)) :=
    congrArg (fun e : E => Manifold.extDeriv J (LieGroup.oneForm A) x ![v, w] + (3 : ℝ)⁻¹ • e)
      (Manifold.wedgeOne_apply_one (LieGroup.lieBracketCLM I G) (LieGroup.oneForm A)
        (LieGroup.oneForm A) x v w)
  have key : ∀ d a b : E, d + (3 : ℝ)⁻¹ • (LieGroup.lieBracketCLM I G a b -
      LieGroup.lieBracketCLM I G b a) = d + LieGroup.lieBracketCLM I G a b -
        (3 : ℝ)⁻¹ • LieGroup.lieBracketCLM I G a b := fun d a b => by
    rw [lieBracketCLM_skew a b]
    module
  rw [h1, curvatureForm_eq_extDeriv]
  exact key _ _ _

/-- The form `⟨A ∧ dA⟩ + ⅓ ⟨A ∧ [A ∧ A]⟩` on three vectors, through the curvature. -/
theorem primitiveForm_apply (pol : LieGroup.InvariantQuadraticForm I G)
    (A : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X) (u v w : F) :
    primitiveForm J pol A x ![u, v, w] =
      pol.trCLM (A x u) (LieGroup.curvatureForm I J A x v w) -
        pol.trCLM (A x v) (LieGroup.curvatureForm I J A x u w) +
        pol.trCLM (A x w) (LieGroup.curvatureForm I J A x u v) -
      pol.trCLM (A x u) (LieGroup.lieBracketCLM I G (A x v) (A x w)) := by
  have h : primitiveForm J pol A x ![u, v, w] =
      pol.trCLM (A x u) (primitiveCurvature J A x ![v, w]) -
        pol.trCLM (A x v) (primitiveCurvature J A x ![u, w]) +
        pol.trCLM (A x w) (primitiveCurvature J A x ![u, v]) :=
    Manifold.wedgeOne_apply_two _ _ _ x u v w
  have key : ∀ a b c r s t : E,
      pol.trCLM a (r - (3 : ℝ)⁻¹ • LieGroup.lieBracketCLM I G b c) -
          pol.trCLM b (s - (3 : ℝ)⁻¹ • LieGroup.lieBracketCLM I G a c) +
          pol.trCLM c (t - (3 : ℝ)⁻¹ • LieGroup.lieBracketCLM I G a b) =
        pol.trCLM a r - pol.trCLM b s + pol.trCLM c t -
          pol.trCLM a (LieGroup.lieBracketCLM I G b c) := by
    intro a b c r s t
    have e1 : pol.trCLM b (LieGroup.lieBracketCLM I G a c) =
        -pol.trCLM a (LieGroup.lieBracketCLM I G b c) := by
      rw [trCLM_lie, lieBracketCLM_skew a b, map_neg, neg_apply, ← trCLM_lie]
    have e2 : pol.trCLM c (LieGroup.lieBracketCLM I G a b) =
        pol.trCLM a (LieGroup.lieBracketCLM I G b c) := by
      rw [trCLM_comm, ← trCLM_lie]
    simp only [map_sub, map_smul, smul_eq_mul]
    linear_combination (3 : ℝ)⁻¹ * e1 - (3 : ℝ)⁻¹ * e2
  rw [h, primitiveCurvature_eq, primitiveCurvature_eq, primitiveCurvature_eq]
  exact key _ _ _ _ _ _

end ChernSimons.Universal

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]

/-- The curvature of a multiple of a one-form. -/
theorem _root_.LieGroup.curvatureForm_const_smul (t : ℝ)
    (A : ∀ m : M, TangentSpace IM m →L[ℝ] GroupLieAlgebra I G) (m : M) (v w : EM) :
    @id E (LieGroup.curvatureForm I IM (fun m => t • A m) m v w) =
      t • Manifold.extDeriv IM (LieGroup.oneForm A) m ![v, w] +
        t ^ 2 • LieGroup.lieBracketCLM I G (A m v) (A m w) := by
  have h : LieGroup.oneForm (fun m => t • A m) = t • LieGroup.oneForm A := rfl
  rw [ChernSimons.Universal.curvatureForm_eq_extDeriv, h, Manifold.extDeriv_smul]
  have key : ∀ d a b : E, t • d + LieGroup.lieBracketCLM I G (t • a) (t • b) =
      t • d + t ^ 2 • LieGroup.lieBracketCLM I G a b := fun d a b => by
    simp only [map_smul, smul_apply, smul_smul, sq]
  exact key _ _ _

/-- The integral along the segment of a combination of `t` and `t ^ 2`. -/
theorem _root_.intervalIntegral_two_mul_add_sq (x y : ℝ) :
    ∫ t in (0 : ℝ)..1, 2 * (t * x + t ^ 2 * y) = x + 2 / 3 * y := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t ^ 2 * x + t ^ 3 * (2 / 3 * y)) (2 * (t * x + t ^ 2 * y)) t :=
    fun t _ => (((hasDerivAt_pow 2 t).mul_const x).add
      ((hasDerivAt_pow 3 t).mul_const (2 / 3 * y))).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  ring

/-- **The Chern–Simons three-form written out**: pulled back by a smooth map to the total space it
is `⟨A ∧ dA⟩ + ⅓ ⟨A ∧ [A ∧ A]⟩`, with `A` the pullback of the connection. -/
theorem pullback_chernSimonsForm_eq_primitiveForm {hP : P.IsSmooth IX I IP}
    (pol : LieGroup.invariantForms I G (1 + 1)) (Θ : P.connections I IP hP) {s : M → P.E}
    (hs : ContMDiff IM IP ∞ s) :
    pullback IM IP s (P.chernSimonsForm I IP pol Θ) =
      ChernSimons.Universal.primitiveForm IM pol fun m => Θ.1 (s m) ∘L mfderiv IM IP s m := by
  set A : ∀ m : M, TangentSpace IM m →L[ℝ] GroupLieAlgebra I G :=
    fun m => Θ.1 (s m) ∘L mfderiv IM IP s m with hA
  let S := LieGroup.universalConnectionSegment (𝒜 := ⊤)
    ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
    ⟨pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩
  have hΔ : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP.prod I)) ∞
      fun q : ℝ × M => (q.1, (s q.2, (1 : G))) :=
    contMDiff_fst.prodMk ((hs.comp contMDiff_snd).prodMk contMDiff_const)
  have hfam : (fun q : ℝ × M => S (q.1, (s q.2, (1 : G))) ∘L
      mfderiv (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP.prod I))
        (fun q : ℝ × M => (q.1, (s q.2, (1 : G)))) q) =
      LieGroup.familyForm fun t : ℝ => fun m => t • A m := by
    funext q
    refine ContinuousLinearMap.ext fun v => ?_
    exact (segment_cylinder_apply hP.contMDiff_smul Θ.1 hs q v).trans
      (LieGroup.familyForm_apply (fun t : ℝ => fun m => t • A m) q v).symm
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod IM).tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle (𝓘(ℝ, ℝ).prod IM) (ℝ × M) =>
        @id E (LieGroup.familyForm (fun t : ℝ => fun m => t • A m) v.1 v.2) := by
    rw [← hfam]
    exact (contMDiff_diagonalSegment Θ).comp (hΔ.contMDiff_tangentMap le_rfl)
  have hd := LieGroup.differentiableWithinAt_formInChart hsm
  have hW : pullback (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP.prod I))
      (fun q : ℝ × M => (q.1, (s q.2, (1 : G))))
      (LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod (IP.prod I)) pol S) =
      LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod IM) pol
        (LieGroup.familyForm fun t : ℝ => fun m => t • A m) := by
    rw [← hfam, LieGroup.chernWeilForm_comp_mfderiv hΔ pol fun r =>
      LieGroup.differentiableWithinAt_formInChart (contMDiff_diagonalSegment Θ) r]
  have hmix : ∀ (t : ℝ) (m : M) (v : EM),
      LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod IM)
        (LieGroup.familyForm fun t : ℝ => fun m => t • A m) (t, m) ((1, 0) : ℝ × EM)
        ((0, v) : ℝ × EM) = A m v := fun t m v => by
    refine LieGroup.curvatureForm_family_mixed _ (hd (t, m)) 1 v ?_
    have h : ∀ a : E, HasDerivAt (fun r : ℝ => (t + r • (1 : ℝ)) • a) a 0 := fun a => by
      have h1 : HasDerivAt (fun r : ℝ => t + r • (1 : ℝ)) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add t
      simpa using h1.smul_const a
    exact h _
  have hslice : ∀ (t : ℝ) (m : M) (v w : EM),
      LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod IM)
        (LieGroup.familyForm fun t : ℝ => fun m => t • A m) (t, m) ((0, v) : ℝ × EM)
        ((0, w) : ℝ × EM) = LieGroup.curvatureForm I IM (fun m => t • A m) m v w :=
      fun t m v w => by
    have hι : ContMDiff IM (𝓘(ℝ, ℝ).prod IM) ∞ fun m : M => (t, m) :=
      contMDiff_const.prodMk contMDiff_id
    have hm : ∀ (m : M) (u : EM), mfderiv IM (𝓘(ℝ, ℝ).prod IM) (fun m : M => (t, m)) m u =
        ((0, u) : ℝ × EM) := fun m u => by
      rw [mfderiv_prod_right]
      rfl
    have e : (fun m : M => LieGroup.familyForm (fun t : ℝ => fun m => t • A m) (t, m) ∘L
        mfderiv IM (𝓘(ℝ, ℝ).prod IM) (fun m : M => (t, m)) m) = fun m => t • A m := by
      funext m
      refine ContinuousLinearMap.ext fun u => ?_
      refine (LieGroup.familyForm_apply (fun t : ℝ => fun m => t • A m) (t, m) _).trans ?_
      exact congrArg (fun z : ℝ × EM => t • A m z.2) (hm m u)
    have h := LieGroup.curvatureForm_comp_mfderiv hι hd m v w
    rw [e] at h
    refine Eq.trans ?_ h.symm
    exact (congrArg₂ (fun a b : ℝ × EM => LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod IM)
      (LieGroup.familyForm fun t : ℝ => fun m => t • A m) (t, m) a b) (hm m v) (hm m w)).symm
  funext m
  refine ContinuousAlternatingMap.ext fun (v : Fin 3 → EM) => ?_
  refine (pullback_chernSimonsForm_eq_integral pol Θ hs m
    (intervalIntegrable_diagonalSegment pol Θ (s m)) v).trans ?_
  let τ : E →L[ℝ] E →L[ℝ] ℝ := LieGroup.InvariantQuadraticForm.trCLM pol
  let B : E →L[ℝ] E →L[ℝ] E := LieGroup.lieBracketCLM I G
  let a : Fin 3 → E := fun i => A m (v i)
  let d : Fin 3 → Fin 3 → E := fun i j =>
    Manifold.extDeriv IM (LieGroup.oneForm A) m ![v i, v j]
  have hval : ∀ t : ℝ, (show (ℝ × EM) [⋀^Fin (2 * 1 + 1 + 1)]→L[ℝ] ℝ from
      pullback (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP.prod I))
        (fun q : ℝ × M => (q.1, (s q.2, (1 : G))))
        (LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod (IP.prod I)) pol S) (t, m))
      (Matrix.vecCons ((1, 0) : ℝ × EM) fun i => (0, v i)) =
      2 * (t * (τ (a 0) (d 1 2) - τ (a 1) (d 0 2) + τ (a 2) (d 0 1)) +
        t ^ 2 * (τ (a 0) (B (a 1) (a 2)) - τ (a 1) (B (a 0) (a 2)) + τ (a 2) (B (a 0) (a 1)))) := by
    intro t
    rw [hW]
    refine (LieGroup.chernWeilForm_apply_four pol _ (t, m) _).trans ?_
    have hpair : ∀ i j k : Fin 3, pol.1 ![
        LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod IM)
          (LieGroup.familyForm fun t : ℝ => fun m => t • A m) (t, m) ((1, 0) : ℝ × EM)
          ((0, v i) : ℝ × EM),
        LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod IM)
          (LieGroup.familyForm fun t : ℝ => fun m => t • A m) (t, m) ((0, v j) : ℝ × EM)
          ((0, v k) : ℝ × EM)] = t * τ (a i) (d j k) + t ^ 2 * τ (a i) (B (a j) (a k)) := by
      intro i j k
      rw [hmix, hslice]
      show τ (a i) (@id E (LieGroup.curvatureForm I IM (fun m => t • A m) m (v j) (v k))) = _
      rw [LieGroup.curvatureForm_const_smul, map_add, map_smul, map_smul]
      rfl
    refine (congrArg (2 * ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) (hpair 0 1 2) (hpair 1 0 2))
      (hpair 2 0 1))).trans ?_
    ring
  refine (intervalIntegral.integral_congr fun t _ => hval t).trans
    ((intervalIntegral_two_mul_add_sq _ _).trans ?_)
  have hv : v = ![v 0, v 1, v 2] := funext fun i => by fin_cases i <;> rfl
  have hΩ : ∀ i j : Fin 3, @id E (LieGroup.curvatureForm I IM A m (v i) (v j)) =
      d i j + B (a i) (a j) := fun i j =>
    ChernSimons.Universal.curvatureForm_eq_extDeriv A m (v i) (v j)
  have key : ∀ a b c r s t : E, τ a r - τ b s + τ c t +
      2 / 3 * (τ a (B b c) - τ b (B a c) + τ c (B a b)) =
        τ a (r + B b c) - τ b (s + B a c) + τ c (t + B a b) - τ a (B b c) := by
    intro a b c r s t
    have e1 : τ b (B a c) = -τ a (B b c) := by
      rw [ChernSimons.Universal.trCLM_lie, ChernSimons.Universal.lieBracketCLM_skew a b, map_neg,
        neg_apply, ← ChernSimons.Universal.trCLM_lie]
    have e2 : τ c (B a b) = τ a (B b c) := by
      rw [ChernSimons.Universal.trCLM_comm, ← ChernSimons.Universal.trCLM_lie]
    simp only [map_add]
    linear_combination (1 / 3 : ℝ) * e1 - (1 / 3 : ℝ) * e2
  refine (key (a 0) (a 1) (a 2) (d 1 2) (d 0 2) (d 0 1)).trans ?_
  rw [← hΩ 1 2, ← hΩ 0 2, ← hΩ 0 1]
  refine (ChernSimons.Universal.primitiveForm_apply pol A m (v 0) (v 1) (v 2)).symm.trans ?_
  exact congrArg (ChernSimons.Universal.primitiveForm IM pol A m) hv.symm

omit [FiniteDimensional ℝ E] in
/-- The pullback of a connection by a smooth map to the total space is smooth. -/
theorem IsConnection.isSmoothForm_comp_mfderiv {hP : P.IsSmooth IX I IP}
    {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} (hΘ : P.IsConnection I IP hP Θ)
    {s : M → P.E} (hs : ContMDiff IM IP ∞ s) :
    IsSmoothForm IM (LieGroup.oneForm fun m => Θ (s m) ∘L mfderiv IM IP s m) := by
  rw [LieGroup.oneForm_comp_mfderiv]
  exact (LieGroup.isSmoothForm_oneForm hΘ.contMDiff).pullback hs

/-- The pullback of the Chern–Simons three-form by a smooth map to the total space is smooth. -/
theorem isSmoothForm_pullback_chernSimonsForm {hP : P.IsSmooth IX I IP}
    (pol : LieGroup.invariantForms I G (1 + 1)) (Θ : P.connections I IP hP) {s : M → P.E}
    (hs : ContMDiff IM IP ∞ s) :
    IsSmoothForm IM (pullback IM IP s (P.chernSimonsForm I IP (k := 1) pol Θ)) := by
  rw [pullback_chernSimonsForm_eq_primitiveForm pol Θ hs]
  exact ChernSimons.Universal.isSmoothForm_primitiveForm pol
    (IsConnection.isSmoothForm_comp_mfderiv Θ.2 hs)

end PrincipalBundle
