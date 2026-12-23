/-
The form `⟨a ∧ dg g⁻¹⟩` for products and inverses of maps to the group.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.GaugeForm
import Canon.Lemmas.FurtherTheory.ChernSimons.GaugeFormula
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Gauge.LieGaugeTransform

/-!
# The cocycle identity of the form `⟨a ∧ dg g⁻¹⟩`

For a one-form `a` with values in the Lie algebra and its gauge transform `a^g = Ad g⁻¹ a + g⁻¹dg`
the sum of `⟨a ∧ d(gh) (gh)⁻¹⟩` and `⟨g⁻¹dg ∧ dh h⁻¹⟩` is that of `⟨a ∧ dg g⁻¹⟩` and
`⟨a^g ∧ dh h⁻¹⟩`. The inversion of the group changes the sign of the lagrangian.

## Main results

* `FurtherTheory.WessZuminoWitten.gaugeForm_mul`: the cocycle identity.
* `FurtherTheory.WessZuminoWitten.gaugeForm_connection_mul`,
  `FurtherTheory.WessZuminoWitten.gaugeForm_maurerCartan_mul`: the cases of the pullbacks of a
  connection and of the Maurer–Cartan form.
* `FurtherTheory.WessZuminoWitten.pullback_inv_form`: the lagrangian under inversion.
-/

open Bundle MulOpposite Manifold LieGroup ChernSimons.Universal
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  {g h : Y → G} {y : Y}

omit [LieGroup I ∞ G] in
/-- The pullback of the left Maurer–Cartan form. -/
theorem pullback_leftMaurerCartan_apply (g : Y → G) (y : Y) (u : TangentSpace J y) :
    pullback J I g (leftMaurerCartan I) y ![u] =
      mulMulDeriv I (g y)⁻¹ 1 (g y) (mfderiv J I g y u) :=
  DFunLike.congr_fun (mfderiv_const_mul (I := I) (g y)⁻¹ (g y)) (mfderiv J I g y u)

omit [LieGroup I ∞ G] in
/-- The pullback of the right Maurer–Cartan form. -/
theorem pullback_rightMaurerCartan_apply (g : Y → G) (y : Y) (u : TangentSpace J y) :
    pullback J I g (rightMaurerCartan I) y ![u] =
      mulMulDeriv I 1 (g y)⁻¹ (g y) (mfderiv J I g y u) :=
  DFunLike.congr_fun (mfderiv_mul_const (I := I) (g y)⁻¹ (g y)) (mfderiv J I g y u)

/-- The left Maurer–Cartan form on a product of maps. -/
theorem pullback_leftMaurerCartan_mul (hg : MDifferentiableAt J I g y)
    (hh : MDifferentiableAt J I h y) (u : TangentSpace J y) :
    pullback J I (g * h) (leftMaurerCartan I) y ![u] =
      mulMulDeriv I (h y)⁻¹ (h y) 1 (pullback J I g (leftMaurerCartan I) y ![u]) +
        pullback J I h (leftMaurerCartan I) y ![u] := by
  rw [pullback_leftMaurerCartan_apply, pullback_leftMaurerCartan_apply,
    pullback_leftMaurerCartan_apply]
  refine (congrArg (mulMulDeriv I ((g * h) y)⁻¹ 1 ((g * h) y)) (mfderiv_mul_apply' hg hh u)).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_))
  · refine (DFunLike.congr_fun (mulMulDeriv_comp _ _ _ _ (g y) _ (by simp)) _).trans
      ((DFunLike.congr_fun (mulMulDeriv_comp _ _ _ _ (g y) _ (by simp)) _).trans ?_).symm
    simp
  · refine (DFunLike.congr_fun (mulMulDeriv_comp _ _ _ _ (h y) _ (by simp)) _).trans ?_
    simp

/-- The right Maurer–Cartan form on a product of maps. -/
theorem pullback_rightMaurerCartan_mul (hg : MDifferentiableAt J I g y)
    (hh : MDifferentiableAt J I h y) (u : TangentSpace J y) :
    pullback J I (g * h) (rightMaurerCartan I) y ![u] =
      pullback J I g (rightMaurerCartan I) y ![u] +
        mulMulDeriv I (g y) (g y)⁻¹ 1 (pullback J I h (rightMaurerCartan I) y ![u]) := by
  rw [pullback_rightMaurerCartan_apply, pullback_rightMaurerCartan_apply,
    pullback_rightMaurerCartan_apply]
  refine (congrArg (mulMulDeriv I 1 ((g * h) y)⁻¹ ((g * h) y)) (mfderiv_mul_apply' hg hh u)).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_))
  · refine (DFunLike.congr_fun (mulMulDeriv_comp _ _ _ _ (g y) _ (by simp)) _).trans ?_
    simp
  · refine (DFunLike.congr_fun (mulMulDeriv_comp _ _ _ _ (h y) _ (by simp)) _).trans
      ((DFunLike.congr_fun (mulMulDeriv_comp _ _ _ _ (h y) _ (by simp)) _).trans ?_).symm
    simp

/-- The left Maurer–Cartan form on the inverse of a map. -/
theorem pullback_inv_leftMaurerCartan (hg : MDifferentiable J I g)
    (u : TangentSpace J y) :
    pullback J I g⁻¹ (leftMaurerCartan I) y ![u] =
      -pullback J I g (rightMaurerCartan I) y ![u] := by
  have h := congrFun (pullback_comp (I := J) (I' := I) (I'' := I) (g := fun x : G => x⁻¹)
    ((contMDiff_id.inv : ContMDiff I I ∞ fun x : G => x⁻¹).mdifferentiable (by simp)) hg
    (leftMaurerCartan I)) y
  rw [rightMaurerCartan_eq_neg_pullback_inv]
  refine (DFunLike.congr_fun h ![u]).trans (neg_neg _).symm

/-- The right Maurer–Cartan form on the inverse of a map. -/
theorem pullback_inv_rightMaurerCartan (hg : MDifferentiable J I g) (u : TangentSpace J y) :
    pullback J I g⁻¹ (rightMaurerCartan I) y ![u] =
      -pullback J I g (leftMaurerCartan I) y ![u] := by
  have h := pullback_inv_leftMaurerCartan (y := y) (g := g⁻¹) (fun y =>
    ((contMDiff_id.inv : ContMDiff I I ∞ fun x : G => x⁻¹).mdifferentiable (by simp) _).comp y
      (hg y)) u
  rw [inv_inv] at h
  rw [h, neg_neg]

end LieGroup

namespace FurtherTheory.WessZuminoWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (P : LieGroup.InvariantQuadraticForm I G)
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  {g h : Y → G}

/-- The bilinear form is invariant under the adjoint action. -/
theorem trCLM_mulMulDeriv (g : G) (a b : E) :
    P.trCLM (mulMulDeriv I g g⁻¹ 1 a) (mulMulDeriv I g g⁻¹ 1 b) = P.trCLM a b := by
  refine Eq.trans (congrArg P.1 (funext fun i => ?_)) (P.2.2 g ![a, b])
  fin_cases i <;> rfl

/-- The values of the form `⟨a ∧ dg g⁻¹⟩`. -/
theorem gaugeForm_apply (a : (y : Y) → TangentSpace J y [⋀^Fin 1]→L[ℝ] E) (g : Y → G) (y : Y)
    (u w : TangentSpace J y) :
    gaugeForm P a g y ![u, w] =
      P.trCLM (a y ![u]) (pullback J I g (rightMaurerCartan I) y ![w]) -
        P.trCLM (a y ![w]) (pullback J I g (rightMaurerCartan I) y ![u]) :=
  wedgeOne_apply_one _ _ _ y u w

/-- Two-forms are equal if their values at pairs of vectors are. -/
theorem form_two_ext {η μ : (y : Y) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ y u w, η y ![u, w] = μ y ![u, w]) : η = μ := by
  funext y
  refine ContinuousAlternatingMap.ext fun (v : Fin 2 → EY) => ?_
  obtain ⟨u, w, rfl⟩ : ∃ u w, v = ![u, w] :=
    ⟨v 0, v 1, funext fun i => by fin_cases i <;> rfl⟩
  exact h y u w

/-- **The cocycle identity** of the form `⟨a ∧ dg g⁻¹⟩`, for the gauge transform `b` of the one-form
`a` by `g`. -/
theorem gaugeForm_mul {a b : (y : Y) → TangentSpace J y [⋀^Fin 1]→L[ℝ] E}
    (hg : MDifferentiable J I g) (hh : MDifferentiable J I h)
    (hb : ∀ y u, b y ![u] = mulMulDeriv I (g y)⁻¹ (g y) 1 (a y ![u]) +
      pullback J I g (leftMaurerCartan I) y ![u]) :
    gaugeForm P a (g * h) + gaugeForm P (pullback J I g (leftMaurerCartan I)) h =
      gaugeForm P a g + gaugeForm P b h := by
  refine form_two_ext fun y u w => ?_
  have key : ∀ u w : TangentSpace J y, P.trCLM (mulMulDeriv I (g y)⁻¹ (g y) 1 (a y ![u]))
      (pullback J I h (rightMaurerCartan I) y ![w]) = P.trCLM (a y ![u])
        (mulMulDeriv I (g y) (g y)⁻¹ 1 (pullback J I h (rightMaurerCartan I) y ![w])) := by
    intro u w
    rw [← trCLM_mulMulDeriv P (g y)]
    refine congrArg (fun x => P.trCLM x _) ?_
    refine (DFunLike.congr_fun (mulMulDeriv_comp (I := I) (g y) (g y)⁻¹ (g y)⁻¹ (g y) 1 1
      (by simp)) _).trans ?_
    rw [mul_inv_cancel, mulMulDeriv_one_one]
    rfl
  show gaugeForm P a (g * h) y ![u, w] +
    gaugeForm P (pullback J I g (leftMaurerCartan I)) h y ![u, w] =
      gaugeForm P a g y ![u, w] + gaugeForm P b h y ![u, w]
  simp only [gaugeForm_apply, pullback_rightMaurerCartan_mul (hg y) (hh y), hb, map_add, add_apply,
    key]
  ring

/-- The cocycle identity for the pullbacks of a connection by a map `f` and by `f' = f · g`. -/
theorem gaugeForm_connection_mul {EB HB EQ HQ B : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
    [IsManifold IB ∞ B] [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle G B} [ChartedSpace HQ Q.E]
    [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth IB I IQ}
    {Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G} (hΘ : Q.IsConnection I IQ hQ Θ)
    {f f' : Y → Q.E} (hf : MDifferentiable J IQ f) (hg : MDifferentiable J I g)
    (hh : MDifferentiable J I h) (hf' : ∀ y, f' y = op (g y) • f y) :
    gaugeForm P (oneForm fun y => Θ (f y) ∘L mfderiv J IQ f y) (g * h) +
        gaugeForm P (pullback J I g (leftMaurerCartan I)) h =
      gaugeForm P (oneForm fun y => Θ (f y) ∘L mfderiv J IQ f y) g +
        gaugeForm P (oneForm fun y => Θ (f' y) ∘L mfderiv J IQ f' y) h := by
  obtain rfl : f' = fun y => op (g y) • f y := funext hf'
  exact gaugeForm_mul P hg hh fun y u => (hΘ.apply_mfderiv_smul (hf y) (hg y) u).trans
    (congrArg (fun x : G => mulMulDeriv I (g y)⁻¹ x 1 (@id E (Θ (f y) (mfderiv J IQ f y u))) +
      pullback J I g (leftMaurerCartan I) y ![u]) (inv_inv (g y)))

/-- The cocycle identity for the Maurer–Cartan form. -/
theorem gaugeForm_maurerCartan_mul {k : Y → G} (hk : MDifferentiable J I k)
    (hg : MDifferentiable J I g) (hh : MDifferentiable J I h) :
    gaugeForm P (pullback J I k (leftMaurerCartan I)) (g * h) +
        gaugeForm P (pullback J I g (leftMaurerCartan I)) h =
      gaugeForm P (pullback J I k (leftMaurerCartan I)) g +
        gaugeForm P (pullback J I (k * g) (leftMaurerCartan I)) h :=
  gaugeForm_mul P hg hh fun y u => pullback_leftMaurerCartan_mul (hk y) (hg y) u

/-- The form of a constant map vanishes. -/
theorem gaugeForm_const (a : (y : Y) → TangentSpace J y [⋀^Fin 1]→L[ℝ] E) (c : G) :
    gaugeForm P a (fun _ => c) = 0 :=
  form_two_ext fun y u w => by
    have h : ∀ u : TangentSpace J y,
        pullback J I (fun _ : Y => c) (rightMaurerCartan I) y ![u] = 0 := fun u => by
      rw [pullback_rightMaurerCartan_apply, mfderiv_const]
      exact map_zero (mulMulDeriv I 1 c⁻¹ c)
    rw [gaugeForm_apply, h, h, map_zero, map_zero, sub_zero]
    rfl

/-- The phase of a constant map is one. -/
theorem phase_gaugeForm_const (a : (y : Y) → TangentSpace J y [⋀^Fin 1]→L[ℝ] E) (c : G)
    (y : SmoothSimplex J Y 2 →₀ ℤ) :
    phase (-chainIntegral J (gaugeForm P a fun _ => c) y) = 1 := by
  rw [gaugeForm_const, chainIntegral_zero, neg_zero, phase, AddCircle.coe_zero,
    AddCircle.toCircle_zero, Circle.coe_one]

/-- The form `⟨g⁻¹dg ∧ dh h⁻¹⟩` vanishes for constant `g`. -/
theorem gaugeForm_maurerCartan_const (c : G) (h : Y → G) :
    gaugeForm P (pullback J I (fun _ : Y => c) (leftMaurerCartan I)) h = 0 :=
  form_two_ext fun y u w => by
    have h1 : ∀ u : TangentSpace J y,
        pullback J I (fun _ : Y => c) (leftMaurerCartan I) y ![u] = 0 := fun u => by
      rw [pullback_leftMaurerCartan_apply, mfderiv_const]
      exact map_zero (mulMulDeriv I c⁻¹ 1 c)
    rw [gaugeForm_apply, h1, h1, map_zero, zero_apply, zero_apply, sub_zero]
    rfl

/-- The form `⟨g⁻¹dg ∧ dh h⁻¹⟩` for the inverses of the maps in the opposite order. -/
theorem gaugeForm_maurerCartan_inv (hg : MDifferentiable J I g) (hh : MDifferentiable J I h) :
    gaugeForm P (pullback J I h⁻¹ (leftMaurerCartan I)) g⁻¹ =
      -gaugeForm P (pullback J I g (leftMaurerCartan I)) h :=
  form_two_ext fun y u w => by
    show _ = -gaugeForm P (pullback J I g (leftMaurerCartan I)) h y ![u, w]
    simp only [gaugeForm_apply, pullback_inv_leftMaurerCartan hh, pullback_inv_rightMaurerCartan hg,
      map_neg, neg_apply, neg_neg]
    rw [trCLM_comm P (pullback J I g _ y ![u]), trCLM_comm P (pullback J I g _ y ![w])]
    ring

/-- The form `⟨g⁻¹dg ∧ dh h⁻¹⟩` vanishes if the first map is the inverse of the second. -/
theorem gaugeForm_maurerCartan_inv_self (hg : MDifferentiable J I g) :
    gaugeForm P (pullback J I g⁻¹ (leftMaurerCartan I)) g = 0 :=
  form_two_ext fun y u w => by
    simp only [gaugeForm_apply, pullback_inv_leftMaurerCartan hg, map_neg, neg_apply]
    rw [trCLM_comm P (pullback J I g _ y ![u]), sub_self]
    rfl

/-- The inversion of the group changes the sign of the lagrangian. -/
theorem pullback_inv_form : pullback I I (fun g : G => g⁻¹) (form P) = -form P := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [form_eq]
  funext g
  refine ContinuousAlternatingMap.ext fun (v : Fin 3 → TangentSpace I g) => ?_
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, v = ![a, b, c] :=
    ⟨v 0, v 1, v 2, funext fun i => by fin_cases i <;> rfl⟩
  have h1 : ∀ a : TangentSpace I g, pullback I I (fun g : G => g⁻¹) (leftMaurerCartan I) g ![a] =
      -@id E (adjoint I G g (leftMaurerCartan I g ![a])) := fun a => by
    have h := (pullback_inv_leftMaurerCartan (g := id) (J := I) (y := g) mdifferentiable_id a).trans
      (congrArg Neg.neg (congrArg (fun η => η g ![a]) (pullback_id (I := I) (rightMaurerCartan I))))
    exact h.trans (congrArg Neg.neg (rightMaurerCartan_eq_adjointRep g a))
  have h2 : ∀ β : (x : G) → TangentSpace I x [⋀^Fin 1]→L[ℝ] E,
      (-(6⁻¹ : ℝ) • wedgeOne I P.trCLM β (wedgeOne I (lieBracketCLM I G) β β)) g ![a, b, c] =
        -P.trCLM (β g ![a]) (lieBracketCLM I G (β g ![b]) (β g ![c])) := fun β =>
    cubicForm_apply P β g a b c
  have h3 : pullback I I (fun g : G => g⁻¹) (-(6⁻¹ : ℝ) • wedgeOne I P.trCLM (leftMaurerCartan I)
      (wedgeOne I (lieBracketCLM I G) (leftMaurerCartan I) (leftMaurerCartan I))) =
      -(6⁻¹ : ℝ) • wedgeOne I P.trCLM (pullback I I (fun g : G => g⁻¹) (leftMaurerCartan I))
        (wedgeOne I (lieBracketCLM I G) (pullback I I (fun g : G => g⁻¹) (leftMaurerCartan I))
          (pullback I I (fun g : G => g⁻¹) (leftMaurerCartan I))) := by
    rw [← pullback_wedgeOne, ← pullback_wedgeOne]
    rfl
  refine (congrArg (fun η => η g ![a, b, c]) h3).trans ((h2 _).trans ?_)
  refine Eq.trans ?_ (congrArg Neg.neg (h2 (leftMaurerCartan I))).symm
  rw [h1, h1, h1, neg_neg]
  have h4 : ∀ x y : E, lieBracketCLM I G (@id E (adjoint I G g x)) (@id E (adjoint I G g y)) =
      @id E (adjoint I G g (lieBracketCLM I G x y)) := fun x y =>
    (adjoint_lie (I := I) g x y).symm
  have h5 : ∀ x y : E, P.trCLM (@id E (adjoint I G g x)) (@id E (adjoint I G g y)) = P.trCLM x y :=
    trCLM_mulMulDeriv P g
  simp only [map_neg, neg_apply, neg_neg, h4, h5]

end FurtherTheory.WessZuminoWitten
