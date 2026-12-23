/-
The Chern–Simons three-form under a change of gauge.
-/
import Canon.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Lemmas.ChernSimons.Universal.Descent
import Canon.Lemmas.FurtherTheory.ChernSimons.ExplicitForm
import Canon.Lemmas.FurtherTheory.ChernSimons.GaugeForm
import Canon.Lemmas.Gauge.CurvatureEquivariant
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz

/-!
# The Chern–Simons three-form under a change of gauge

For a map `r` to the total space of a bundle with connection and a map `h` to the group the
Chern–Simons three-form pulled back by `r · h` differs from its pullback by `r` by
`d ⟨Ad h⁻¹ A ∧ h^*θ⟩ - ⅙ ⟨h^*θ ∧ [h^*θ ∧ h^*θ]⟩`, with `A` the pullback of the connection by `r` and
`θ` the Maurer–Cartan form.

## Main results

* `ChernSimons.Universal.primitiveForm_add_of_flat`: the form `⟨A ∧ dA⟩ + ⅓ ⟨A ∧ [A ∧ A]⟩` of the
  sum of a one-form and a flat one.
* `PrincipalBundle.IsConnection.curvatureForm_mfderiv_smul`: the curvature under a change of gauge.
* `PrincipalBundle.pullback_smul_chernSimonsForm`: the formula.
-/

open Bundle MulOpposite Set Manifold FurtherTheory.WessZuminoWitten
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

/-- The identity behind the change of gauge, for the values `a`, `b`, `c` and `f`, `g`, `h` of two
one-forms, the second flat, and the values `r`, `s`, `t` of the curvature of the sum. -/
theorem gauge_algebra (pol : LieGroup.InvariantQuadraticForm I G) (a b c f g h r s t : E) :
    let τ := pol.trCLM
    let B := LieGroup.lieBracketCLM I G
    τ (a + f) r - τ (b + g) s + τ (c + h) t - τ (a + f) (B (b + g) (c + h)) =
      (τ a r - τ b s + τ c t - τ a (B b c)) +
        (τ (t - B (a + f) (b + g) - -B f g) h - τ (s - B (a + f) (c + h) - -B f h) g +
            τ (r - B (b + g) (c + h) - -B g h) f -
          (τ a (-B g h) - τ b (-B f h) + τ c (-B f g))) +
        -τ f (B g h) := by
  intro τ B
  have e0 : ∀ x y, τ x y = τ y x := trCLM_comm pol
  have e1 : ∀ x y z, τ (B x y) z = τ x (B y z) := fun x y z => (trCLM_lie pol x y z).symm
  have e2 : ∀ x y z, τ (B x z) y = -τ x (B y z) := fun x y z => by
    rw [e1, show B z y = -B y z from lieBracketCLM_skew y z, map_neg]
  have e3 : ∀ x y, τ (B x y) f = τ f (B x y) := fun x y => e0 _ _
  have e4 : τ b (B f h) = -τ f (B b h) := by rw [e0, e2]
  have e5 : τ c (B f g) = τ f (B g c) := by rw [e0, e1]
  simp only [map_add, map_sub, map_neg, add_apply, sub_apply, neg_apply, e1 _ _ h, e2 _ g, e3, e4,
    e5, e0 t h, e0 s g, e0 r f]
  ring

omit [IsManifold J ∞ X] in
/-- The form `-⅙ ⟨β ∧ [β ∧ β]⟩` on three vectors. -/
theorem cubicForm_apply (pol : LieGroup.InvariantQuadraticForm I G)
    (β : (x : X) → TangentSpace J x [⋀^Fin 1]→L[ℝ] E) (x : X) (u v w : TangentSpace J x) :
    (-(6 : ℝ)⁻¹ • Manifold.wedgeOne J pol.trCLM β
        (Manifold.wedgeOne J (LieGroup.lieBracketCLM I G) β β)) x ![u, v, w] =
      -pol.trCLM (β x ![u]) (LieGroup.lieBracketCLM I G (β x ![v]) (β x ![w])) := by
  have e1 : ∀ a b c : E, pol.trCLM b (LieGroup.lieBracketCLM I G a c) =
      -pol.trCLM a (LieGroup.lieBracketCLM I G b c) := fun a b c => by
    rw [trCLM_lie, lieBracketCLM_skew a b, map_neg, neg_apply, ← trCLM_lie]
  have e2 : ∀ a b c : E, pol.trCLM c (LieGroup.lieBracketCLM I G a b) =
      pol.trCLM a (LieGroup.lieBracketCLM I G b c) := fun a b c => by
    rw [trCLM_comm, ← trCLM_lie]
  have h : ∀ v w : TangentSpace J x, Manifold.wedgeOne J (LieGroup.lieBracketCLM I G) β β x ![v, w] =
      (2 : ℝ) • LieGroup.lieBracketCLM I G (β x ![v]) (β x ![w]) := fun v w => by
    rw [Manifold.wedgeOne_apply_one, lieBracketCLM_skew (β x ![v]) (β x ![w])]
    module
  show -(6 : ℝ)⁻¹ * Manifold.wedgeOne J pol.trCLM β
    (Manifold.wedgeOne J (LieGroup.lieBracketCLM I G) β β) x ![u, v, w] = _
  rw [Manifold.wedgeOne_apply_two, h, h, h, map_smul, map_smul, map_smul, e1 (β x ![u]),
    e2 (β x ![u])]
  simp only [smul_eq_mul]
  ring

/-- **Adding a flat one-form** `φ` to a one-form `a` changes `⟨A ∧ dA⟩ + ⅓ ⟨A ∧ [A ∧ A]⟩` by the
value on `φ` and `d ⟨a ∧ φ⟩`, when the curvature is taken of the sum. -/
theorem primitiveForm_add_of_flat (pol : LieGroup.InvariantQuadraticForm I G)
    {a φ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (ha : Manifold.IsSmoothForm J (LieGroup.oneForm a))
    (hφ : Manifold.IsSmoothForm J (LieGroup.oneForm φ)) {x : X}
    (hflat : ∀ v w : F, LieGroup.curvatureForm I J φ x v w = 0) (u v w : F) :
    primitiveForm J pol (fun x => a x + φ x) x ![u, v, w] =
      (pol.trCLM (a x u) (LieGroup.curvatureForm I J (fun x => a x + φ x) x v w) -
          pol.trCLM (a x v) (LieGroup.curvatureForm I J (fun x => a x + φ x) x u w) +
          pol.trCLM (a x w) (LieGroup.curvatureForm I J (fun x => a x + φ x) x u v) -
        pol.trCLM (a x u) (LieGroup.lieBracketCLM I G (a x v) (a x w))) +
        Manifold.extDeriv J (Manifold.wedgeOne J pol.trCLM (LieGroup.oneForm a)
          (LieGroup.oneForm φ)) x ![u, v, w] +
        primitiveForm J pol φ x ![u, v, w] := by
  let B : E →L[ℝ] E →L[ℝ] E := LieGroup.lieBracketCLM I G
  have hdφ : ∀ v w : F, Manifold.extDeriv J (LieGroup.oneForm φ) x ![v, w] =
      -B (φ x v) (φ x w) := fun v w => by
    have h := curvatureForm_eq_extDeriv φ x v w
    rw [hflat] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hda : ∀ v w : F, Manifold.extDeriv J (LieGroup.oneForm a) x ![v, w] =
      @id E (LieGroup.curvatureForm I J (fun x => a x + φ x) x v w) -
        B (a x v + φ x v) (a x w + φ x w) - -B (φ x v) (φ x w) := fun v w => by
    have h := curvatureForm_eq_extDeriv (fun x => a x + φ x) x v w
    have e : LieGroup.oneForm (fun x => a x + φ x) = LieGroup.oneForm a + LieGroup.oneForm φ := rfl
    rw [e, Manifold.extDeriv_add ha hφ] at h
    have key : ∀ k d e b : E, k = d + e + b → d = k - b - e := fun k d e b h => by rw [h]; abel
    rw [← hdφ]
    exact key _ _ _ _ h
  have h1 := Manifold.extDeriv_wedgeOne_apply_one pol.trCLM ha hφ x u v w
  rw [hda, hda, hda, hdφ, hdφ, hdφ] at h1
  have h2 : primitiveForm J pol φ x ![u, v, w] = -pol.trCLM (φ x u) (B (φ x v) (φ x w)) := by
    rw [primitiveForm_apply, hflat, hflat, hflat]
    have key : ∀ p q r : E, ∀ t : ℝ, pol.trCLM p (0 : E) - pol.trCLM q (0 : E) +
        pol.trCLM r (0 : E) - t = -t := fun p q r t => by simp
    exact key _ _ _ _
  rw [h1, h2, primitiveForm_apply]
  exact gauge_algebra pol _ _ _ _ _ _ _ _ _

end ChernSimons.Universal

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

/-- The curvature is additive in the first vector. -/
theorem curvatureForm_add_left (p : P.E) (a b c : EP) :
    LieGroup.curvatureForm I IP Θ p (a + b) c =
      LieGroup.curvatureForm I IP Θ p a c + LieGroup.curvatureForm I IP Θ p b c := by
  have h := fun v => ChernSimons.Universal.curvatureForm_eq_extDeriv Θ p v c
  have hd : Manifold.extDeriv IP (LieGroup.oneForm Θ) p ![a + b, c] =
      Manifold.extDeriv IP (LieGroup.oneForm Θ) p ![a, c] +
        Manifold.extDeriv IP (LieGroup.oneForm Θ) p ![b, c] :=
    (show EP [⋀^Fin 2]→L[ℝ] E from Manifold.extDeriv IP (LieGroup.oneForm Θ) p).map_vecCons_add
      ![c] a b
  have key : ∀ k l m d e x y z : E, k = d + LieGroup.lieBracketCLM I G x z →
      l = e + LieGroup.lieBracketCLM I G y z →
      m = d + e + LieGroup.lieBracketCLM I G (x + y) z → m = k + l := by
    rintro k l m d e x y z rfl rfl rfl
    rw [map_add, add_apply]
    abel
  refine key _ _ _ _ _ _ _ _ (h a) (h b) ((h (a + b)).trans ?_)
  rw [hd]
  exact congrArg (fun x : E => _ + LieGroup.lieBracketCLM I G x (Θ p c))
    (map_add (show EP →L[ℝ] E from Θ p) a b)

/-- **The curvature under a change of gauge.** On the derivative of `y ↦ r y · h y` the curvature
of a connection is `Ad h⁻¹` of its value on the derivative of `r`. -/
theorem IsConnection.curvatureForm_mfderiv_smul (hΘ : P.IsConnection I IP hP Θ) {r : M → P.E}
    {h : M → G} {y : M} (hr : MDifferentiableAt IM IP r y) (hh : MDifferentiableAt IM I h y)
    (v w : EM) :
    LieGroup.curvatureForm I IP Θ (op (h y) • r y)
        (mfderiv IM IP (fun z => op (h z) • r z) y v)
        (mfderiv IM IP (fun z => op (h z) • r z) y w) =
      LieGroup.adjoint I G (h y)⁻¹ (LieGroup.curvatureForm I IP Θ (r y) (mfderiv IM IP r y v)
        (mfderiv IM IP r y w)) := by
  have hA : ContMDiff (IP.prod I) IP ∞ fun z : P.E × G => op z.2 • z.1 := hP.contMDiff_smul
  set p := op (h y) • r y with hp
  -- the derivative is a translate plus a vertical vector
  have hdec : ∀ v : EM, ∃ ξ : GroupLieAlgebra I G,
      (mfderiv IM IP (fun z => op (h z) • r z) y v : EP) =
        @id EP (mfderiv IP IP (fun q : P.E => op (h y) • q) (r y) (mfderiv IM IP r y v)) +
          @id EP (mfderiv I IP (fun a : G => op a • p) 1 ξ) := by
    intro v
    have e1 := mfderiv_comp_apply_of_eq (g := fun z : P.E × G => op z.2 • z.1)
      (f := fun z => (r z, h z)) y (hA.mdifferentiableAt (by simp)) (hr.prodMk hh) rfl v
    rw [mfderiv_prodMk hr hh] at e1
    have e2 := mfderiv_prod_eq_add_apply (I := IP) (I' := I) (I'' := IP)
      (f := fun z : P.E × G => op z.2 • z.1) (p := (r y, h y))
      (v := ((mfderiv IM IP r y v : EP), (mfderiv IM I h y v : E)))
      (hA.mdifferentiableAt (by simp))
    have b1 : (fun z : G => op z • r y) = (fun a : G => op a • p) ∘ fun z : G => (h y)⁻¹ * z := by
      funext z
      show op z • r y = op ((h y)⁻¹ * z) • (op (h y) • r y)
      rw [smul_smul, ← op_mul, mul_inv_cancel_left]
    have b2 := mfderiv_comp_apply_of_eq (g := fun a : G => op a • p)
      (f := fun z : G => (h y)⁻¹ * z) (h y)
      ((hP.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)) (inv_mul_cancel (h y))
      (mfderiv IM I h y v)
    rw [← b1] at b2
    exact ⟨_, (e1.trans e2).trans (congrArg (_ + ·) b2)⟩
  have hadd : ∀ (a : EP) (ζ : GroupLieAlgebra I G) (c : EP), LieGroup.curvatureForm I IP Θ p
      (a + @id EP (mfderiv I IP (fun a : G => op a • p) 1 ζ)) c =
        LieGroup.curvatureForm I IP Θ p a c := fun a ζ c => by
    rw [curvatureForm_add_left]
    refine (congrArg (_ + ·) (hΘ.curvatureForm_vertical p ζ c)).trans (add_zero _)
  obtain ⟨ξ, hξ⟩ := hdec v
  obtain ⟨η, hη⟩ := hdec w
  rw [← hΘ.curvatureForm_smul]
  refine (congrArg₂ (LieGroup.curvatureForm I IP Θ p) hξ hη).trans ((hadd _ ξ _).trans ?_)
  refine (curvatureForm_swap p _ _).trans ((congrArg Neg.neg (hadd _ η _)).trans ?_)
  exact (curvatureForm_swap p _ _).symm

/-- **The Chern–Simons three-form under a change of gauge.** -/
theorem pullback_smul_chernSimonsForm [IsManifold IM ∞ M] (pol : LieGroup.invariantForms I G (1 + 1))
    (Θ : P.connections I IP hP) {r : M → P.E} {h : M → G} (hr : ContMDiff IM IP ∞ r)
    (hh : ContMDiff IM I ∞ h) :
    pullback IM IP (fun y => op (h y) • r y) (P.chernSimonsForm I IP (k := 1) pol Θ) =
      pullback IM IP r (P.chernSimonsForm I IP (k := 1) pol Θ) +
        Manifold.extDeriv IM (gaugeForm pol
          (LieGroup.oneForm fun y => Θ.1 (r y) ∘L mfderiv IM IP r y) h) +
        pullback IM I h (form pol) := by
  rw [← wedgeOne_adjoint_inv_eq_gaugeForm, form_eq]
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hΘ : P.IsConnection I IP hP Θ.1 := Θ.2
  have hrh : ContMDiff IM IP ∞ fun y => op (h y) • r y := hP.contMDiff_smul.comp (hr.prodMk hh)
  let τ : E →L[ℝ] E →L[ℝ] ℝ := LieGroup.InvariantQuadraticForm.trCLM pol
  let B : E →L[ℝ] E →L[ℝ] E := LieGroup.lieBracketCLM I G
  let A : ∀ y : M, TangentSpace IM y →L[ℝ] GroupLieAlgebra I G :=
    fun y => Θ.1 (r y) ∘L mfderiv IM IP r y
  let a : ∀ y : M, TangentSpace IM y →L[ℝ] GroupLieAlgebra I G :=
    fun y => LieGroup.adjoint I G (h y)⁻¹ ∘L A y
  let φ : ∀ y : M, TangentSpace IM y →L[ℝ] GroupLieAlgebra I G :=
    fun y => mfderiv I I (fun z : G => (h y)⁻¹ * z) (h y) ∘L mfderiv IM I h y
  have hα : (fun y => Θ.1 (op (h y) • r y) ∘L mfderiv IM IP (fun z => op (h z) • r z) y) =
      fun y => a y + φ y := by
    funext y
    exact ContinuousLinearMap.ext fun v => hΘ.apply_mfderiv_smul (hr.mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp)) v
  have hd := LieGroup.differentiableWithinAt_formInChart hΘ.contMDiff
  have hφ : IsSmoothForm IM (LieGroup.oneForm φ) := LieGroup.isSmoothForm_oneForm
    (ContMDiff.comp (LieGroup.contMDiff_maurerCartan (I := I) (G := G))
      (hh.contMDiff_tangentMap (m := ∞) (by simp)))
  have ha : IsSmoothForm IM (LieGroup.oneForm a) := by
    have h1 := hΘ.isSmoothForm_comp_mfderiv hrh
    rw [hα] at h1
    have h2 : LieGroup.oneForm a = LieGroup.oneForm (fun y => a y + φ y) - LieGroup.oneForm φ := by
      rw [show LieGroup.oneForm (fun y => a y + φ y) = LieGroup.oneForm a + LieGroup.oneForm φ from
        rfl, add_sub_cancel_right]
    rw [h2]
    exact h1.sub hφ
  have hflat : ∀ (y : M) (v w : EM), LieGroup.curvatureForm I IM φ y v w = 0 := by
    intro y v w
    have hc : ContMDiff IM IP ∞ fun z => op (h z) • r y :=
      hP.contMDiff_smul.comp (contMDiff_const.prodMk hh)
    have e : φ = fun z => Θ.1 (op (h z) • r y) ∘L mfderiv IM IP (fun z => op (h z) • r y) z := by
      funext z
      refine ContinuousLinearMap.ext fun u => ?_
      have h1 := hΘ.apply_mfderiv_smul (J := IM) (r := fun _ => r y) (h := h) (y := z)
        mdifferentiableAt_const (hh.mdifferentiableAt (by simp)) u
      rw [mfderiv_const] at h1
      have h0 : @id E (LieGroup.adjoint I G (h z)⁻¹ (Θ.1 (r y) ((0 : EM →L[ℝ] EP) u))) = 0 :=
        (congrArg (fun e : E => @id E (LieGroup.adjoint I G (h z)⁻¹ e))
          (map_zero (show EP →L[ℝ] E from Θ.1 (r y)))).trans
            (map_zero (show E →L[ℝ] E from LieGroup.adjoint I G (h z)⁻¹))
      exact (h1.trans ((congrArg (· + _) h0).trans (zero_add _))).symm
    rw [e]
    refine (LieGroup.curvatureForm_comp_mfderiv hc hd y v w).trans ?_
    refine (hΘ.curvatureForm_mfderiv_smul (r := fun _ : M => r y) mdifferentiableAt_const
      (hh.mdifferentiableAt (by simp)) v w).trans ?_
    rw [mfderiv_const]
    have h0 : LieGroup.curvatureForm I IP Θ.1 (r y) ((0 : EM →L[ℝ] EP) v)
        ((0 : EM →L[ℝ] EP) w) = 0 := by
      have h1 := curvatureForm_add_left (Θ := Θ.1) (r y) 0 0 ((0 : EM →L[ℝ] EP) w)
      rw [add_zero] at h1
      exact left_eq_add.1 h1
    exact (congrArg (LieGroup.adjoint I G (h y)⁻¹) h0).trans (map_zero _)
  rw [pullback_chernSimonsForm_eq_primitiveForm pol Θ hrh,
    pullback_chernSimonsForm_eq_primitiveForm pol Θ hr, hα]
  funext y
  refine ContinuousAlternatingMap.ext fun (v : Fin 3 → EM) => ?_
  obtain ⟨x, y', z, rfl⟩ : ∃ x y z, v = ![x, y, z] :=
    ⟨v 0, v 1, v 2, funext fun i => by fin_cases i <;> rfl⟩
  refine (ChernSimons.Universal.primitiveForm_add_of_flat pol ha hφ (hflat y) x y' z).trans ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_
  · have hΩ : ∀ v w : EM, LieGroup.curvatureForm I IM (fun y => a y + φ y) y v w =
        LieGroup.adjoint I G (h y)⁻¹ (LieGroup.curvatureForm I IM A y v w) := fun v w => by
      rw [← hα]
      refine (LieGroup.curvatureForm_comp_mfderiv hrh hd y v w).trans ?_
      refine (hΘ.curvatureForm_mfderiv_smul (hr.mdifferentiableAt (by simp))
        (hh.mdifferentiableAt (by simp)) v w).trans ?_
      exact congrArg _ (LieGroup.curvatureForm_comp_mfderiv hr hd y v w).symm
    let L : E →L[ℝ] E := LieGroup.adjoint I G (h y)⁻¹
    have hτL : ∀ b c : E, τ (L b) (L c) = τ b c := fun b c => by
      refine Eq.trans (congrArg pol.1 (funext fun i => ?_)) (pol.2.2 (h y)⁻¹ ![b, c])
      fin_cases i <;> rfl
    have hBL : ∀ b c : E, B (L b) (L c) = L (B b c) := fun b c =>
      (LieGroup.adjoint_lie I (h y)⁻¹ b c).symm
    rw [hΩ, hΩ, hΩ]
    refine Eq.trans ?_ (ChernSimons.Universal.primitiveForm_apply pol A y x y' z).symm
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) (hτL _ _) (hτL _ _)) (hτL _ _))
      ((congrArg (τ _) (hBL _ _)).trans (hτL _ _))
  · refine (ChernSimons.Universal.primitiveForm_apply pol φ y x y' z).trans ?_
    rw [hflat, hflat, hflat]
    have h0 : ∀ p q r : E, ∀ t : ℝ, τ p 0 - τ q 0 + τ r 0 - t = -t := fun p q r t => by simp
    refine (h0 _ _ _ _).trans ((ChernSimons.Universal.cubicForm_apply pol
      (LieGroup.leftMaurerCartan I) (h y) (mfderiv IM I h y x) (mfderiv IM I h y y')
        (mfderiv IM I h y z)).symm.trans ?_)
    refine congrArg (show E [⋀^Fin 3]→L[ℝ] ℝ from (-(6 : ℝ)⁻¹ •
      wedgeOne I (LieGroup.InvariantQuadraticForm.trCLM pol) (LieGroup.leftMaurerCartan I)
        (wedgeOne I (LieGroup.lieBracketCLM I G) (LieGroup.leftMaurerCartan I)
          (LieGroup.leftMaurerCartan I))) (h y)) (funext fun i => ?_)
    fin_cases i <;> rfl

end PrincipalBundle
