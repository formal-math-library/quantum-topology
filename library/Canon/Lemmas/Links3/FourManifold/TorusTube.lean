/-
Tubular neighbourhoods of tori in a 4-manifold.
-/
import Canon.Lemmas.Links3.FourManifold.DualTorusModel
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Tubular neighbourhoods of tori

A map on `T² × ℂ` is a local diffeomorphism when its lift to `ℂ × ℂ` is one.  So the radii of the
two circles of a round torus in `ℂ²` give it a tubular neighbourhood `T² × ℂ`.

## Main results

* `Published3.DualTorusModel.isLocalDiffeomorph_of_lift`
* `Published3.DualTorusModel.exists_framing_circleAbout`
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.DualTorusModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map on `T² × ℂ` is a local diffeomorphism if its lift to `ℂ × ℂ` is one. -/
theorem isLocalDiffeomorph_of_lift {c : ℝ} (hc : c ≠ 0) {R : ℂ × ℂ → M}
    (hR : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ R) {F : (Circle × Circle) × ℂ → M}
    (hF : ∀ z w : ℂ, F ((Circle.exp (c * z.re), Circle.exp (c * z.im)), w) = R (z, w)) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) I ∞ F := by
  let K : ((ℝ × ℝ) × ℂ) ≃L[ℝ] ℂ × ℂ := Complex.equivRealProdCLM.symm.prodCongr (.refl ℝ ℂ)
  have hK : IsLocalDiffeomorph ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ K := by
    have h : IsLocalDiffeomorph 𝓘(ℝ, (ℝ × ℝ) × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ K :=
      K.toDiffeomorph.isLocalDiffeomorph
    rwa [modelWithCornersSelf_prod (E := ℝ × ℝ), modelWithCornersSelf_prod (E := ℝ),
      ← chartedSpaceSelf_prod (H := ℝ × ℝ), ← chartedSpaceSelf_prod (H := ℝ)] at h
  have he := Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) hc
  have hj := (he.prodMap he).prodMap (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph
  rintro ⟨⟨a, b⟩, w⟩
  have ha (x : Circle) : Circle.exp (c * (Complex.arg x / c)) = x := by
    rw [mul_div_cancel₀ _ hc, Circle.exp_arg]
  have h := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := F)
    (hj ((Complex.arg a / c, Complex.arg b / c), w))
    ((hK _).comp I M (hR _)) (.of_forall fun u => hF ⟨u.1.1, u.1.2⟩ u.2)
  simp only [Prod.map_apply, ha] at h
  exact h

/-- The angles of a torus and its radii are local coordinates of `ℂ²`. -/
theorem isLocalDiffeomorph_radii (b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fun p : ℂ × ℂ =>
      ((b + r * Complex.exp ⟨p.2.re, p.1.re⟩ : ℂ), Complex.exp ⟨p.2.im, p.1.im⟩) := by
  let L : (ℂ × ℂ) ≃ₗ[ℝ] ℂ × ℂ :=
    { toFun := fun p => (⟨p.2.re, p.1.re⟩, ⟨p.2.im, p.1.im⟩)
      invFun := fun q => (⟨q.1.im, q.2.im⟩, ⟨q.1.re, q.2.re⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun r p => by simp [Complex.ext_iff]
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  intro p
  refine (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph (n := ∞) p).comp _ _
    (g := Prod.map (fun z => b + r * Complex.exp z) Complex.exp) ?_
  have h0 : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
  have h (x : ℂ) : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp x)).restrictScalars ℝ) x :=
    (Complex.hasDerivAt_exp x).hasFDerivAt.restrictScalars ℝ
  have h' (x : ℂ) : HasFDerivAt (fun z => b + r * Complex.exp z)
      ((ContinuousLinearMap.toSpanSingleton ℂ (r * Complex.exp x)).restrictScalars ℝ) x :=
    (((Complex.hasDerivAt_exp x).const_mul (r : ℂ)).const_add (b : ℂ)).hasFDerivAt.restrictScalars ℝ
  have hb {x : ℂ} (hx : x ≠ 0) : Bijective fun z : ℂ => z • x := mulRight_bijective₀ _ hx
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (.of_forall ((contDiff_const.add (contDiff_const.mul h0)).prodMap h0).contMDiff) ?_
  rw [mfderiv_eq_fderiv, ((h' _).prodMap _ (h _)).fderiv]
  exact (hb (mul_ne_zero (Complex.ofReal_ne_zero.2 hr) (Complex.exp_ne_zero _))).prodMap
    (hb (Complex.exp_ne_zero _))

/-- The exponential function in polar coordinates. -/
theorem exp_mk (x y : ℝ) : Complex.exp ⟨x, y⟩ = Real.exp x * Circle.exp y := by
  rw [Complex.mk_eq_add_mul_I, Complex.exp_add, Complex.ofReal_exp, Circle.coe_exp]

/-- Polar coordinates are unique. -/
theorem exp_mul_circle_inj {x x' : ℝ} {a a' : Circle}
    (h : (Real.exp x * a : ℂ) = Real.exp x' * a') : x = x' ∧ a = a' := by
  have h1 := congrArg norm h
  simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Real.abs_exp, Real.exp_eq_exp] at h1
  subst h1
  exact ⟨rfl, Circle.ext (mul_left_cancel₀ (by simp) h)⟩

/-- The torus over a round circle is framed by the radii of its two circles. -/
theorem exists_framing_circleAbout (b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∃ F : (Circle × Circle) × ℂ → ℂ × ℂ,
      IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ F ∧
        Injective F ∧ ∀ p, F (p, 0) = torus (circleAbout b r) p := by
  refine ⟨fun q => (b + r * (Real.exp q.2.re * q.1.1), Real.exp q.2.im * q.1.2), ?_,
    fun q q' h => ?_, fun p => by simp [torus, circleAbout]⟩
  · have h := isLocalDiffeomorph_of_lift one_ne_zero (isLocalDiffeomorph_radii b hr)
      (F := fun q => ((b + r * (Real.exp q.2.re * q.1.1), Real.exp q.2.im * q.1.2) : ℂ × ℂ))
      fun z w => by simp only [exp_mk, one_mul]
    rwa [modelWithCornersSelf_prod (E := ℂ), ← chartedSpaceSelf_prod (H := ℂ)] at h
  · obtain ⟨h1, h2⟩ := exp_mul_circle_inj (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr)
      (add_left_cancel (congrArg Prod.fst h)))
    obtain ⟨h3, h4⟩ := exp_mul_circle_inj (congrArg Prod.snd h)
    exact Prod.ext (Prod.ext h2 h4) (Complex.ext h1 h3)

/-- The Clifford torus is framed by the radii of its two circles. -/
theorem exists_framing_torus : ∃ F : (Circle × Circle) × ℂ → ℂ × ℂ,
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ F ∧
      Injective F ∧ ∀ p, F (p, 0) = torus (fun z => z) p := by
  have h : circleAbout 0 1 = fun z : Circle => (z : ℂ) := funext fun z => by simp [circleAbout]
  exact h ▸ exists_framing_circleAbout 0 one_ne_zero

end Published3.DualTorusModel

end
