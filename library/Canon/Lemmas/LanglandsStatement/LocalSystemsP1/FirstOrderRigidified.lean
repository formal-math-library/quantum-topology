/-
First-order deformations of connections trivialised at a point.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderCharts
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedDiscrete.GluedConnection

/-!
# Rigidified first-order deformations on the charts

Let `f : R' → R` be a surjection of algebras with kernel of square zero.  A torsor with connection
over `R'` on a chart with a point, trivialised at the point, whose reduction is horizontally
trivialised compatibly, has in normal form exactly one trivialisation: changing one by a constant
is the only freedom, and the trivialisation at the point fixes the constant.  So on an affine
line these deformations are uniquely isomorphic to the trivial one, and on the punctured line to
`d + a dt/t` for exactly one vector `a` in the kernel.

## Main definitions

* `LanglandsStatement.ProjectiveLine.valuesAt`

## Main results

* `LanglandsStatement.ProjectiveLine.existsUnique_pointed_isConnectionForm`
* `LanglandsStatement.ProjectiveLine.existsUnique_pointed_lift_zero`
* `LanglandsStatement.ProjectiveLine.existsUnique_pointed_lift_pureForm`
* `LanglandsStatement.ProjectiveLine.existsUnique_horizontal_of_pointed`
-/

noncomputable section

open TensorProduct HopfAlgebra HopfAlgebra.AffineTorsor WithConv DerivedGeometry
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {A : Type u} [CommRing A] [Algebra k A]

/-- Evaluation at a point of a chart, over a base. -/
abbrev valuesAt (R : Type u) [CommRing R] [Algebra k R] (χ : A →ₐ[k] k) : R ⊗[k] A →ₐ[k] R :=
  (Algebra.TensorProduct.rid k k R).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k R) χ)

variable {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- Evaluation at a point fixes the base. -/
theorem valuesAt_comp_includeLeft (χ : A →ₐ[k] k) :
    (valuesAt R χ).comp Algebra.TensorProduct.includeLeft = AlgHom.id k R :=
  AlgHom.ext fun r ↦ by simp

variable {D : Derivation k A A} {ω₀ : A} {P : A →ₗ[k] A} {res c₀ : A →ₗ[k] k} {f : R' →ₐ[k] R}

/-- A constant point over the unit keeps the forms that reduce to zero. -/
theorem IsConnectionForm.translateLeft_constant (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    {T : AffineTorsor k H (R' ⊗[k] A)} {δ : Derivation k T.A T.A}
    (hd : ∀ c, δ (algebraMap (R' ⊗[k] A) T.A c) =
      algebraMap (R' ⊗[k] A) T.A (baseDerivation R' D c))
    {φ : Hom (Algebra.ofId k (R' ⊗[k] A)) (unit k H) T} {ω : WithConv (H →ₗ[k] R' ⊗[k] A)}
    (hω : IsConnectionForm δ.toLinearMap φ ω)
    (hω₀ : AlgHom.convMap H (chartReduction A f) ω = 0)
    {g₀ : Points k H R'} (hg₀ : pointsMap k H f g₀ = 1) :
    IsConnectionForm δ.toLinearMap
      (translateLeft (pointsMap k H Algebra.TensorProduct.includeLeft g₀) φ) ω := by
  have hq := fun x y ↦ mul_eq_zero_of_chartReduction_eq_zero (A := A) f hf (x := x) (y := y)
  obtain ⟨η₁, hη₁₀, hη₁⟩ := (exists_point_iff_exists_tangentVector hf
    (pointForm (g₀ : WithConv (H →ₐ[k] R')) - 1)).1 ⟨g₀, hg₀, (add_sub_cancel _ _).symm⟩
  obtain ⟨η, hη⟩ := exists_tangentVector_comp ((TensorProduct.mk k R' A).flip 1) η₁
  have hval : ∀ a, η.form.ofConv a = η₁.form.ofConv a ⊗ₜ (1 : A) := fun a ↦ by rw [hη]; rfl
  have hη₀ : AlgHom.convMap H (chartReduction A f) η.form = 0 :=
    WithConv.ofConv_injective (LinearMap.ext fun a ↦ by
      show chartReduction A f (η.form.ofConv a) = 0
      rw [hval, Algebra.TensorProduct.map_tmul,
        show f (η₁.form.ofConv a) = 0 from
          LinearMap.congr_fun (congrArg WithConv.ofConv hη₁₀) a, TensorProduct.zero_tmul])
  refine (isConnectionForm_translateLeft_iff hd hω _ _).2
    ((gauge_eq_iff hq (fun x ↦ chartReduction_baseDerivation D) (η := η.form) ?_ hη₀ hω₀).2 ?_)
  · refine WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_)
    have e : (g₀ : WithConv (H →ₐ[k] R')).ofConv a =
        (1 + η₁.form : WithConv (H →ₗ[k] R')).ofConv a := by
      rw [hη₁, add_sub_cancel]
      rfl
    show (g₀ : WithConv (H →ₐ[k] R')).ofConv a ⊗ₜ (1 : A) =
      (1 + η.form : WithConv (H →ₗ[k] R' ⊗[k] A)).ofConv a
    rw [e]
    simp [hval, TensorProduct.add_tmul, Algebra.TensorProduct.algebraMap_apply]
  · refine (eq_comm.1 (add_eq_right.2 (WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_))))
    show baseDerivation R' D (η.form.ofConv a) = 0
    rw [hval, baseDerivation_tmul, Derivation.map_one_eq_zero, TensorProduct.tmul_zero]

/-- **Rigidified normal forms.** If a trivialisation lifting that of the reduction has a form that
reduces to zero, exactly one trivialisation lifts it, has the same form and is the given one at
the point. -/
theorem existsUnique_pointed_isConnectionForm (h : IsPrimitive D ω₀ P res c₀)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) {T : AffineTorsor k H (R' ⊗[k] A)}
    {δ : Derivation k T.A T.A}
    (hd : ∀ c, δ (algebraMap (R' ⊗[k] A) T.A c) =
      algebraMap (R' ⊗[k] A) T.A (baseDerivation R' D c))
    {T₀ : AffineTorsor k H (R ⊗[k] A)} (r : Hom (chartReduction A f) T T₀)
    {φ₀ : Hom (Algebra.ofId k (R ⊗[k] A)) (unit k H) T₀} (χ : A →ₐ[k] k)
    {T₁ : AffineTorsor k H R'} {T₁₀ : AffineTorsor k H R} (e : Hom (valuesAt R' χ) T T₁)
    (e₀ : Hom (valuesAt R χ) T₀ T₁₀) (r₁ : Hom f T₁ T₁₀)
    (hsq : r₁.toAlgHom.comp e.toAlgHom = e₀.toAlgHom.comp r.toAlgHom)
    {ψ₁ : Hom (Algebra.ofId k R') (unit k H) T₁}
    (hψ : e₀.mapTrivialisation φ₀ = r₁.mapTrivialisation ψ₁)
    {φ : Hom (Algebra.ofId k (R' ⊗[k] A)) (unit k H) T} (hφ : r.mapTrivialisation φ = φ₀)
    {ξ : TangentVector k H (R' ⊗[k] A)} (hξ : IsConnectionForm δ.toLinearMap φ ξ.form)
    (hξ₀ : AlgHom.convMap H (chartReduction A f) ξ.form = 0) :
    ∃! φ' : Hom (Algebra.ofId k (R' ⊗[k] A)) (unit k H) T,
      r.mapTrivialisation φ' = φ₀ ∧ IsConnectionForm δ.toLinearMap φ' ξ.form ∧
        e.mapTrivialisation φ' = ψ₁ := by
  obtain ⟨g₁, hg₁, -⟩ := existsUnique_translateLeft_eq (e.mapTrivialisation φ) ψ₁
  have hre : r₁.mapTrivialisation (e.mapTrivialisation φ) = r₁.mapTrivialisation ψ₁ := by
    rw [← hψ, ← hφ]
    exact AffineTorsor.Hom.ext ((AlgHom.comp_assoc _ _ _).symm.trans
      ((congrArg (fun F ↦ F.comp φ.toAlgHom) hsq).trans (AlgHom.comp_assoc _ _ _)))
  have hg₁₀ : pointsMap k H f g₁ = 1 := by
    have h₁ : translateLeft (pointsMap k H f g₁) (r₁.mapTrivialisation (e.mapTrivialisation φ)) =
        r₁.mapTrivialisation ψ₁ :=
      (AffineTorsor.Hom.mapTrivialisation_translateLeft r₁ g₁ _).symm.trans
        (congrArg (AffineTorsor.Hom.mapTrivialisation r₁) hg₁)
    rw [hre] at h₁
    exact (existsUnique_translateLeft_eq (r₁.mapTrivialisation ψ₁)
      (r₁.mapTrivialisation ψ₁)).unique h₁ (translateLeft_one _)
  have hconst : ∀ g : Points k H R', pointsMap k H (valuesAt R' χ)
      (pointsMap k H Algebra.TensorProduct.includeLeft g) = g := fun g ↦ by
    rw [pointsMap_pointsMap_apply, valuesAt_comp_includeLeft]
    exact Units.ext rfl
  have hlift : ∀ g : Points k H R', pointsMap k H f g = 1 →
      pointsMap k H (chartReduction A f) (pointsMap k H Algebra.TensorProduct.includeLeft g) = 1 :=
    fun g hg ↦ by
      rw [pointsMap_pointsMap_apply,
        show (chartReduction A f).comp Algebra.TensorProduct.includeLeft =
          (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A).comp f from
          AlgHom.ext fun r ↦ by simp, ← pointsMap_pointsMap_apply, hg, map_one]
  set g' : Points k H (R' ⊗[k] A) :=
    pointsMap k H Algebra.TensorProduct.includeLeft g₁ with hg'
  have h₁ : r.mapTrivialisation (translateLeft g' φ) = φ₀ := by
    rw [AffineTorsor.Hom.mapTrivialisation_translateLeft, hφ, hlift g₁ hg₁₀, translateLeft_one]
  have h₂ : IsConnectionForm δ.toLinearMap (translateLeft g' φ) ξ.form :=
    IsConnectionForm.translateLeft_constant hf hd hξ hξ₀ hg₁₀
  have h₃ : e.mapTrivialisation (translateLeft g' φ) = ψ₁ := by
    rw [AffineTorsor.Hom.mapTrivialisation_translateLeft, hg', hconst, hg₁]
  refine ⟨translateLeft g' φ, ⟨h₁, h₂, h₃⟩, ?_⟩
  · rintro φ' ⟨hφ', hφ'ξ, hφ'e⟩
    obtain ⟨g, hg, rfl⟩ := (exists_translateLeft_of_lift r hφ φ').1 hφ'
    obtain ⟨g₀, -, hg₀⟩ :=
      exists_pointsMap_includeLeft_of_horizontal h hf hd hξ hξ₀ hg hφ'ξ
    rw [← hg₀] at hφ'e ⊢
    rw [AffineTorsor.Hom.mapTrivialisation_translateLeft, hconst] at hφ'e
    rw [(existsUnique_translateLeft_eq (e.mapTrivialisation φ) ψ₁).unique hφ'e hg₁]

/-- **Maps of rigidified normal forms.** Two rigidified deformations with the same form in normal
form are related by exactly one horizontal map compatible with the reductions and with the
trivialisations at the point. -/
theorem existsUnique_horizontal_of_pointed
    {T U : AffineTorsor k H (R' ⊗[k] A)} {δ : Derivation k T.A T.A} {δ' : Derivation k U.A U.A}
    (hd : ∀ c, δ (algebraMap (R' ⊗[k] A) T.A c) =
      algebraMap (R' ⊗[k] A) T.A (baseDerivation R' D c))
    (hd' : ∀ c, δ' (algebraMap (R' ⊗[k] A) U.A c) =
      algebraMap (R' ⊗[k] A) U.A (baseDerivation R' D c))
    {T₀ : AffineTorsor k H (R ⊗[k] A)} (r : Hom (chartReduction A f) T T₀)
    (r' : Hom (chartReduction A f) U T₀)
    {φ₀ : Hom (Algebra.ofId k (R ⊗[k] A)) (unit k H) T₀} (χ : A →ₐ[k] k)
    {T₁ : AffineTorsor k H R'} (e : Hom (valuesAt R' χ) T T₁) (e' : Hom (valuesAt R' χ) U T₁)
    {ψ₁ : Hom (Algebra.ofId k R') (unit k H) T₁}
    {φ : Hom (Algebra.ofId k (R' ⊗[k] A)) (unit k H) T}
    {φ' : Hom (Algebra.ofId k (R' ⊗[k] A)) (unit k H) U}
    {ω : WithConv (H →ₗ[k] R' ⊗[k] A)}
    (hφ : r.mapTrivialisation φ = φ₀) (hφe : e.mapTrivialisation φ = ψ₁)
    (hω : IsConnectionForm δ.toLinearMap φ ω)
    (hφ' : r'.mapTrivialisation φ' = φ₀) (hφ'e : e'.mapTrivialisation φ' = ψ₁)
    (hω' : IsConnectionForm δ'.toLinearMap φ' ω)
    (huniq : ∀ ψ : Hom (Algebra.ofId k (R' ⊗[k] A)) (unit k H) U, r'.mapTrivialisation ψ = φ₀ →
      IsConnectionForm δ'.toLinearMap ψ ω → e'.mapTrivialisation ψ = ψ₁ → ψ = φ') :
    ∃! m : Hom (AlgHom.id k (R' ⊗[k] A)) T U,
      (∀ x, m.toAlgHom (δ x) = δ' (m.toAlgHom x)) ∧
        r'.toAlgHom.comp m.toAlgHom = r.toAlgHom ∧
          e'.toAlgHom.comp m.toAlgHom = e.toAlgHom := by
  obtain ⟨m, hm, -⟩ := φ.existsUnique_extend (χ := AlgHom.id k (R' ⊗[k] A)) (fun _ ↦ rfl) φ'
  have hm' : m.mapTrivialisation φ = φ' := AffineTorsor.Hom.ext hm
  refine ⟨m, ⟨(map_deriv_iff_isConnectionForm hd hd' hω m).2 (hm'.symm ▸ hω'), ?_, ?_⟩, ?_⟩
  · refine congrArg AffineTorsor.Hom.toAlgHom (φ.extend_unique
      (e := r'.comp m (χ := chartReduction A f) fun _ ↦ rfl) (e' := r) ?_)
    exact (AlgHom.comp_assoc _ _ _).trans ((congrArg r'.toAlgHom.comp hm).trans
      (congrArg AffineTorsor.Hom.toAlgHom (hφ'.trans hφ.symm)))
  · refine congrArg AffineTorsor.Hom.toAlgHom (φ.extend_unique
      (e := e'.comp m (χ := valuesAt R' χ) fun _ ↦ rfl) (e' := e) ?_)
    exact (AlgHom.comp_assoc _ _ _).trans ((congrArg e'.toAlgHom.comp hm).trans
      (congrArg AffineTorsor.Hom.toAlgHom (hφ'e.trans hφe.symm)))
  · rintro n ⟨hn, hnr, hne⟩
    have hn' : n.mapTrivialisation φ = φ' := huniq _
      ((AffineTorsor.Hom.ext ((AlgHom.comp_assoc _ _ _).symm.trans
        (congrArg (fun F ↦ F.comp φ.toAlgHom) hnr))).trans hφ)
      ((map_deriv_iff_isConnectionForm hd hd' hω n).1 hn)
      ((AffineTorsor.Hom.ext ((AlgHom.comp_assoc _ _ _).symm.trans
        (congrArg (fun F ↦ F.comp φ.toAlgHom) hne))).trans hφe)
    exact φ.extend_unique ((congrArg AffineTorsor.Hom.toAlgHom hn').trans hm.symm)

section Charts

variable [CharZero k] [Algebra.Smooth k H]

/-- **On an affine line rigidified deformations are trivial.** A connection trivialised at a
point with compatibly trivial reduction has exactly one horizontal trivialisation lifting that of
the reduction and equal to the given one at the point. -/
theorem existsUnique_pointed_lift_zero (hsurj : Function.Surjective f)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) (Q : ChartConnection H R' (taut k))
    {T₀ : AffineTorsor k H (R ⊗[k] (taut k).alg)}
    (r : Hom (chartReduction (taut k).alg f) Q.torsor T₀) {δ₀ : Derivation k T₀.A T₀.A}
    (hr : ∀ x, r.toAlgHom (Q.deriv x) = δ₀ (r.toAlgHom x))
    {φ₀ : Hom (Algebra.ofId k (R ⊗[k] (taut k).alg)) (unit k H) T₀}
    (hφ₀ : IsConnectionForm δ₀.toLinearMap φ₀ 0) (χ : (taut k).alg →ₐ[k] k)
    {T₁ : AffineTorsor k H R'} {T₁₀ : AffineTorsor k H R} (e : Hom (valuesAt R' χ) Q.torsor T₁)
    (e₀ : Hom (valuesAt R χ) T₀ T₁₀) (r₁ : Hom f T₁ T₁₀)
    (hsq : r₁.toAlgHom.comp e.toAlgHom = e₀.toAlgHom.comp r.toAlgHom)
    {ψ₁ : Hom (Algebra.ofId k R') (unit k H) T₁}
    (hψ : e₀.mapTrivialisation φ₀ = r₁.mapTrivialisation ψ₁) :
    ∃! φ : Hom (Algebra.ofId k (R' ⊗[k] (taut k).alg)) (unit k H) Q.torsor,
      r.mapTrivialisation φ = φ₀ ∧ IsConnectionForm Q.deriv.toLinearMap φ 0 ∧
        e.mapTrivialisation φ = ψ₁ := by
  obtain ⟨D, hD⟩ := (isChartPoint_taut : IsChartPoint (finitePoints k) (taut k)).exists_derivation
  obtain ⟨Pr, c₀, h⟩ : ∃ (P : (taut k).alg →ₗ[k] (taut k).alg) (c₀ : (taut k).alg →ₗ[k] k),
      IsPrimitive D 0 P 0 c₀ :=
    exists_isPrimitive_polynomial (D : Derivation k (Polynomial k) (Polynomial k)) hD
  obtain ⟨φ, hφ, hφ0⟩ := exists_lift_isConnectionForm_zero hsurj hf Q r hr hφ₀
  obtain ⟨ξ, hξ⟩ := exists_tangentVector_isConnectionForm Q.deriv Q.equivariant φ
  have hξ0 : ξ.form = 0 := hξ.unique hφ0
  have key := existsUnique_pointed_isConnectionForm h hf (Q.deriv_algebraMap isChartPoint_taut hD)
    r χ e e₀ r₁ hsq hψ hφ hξ (by rw [hξ0, map_zero])
  simpa only [hξ0] using key

/-- **On the punctured line rigidified deformations are the vectors in the kernel.** A connection
trivialised at a point with compatibly trivial reduction is, for exactly one vector `a` reducing
to zero, `d + a dt/t` in a trivialisation lifting that of the reduction and equal to the given
one at the point, and this trivialisation is unique. -/
theorem existsUnique_pointed_lift_pureForm (hsurj : Function.Surjective f)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) (Q : ChartConnection H R' (puncturedTaut k))
    {T₀ : AffineTorsor k H (R ⊗[k] (puncturedTaut k).alg)}
    (r : Hom (chartReduction (puncturedTaut k).alg f) Q.torsor T₀) {δ₀ : Derivation k T₀.A T₀.A}
    (hr : ∀ x, r.toAlgHom (Q.deriv x) = δ₀ (r.toAlgHom x))
    {φ₀ : Hom (Algebra.ofId k (R ⊗[k] (puncturedTaut k).alg)) (unit k H) T₀}
    (hφ₀ : IsConnectionForm δ₀.toLinearMap φ₀ 0) (χ : (puncturedTaut k).alg →ₐ[k] k)
    {T₁ : AffineTorsor k H R'} {T₁₀ : AffineTorsor k H R} (e : Hom (valuesAt R' χ) Q.torsor T₁)
    (e₀ : Hom (valuesAt R χ) T₀ T₁₀) (r₁ : Hom f T₁ T₁₀)
    (hsq : r₁.toAlgHom.comp e.toAlgHom = e₀.toAlgHom.comp r.toAlgHom)
    {ψ₁ : Hom (Algebra.ofId k R') (unit k H) T₁}
    (hψ : e₀.mapTrivialisation φ₀ = r₁.mapTrivialisation ψ₁) :
    ∃! a : WithConv (H →ₗ[k] R'), AlgHom.convMap H f a = 0 ∧
      ∃! φ : Hom (Algebra.ofId k (R' ⊗[k] (puncturedTaut k).alg)) (unit k H) Q.torsor,
        r.mapTrivialisation φ = φ₀ ∧ IsConnectionForm Q.deriv.toLinearMap φ
            (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a) ∧
          e.mapTrivialisation φ = ψ₁ := by
  obtain ⟨D, hD⟩ :=
    (isChartPoint_puncturedTaut : IsChartPoint puncturedFinitePoints (puncturedTaut k)).exists_derivation
  obtain ⟨Pr, res, c₀, h, -⟩ : ∃ (P : (puncturedTaut k).alg →ₗ[k] (puncturedTaut k).alg)
      (res c₀ : (puncturedTaut k).alg →ₗ[k] k),
      IsPrimitive D (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) P res c₀ ∧
        res (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) = 1 :=
    exists_isPrimitive_laurent (D : Derivation k (LaurentPolynomial k) (LaurentPolynomial k)) hD
  obtain ⟨a, ⟨ha, φ, hφ, hφa⟩, huniq⟩ :=
    existsUnique_lift_isConnectionForm_pureForm hsurj hf Q r hr hφ₀
  obtain ⟨ξ, hξ⟩ := exists_tangentVector_isConnectionForm Q.deriv Q.equivariant φ
  have hξa : ξ.form = pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a :=
    hξ.unique hφa
  have key := existsUnique_pointed_isConnectionForm h hf
    (Q.deriv_algebraMap isChartPoint_puncturedTaut hD) r χ e e₀ r₁ hsq hψ hφ hξ
      (by rw [hξa]; exact convMap_pureForm_eq_zero ha)
  rw [hξa] at key
  exact ⟨a, ⟨ha, key⟩, fun b hb ↦
    huniq b ⟨hb.1, hb.2.exists.imp fun _ h ↦ ⟨h.1, h.2.1⟩⟩⟩

end Charts

end LanglandsStatement.ProjectiveLine

end
