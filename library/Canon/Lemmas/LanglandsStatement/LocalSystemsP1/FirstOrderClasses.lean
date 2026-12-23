/-
First-order classes of trivialised connections on a chart.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Basic
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.ConnectionForm
import Mathlib.RingTheory.Flat.Basic

/-!
# Deformations of the trivial connection to first order

Let `f : R' → R` have a kernel of square zero and `A` be the ring of a chart with derivation `D`
that has a primitive up to a form `ω₀`: a residue `res` with values in the ground field. Connections
on trivialised torsors over `R' ⊗ A` whose form vanishes over `R` are classified, up to maps that
are the identity over `R`, by the residue of the form, a tangent vector with values in the kernel
of `f`; each such vector `a` is the residue of the connection `d + a ω₀`, whose automorphisms over
the identity are the constant ones. On the line there are no residues and on the punctured line
`ω₀` is `dt/t`.

## Main definitions

* `LanglandsStatement.ProjectiveLine.IsPrimitive`
* `LanglandsStatement.ProjectiveLine.residueForm`, `LanglandsStatement.ProjectiveLine.pureForm`

## Main results

* `LanglandsStatement.ProjectiveLine.exists_translateLeft_isConnectionForm_pureForm`
* `LanglandsStatement.ProjectiveLine.exists_horizontal_iff_residueForm_eq`
* `LanglandsStatement.ProjectiveLine.exists_chartConnection_pureForm`
* `LanglandsStatement.ProjectiveLine.exists_pointsMap_includeLeft_of_horizontal`
-/

noncomputable section

open TensorProduct HopfAlgebra HopfAlgebra.AffineTorsor WithConv DerivedGeometry.DeRhamLine

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Primitive

variable {A : Type u} [CommRing A] [Algebra k A]

/-- A primitive `P`, residue `res` and constant term `c₀` for a derivation, up to `ω₀`. -/
structure IsPrimitive (D : Derivation k A A) (ω₀ : A) (P : A →ₗ[k] A) (res c₀ : A →ₗ[k] k) :
    Prop where
  /-- Every element is a derivative plus a multiple of the form. -/
  deriv_add : ∀ a, D (P a) + res a • ω₀ = a
  /-- Derivatives have no residue. -/
  res_deriv : ∀ a, res (D a) = 0
  /-- An element is the primitive of its derivative plus a constant. -/
  add_const : ∀ a, P (D a) + c₀ a • (1 : A) = a

variable {D : Derivation k A A} {ω₀ : A} {P : A →ₗ[k] A} {res c₀ : A →ₗ[k] k}
  (R' : Type u) [CommRing R'] [Algebra k R']

/-- A functional on the chart, over a base. -/
def baseFunctional (φ : A →ₗ[k] k) : R' ⊗[k] A →ₗ[k] R' :=
  (TensorProduct.rid k R').toLinearMap ∘ₗ φ.lTensor R'

/-- The functional on a pure tensor. -/
@[simp]
theorem baseFunctional_tmul (φ : A →ₗ[k] k) (r : R') (a : A) :
    baseFunctional R' φ (r ⊗ₜ a) = φ a • r := by
  simp [baseFunctional]

/-- Over a base every element is a derivative plus a multiple of the form. -/
theorem IsPrimitive.base_deriv_add (h : IsPrimitive D ω₀ P res c₀) (x : R' ⊗[k] A) :
    baseDerivation R' D (P.lTensor R' x) + baseFunctional R' res x ⊗ₜ ω₀ = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz =>
    simp only [map_add, TensorProduct.add_tmul]
    conv_rhs => rw [← hy, ← hz]
    abel
  | tmul r a =>
    rw [LinearMap.lTensor_tmul, baseDerivation_tmul, baseFunctional_tmul, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_add, h.deriv_add]

/-- Over a base derivatives have no residue. -/
theorem IsPrimitive.base_res_deriv (h : IsPrimitive D ω₀ P res c₀) (x : R' ⊗[k] A) :
    baseFunctional R' res (baseDerivation R' D x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, add_zero]
  | tmul r a => rw [baseDerivation_tmul, baseFunctional_tmul, h.res_deriv, zero_smul]

/-- Over a base an element is the primitive of its derivative plus a constant. -/
theorem IsPrimitive.base_add_const (h : IsPrimitive D ω₀ P res c₀) (x : R' ⊗[k] A) :
    P.lTensor R' (baseDerivation R' D x) + baseFunctional R' c₀ x ⊗ₜ (1 : A) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz =>
    simp only [map_add, TensorProduct.add_tmul]
    conv_rhs => rw [← hy, ← hz]
    abel
  | tmul r a =>
    rw [baseDerivation_tmul, LinearMap.lTensor_tmul, baseFunctional_tmul, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_add, h.add_const]

end Primitive

section Reduction

variable {A : Type u} [CommRing A] [Algebra k A] {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] (f : R' →ₐ[k] R)

variable (A) in
/-- The reduction of the functions on the chart. -/
abbrev chartReduction : R' ⊗[k] A →ₐ[k] R ⊗[k] A :=
  Algebra.TensorProduct.map f (AlgHom.id k A)

/-- Reduction commutes with the operators on the chart. -/
theorem chartReduction_lTensor (L : A →ₗ[k] A) (x : R' ⊗[k] A) :
    chartReduction A f (L.lTensor R' x) = L.lTensor R (chartReduction A f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul r a => simp

/-- Reduction commutes with the functionals on the chart. -/
theorem map_baseFunctional (φ : A →ₗ[k] k) (x : R' ⊗[k] A) :
    f (baseFunctional R' φ x) = baseFunctional R φ (chartReduction A f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul r a => simp

/-- Elements in the kernel of the reduction multiply to zero. -/
theorem mul_eq_zero_of_chartReduction_eq_zero (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    {x y : R' ⊗[k] A} (hx : chartReduction A f x = 0) (hy : chartReduction A f y = 0) :
    x * y = 0 := by
  have hex : Function.Exact ((LinearMap.ker f.toLinearMap).subtype.rTensor A)
      (f.toLinearMap.rTensor A) :=
    Module.Flat.rTensor_exact A (LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm)
  have hker : ∀ z, chartReduction A f z = 0 →
      ∃ z', (LinearMap.ker f.toLinearMap).subtype.rTensor A z' = z := fun z hz ↦
    (hex z).1 ((show f.toLinearMap.rTensor A z = chartReduction A f z by
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul r a => simp).trans hz)
  obtain ⟨x', rfl⟩ := hker x hx
  obtain ⟨y', rfl⟩ := hker y hy
  clear hx hy
  induction x' using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_mul, hp, hq, add_zero]
  | tmul r a =>
    induction y' using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq, add_zero]
    | tmul s b =>
      simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype,
        Algebra.TensorProduct.tmul_mul_tmul]
      rw [hf r.1 s.1 r.2 s.2, TensorProduct.zero_tmul]

end Reduction

section Forms

variable {C C' : Type u} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C']

/-- The composite of a tangent vector and a linear map is one. -/
theorem exists_tangentVector_comp (L : C →ₗ[k] C') (ξ : TangentVector k H C) :
    ∃ η : TangentVector k H C', η.form = toConv (L ∘ₗ ξ.form.ofConv) := by
  refine ⟨⟨toConv (L ∘ₗ ξ.form.ofConv), fun a b ↦ ?_⟩, rfl⟩
  show L (ξ.form.ofConv (a * b)) = _
  rw [ξ.leibniz, mul_comm (ξ.form.ofConv a), ← Algebra.smul_def, ← Algebra.smul_def, map_add,
    map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
  simp [mul_comm]

variable {q : C →ₐ[k] C'}

/-- Forms that reduce to zero multiply to zero. -/
theorem convMul_eq_zero (hq : ∀ x y, q x = 0 → q y = 0 → x * y = 0)
    {F G : WithConv (H →ₗ[k] C)} (hF : AlgHom.convMap H q F = 0)
    (hG : AlgHom.convMap H q G = 0) : F * G = 0 := by
  have hF' : ∀ a, q (F.ofConv a) = 0 := fun a ↦ LinearMap.congr_fun (congrArg WithConv.ofConv hF) a
  have hG' : ∀ a, q (G.ofConv a) = 0 := fun a ↦ LinearMap.congr_fun (congrArg WithConv.ofConv hG) a
  refine WithConv.ofConv_injective (LinearMap.ext fun h ↦ ?_)
  simp only [LinearMap.convMul_apply, ofConv_zero, LinearMap.zero_apply]
  induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul a b => simpa using hq _ _ (hF' a) (hG' b)

/-- The points over the unit are the unit plus the tangent vectors that reduce to zero. -/
theorem exists_point_iff_exists_tangentVector (hq : ∀ x y, q x = 0 → q y = 0 → x * y = 0)
    (F : WithConv (H →ₗ[k] C)) :
    (∃ g : Points k H C, pointsMap k H q g = 1 ∧ pointForm (g : WithConv (H →ₐ[k] C)) = 1 + F) ↔
      ∃ η : TangentVector k H C, AlgHom.convMap H q η.form = 0 ∧ η.form = F := by
  constructor
  · rintro ⟨g, hg, hgF⟩
    have hF : AlgHom.convMap H q F = 0 := by
      have h := congrArg (AlgHom.convMap H q) hgF
      rw [map_add, map_one, convMap_pointForm] at h
      have h' : pointForm ((pointsMap k H q g : WithConv (H →ₐ[k] C'))) = 1 + _ := h
      rw [hg, Units.val_one, map_one, left_eq_add] at h'
      exact h'
    have hv : ∀ a, F.ofConv a = (g : WithConv (H →ₐ[k] C)).ofConv a -
        algebraMap k C (Coalgebra.counit a) := fun a ↦ by
      have h : (g : WithConv (H →ₐ[k] C)).ofConv a =
          (1 + F : WithConv (H →ₗ[k] C)).ofConv a :=
        LinearMap.congr_fun (congrArg WithConv.ofConv hgF) a
      rw [h]
      simp
    have hm : ∀ a, q (F.ofConv a) = 0 := fun a ↦
      LinearMap.congr_fun (congrArg WithConv.ofConv hF) a
    refine ⟨⟨F, fun a b ↦ ?_⟩, hF, rfl⟩
    have hab := hq _ _ (hm a) (hm b)
    rw [hv, hv] at hab
    rw [hv, hv, hv, map_mul, Bialgebra.counit_mul, map_mul]
    linear_combination hab
  · rintro ⟨η, hη, rfl⟩
    have hm : ∀ a, q (η.form.ofConv a) = 0 := fun a ↦
      LinearMap.congr_fun (congrArg WithConv.ofConv hη) a
    let x : H →ₐ[k] C := AlgHom.ofLinearMap (Algebra.linearMap k C ∘ₗ Coalgebra.counit + η.form.ofConv)
      (by simp [Bialgebra.tangent_apply_one η.leibniz]) fun a b ↦ by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
          Bialgebra.counit_mul, map_mul, η.leibniz a b]
        linear_combination -(hq _ _ (hm a) (hm b))
    refine ⟨Points.ofAlgHom k H x, Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)),
      WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_)⟩
    · simp [x, hm]
    · simp [pointForm, x]

/-- A form that reduces to zero is unchanged by the forms of the points over the unit. -/
theorem gauge_eq_iff {d : Derivation k C C} (hq : ∀ x y, q x = 0 → q y = 0 → x * y = 0)
    (hd : ∀ x, q x = 0 → q (d x) = 0) {g : Points k H C} {η ω ω' : WithConv (H →ₗ[k] C)}
    (hg : pointForm (g : WithConv (H →ₐ[k] C)) = 1 + η) (hη : AlgHom.convMap H q η = 0)
    (hω : AlgHom.convMap H q ω = 0) :
    ω' * pointForm (g : WithConv (H →ₐ[k] C)) =
        derivForm d.toLinearMap (pointForm (g : WithConv (H →ₐ[k] C))) +
          pointForm (g : WithConv (H →ₐ[k] C)) * ω ↔
      ω' = derivForm d.toLinearMap η + ω := by
  have hdη : AlgHom.convMap H q (derivForm d.toLinearMap η) = 0 :=
    WithConv.ofConv_injective (LinearMap.ext fun a ↦
      hd _ (LinearMap.congr_fun (congrArg WithConv.ofConv hη) a))
  have hd1 : derivForm d.toLinearMap (1 + η) = derivForm d.toLinearMap η :=
    WithConv.ofConv_injective (LinearMap.ext fun a ↦ by simp)
  have h0 : AlgHom.convMap H q (derivForm d.toLinearMap η + ω) = 0 := by
    rw [map_add, hdη, hω, add_zero]
  have key : (derivForm d.toLinearMap η + ω) * pointForm (g : WithConv (H →ₐ[k] C)) =
      derivForm d.toLinearMap (pointForm (g : WithConv (H →ₐ[k] C))) +
        pointForm (g : WithConv (H →ₐ[k] C)) * ω := by
    rw [hg, hd1, mul_add, mul_one, convMul_eq_zero hq h0 hη, add_zero, add_mul, one_mul,
      convMul_eq_zero hq hη hω, add_zero]
  exact ⟨fun h ↦ ((Units.map (pointForm (k := k) (H := H) (B := C)) g).mul_left_inj).1
    (h.trans key.symm), fun h ↦ h ▸ key⟩

end Forms

variable {A : Type u} [CommRing A] [Algebra k A] {D : Derivation k A A} {ω₀ : A}
  {P : A →ₗ[k] A} {res c₀ : A →ₗ[k] k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {f : R' →ₐ[k] R}

variable (res) in
/-- The residue of a form. -/
abbrev residueForm (ω : WithConv (H →ₗ[k] R' ⊗[k] A)) : WithConv (H →ₗ[k] R') :=
  toConv (baseFunctional R' res ∘ₗ ω.ofConv)

variable (ω₀) in
/-- The form `a ω₀` of a vector `a` on the base. -/
abbrev pureForm (a : WithConv (H →ₗ[k] R')) : WithConv (H →ₗ[k] R' ⊗[k] A) :=
  toConv ((TensorProduct.mk k R' A).flip ω₀ ∘ₗ a.ofConv)

/-- The derivative keeps the kernel of the reduction. -/
theorem chartReduction_baseDerivation (D : Derivation k A A) {x : R' ⊗[k] A}
    (hx : chartReduction A f x = 0) : chartReduction A f (baseDerivation R' D x) = 0 :=
  (chartReduction_lTensor f D.toLinearMap x).trans (by rw [hx, map_zero])

variable {T U : AffineTorsor k H (R' ⊗[k] A)} {δ : Derivation k T.A T.A}
  {δ' : Derivation k U.A U.A}

/-- **Normal form.** A connection whose form reduces to zero is `d + a ω₀` in a trivialisation
that is the same over the reduction, `a` being the residue of the form. -/
theorem exists_translateLeft_isConnectionForm_pureForm (h : IsPrimitive D ω₀ P res c₀)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    (hd : ∀ c, δ (algebraMap (R' ⊗[k] A) T.A c) =
      algebraMap (R' ⊗[k] A) T.A (baseDerivation R' D c))
    {φ : Hom (Algebra.ofId k (R' ⊗[k] A)) (unit k H) T} {ξ : TangentVector k H (R' ⊗[k] A)}
    (hξ : IsConnectionForm δ.toLinearMap φ ξ.form)
    (hξ₀ : AlgHom.convMap H (chartReduction A f) ξ.form = 0) :
    ∃ g : Points k H (R' ⊗[k] A), pointsMap k H (chartReduction A f) g = 1 ∧
      IsConnectionForm δ.toLinearMap (translateLeft g φ)
        (pureForm ω₀ (residueForm res ξ.form)) := by
  have hq := fun x y ↦ mul_eq_zero_of_chartReduction_eq_zero (A := A) f hf (x := x) (y := y)
  obtain ⟨η, hη⟩ := exists_tangentVector_comp (-(P.lTensor R')) ξ
  have hη₀ : AlgHom.convMap H (chartReduction A f) η.form = 0 := by
    refine WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_)
    show chartReduction A f (η.form.ofConv a) = 0
    rw [hη, ofConv_toConv, LinearMap.comp_apply, LinearMap.neg_apply, map_neg,
      chartReduction_lTensor,
      show chartReduction A f (ξ.form.ofConv a) = 0 from
        LinearMap.congr_fun (congrArg WithConv.ofConv hξ₀) a, map_zero, neg_zero]
  obtain ⟨g, hg, hgη⟩ :=
    (exists_point_iff_exists_tangentVector hq η.form).2 ⟨η, hη₀, rfl⟩
  refine ⟨g, hg, (isConnectionForm_translateLeft_iff hd hξ g _).2
    ((gauge_eq_iff hq (fun x ↦ chartReduction_baseDerivation D) hgη hη₀ hξ₀).2
      (WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_)))⟩
  show baseFunctional R' res (ξ.form.ofConv a) ⊗ₜ ω₀ =
    baseDerivation R' D (η.form.ofConv a) + ξ.form.ofConv a
  conv_rhs => arg 2; rw [← h.base_deriv_add R' (ξ.form.ofConv a)]
  rw [hη, ofConv_toConv, LinearMap.comp_apply, LinearMap.neg_apply, map_neg, neg_add_cancel_left]

/-- **Classification.** Two connections whose forms reduce to zero are related by a horizontal
map that is the identity over the reduction exactly when their residues agree. -/
theorem exists_horizontal_iff_residueForm_eq (h : IsPrimitive D ω₀ P res c₀)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    (hd : ∀ c, δ (algebraMap (R' ⊗[k] A) T.A c) =
      algebraMap (R' ⊗[k] A) T.A (baseDerivation R' D c))
    (hd' : ∀ c, δ' (algebraMap (R' ⊗[k] A) U.A c) =
      algebraMap (R' ⊗[k] A) U.A (baseDerivation R' D c))
    {φ : Hom (Algebra.ofId k (R' ⊗[k] A)) (unit k H) T} {ξ : TangentVector k H (R' ⊗[k] A)}
    (hξ : IsConnectionForm δ.toLinearMap φ ξ.form)
    (hξ₀ : AlgHom.convMap H (chartReduction A f) ξ.form = 0)
    {ψ : Hom (Algebra.ofId k (R' ⊗[k] A)) (unit k H) U} {ξ' : TangentVector k H (R' ⊗[k] A)}
    (hξ' : IsConnectionForm δ'.toLinearMap ψ ξ'.form)
    (hξ'₀ : AlgHom.convMap H (chartReduction A f) ξ'.form = 0) :
    (∃ (e : Hom (AlgHom.id k (R' ⊗[k] A)) T U) (g : Points k H (R' ⊗[k] A)),
        (∀ a, e.toAlgHom (δ a) = δ' (e.toAlgHom a)) ∧
          pointsMap k H (chartReduction A f) g = 1 ∧
            e.mapTrivialisation φ = translateLeft g ψ) ↔
      residueForm res ξ.form = residueForm res ξ'.form := by
  have hq := fun x y ↦ mul_eq_zero_of_chartReduction_eq_zero (A := A) f hf (x := x) (y := y)
  constructor
  · rintro ⟨e, g, he, hg, heg⟩
    obtain ⟨η, hη₀, hη⟩ := (exists_point_iff_exists_tangentVector hq
      (pointForm (g : WithConv (H →ₐ[k] R' ⊗[k] A)) - 1)).1 ⟨g, hg, (add_sub_cancel _ _).symm⟩
    have hform := (map_deriv_iff_isConnectionForm hd hd' hξ e).1 he
    rw [heg] at hform
    have e' := (gauge_eq_iff hq (fun x ↦ chartReduction_baseDerivation D)
      (by rw [hη, add_sub_cancel] : _ = 1 + η.form) hη₀ hξ'₀).1
        ((isConnectionForm_translateLeft_iff hd' hξ' g _).1 hform)
    rw [e']
    refine WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_)
    show baseFunctional R' res (baseDerivation R' D (η.form.ofConv a) + ξ'.form.ofConv a) = _
    rw [map_add, h.base_res_deriv (R' := R'), zero_add]
    rfl
  · intro hres
    obtain ⟨g₁, hg₁, hφ⟩ := exists_translateLeft_isConnectionForm_pureForm h hf hd hξ hξ₀
    obtain ⟨g₂, hg₂, hψ⟩ := exists_translateLeft_isConnectionForm_pureForm h hf hd' hξ' hξ'₀
    obtain ⟨e, he, -⟩ := (translateLeft g₁ φ).existsUnique_extend
      (χ := AlgHom.id k (R' ⊗[k] A)) (fun _ ↦ rfl) (translateLeft g₂ ψ)
    have he' : e.mapTrivialisation (translateLeft g₁ φ) = translateLeft g₂ ψ := Hom.ext he
    refine ⟨e, g₁⁻¹ * g₂, (map_deriv_iff_isConnectionForm hd hd' hφ e).2 ?_, ?_, ?_⟩
    · rw [he', hres]
      exact hψ
    · rw [map_mul, map_inv, hg₁, hg₂, inv_one, one_mul]
    · rw [← translateLeft_translateLeft, ← he', Hom.mapTrivialisation_translateLeft,
        translateLeft_translateLeft,
        show pointsMap k H (AlgHom.id k (R' ⊗[k] A)) g₁ = g₁ from Units.ext rfl, inv_mul_cancel,
        translateLeft_one]

/-- **Existence.** For every vector `a` the trivial torsor carries the connection `d + a ω₀`. -/
theorem exists_chartConnection_pureForm {τ : LinePoint k}
    {D : Derivation k τ.alg τ.alg} (hD : D τ.pt = 1) (ω₀ : τ.alg) (a : TangentVector k H R') :
    ∃ (Q : ChartConnection H R' τ) (φ : Hom (Algebra.ofId k (R' ⊗[k] τ.alg)) (unit k H) Q.torsor)
      (ξ : TangentVector k H (R' ⊗[k] τ.alg)),
      ξ.form = pureForm ω₀ a.form ∧ IsConnectionForm Q.deriv.toLinearMap φ ξ.form := by
  obtain ⟨ξ, hξ⟩ := exists_tangentVector_comp ((TensorProduct.mk k R' τ.alg).flip ω₀) a
  obtain ⟨δ, hδ, hd, hform⟩ := exists_derivation_isConnectionForm (baseDerivation R' D) ξ
    (trivialisation k H (R' ⊗[k] τ.alg))
  refine ⟨⟨trivial k H (R' ⊗[k] τ.alg), ?_, δ, hδ, fun r ↦ ?_, ?_⟩,
    trivialisation k H (R' ⊗[k] τ.alg), ξ, hξ, hform⟩
  · exact ⟨_, inferInstance, inferInstance, AlgHom.id k _,
      RingHom.Etale.of_bijective Function.bijective_id,
      RingHom.FaithfullyFlat.of_bijective Function.bijective_id, trivial k H _,
      ⟨Hom.id _⟩, ⟨trivialisation k H _⟩⟩
  · rw [hd, baseDerivation_tmul, Derivation.map_one_eq_zero, TensorProduct.tmul_zero, map_zero]
  · rw [hd, baseDerivation_tmul, hD, ← Algebra.TensorProduct.one_def, map_one]

/-- The residue of `d + a ω₀` is `a`. -/
theorem residueForm_pureForm (hω₀ : res ω₀ = 1) (a : WithConv (H →ₗ[k] R')) :
    residueForm res (pureForm ω₀ a) = a :=
  WithConv.ofConv_injective (LinearMap.ext fun h ↦ by simp [hω₀])

/-- The residue of a form that reduces to zero reduces to zero. -/
theorem convMap_residueForm_eq_zero {ω : WithConv (H →ₗ[k] R' ⊗[k] A)}
    (hω : AlgHom.convMap H (chartReduction A f) ω = 0) :
    AlgHom.convMap H f (residueForm res ω) = 0 :=
  WithConv.ofConv_injective (LinearMap.ext fun h ↦ (map_baseFunctional f res _).trans
    ((congrArg _ (LinearMap.congr_fun (congrArg WithConv.ofConv hω) h)).trans (map_zero _)))

/-- A vector that reduces to zero gives a form that reduces to zero. -/
theorem convMap_pureForm_eq_zero {a : WithConv (H →ₗ[k] R')}
    (ha : AlgHom.convMap H f a = 0) :
    AlgHom.convMap H (chartReduction A f) (pureForm ω₀ a) = 0 :=
  WithConv.ofConv_injective (LinearMap.ext fun h ↦ by
    have h0 : f (a.ofConv h) = 0 := LinearMap.congr_fun (congrArg WithConv.ofConv ha) h
    show chartReduction A f (a.ofConv h ⊗ₜ ω₀) = 0
    rw [Algebra.TensorProduct.map_tmul, h0, TensorProduct.zero_tmul])

/-- **Automorphisms.** A change of trivialisation over the identity that keeps a form reducing to
zero is constant. -/
theorem exists_pointsMap_includeLeft_of_horizontal (h : IsPrimitive D ω₀ P res c₀)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    (hd : ∀ c, δ (algebraMap (R' ⊗[k] A) T.A c) =
      algebraMap (R' ⊗[k] A) T.A (baseDerivation R' D c))
    {φ : Hom (Algebra.ofId k (R' ⊗[k] A)) (unit k H) T} {ξ : TangentVector k H (R' ⊗[k] A)}
    (hξ : IsConnectionForm δ.toLinearMap φ ξ.form)
    (hξ₀ : AlgHom.convMap H (chartReduction A f) ξ.form = 0)
    {g : Points k H (R' ⊗[k] A)} (hg : pointsMap k H (chartReduction A f) g = 1)
    (hgξ : IsConnectionForm δ.toLinearMap (translateLeft g φ) ξ.form) :
    ∃ g₀ : Points k H R', pointsMap k H f g₀ = 1 ∧
      pointsMap k H Algebra.TensorProduct.includeLeft g₀ = g := by
  have hq := fun x y ↦ mul_eq_zero_of_chartReduction_eq_zero (A := A) f hf (x := x) (y := y)
  obtain ⟨η, hη₀, hη⟩ := (exists_point_iff_exists_tangentVector hq
    (pointForm (g : WithConv (H →ₐ[k] R' ⊗[k] A)) - 1)).1 ⟨g, hg, (add_sub_cancel _ _).symm⟩
  have e := (gauge_eq_iff hq (fun x ↦ chartReduction_baseDerivation D)
    (by rw [hη, add_sub_cancel] : _ = 1 + η.form) hη₀ hξ₀).1
      ((isConnectionForm_translateLeft_iff hd hξ g _).1 hgξ)
  have hdη : ∀ a, baseDerivation R' D (η.form.ofConv a) = 0 := fun a ↦
    add_eq_right.1 (LinearMap.congr_fun (congrArg WithConv.ofConv e) a).symm
  obtain ⟨η₁, hη₁⟩ := exists_tangentVector_comp (baseFunctional R' c₀) η
  have hval : ∀ a, η₁.form.ofConv a ⊗ₜ (1 : A) = η.form.ofConv a := fun a ↦ by
    conv_rhs => rw [← h.base_add_const R' (η.form.ofConv a), hdη, map_zero, zero_add]
    rw [hη₁]
    rfl
  have hη₁₀ : AlgHom.convMap H f η₁.form = 0 := by
    refine WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_)
    show f (η₁.form.ofConv a) = 0
    rw [hη₁, ofConv_toConv, LinearMap.comp_apply, map_baseFunctional,
      show chartReduction A f (η.form.ofConv a) = 0 from
        LinearMap.congr_fun (congrArg WithConv.ofConv hη₀) a, map_zero]
  obtain ⟨g₀, hg₀, hg₀η⟩ := (exists_point_iff_exists_tangentVector hf η₁.form).2 ⟨η₁, hη₁₀, rfl⟩
  refine ⟨g₀, hg₀, Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_))⟩
  have e₀ : (g₀ : WithConv (H →ₐ[k] R')).ofConv a =
      (1 + η₁.form : WithConv (H →ₗ[k] R')).ofConv a :=
    LinearMap.congr_fun (congrArg WithConv.ofConv hg₀η) a
  have e₁ : (g : WithConv (H →ₐ[k] R' ⊗[k] A)).ofConv a =
      (1 + η.form : WithConv (H →ₗ[k] R' ⊗[k] A)).ofConv a := by
    rw [hη, add_sub_cancel]
    rfl
  show (g₀ : WithConv (H →ₐ[k] R')).ofConv a ⊗ₜ (1 : A) =
    (g : WithConv (H →ₐ[k] R' ⊗[k] A)).ofConv a
  rw [e₀, e₁]
  simp [TensorProduct.add_tmul, hval, Algebra.TensorProduct.algebraMap_apply]

end LanglandsStatement.ProjectiveLine

end
