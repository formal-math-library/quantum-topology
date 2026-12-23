/-
The forms of trivialised connections on affine torsors.
-/
import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.FirstOrder
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.PuncturedLineFunctor
import Canon.RingTheory.Coalgebra.Convolution
import Mathlib.Algebra.DualNumber

/-!
# Forms of connections on trivialised torsors

An equivariant derivation `δ` of a torsor over a derivation `d` of its base has, in a
trivialisation `φ`, a form `ω` with values in the base: the tangent vector with `δ φ = ω φ` in
the convolution algebra. Every tangent vector occurs, translating the trivialisation by `g` makes
`ω` into `ω'` with `ω' g = d g + g ω`, and a map of torsors is horizontal exactly when the forms in
a trivialisation and in its image agree.

## Main definitions

* `LanglandsStatement.ProjectiveLine.IsConnectionForm`

## Main results

* `LanglandsStatement.ProjectiveLine.exists_tangentVector_isConnectionForm`
* `LanglandsStatement.ProjectiveLine.exists_derivation_isConnectionForm`
* `LanglandsStatement.ProjectiveLine.isConnectionForm_translateLeft_iff`
* `LanglandsStatement.ProjectiveLine.map_deriv_iff_isConnectionForm`
-/

noncomputable section

open TensorProduct HopfAlgebra HopfAlgebra.AffineTorsor WithConv TrivSqZeroExt

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Convolution

variable {A : Type u} [CommRing A] [Algebra k A]

/-- The derivative of a form. -/
abbrev derivForm (δ : A →ₗ[k] A) (F : WithConv (H →ₗ[k] A)) : WithConv (H →ₗ[k] A) :=
  toConv (δ ∘ₗ F.ofConv)

/-- The derivative of a product of forms. -/
theorem derivForm_mul (δ : Derivation k A A) (F G : WithConv (H →ₗ[k] A)) :
    derivForm δ.toLinearMap (F * G) =
      derivForm δ.toLinearMap F * G + F * derivForm δ.toLinearMap G := by
  refine WithConv.ofConv_injective (LinearMap.ext fun h ↦ ?_)
  show δ ((F * G).ofConv h) =
    (derivForm δ.toLinearMap F * G).ofConv h + (F * derivForm δ.toLinearMap G).ofConv h
  simp only [LinearMap.convMul_apply]
  induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
    ring

/-- The infinitesimal part of a product of points with values in the dual numbers. -/
theorem snd_convMul (x y : WithConv (H →ₐ[k] DualNumber A)) (h : H) :
    ((x * y).ofConv h).snd =
      (toConv ((sndHom A A).restrictScalars k ∘ₗ x.ofConv.toLinearMap) *
            pointForm (toConv ((fstHom k A A).comp y.ofConv)) +
          pointForm (toConv ((fstHom k A A).comp x.ofConv)) *
            toConv ((sndHom A A).restrictScalars k ∘ₗ y.ofConv.toLinearMap)).ofConv h := by
  simp only [ofConv_add, LinearMap.add_apply, LinearMap.convMul_apply, AlgHom.convMul_apply]
  induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, TrivSqZeroExt.snd_add, ha, hb]; abel
  | tmul a b => simp [pointForm, mul_comm, add_comm]

/-- The linear forms of a composite are the composites of the linear forms. -/
theorem convMap_pointForm {B : Type u} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (x : WithConv (H →ₐ[k] A)) :
    AlgHom.convMap H f (pointForm x) = pointForm (toConv (f.comp x.ofConv)) :=
  rfl

/-- A linear form that is the infinitesimal part of a point over the unit is a tangent vector. -/
theorem exists_tangentVector_of_fst_eq (x : WithConv (H →ₐ[k] DualNumber A))
    (hx : toConv ((fstHom k A A).comp x.ofConv) = 1) :
    ∃ ξ : TangentVector k H A,
      ξ.form = toConv ((sndHom A A).restrictScalars k ∘ₗ x.ofConv.toLinearMap) := by
  have h1 : ∀ a, (x.ofConv a).fst = algebraMap k A (Coalgebra.counit a) := fun a ↦
    congrArg (fun p : WithConv (H →ₐ[k] A) ↦ p.ofConv a) hx
  refine ⟨⟨toConv ((sndHom A A).restrictScalars k ∘ₗ x.ofConv.toLinearMap), fun a b ↦ ?_⟩, rfl⟩
  show (x.ofConv (a * b)).snd = _
  simp [h1]

end Convolution

variable {C : Type u} [CommRing C] [Algebra k C] {T : AffineTorsor k H C}

/-- `ω` is the form of `δ` in the trivialisation `φ`. -/
def IsConnectionForm (δ : T.A →ₗ[k] T.A) (φ : Hom (Algebra.ofId k C) (unit k H) T)
    (ω : WithConv (H →ₗ[k] C)) : Prop :=
  derivForm δ (pointForm (homPoint φ : WithConv (H →ₐ[k] T.A))) =
    AlgHom.convMap H T.baseMap ω * pointForm (homPoint φ : WithConv (H →ₐ[k] T.A))

/-- The value of a derivation on a trivialisation. -/
theorem IsConnectionForm.apply {δ : T.A →ₗ[k] T.A} {φ : Hom (Algebra.ofId k C) (unit k H) T}
    {ω : WithConv (H →ₗ[k] C)} (hω : IsConnectionForm δ φ ω) (h : H) :
    δ (φ.toAlgHom h) = (AlgHom.convMap H T.baseMap ω *
      pointForm (homPoint φ : WithConv (H →ₐ[k] T.A))).ofConv h :=
  LinearMap.congr_fun (congrArg WithConv.ofConv hω) h

/-- Multiplication by the form of a point of the group is injective. -/
theorem mul_pointForm_injective (u : Points k H T.A) :
    Function.Injective (· * pointForm (u : WithConv (H →ₐ[k] T.A))) :=
  fun _ _ h ↦ ((Units.map (pointForm (k := k) (H := H) (B := T.A)) u).mul_left_inj).1 h

/-- The form of a derivation in a trivialisation is unique. -/
theorem IsConnectionForm.unique {δ : T.A →ₗ[k] T.A} {φ : Hom (Algebra.ofId k C) (unit k H) T}
    {ω ω' : WithConv (H →ₗ[k] C)} (hω : IsConnectionForm δ φ ω)
    (hω' : IsConnectionForm δ φ ω') : ω = ω' := by
  have h := mul_pointForm_injective (homPoint φ) (hω.symm.trans hω')
  exact WithConv.ofConv_injective (LinearMap.ext fun a ↦ T.injective_baseMap
    (LinearMap.congr_fun (congrArg WithConv.ofConv h) a))

/-- Two maps out of a trivialised torsor with the Leibniz rule along one algebra map agree when
they agree on the base and on the trivialisation. -/
theorem linearMap_ext_of_leibniz (φ : Hom (Algebra.ofId k C) (unit k H) T) {B : Type u}
    [CommRing B] [Algebra k B] (f : T.A →ₐ[k] B) {D D' : T.A →ₗ[k] B}
    (hD : ∀ a b, D (a * b) = f a * D b + f b * D a)
    (hD' : ∀ a b, D' (a * b) = f a * D' b + f b * D' a)
    (hb : ∀ c, D (algebraMap C T.A c) = D' (algebraMap C T.A c))
    (hφ : ∀ h, D (φ.toAlgHom h) = D' (φ.toAlgHom h)) : D = D' := by
  have lift : ∀ E : T.A →ₗ[k] B, (∀ a b, E (a * b) = f a * E b + f b * E a) →
      ∃ g : T.A →ₐ[k] DualNumber B, ∀ a, g a = inl (f a) + inr (E a) := fun E hE ↦ by
    have h1 : E 1 = 0 := by simpa using hE 1 1
    exact ⟨AlgHom.ofLinearMap
      ((inlAlgHom k B B).toLinearMap ∘ₗ f.toLinearMap + (inrHom B B).restrictScalars k ∘ₗ E)
      (by ext <;> simp [h1]) fun a b ↦ by ext <;> simp [hE, mul_comm], fun _ ↦ rfl⟩
  obtain ⟨g, hg⟩ := lift D hD
  obtain ⟨g', hg'⟩ := lift D' hD'
  have e : g = g' := φ.algHom_ext (fun h ↦ by rw [hg, hg', hφ]) fun c ↦ by rw [hg, hg', hb]
  refine LinearMap.ext fun a ↦ ?_
  simpa [hg, hg'] using congrArg snd (DFunLike.congr_fun e a)

variable {d : Derivation k C C}

/-- An equivariant derivation over the base has a tangent vector as its form in every
trivialisation. -/
theorem exists_tangentVector_isConnectionForm (δ : Derivation k T.A T.A)
    (hδ : T.coaction.IsEquivariant T.coaction δ.toLinearMap)
    (φ : Hom (Algebra.ofId k C) (unit k H) T) :
    ∃ ξ : TangentVector k H C, IsConnectionForm δ.toLinearMap φ ξ.form := by
  obtain ⟨g, hg⟩ := Derivation.exists_algHom_dualNumber δ
  let u : Points k H T.A := homPoint φ
  let u' : WithConv (H →ₐ[k] T.A) := ((u⁻¹ : Points k H T.A) : WithConv (H →ₐ[k] T.A))
  let x : WithConv (H →ₐ[k] DualNumber T.A) :=
    toConv (g.comp φ.toAlgHom) * toConv ((inlAlgHom k T.A T.A).comp u'.ofConv)
  let η : WithConv (H →ₗ[k] T.A) :=
    derivForm δ.toLinearMap (pointForm (u : WithConv (H →ₐ[k] T.A))) *
      pointForm ((u⁻¹ : Points k H T.A) : WithConv (H →ₐ[k] T.A))
  have hgf : (fstHom k T.A T.A).comp (g.comp φ.toAlgHom) = φ.toAlgHom :=
    AlgHom.ext fun a ↦ by simp [hg]
  have hx : toConv ((fstHom k T.A T.A).comp x.ofConv) = 1 := by
    refine Eq.trans (congrArg toConv (AlgHom.comp_convMul_distrib _ _ _)) ?_
    refine Eq.trans ?_ u.mul_inv
    exact congrArg₂ (· * ·) (congrArg toConv hgf) (congrArg toConv (AlgHom.ext fun _ ↦ rfl))
  have hxη : toConv ((sndHom T.A T.A).restrictScalars k ∘ₗ x.ofConv.toLinearMap) = η := by
    refine WithConv.ofConv_injective (LinearMap.ext fun a ↦ (snd_convMul _ _ a).trans ?_)
    have e1 : toConv ((sndHom T.A T.A).restrictScalars k ∘ₗ (g.comp φ.toAlgHom).toLinearMap) =
        derivForm δ.toLinearMap (pointForm (u : WithConv (H →ₐ[k] T.A))) :=
      WithConv.ofConv_injective (LinearMap.ext fun b ↦ by simp [hg, u, pointForm])
    have e2 : toConv ((sndHom T.A T.A).restrictScalars k ∘ₗ
        ((inlAlgHom k T.A T.A).comp u'.ofConv).toLinearMap) = 0 :=
      WithConv.ofConv_injective (LinearMap.ext fun _ ↦ rfl)
    rw [WithConv.ofConv_toConv, WithConv.ofConv_toConv, e1, e2, mul_zero, add_zero]
    rfl
  obtain ⟨ξ, hξ⟩ := exists_tangentVector_of_fst_eq x hx
  rw [hxη] at hξ
  -- the values are invariant
  let L : T.A →ₐ[k] T.A ⊗[k] H := Algebra.TensorProduct.includeLeft
  let ρ := T.isAlgebraCoaction.algHom
  let v : Points k H (T.A ⊗[k] H) := Points.ofAlgHom k H Algebra.TensorProduct.includeRight
  have hρu : AlgHom.convMap H ρ (derivForm δ.toLinearMap (pointForm (u : WithConv (H →ₐ[k] T.A)))) =
      AlgHom.convMap H L (derivForm δ.toLinearMap (pointForm (u : WithConv (H →ₐ[k] T.A)))) *
        pointForm (v : WithConv (H →ₐ[k] T.A ⊗[k] H)) := by
    refine WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_)
    show T.coaction.coact (δ (φ.toAlgHom a)) = _
    have h1 : δ.toLinearMap.rTensor H (T.coaction.coact (φ.toAlgHom a)) =
        T.coaction.coact (δ (φ.toAlgHom a)) := LinearMap.congr_fun hδ (φ.toAlgHom a)
    have h2 : φ.toAlgHom.toLinearMap.rTensor H (Coalgebra.comul a) =
        T.coaction.coact (φ.toAlgHom a) := LinearMap.congr_fun φ.isEquivariant a
    rw [← h1, ← h2, LinearMap.convMul_apply]
    induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul b c => simp [pointForm, L, u, v]
  have hρu' : pointsMap k H ρ u⁻¹ = v⁻¹ * pointsMap k H L u⁻¹ := by
    rw [map_inv, algHom_homPoint, mul_inv_rev, map_inv]
  have hη : ∀ a, η.ofConv a ∈ T.coaction.invariants := fun a ↦ by
    have e : AlgHom.convMap H ρ η = AlgHom.convMap H L η := by
      show AlgHom.convMap H ρ (_ * _) = AlgHom.convMap H L (_ * _)
      rw [map_mul, map_mul, hρu, mul_assoc, convMap_pointForm, convMap_pointForm,
        show toConv (ρ.comp ((u⁻¹ : Points k H T.A) : WithConv (H →ₐ[k] T.A)).ofConv) =
          (pointsMap k H ρ u⁻¹ : WithConv (H →ₐ[k] T.A ⊗[k] H)) from rfl, hρu', Units.val_mul,
        map_mul pointForm, ← mul_assoc (pointForm (v : WithConv (H →ₐ[k] T.A ⊗[k] H))),
        ← map_mul pointForm, Units.mul_inv, map_one, one_mul]
      rfl
    exact RightComodule.mem_invariants.2 (LinearMap.congr_fun (congrArg WithConv.ofConv e) a)
  let e : C ≃ₐ[k] T.baseMap.range := AlgEquiv.ofInjective _ T.injective_baseMap
  let ω : WithConv (H →ₗ[k] C) := toConv (e.symm.toLinearMap ∘ₗ
    (η.ofConv.codRestrict (Subalgebra.toSubmodule T.baseMap.range) fun a ↦
      T.isTorsor.mem_range_algebraMap (hη a)))
  have hωη : ∀ a, T.baseMap (ω.ofConv a) = η.ofConv a := fun a ↦
    congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨⟨ω, fun a b ↦ T.injective_baseMap ?_⟩, ?_⟩
  · have h := ξ.leibniz a b
    rw [hξ] at h
    simp only [map_add, map_mul, hωη, AlgHom.commutes]
    exact h
  · show derivForm δ.toLinearMap _ = AlgHom.convMap H T.baseMap ω * _
    rw [show AlgHom.convMap H T.baseMap ω = η from WithConv.ofConv_injective (LinearMap.ext hωη)]
    show _ = derivForm δ.toLinearMap _ * _ * _
    rw [mul_assoc, ← map_mul pointForm, Units.inv_mul, map_one, mul_one]

/-- Every tangent vector is the form of an equivariant derivation over the base. -/
theorem exists_derivation_isConnectionForm (d : Derivation k C C) (ξ : TangentVector k H C)
    (φ : Hom (Algebra.ofId k C) (unit k H) T) :
    ∃ δ : Derivation k T.A T.A, T.coaction.IsEquivariant T.coaction δ.toLinearMap ∧
      (∀ c, δ (algebraMap C T.A c) = algebraMap C T.A (d c)) ∧
        IsConnectionForm δ.toLinearMap φ ξ.form := by
  let ι : C →ₐ[k] T.A := T.baseMap
  let u : Points k H T.A := homPoint φ
  -- the point `1 + ε ξ`
  let x : WithConv (H →ₐ[k] DualNumber T.A) := toConv <| AlgHom.ofLinearMap
    ((inlAlgHom k T.A T.A).toLinearMap ∘ₗ (Algebra.linearMap k T.A ∘ₗ Coalgebra.counit) +
      (inrHom T.A T.A).restrictScalars k ∘ₗ (ι.toLinearMap ∘ₗ ξ.form.ofConv))
    (by ext <;> simp [Bialgebra.tangent_apply_one ξ.leibniz])
    fun a b ↦ by
      ext
      · simp [algebraMap_eq_inl']
      · simp [ξ.leibniz a b, algebraMap_eq_inl', mul_comm]
  let y : WithConv (H →ₐ[k] DualNumber T.A) :=
    (pointsMap k H (inlAlgHom k T.A T.A) u : WithConv (H →ₐ[k] DualNumber T.A))
  let v : C →ₐ[k] DualNumber T.A :=
    AlgHom.ofLinearMap
      ((inlAlgHom k T.A T.A).toLinearMap ∘ₗ ι.toLinearMap +
        (inrHom T.A T.A).restrictScalars k ∘ₗ (ι.toLinearMap ∘ₗ d.toLinearMap))
      (by ext <;> simp) fun a b ↦ by ext <;> simp [mul_comm]
  obtain ⟨G, ⟨hGφ, hGC⟩, -⟩ := φ.existsUnique_algHom (x * y).ofConv v fun c ↦
    ((x * y).ofConv.commutes c).trans (v.commutes c).symm
  have hfx : toConv ((fstHom k T.A T.A).comp x.ofConv) = 1 :=
    WithConv.ofConv_injective (AlgHom.ext fun a ↦ by simp [x, algebraMap_eq_inl'])
  have hsy : toConv ((sndHom T.A T.A).restrictScalars k ∘ₗ y.ofConv.toLinearMap) = 0 :=
    WithConv.ofConv_injective (LinearMap.ext fun a ↦ by simp [y, inlAlgHom])
  have hfy : toConv ((fstHom k T.A T.A).comp y.ofConv) = (u : WithConv (H →ₐ[k] T.A)) :=
    WithConv.ofConv_injective (AlgHom.ext fun a ↦ by simp [y, inlAlgHom])
  have hfst : ∀ a, (G a).fst = a := by
    refine DFunLike.congr_fun (f := (fstHom k T.A T.A).comp G) (g := AlgHom.id k T.A)
      (φ.algHom_ext (fun a ↦ ?_) fun c ↦ ?_)
    · show (G (φ.toAlgHom a)).fst = φ.toAlgHom a
      rw [show G (φ.toAlgHom a) = (x * y).ofConv a from DFunLike.congr_fun hGφ a]
      exact DFunLike.congr_fun (g := φ.toAlgHom) (congrArg WithConv.ofConv
        (show toConv ((fstHom k T.A T.A).comp (x * y).ofConv) = (u : WithConv (H →ₐ[k] T.A)) by
          rw [AlgHom.comp_convMul_distrib, toConv_ofConv, hfx, hfy, one_mul])) a
    · show (G (algebraMap C T.A c)).fst = algebraMap C T.A c
      rw [show G (algebraMap C T.A c) = v c from DFunLike.congr_fun hGC c]
      simp [v, ι]
  let δ : Derivation k T.A T.A := Derivation.mk'
    ((sndHom T.A T.A).restrictScalars k ∘ₗ G.toLinearMap) fun a b ↦ by
      simp [hfst, mul_comm]
  have hδC : ∀ c, δ (algebraMap C T.A c) = algebraMap C T.A (d c) := fun c ↦ by
    show (G (algebraMap C T.A c)).snd = _
    rw [show G (algebraMap C T.A c) = v c from DFunLike.congr_fun hGC c]
    simp [v, ι, Algebra.algebraMap_eq_smul_one]
  have hform : IsConnectionForm δ.toLinearMap φ ξ.form := by
    refine WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_)
    show (G (φ.toAlgHom a)).snd = _
    rw [show G (φ.toAlgHom a) = (x * y).ofConv a from DFunLike.congr_fun hGφ a, snd_convMul,
      hfy, hsy, mul_zero, add_zero]
    refine congrArg (fun F : WithConv (H →ₗ[k] T.A) ↦
      (F * pointForm (u : WithConv (H →ₐ[k] T.A))).ofConv a) ?_
    exact WithConv.ofConv_injective (LinearMap.ext fun b ↦ by
      simp [x, ι, Algebra.algebraMap_eq_smul_one])
  refine ⟨δ, ?_, hδC, hform⟩
  -- equivariance
  let ρ := T.isAlgebraCoaction.algHom
  have hr : ∀ z w : T.A ⊗[k] H, δ.toLinearMap.rTensor H (z * w) =
      z * δ.toLinearMap.rTensor H w + w * δ.toLinearMap.rTensor H z := fun z w ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, mul_add, hp, hq]; abel
    | tmul a b =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [add_mul, map_add, mul_add, hp, hq]; abel
      | tmul a' b' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.add_tmul]
        rw [mul_comm b' b]
  refine linearMap_ext_of_leibniz φ ρ (fun a b ↦ ?_) (fun a b ↦ ?_) (fun c ↦ ?_) fun a ↦ ?_
  · show δ.toLinearMap.rTensor H (T.coaction.coact (a * b)) = _
    rw [T.isAlgebraCoaction.coact_mul]
    exact hr _ _
  · show T.coaction.coact (δ (a * b)) = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, T.isAlgebraCoaction.coact_mul,
      T.isAlgebraCoaction.coact_mul]
    rfl
  · show δ.toLinearMap.rTensor H (T.coaction.coact (algebraMap C T.A c)) =
      T.coaction.coact (δ (algebraMap C T.A c))
    rw [hδC, RightComodule.mem_invariants.1 (T.isTorsor.isInvariantOver c),
      RightComodule.mem_invariants.1 (T.isTorsor.isInvariantOver (d c))]
    simp [hδC]
  · let w : Points k H (T.A ⊗[k] H) := Points.ofAlgHom k H Algebra.TensorProduct.includeRight
    let L : T.A →ₐ[k] T.A ⊗[k] H := Algebra.TensorProduct.includeLeft
    show δ.toLinearMap.rTensor H (T.coaction.coact (φ.toAlgHom a)) =
      T.coaction.coact (δ (φ.toAlgHom a))
    have h2 : φ.toAlgHom.toLinearMap.rTensor H (Coalgebra.comul a) =
        T.coaction.coact (φ.toAlgHom a) := LinearMap.congr_fun φ.isEquivariant a
    have hρ : (pointsMap k H ρ u : WithConv (H →ₐ[k] T.A ⊗[k] H)) =
        (pointsMap k H L u : WithConv (H →ₐ[k] T.A ⊗[k] H)) *
          (w : WithConv (H →ₐ[k] T.A ⊗[k] H)) :=
      congrArg Units.val (algHom_homPoint φ)
    have e : AlgHom.convMap H ρ (derivForm δ.toLinearMap (pointForm (u : WithConv (H →ₐ[k] T.A)))) =
        AlgHom.convMap H L (derivForm δ.toLinearMap (pointForm (u : WithConv (H →ₐ[k] T.A)))) *
          pointForm (w : WithConv (H →ₐ[k] T.A ⊗[k] H)) := by
      rw [hform, map_mul, map_mul, convMap_pointForm, convMap_pointForm,
        show toConv (ρ.comp (u : WithConv (H →ₐ[k] T.A)).ofConv) =
          (pointsMap k H ρ u : WithConv (H →ₐ[k] T.A ⊗[k] H)) from rfl, hρ, map_mul pointForm,
        mul_assoc]
      refine congrArg (· * _) (WithConv.ofConv_injective (LinearMap.ext fun b ↦ ?_))
      exact RightComodule.mem_invariants.1 (T.isTorsor.isInvariantOver (ξ.form.ofConv b))
    refine Eq.trans ?_ (LinearMap.congr_fun (congrArg WithConv.ofConv e) a).symm
    rw [← h2, LinearMap.convMul_apply]
    induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul b c => simp [pointForm, L, u, w]

/-- **Gauge transformation.** The forms in two trivialisations differing by `g`. -/
theorem isConnectionForm_translateLeft_iff {δ : Derivation k T.A T.A}
    (hd : ∀ c, δ (algebraMap C T.A c) = algebraMap C T.A (d c))
    {φ : Hom (Algebra.ofId k C) (unit k H) T} {ω : WithConv (H →ₗ[k] C)}
    (hω : IsConnectionForm δ.toLinearMap φ ω) (g : Points k H C) (ω' : WithConv (H →ₗ[k] C)) :
    IsConnectionForm δ.toLinearMap (translateLeft g φ) ω' ↔
      ω' * pointForm (g : WithConv (H →ₐ[k] C)) =
        derivForm d.toLinearMap (pointForm (g : WithConv (H →ₐ[k] C))) +
          pointForm (g : WithConv (H →ₐ[k] C)) * ω := by
  let G := pointForm (g : WithConv (H →ₐ[k] C))
  let U := pointForm (homPoint φ : WithConv (H →ₐ[k] T.A))
  let ι := AlgHom.convMap H T.baseMap
  have hpt : pointForm (homPoint (translateLeft g φ) : WithConv (H →ₐ[k] T.A)) = ι G * U := by
    rw [homPoint_translateLeft, Units.val_mul, map_mul pointForm]
    rfl
  have hdG : derivForm δ.toLinearMap (ι G) = ι (derivForm d.toLinearMap G) :=
    WithConv.ofConv_injective (LinearMap.ext fun a ↦ hd _)
  have key : derivForm δ.toLinearMap (pointForm (homPoint (translateLeft g φ) :
      WithConv (H →ₐ[k] T.A))) = ι (derivForm d.toLinearMap G + G * ω) * U := by
    rw [hpt, derivForm_mul, hdG, map_add, map_mul, add_mul, mul_assoc (ι G)]
    exact congrArg (fun F ↦ _ + ι G * F) hω
  have hinj : Function.Injective ι := fun F F' h ↦ WithConv.ofConv_injective
    (LinearMap.ext fun a ↦ T.injective_baseMap
      (LinearMap.congr_fun (congrArg WithConv.ofConv h) a))
  constructor
  · intro h
    have e : ι (derivForm d.toLinearMap G + G * ω) * U = ι (ω' * G) * U := by
      rw [← key, h, hpt, ← mul_assoc, map_mul]
    exact (hinj (mul_pointForm_injective _ e)).symm
  · intro h
    show derivForm δ.toLinearMap _ = ι ω' * _
    rw [key, hpt, ← mul_assoc, ← map_mul, h]

variable {U : AffineTorsor k H C}

/-- A map of torsors is horizontal exactly when it keeps the form of a trivialisation. -/
theorem map_deriv_iff_isConnectionForm {δ : Derivation k T.A T.A} {δ' : Derivation k U.A U.A}
    (hd : ∀ c, δ (algebraMap C T.A c) = algebraMap C T.A (d c))
    (hd' : ∀ c, δ' (algebraMap C U.A c) = algebraMap C U.A (d c))
    {φ : Hom (Algebra.ofId k C) (unit k H) T} {ω : WithConv (H →ₗ[k] C)}
    (hω : IsConnectionForm δ.toLinearMap φ ω) (e : Hom (AlgHom.id k C) T U) :
    (∀ a, e.toAlgHom (δ a) = δ' (e.toAlgHom a)) ↔
      IsConnectionForm δ'.toLinearMap (e.mapTrivialisation φ) ω := by
  let F := pointForm (homPoint φ : WithConv (H →ₐ[k] T.A))
  have hb : AlgHom.convMap H e.toAlgHom (AlgHom.convMap H T.baseMap ω) =
      AlgHom.convMap H U.baseMap ω :=
    WithConv.ofConv_injective (LinearMap.ext fun a ↦ e.map_algebraMap _)
  have hω' : AlgHom.convMap H e.toAlgHom (derivForm δ.toLinearMap F) =
      AlgHom.convMap H U.baseMap ω * pointForm (homPoint (e.mapTrivialisation φ) :
        WithConv (H →ₐ[k] U.A)) := by
    rw [hω, map_mul, hb]
    rfl
  constructor
  · intro h
    refine Eq.trans (WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_)) hω'
    exact (h _).symm
  · intro h
    refine LinearMap.congr_fun (f := e.toAlgHom.toLinearMap ∘ₗ δ.toLinearMap)
      (g := δ'.toLinearMap ∘ₗ e.toAlgHom.toLinearMap)
      (linearMap_ext_of_leibniz φ e.toAlgHom (fun a b ↦ by simp) (fun a b ↦ by simp)
        (fun c ↦ ?_) fun a ↦ ?_)
    · show e.toAlgHom (δ (algebraMap C T.A c)) = δ' (e.toAlgHom (algebraMap C T.A c))
      rw [hd, e.map_algebraMap, e.map_algebraMap, hd']
      rfl
    · exact LinearMap.congr_fun (congrArg WithConv.ofConv (hω'.trans h.symm)) a

end LanglandsStatement.ProjectiveLine

end
