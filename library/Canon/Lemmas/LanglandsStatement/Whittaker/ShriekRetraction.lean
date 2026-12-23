import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.Lemmas.CategoryTheory.UniversalArrowRetract
import Canon.Lemmas.ClassicalLanglands.Fourier.SpencerFrame.Coordinates
import Canon.Lemmas.ClassicalLanglands.LocalFrame.RelativeCoordinates
import Canon.Lemmas.LanglandsStatement.Whittaker.SmoothKeptUniversal
import Canon.Lemmas.LanglandsStatement.Whittaker.SmoothRetraction

/-!
# Shriek images along maps of smooth algebras from those between algebras with coordinates

Let sheaves of a class, kept by pullback, have universal arrows to pullback along maps of smooth
algebras with coordinates, kept by smooth changes of base among those.  Smooth algebras are
retracts of smooth algebras with coordinates, and a smooth map is a retract, over such a
retraction, of one with coordinates; so universal arrows exist along every map of smooth algebras
and every smooth change of base keeps them.

## Main results

* `DerivedGeometry.exists_isUniversalArrowTo_of_smooth`: existence.
* `DerivedGeometry.isKeptUniversalAlong_of_smooth`: base change.
-/

noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct

universe u

namespace Algebra.IsPushout

variable {k R S R' S' T : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  [CommRing T] [Algebra R S] [Algebra R R'] [Algebra S S'] [Algebra R' S'] [Algebra R S']
  [IsScalarTower R S S'] [IsScalarTower R R' S'] [Algebra.IsPushout R S R' S']
  [Algebra k S'] [Algebra k T]

/-- Maps out of the corners that agree on the corner below extend to the pushout. -/
theorem exists_algHom [Algebra k S] [Algebra k R'] [IsScalarTower k S S'] (u : S →ₐ[k] T)
    (v : R' →ₐ[k] T)
    (h : ∀ x, u (algebraMap R S x) = v (algebraMap R R' x)) :
    ∃ w : S' →ₐ[k] T, (∀ x, w (algebraMap S S' x) = u x) ∧
      ∀ y, w (algebraMap R' S' y) = v y := by
  let _ : Algebra R T := (u.toRingHom.comp (algebraMap R S)).toAlgebra
  let f₁ : S →ₐ[R] T := { u.toRingHom with commutes' := fun _ => rfl }
  let g₁ : R' →ₐ[R] T := { v.toRingHom with commutes' := fun x => (h x).symm }
  let w : S' →ₐ[R] T := Algebra.pushoutDesc S' f₁ g₁ fun _ _ => Commute.all _ _
  have h₁ : ∀ x, w (algebraMap S S' x) = f₁ x := fun x => Algebra.pushoutDesc_left S' f₁ g₁ _ x
  have h₂ : ∀ y, w (algebraMap R' S' y) = g₁ y := fun y => Algebra.pushoutDesc_right S' f₁ g₁ _ y
  refine ⟨{ w.toRingHom with commutes' := fun c => ?_ }, h₁, h₂⟩
  show w (algebraMap k S' c) = _
  rw [IsScalarTower.algebraMap_apply k S S']
  exact (h₁ _).trans (u.commutes c)

variable (R S R') in
include R in
/-- Maps out of the pushout that agree on both corners are equal. -/
theorem algHom_ext_corners {f g : S' →ₐ[k] T}
    (h₁ : ∀ x, f (algebraMap S S' x) = g (algebraMap S S' x))
    (h₂ : ∀ y, f (algebraMap R' S' y) = g (algebraMap R' S' y)) : f = g := by
  let _ : Algebra R T := (f.toRingHom.comp (algebraMap R S')).toAlgebra
  have hg : ∀ x, g (algebraMap R S' x) = f (algebraMap R S' x) := fun x => by
    rw [IsScalarTower.algebraMap_apply R S S', h₁]
  let f' : S' →ₐ[R] T := { f.toRingHom with commutes' := fun _ => rfl }
  let g' : S' →ₐ[R] T := { g.toRingHom with commutes' := hg }
  have e : f' = g' :=
    Algebra.IsPushout.algHom_ext (R := R) (S := S) (R' := R') (S' := S') (AlgHom.ext h₂)
      (AlgHom.ext h₁)
  exact AlgHom.ext fun x => DFunLike.congr_fun e x

end Algebra.IsPushout

namespace CategoryTheory.Functor.IsUniversalArrowTo

/-- Universal arrows to a retract of a functor exist, for strictly commuting squares. -/
theorem exists_of_retract_strict {C D C' D' : Type*} [Category* C] [Category* D] [Category* C']
    [Category* D'] {f : D ⥤ C} {g : D' ⥤ C'} {ρ : D ⥤ D'} {π : D' ⥤ D} {i : C ⥤ C'} {p : C' ⥤ C}
    (h : f ⋙ i = ρ ⋙ g) (h' : g ⋙ p = π ⋙ f) (hC : i ⋙ p = 𝟭 C) (hD : ρ ⋙ π = 𝟭 D)
    [IsIdempotentComplete D] {M : C} {N' : D'} {η' : i.obj M ⟶ g.obj N'}
    (hη' : g.IsUniversalArrowTo η') : ∃ (N : D) (η : M ⟶ f.obj N), f.IsUniversalArrowTo η :=
  exists_of_retract (eqToIso h) (eqToIso h') (eqToIso hC) (eqToIso hD)
    (fun G => by simp [eqToHom_map]) hη'

end CategoryTheory.Functor.IsUniversalArrowTo

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An algebra étale over a polynomial algebra over a smooth algebra with coordinates is smooth and
has coordinates. -/
theorem exists_coordinateSystem_of_etale_mvPolynomial {A B : Type u} [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] {m : ℕ} (c : CoordinateSystem k A (Fin m)) (N : ℕ) [CommRing B]
    [Algebra k B] [Algebra (MvPolynomial (Fin N) A) B]
    [IsScalarTower k (MvPolynomial (Fin N) A) B] [Algebra.Etale (MvPolynomial (Fin N) A) B] :
    Algebra.Smooth k B ∧ ∃ m', Nonempty (CoordinateSystem k B (Fin m')) := by
  have := Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial A (Fin N)
  obtain ⟨c', -⟩ := c.exists_extend (B := MvPolynomial (Fin N) A) (Nat.card (Fin N))
  have : Algebra.Smooth A (MvPolynomial (Fin N) A) :=
    { formallySmooth := inferInstance, finitePresentation := inferInstance }
  have : Algebra.Smooth k (MvPolynomial (Fin N) A) := Algebra.Smooth.comp k A _
  exact ⟨Algebra.Smooth.comp k (MvPolynomial (Fin N) A) B, _, ⟨c'.ofFormallyEtale B⟩⟩

variable [Algebra ℚ k] (D : (CommAlgCat.{u} k)ᵒᵖ ⥤ Prestack k)

/-- Pullback of sheaves along a homomorphism of algebras. -/
abbrev algHomPullback {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) : AlgSheaves D A ⥤ AlgSheaves D B :=
  Prestack.sheafPullback (D.map (CommAlgCat.ofHom f).op)

section

variable {A B C : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C]
  [Algebra k C]

/-- Pullback along a composite. -/
theorem algHomPullback_comp (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    algHomPullback D (g.comp f) = algHomPullback D f ⋙ algHomPullback D g := by
  rw [← Prestack.sheafPullback_comp, ← D.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]

/-- Pullback along the identity. -/
theorem algHomPullback_id : algHomPullback D (AlgHom.id k A) = 𝟭 _ := by
  rw [algHomPullback, CommAlgCat.ofHom_id, op_id, D.map_id]
  simp [Prestack.sheafPullback]

/-- Pullbacks along composites with the same value agree. -/
theorem algHomPullback_comm {B' : Type u} [CommRing B'] [Algebra k B'] {f : A →ₐ[k] B}
    {g : B →ₐ[k] C} {f' : A →ₐ[k] B'} {g' : B' →ₐ[k] C} (h : g.comp f = g'.comp f') :
    algHomPullback D f ⋙ algHomPullback D g = algHomPullback D f' ⋙ algHomPullback D g' := by
  rw [← algHomPullback_comp, ← algHomPullback_comp, h]

/-- Pullback along a retraction. -/
theorem algHomPullback_retraction {f : A →ₐ[k] B} {g : B →ₐ[k] A}
    (h : g.comp f = AlgHom.id k A) : algHomPullback D f ⋙ algHomPullback D g = 𝟭 _ := by
  rw [← algHomPullback_comp, h, algHomPullback_id]

end

variable (Good : ∀ (B : Type u) [CommRing B] [Algebra k B], AlgSheaves D B → Prop)
  (hgood : ∀ (B B' : Type u) [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    [Algebra B B'] [IsScalarTower k B B'] (M : AlgSheaves D B),
      Good B M → Good B' ((algPullback D B B').obj M))
  (hexists : ∀ {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.Smooth k A] [Algebra.Smooth k B] {n d : ℕ}
    (_ : CoordinateSystem k A (Fin n)) (_ : CoordinateSystem k B (Fin d)) {M : AlgSheaves D B},
      Good B M → ∃ (N : AlgSheaves D A) (η : M ⟶ (algPullback D A B).obj N),
        (algPullback D A B).IsUniversalArrowTo η)

variable (hidem : ∀ (A : Type u) [CommRing A] [Algebra k A],
    IsIdempotentComplete (AlgSheaves D A))
  {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B] [Algebra.Smooth k A] [Algebra.Smooth k B] {M : AlgSheaves D B}
  (hM : Good B M)

include hgood hexists hidem hM in
/-- **Universal arrows exist along every map of smooth algebras.** -/
theorem exists_isUniversalArrowTo_of_smooth :
    ∃ (N : AlgSheaves D A) (η : M ⟶ (algPullback D A B).obj N),
      (algPullback D A B).IsUniversalArrowTo η := by
  obtain ⟨_, V, _, _, _, iA, rA, hA, ⟨cV⟩⟩ := exists_coordinateSystem_retraction k A
  obtain ⟨_, U, _, _, _, iB, rB, hB, ⟨cU⟩⟩ := exists_coordinateSystem_retraction k B
  let fAB : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  let f : V →ₐ[k] U := iB.comp (fAB.comp rA)
  let _ : Algebra V U := f.toRingHom.toAlgebra
  have : IsScalarTower k V U := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have hMU : Good U ((algHomPullback D iB).obj M) := by
    let _ : Algebra B U := iB.toRingHom.toAlgebra
    have : IsScalarTower k B U := IsScalarTower.of_algebraMap_eq fun c => (iB.commutes c).symm
    exact hgood B U M hM
  obtain ⟨N', η', hη'⟩ := hexists cV cU hMU
  have := hidem A
  exact Functor.IsUniversalArrowTo.exists_of_retract_strict (ρ := algHomPullback D iA)
    (π := algHomPullback D rA) (i := algHomPullback D iB) (p := algHomPullback D rB)
    (g := algHomPullback D (IsScalarTower.toAlgHom k V U))
    (algHomPullback_comm D (AlgHom.ext fun a => by
      show iB (fAB a) = iB (fAB (rA (iA a)))
      rw [show rA (iA a) = a from DFunLike.congr_fun hA a]))
    (algHomPullback_comm D (AlgHom.ext fun v => DFunLike.congr_fun hB (fAB (rA v))))
    (algHomPullback_retraction D hB) (algHomPullback_retraction D hA) hη'

variable (hkept : ∀ {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [Algebra.Smooth k A] [Algebra.Smooth k B] {n d : ℕ}
    (_ : CoordinateSystem k A (Fin n)) (_ : CoordinateSystem k B (Fin d)) {M : AlgSheaves D B},
      Good B M → ∀ {N : AlgSheaves D A} {η : M ⟶ (algPullback D A B).obj N},
        (algPullback D A B).IsUniversalArrowTo η → ∀ {A₂ B₂ : Type u} [CommRing A₂] [Algebra k A₂]
          [CommRing B₂] [Algebra k B₂] [Algebra A A₂] [IsScalarTower k A A₂] [Algebra A₂ B₂]
          [IsScalarTower k A₂ B₂] [Algebra B B₂] [IsScalarTower k B B₂] [Algebra A B₂]
          [IsScalarTower A A₂ B₂] [IsScalarTower A B B₂] [Algebra.IsPushout A A₂ B B₂]
          [Algebra.Smooth A A₂] {n₂ d₂ : ℕ} (_ : CoordinateSystem k A₂ (Fin n₂))
          (_ : CoordinateSystem k B₂ (Fin d₂)), IsKeptUniversalAlong D A B A₂ B₂ η)
  {N : AlgSheaves D A} {η : M ⟶ (algPullback D A B).obj N}
  (hη : (algPullback D A B).IsUniversalArrowTo η)
  {A₂ B₂ : Type u} [CommRing A₂] [Algebra k A₂] [CommRing B₂] [Algebra k B₂] [Algebra A A₂]
  [IsScalarTower k A A₂] [Algebra A₂ B₂] [IsScalarTower k A₂ B₂] [Algebra B B₂]
  [IsScalarTower k B B₂] [Algebra A B₂] [IsScalarTower A A₂ B₂] [IsScalarTower A B B₂]
  [Algebra.IsPushout A A₂ B B₂] [Algebra.Smooth A A₂]

attribute [local instance] MvPolynomial.algebraMvPolynomial Algebra.TensorProduct.rightAlgebra in
include hgood hexists hkept hM hη in
/-- **Every smooth change of base keeps the universal arrows.** -/
theorem isKeptUniversalAlong_of_smooth : IsKeptUniversalAlong D A B A₂ B₂ η := by
  obtain ⟨_, V, _, _, _, iA, rA, hA, ⟨cV⟩⟩ := exists_coordinateSystem_retraction k A
  obtain ⟨_, U, _, _, _, iB, rB, hB, ⟨cU⟩⟩ := exists_coordinateSystem_retraction k B
  let fAB : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  let f : V →ₐ[k] U := iB.comp (fAB.comp rA)
  let _ : Algebra V U := f.toRingHom.toAlgebra
  have : IsScalarTower k V U := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  let _ : Algebra A V := iA.toRingHom.toAlgebra
  have : IsScalarTower k A V := IsScalarTower.of_algebraMap_eq fun c => (iA.commutes c).symm
  -- the change of base of `V`, inside an algebra étale over polynomials over `V`
  let T := V ⊗[A] A₂
  have : IsScalarTower k A₂ T := IsScalarTower.of_algebraMap_eq fun c => by
    show (algebraMap k V c) ⊗ₜ[A] (1 : A₂) = (1 : V) ⊗ₜ[A] algebraMap k A₂ c
    rw [IsScalarTower.algebraMap_apply k A V, IsScalarTower.algebraMap_apply k A A₂,
      Algebra.algebraMap_eq_smul_one (A := V), Algebra.algebraMap_eq_smul_one (A := A₂),
      TensorProduct.smul_tmul]
  obtain ⟨qT, hqT₁, hqT₂⟩ := Algebra.IsPushout.exists_algHom (R := A) (S := V) (R' := A₂)
    (S' := T) ((IsScalarTower.toAlgHom k A A₂).comp rA) (AlgHom.id k A₂) fun a =>
      congrArg (algebraMap A A₂) (DFunLike.congr_fun hA a :)
  obtain ⟨n, W, _, _, _, _, _, jW, qW, hW⟩ := Algebra.Smooth.exists_etale_retraction V T
  let _ : Algebra k W := ((algebraMap V W).comp (algebraMap k V)).toAlgebra
  have : IsScalarTower k V W := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k (MvPolynomial (Fin n) V) W :=
    IsScalarTower.to₁₃₄ k V (MvPolynomial (Fin n) V) W
  obtain ⟨_, _, ⟨cW⟩⟩ := exists_coordinateSystem_of_etale_mvPolynomial cV n (B := W)
  have : Algebra.Smooth V (MvPolynomial (Fin n) V) :=
    { formallySmooth := inferInstance, finitePresentation := inferInstance }
  have : Algebra.Smooth V W := Algebra.Smooth.comp V (MvPolynomial (Fin n) V) W
  let iA₂ : A₂ →ₐ[k] W :=
    (jW.restrictScalars k).comp (Algebra.TensorProduct.includeRight.restrictScalars k)
  let rA₂ : W →ₐ[k] A₂ := qT.comp (qW.restrictScalars k)
  have hrA₂ : rA₂.comp iA₂ = AlgHom.id k A₂ := AlgHom.ext fun a => by
    show qT (qW (jW ((1 : V) ⊗ₜ[A] a))) = a
    rw [show qW (jW ((1 : V) ⊗ₜ[A] a)) = (1 : V) ⊗ₜ[A] a from DFunLike.congr_fun hW _]
    exact hqT₂ a
  have hVA₂ : ∀ v, rA₂ (algebraMap V W v) = algebraMap A A₂ (rA v) := fun v => by
    show qT (qW (algebraMap V W v)) = _
    rw [qW.commutes]
    exact hqT₁ v
  have hAW : ∀ a, iA₂ (algebraMap A A₂ a) = algebraMap V W (iA a) := fun a => by
    show jW ((1 : V) ⊗ₜ[A] algebraMap A A₂ a) = _
    have hT : ((1 : V) ⊗ₜ[A] algebraMap A A₂ a : T) = algebraMap V T (iA a) := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one]
      rfl
    rw [hT, jW.commutes]
  -- its pushout to `U`
  let W' := MvPolynomial (Fin n) U ⊗[MvPolynomial (Fin n) V] W
  have : IsScalarTower V W W' := IsScalarTower.of_algebraMap_eq fun v => by
    rw [IsScalarTower.algebraMap_apply V (MvPolynomial (Fin n) V) W,
      ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) V) W W',
      ← IsScalarTower.algebraMap_apply V (MvPolynomial (Fin n) V) W']
  have : IsScalarTower k W W' := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k V W, ← IsScalarTower.algebraMap_apply V W W',
      IsScalarTower.algebraMap_apply V U W', ← IsScalarTower.algebraMap_apply k V U,
      ← IsScalarTower.algebraMap_apply k U W']
  have : Algebra.IsPushout V W U W' := by
    have : Algebra.IsPushout (MvPolynomial (Fin n) V) W (MvPolynomial (Fin n) U) W' :=
      Algebra.IsPushout.symm inferInstance
    exact (Algebra.IsPushout.comp_iff V (MvPolynomial (Fin n) V) (R' := U)
      (S' := MvPolynomial (Fin n) U) (T := W) (T' := W')).2 inferInstance
  obtain ⟨_, _, ⟨cW'⟩⟩ := exists_coordinateSystem_of_etale_mvPolynomial cU n (B := W')
  -- the maps of the retraction of the pushouts
  obtain ⟨iB₂, hiB₂, hiB₂'⟩ := Algebra.IsPushout.exists_algHom (R := A) (S := A₂) (R' := B)
    (S' := B₂) ((IsScalarTower.toAlgHom k W W').comp iA₂)
    ((IsScalarTower.toAlgHom k U W').comp iB) fun a => by
      show algebraMap W W' (iA₂ (algebraMap A A₂ a)) = algebraMap U W' (iB (fAB a))
      rw [hAW, ← IsScalarTower.algebraMap_apply V W W', IsScalarTower.algebraMap_apply V U W']
      show algebraMap U W' (iB (fAB (rA (iA a)))) = _
      rw [show rA (iA a) = a from DFunLike.congr_fun hA a]
  obtain ⟨rB₂, hrB₂, hrB₂'⟩ := Algebra.IsPushout.exists_algHom (R := V) (S := W) (R' := U)
    (S' := W') ((IsScalarTower.toAlgHom k A₂ B₂).comp rA₂)
    ((IsScalarTower.toAlgHom k B B₂).comp rB) fun v => by
      show algebraMap A₂ B₂ (rA₂ (algebraMap V W v)) = algebraMap B B₂ (rB (iB (fAB (rA v))))
      rw [hVA₂, ← IsScalarTower.algebraMap_apply A A₂ B₂,
        show rB (iB (fAB (rA v))) = fAB (rA v) from DFunLike.congr_fun hB _]
      exact IsScalarTower.algebraMap_apply A B B₂ (rA v)
  have hB₂ : rB₂.comp iB₂ = AlgHom.id k B₂ := by
    refine Algebra.IsPushout.algHom_ext_corners A A₂ B (fun x => ?_) fun y => ?_
    · show rB₂ (iB₂ (algebraMap A₂ B₂ x)) = _
      rw [hiB₂]
      exact (hrB₂ _).trans (congrArg (algebraMap A₂ B₂) (DFunLike.congr_fun hrA₂ x :))
    · show rB₂ (iB₂ (algebraMap B B₂ y)) = _
      rw [hiB₂']
      exact (hrB₂' _).trans (congrArg (algebraMap B B₂) (DFunLike.congr_fun hB y :))
  -- the arrow on the algebras with coordinates
  have hMU : Good U ((algHomPullback D iB).obj M) := by
    let _ : Algebra B U := iB.toRingHom.toAlgebra
    have : IsScalarTower k B U := IsScalarTower.of_algebraMap_eq fun c => (iB.commutes c).symm
    exact hgood B U M hM
  obtain ⟨N', η', hη'⟩ := hexists cV cU hMU
  let fVU := IsScalarTower.toAlgHom k V U
  let fA₂B₂ := IsScalarTower.toAlgHom k A₂ B₂
  let fWW' := IsScalarTower.toAlgHom k W W'
  exact Functor.IsUniversalArrowTo.map_of_retract (ρ := algHomPullback D iA)
    (π := algHomPullback D rA) (i := algHomPullback D iB) (p := algHomPullback D rB)
    (ρ₂ := algHomPullback D iA₂) (π₂ := algHomPullback D rA₂) (i₂ := algHomPullback D iB₂)
    (p₂ := algHomPullback D rB₂) (g := algHomPullback D fVU) (g₂ := algHomPullback D fWW')
    (f := algHomPullback D fAB) (f₂ := algHomPullback D fA₂B₂)
    (algHomPullback_comm D (AlgHom.ext fun a => by
      show iB (fAB a) = iB (fAB (rA (iA a)))
      rw [show rA (iA a) = a from DFunLike.congr_fun hA a]))
    (algHomPullback_comm D (AlgHom.ext fun v => DFunLike.congr_fun hB (fAB (rA v))))
    (algHomPullback_retraction D hB) (algHomPullback_retraction D hA)
    (algHomPullback_comm D (AlgHom.ext hiB₂))
    (algHomPullback_comm D (AlgHom.ext hrB₂))
    (algHomPullback_retraction D hB₂) (algHomPullback_retraction D hrA₂)
    (algPullback_square D A B A₂ B₂) (algPullback_square D V U W W')
    (algHomPullback_comm D (AlgHom.ext fun b => (hiB₂' b).symm))
    (algHomPullback_comm D (AlgHom.ext fun x => (hrB₂' x).symm))
    (algHomPullback_comm D (AlgHom.ext fun a => (hAW a).symm))
    (algHomPullback_comm D (AlgHom.ext fun v => (hVA₂ v).symm))
    hη hη' (hkept cV cU hMU hη' cW cW')

end DerivedGeometry

end
