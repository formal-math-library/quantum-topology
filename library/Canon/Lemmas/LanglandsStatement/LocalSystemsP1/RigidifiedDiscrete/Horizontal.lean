/-
The horizontal torsor of a glued torsor with connection.
-/
import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedDiscrete.GluedConnection
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TorsorTriviality

/-!
# A glued torsor with connection comes from the base

Over a `ℚ`-algebra `R` the functions regular at zero and at infinity of a glued torsor with
connection are horizontal and form a torsor over `R` that maps to each of the three parts.

## Main results

* `LanglandsStatement.ProjectiveLine.GluedConnection.torsorConnection`
* `LanglandsStatement.ProjectiveLine.GluedConnection.exists_horizontal`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open LaurentPolynomial (T)
open scoped TensorProduct LaurentPolynomial Polynomial

universe u

namespace LanglandsStatement.ProjectiveLine

open HopfAlgebra

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- The map of coordinate rings from the line to the punctured line is the inclusion of
polynomials. -/
theorem tautToPunctured_apply (p : k[X]) :
    (tautToPunctured k).toAlgHom p = (Polynomial.toLaurent p : k[T;T⁻¹]) := by
  have h : (Polynomial.aeval (T 1) : k[X] →ₐ[k] k[T;T⁻¹]) = Polynomial.toLaurentAlg := by
    refine Polynomial.algHom_ext ?_
    simp
  refine Eq.trans ?_ (DFunLike.congr_fun h p)
  exact congrArg (fun b : k[T;T⁻¹] ↦ Polynomial.aeval (R := k) b p) (coord_alg (puncturedTaut k))

/-- The map of coordinate rings at infinity is the inclusion of polynomials, inverted. -/
theorem inftyPullback_apply (p : k[X]) :
    inftyPullback k p = LaurentPolynomial.invert (Polynomial.toLaurent p : k[T;T⁻¹]) := by
  have h : (Polynomial.aeval (T (-1)) : k[X] →ₐ[k] k[T;T⁻¹]) =
      (LaurentPolynomial.invert (R := k)).toAlgHom.comp Polynomial.toLaurentAlg := by
    refine Polynomial.algHom_ext ?_
    simp
  exact DFunLike.congr_fun h p

variable (R) in
/-- The base of the chart at zero is inside that of the overlap. -/
theorem injective_valuesMap_tautToPunctured :
    Function.Injective (valuesMap R (tautToPunctured k)) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := R)
    (tautToPunctured k).toAlgHom.toLinearMap fun p q h ↦ Polynomial.toLaurent_injective
      ((tautToPunctured_apply p).symm.trans (h.trans (tautToPunctured_apply q)))

variable (R) in
/-- The base of the chart at infinity is inside that of the overlap. -/
theorem injective_inftyValues : Function.Injective (inftyValues (k := k) R) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := R) (inftyPullback k).toLinearMap
    fun p q h ↦ Polynomial.toLaurent_injective <| LaurentPolynomial.invert.injective
      ((inftyPullback_apply p).symm.trans (h.trans (inftyPullback_apply q)))

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- If an element of a subalgebra multiplies two elements into it up to powers, it does so for
their sum. -/
theorem exists_pow_mul_add_mem {A : Type u} [CommRing A] [Algebra k A] {S : Subalgebra k A}
    {t a b : A} (ht : t ∈ S) (ha : ∃ n : ℕ, t ^ n * a ∈ S) (hb : ∃ n : ℕ, t ^ n * b ∈ S) :
    ∃ n : ℕ, t ^ n * (a + b) ∈ S := by
  obtain ⟨m, ha⟩ := ha
  obtain ⟨n, hb⟩ := hb
  refine ⟨m + n, ?_⟩
  rw [show t ^ (m + n) * (a + b) = t ^ n * (t ^ m * a) + t ^ m * (t ^ n * b) by ring]
  exact S.add_mem (S.mul_mem (S.pow_mem ht n) ha) (S.mul_mem (S.pow_mem ht m) hb)

/-- A map of torsors over a localisation of the bases: a power of the inverted function takes
every function into the source. -/
theorem exists_pow_mul_mem_range {σ τ : LinePoint k} {f : σ.alg →ₐ[k] τ.alg}
    {P : AffineTorsor k H (R ⊗[k] σ.alg)} {Q : AffineTorsor k H (R ⊗[k] τ.alg)}
    (c : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) f) P Q) {s : σ.alg}
    {y : τ.alg} (hy : f s = y) (hf : ∀ x, ∃ (n : ℕ) (w : σ.alg), f w = y ^ n * x) (a : Q.A) :
    ∃ n : ℕ, algebraMap (R ⊗[k] τ.alg) Q.A (1 ⊗ₜ y) ^ n * a ∈ c.toAlgHom.range := by
  have hs : algebraMap (R ⊗[k] τ.alg) Q.A (1 ⊗ₜ y) ∈ c.toAlgHom.range :=
    ⟨algebraMap (R ⊗[k] σ.alg) P.A (1 ⊗ₜ s), (c.map_algebraMap _).trans
      (congrArg _ ((Algebra.TensorProduct.map_tmul _ _ _ _).trans
        (congrArg₂ (fun r z ↦ r ⊗ₜ[k] z) rfl hy)))⟩
  induction a using c.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb => exact exists_pow_mul_add_mem hs ha hb
  | mul b p =>
    suffices h : ∃ n : ℕ,
        algebraMap (R ⊗[k] τ.alg) Q.A (1 ⊗ₜ y) ^ n * algebraMap _ Q.A b ∈ c.toAlgHom.range by
      obtain ⟨n, hn⟩ := h
      exact ⟨n, by rw [← mul_assoc]; exact mul_mem hn ⟨p, rfl⟩⟩
    induction b using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add b b' hb hb' => rw [map_add]; exact exists_pow_mul_add_mem hs hb hb'
    | tmul r x =>
      obtain ⟨n, w, hw⟩ := hf x
      refine ⟨n, algebraMap (R ⊗[k] σ.alg) P.A (r ⊗ₜ w), (c.map_algebraMap _).trans ?_⟩
      rw [← map_pow, ← map_mul]
      refine congrArg _ ?_
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hw, Algebra.TensorProduct.tmul_pow,
        one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

namespace ChartConnection

variable {τ : LinePoint k}

/-- The functions on a torsor with connection as an algebra over the parameters. -/
abbrev scalarAlgebra (P : ChartConnection H R τ) : Algebra R P.torsor.A :=
  ((algebraMap (R ⊗[k] τ.alg) P.torsor.A).comp Algebra.TensorProduct.includeLeftRingHom).toAlgebra

/-- The parameters act compatibly with the ground field. -/
theorem isScalarTower_scalarAlgebra (P : ChartConnection H R τ) :
    letI := P.scalarAlgebra
    IsScalarTower k R P.torsor.A :=
  letI := P.scalarAlgebra
  .of_algebraMap_eq fun x ↦ IsScalarTower.algebraMap_apply k (R ⊗[k] τ.alg) P.torsor.A x

/-- The connection as a derivation over the parameters. -/
def scalarDeriv (P : ChartConnection H R τ) :
    letI := P.scalarAlgebra
    Derivation R P.torsor.A P.torsor.A :=
  letI := P.scalarAlgebra
  Derivation.mk'
    { toFun := P.deriv
      map_add' := map_add P.deriv
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        refine (P.deriv.leibniz _ _).trans ?_
        rw [show P.deriv (algebraMap R P.torsor.A r) = 0 from P.deriv_scalar r, smul_zero,
          add_zero, smul_eq_mul] }
    fun a b ↦ P.deriv.leibniz a b

/-- The coordinate at zero on the overlap as a unit. -/
def coordinateUnit (P : ChartConnection H R (puncturedTaut k)) : (P.torsor.A)ˣ :=
  Units.map (algebraMap (R ⊗[k] (puncturedTaut k).alg) P.torsor.A).toMonoidHom
    (Units.map (Algebra.TensorProduct.includeRight :
        (puncturedTaut k).alg →ₐ[k] R ⊗[k] (puncturedTaut k).alg).toRingHom.toMonoidHom
      ({ val := T 1
         inv := T (-1)
         val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
         inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero] } :
        (k[T;T⁻¹])ˣ))

variable (P : ChartConnection H R (taut k))

/-- The functions on a torsor over the line as an algebra over polynomials in the coordinate. -/
abbrev polynomialAlgebra : Algebra R[X] P.torsor.A :=
  ((algebraMap (R ⊗[k] (taut k).alg) P.torsor.A).comp
    (polyEquivTensor' k R).toRingEquiv.toRingHom).toAlgebra

/-- It is compatible with the parameters. -/
theorem isScalarTower_polynomialAlgebra :
    letI := P.scalarAlgebra
    letI := P.polynomialAlgebra
    IsScalarTower R R[X] P.torsor.A :=
  letI := P.scalarAlgebra
  letI := P.polynomialAlgebra
  .of_algebraMap_eq fun r ↦
    (congrArg (algebraMap (R ⊗[k] (taut k).alg) P.torsor.A)
      ((polyEquivTensor' k R).commutes r)).symm

/-- It is compatible with the ground field. -/
theorem isScalarTower_polynomialAlgebra' :
    letI := P.polynomialAlgebra
    IsScalarTower k R[X] P.torsor.A :=
  letI := P.polynomialAlgebra
  .of_algebraMap_eq fun x ↦ by
    refine (IsScalarTower.algebraMap_apply k (R ⊗[k] (taut k).alg) P.torsor.A x).trans
      (congrArg (algebraMap (R ⊗[k] (taut k).alg) P.torsor.A) ?_)
    rw [IsScalarTower.algebraMap_apply k R R[X] x]
    exact ((polyEquivTensor' k R).commutes (algebraMap k R x)).symm

/-- The image of the variable is the coordinate. -/
theorem polyEquivTensor'_X : polyEquivTensor' k R (Polynomial.X : R[X]) = 1 ⊗ₜ (taut k).pt := by
  rw [coe_polyEquivTensor', polyEquivTensor_apply, Polynomial.eval₂_X]
  rfl

end ChartConnection

namespace GluedConnection

open ChartConnection

variable (X : GluedConnection k R H)

/-- The restriction to the overlap from the chart at zero, over the parameters. -/
def zeroEmbedding :
    letI := X.zero.scalarAlgebra
    letI := X.overlap.scalarAlgebra
    X.zero.torsor.A →ₐ[R] X.overlap.torsor.A :=
  letI := X.zero.scalarAlgebra
  letI := X.overlap.scalarAlgebra
  { X.zeroMap.toAlgHom.toRingHom with
    commutes' := fun r ↦ (X.zeroMap.map_algebraMap _).trans
      (congrArg (algebraMap (R ⊗[k] (puncturedTaut k).alg) X.overlap.torsor.A)
        ((Algebra.TensorProduct.map_tmul _ _ r 1).trans (by rw [AlgHom.id_apply, map_one]; rfl))) }

/-- The restriction to the overlap from the chart at infinity, over the parameters. -/
def inftyEmbedding :
    letI := X.infinity.scalarAlgebra
    letI := X.overlap.scalarAlgebra
    X.infinity.torsor.A →ₐ[R] X.overlap.torsor.A :=
  letI := X.infinity.scalarAlgebra
  letI := X.overlap.scalarAlgebra
  { X.inftyMap.toAlgHom.toRingHom with
    commutes' := fun r ↦ (X.inftyMap.map_algebraMap _).trans
      (congrArg (algebraMap (R ⊗[k] (puncturedTaut k).alg) X.overlap.torsor.A)
        ((Algebra.TensorProduct.map_tmul _ _ r 1).trans (by rw [AlgHom.id_apply, map_one]; rfl))) }

/-- A glued torsor with connection is a torsor with connection on the projective line inside the
functions on the overlap. -/
theorem torsorConnection :
    letI := X.zero.scalarAlgebra
    letI := X.infinity.scalarAlgebra
    letI := X.overlap.scalarAlgebra
    letI := X.zero.polynomialAlgebra
    letI := X.infinity.polynomialAlgebra
    haveI := X.zero.isScalarTower_scalarAlgebra
    haveI := X.infinity.isScalarTower_scalarAlgebra
    haveI := X.overlap.isScalarTower_scalarAlgebra
    haveI := X.zero.isScalarTower_polynomialAlgebra'
    haveI := X.infinity.isScalarTower_polynomialAlgebra'
    TorsorConnection X.overlap.torsor.isAlgebraCoaction X.zero.torsor.isAlgebraCoaction
      X.infinity.torsor.isAlgebraCoaction X.overlap.coordinateUnit X.zeroEmbedding
      X.inftyEmbedding X.overlap.scalarDeriv := by
  let := X.zero.scalarAlgebra
  let := X.infinity.scalarAlgebra
  let := X.overlap.scalarAlgebra
  let := X.zero.polynomialAlgebra
  let := X.infinity.polynomialAlgebra
  have := X.zero.isScalarTower_scalarAlgebra
  have := X.infinity.isScalarTower_scalarAlgebra
  have := X.overlap.isScalarTower_scalarAlgebra
  have := X.zero.isScalarTower_polynomialAlgebra'
  have := X.infinity.isScalarTower_polynomialAlgebra'
  refine
    { zero := ⟨?_, X.zeroMap.injective (injective_valuesMap_tautToPunctured R),
        X.zeroMap.isEquivariant, ?_, fun x ↦ ?_⟩
      infinity := ⟨?_, X.inftyMap.injective (injective_inftyValues R), X.inftyMap.isEquivariant,
        ?_, fun x ↦ ?_⟩
      isInvariantOver := fun r ↦ X.overlap.torsor.isTorsor.isInvariantOver _
      deriv_coord := X.overlap.deriv_coord
      equivariant := X.overlap.equivariant
      deriv_mem := fun _ ⟨a, ha⟩ ↦ ⟨X.zero.deriv a, ?_⟩
      sq_mul_deriv_mem := fun _ ⟨a, ha⟩ ↦ ⟨-X.infinity.deriv a, ?_⟩ }
  · exact X.zero.torsor.isTorsor.of_base_equiv (polyEquivTensor' k R).toRingEquiv fun _ ↦ rfl
  · refine (congrArg X.zeroMap.toAlgHom (congrArg (algebraMap (R ⊗[k] (taut k).alg) X.zero.torsor.A)
      polyEquivTensor'_X)).trans ((X.zeroMap.map_algebraMap _).trans ?_)
    refine congrArg (algebraMap (R ⊗[k] (puncturedTaut k).alg) X.overlap.torsor.A) ?_
    exact congrArg ((1 : R) ⊗ₜ[k] ·) ((tautToPunctured_apply _).trans Polynomial.toLaurent_X)
  · refine exists_pow_mul_mem_range (σ := taut k) (τ := puncturedTaut k) X.zeroMap
      (s := (taut k).pt) ((tautToPunctured_apply _).trans Polynomial.toLaurent_X) (fun (b : k[T;T⁻¹]) ↦ ?_) x
    obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow b
    refine ⟨n, p, (tautToPunctured_apply p).trans (hp.trans ?_)⟩
    show b * T n = T 1 ^ n * b
    rw [LaurentPolynomial.T_pow, mul_one, mul_comm]
    rfl
  · exact X.infinity.torsor.isTorsor.of_base_equiv (polyEquivTensor' k R).toRingEquiv fun _ ↦ rfl
  · refine (congrArg X.inftyMap.toAlgHom (congrArg
      (algebraMap (R ⊗[k] (taut k).alg) X.infinity.torsor.A) polyEquivTensor'_X)).trans
        ((X.inftyMap.map_algebraMap _).trans ?_)
    refine congrArg (algebraMap (R ⊗[k] (puncturedTaut k).alg) X.overlap.torsor.A) ?_
    exact congrArg ((1 : R) ⊗ₜ[k] ·) (Polynomial.aeval_X (R := k) (T (-1) : k[T;T⁻¹]))
  · refine exists_pow_mul_mem_range (σ := taut k) (τ := puncturedTaut k) X.inftyMap
      (s := (taut k).pt) (y := (T (-1) : k[T;T⁻¹])) (Polynomial.aeval_X (R := k) (T (-1) : k[T;T⁻¹]))
      (fun (b : k[T;T⁻¹]) ↦ ?_) x
    obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow (LaurentPolynomial.invert b)
    refine ⟨n, p, (inftyPullback_apply p).trans ?_⟩
    show LaurentPolynomial.invert (Polynomial.toLaurent p) = T (-1) ^ n * b
    rw [hp, map_mul, LaurentPolynomial.invert_T, LaurentPolynomial.T_pow, mul_neg_one,
      LaurentPolynomial.involutive_invert b, mul_comm]
    rfl
  · exact (X.zeroMap_deriv a).trans (congrArg X.overlap.deriv ha)
  · show X.inftyMap.toAlgHom (-X.infinity.deriv a) = _
    rw [map_neg, X.inftyMap_deriv, neg_neg]
    exact congrArg (fun z ↦ X.overlap.coordinate * (X.overlap.coordinate * X.overlap.deriv z)) ha

/-- **A glued torsor with connection comes from the base.** It receives horizontally a torsor
over the parameters, with image all functions regular on both charts. -/
theorem exists_horizontal [Algebra ℚ R] :
    ∃ (V : AffineTorsor k H R)
      (i₀ : AffineTorsor.Hom (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] (taut k).alg)
        V X.zero.torsor)
      (i₁ : AffineTorsor.Hom (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] (taut k).alg)
        V X.infinity.torsor)
      (i : AffineTorsor.Hom
        (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] (puncturedTaut k).alg)
        V X.overlap.torsor),
      (∀ v, X.zeroMap.toAlgHom (i₀.toAlgHom v) = i.toAlgHom v) ∧
      (∀ v, X.inftyMap.toAlgHom (i₁.toAlgHom v) = i.toAlgHom v) ∧
      (∀ v, X.overlap.deriv (i.toAlgHom v) = 0) ∧
      ∀ a b, X.zeroMap.toAlgHom a = X.inftyMap.toAlgHom b →
        ∃ v, i.toAlgHom v = X.zeroMap.toAlgHom a := by
  let := X.zero.scalarAlgebra
  let := X.infinity.scalarAlgebra
  let := X.overlap.scalarAlgebra
  let := X.zero.polynomialAlgebra
  let := X.infinity.polynomialAlgebra
  have := X.zero.isScalarTower_scalarAlgebra
  have := X.infinity.isScalarTower_scalarAlgebra
  have := X.overlap.isScalarTower_scalarAlgebra
  have := X.zero.isScalarTower_polynomialAlgebra'
  have := X.infinity.isScalarTower_polynomialAlgebra'
  have := X.zero.isScalarTower_polynomialAlgebra
  have := X.infinity.isScalarTower_polynomialAlgebra
  have h := X.torsorConnection
  set S := X.zeroEmbedding.range ⊓ X.inftyEmbedding.range with hS
  let : Algebra R ↥(S.restrictScalars k) := S.algebra
  have : IsScalarTower k R ↥(S.restrictScalars k) :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      Subtype.ext (IsScalarTower.algebraMap_apply k R X.overlap.torsor.A a)
  let V : AffineTorsor k H R :=
    { A := ↥(S.restrictScalars k)
      coaction := X.overlap.torsor.isAlgebraCoaction.restrict (S.restrictScalars k)
        h.isStable_horizontal
      isAlgebraCoaction := X.overlap.torsor.isAlgebraCoaction.isAlgebraCoaction_restrict
        (S.restrictScalars k) h.isStable_horizontal
      isTorsor := h.isTorsor_horizontal }
  let i : AffineTorsor.Hom
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] (puncturedTaut k).alg)
      V X.overlap.torsor :=
    { toAlgHom := (S.restrictScalars k).val
      isEquivariant := X.overlap.torsor.isAlgebraCoaction.isEquivariant_val _ h.isStable_horizontal
      map_algebraMap := fun _ ↦ rfl }
  let e₀ := AlgEquiv.ofInjective X.zeroEmbedding h.zero.injective
  let e₁ := AlgEquiv.ofInjective X.inftyEmbedding h.infinity.injective
  let f₀ : ↥(S.restrictScalars k) →ₐ[k] X.zero.torsor.A :=
    (e₀.symm.toAlgHom.comp (Subalgebra.inclusion (inf_le_left : S ≤ _))).restrictScalars k
  let f₁ : ↥(S.restrictScalars k) →ₐ[k] X.infinity.torsor.A :=
    (e₁.symm.toAlgHom.comp (Subalgebra.inclusion (inf_le_right : S ≤ _))).restrictScalars k
  have hf₀ : ∀ v, X.zeroMap.toAlgHom (f₀ v) = i.toAlgHom v := fun v ↦
    congrArg Subtype.val (e₀.apply_symm_apply _)
  have hf₁ : ∀ v, X.inftyMap.toAlgHom (f₁ v) = i.toAlgHom v := fun v ↦
    congrArg Subtype.val (e₁.apply_symm_apply _)
  refine ⟨V, AffineTorsor.Hom.ofComp X.zeroMap h.zero.injective
      (fun r ↦ ((Algebra.TensorProduct.map_tmul _ _ r 1).trans
        (by rw [AlgHom.id_apply, map_one]; rfl)).symm) i f₀ hf₀,
    AffineTorsor.Hom.ofComp X.inftyMap h.infinity.injective
      (fun r ↦ ((Algebra.TensorProduct.map_tmul _ _ r 1).trans
        (by rw [AlgHom.id_apply, map_one]; rfl)).symm) i f₁ hf₁,
    i, hf₀, hf₁, fun v ↦ h.derivation_eq_zero v.2, fun a b hab ↦
      ⟨⟨X.zeroMap.toAlgHom a, ⟨a, rfl⟩, ⟨b, hab.symm⟩⟩, rfl⟩⟩

end GluedConnection

end LanglandsStatement.ProjectiveLine

end
