/-
Every quantized universal enveloping algebra has coefficients.
-/
import Canon.Lemmas.FormalHom.SeriesOfComplete
import Canon.Lemmas.Hadic.QUECoefficients.IsQUEAlgebra

/-!
# The coefficients of a quantized universal enveloping algebra

Let `A` be a quantized universal enveloping algebra over `k⟦X⟧`, `h = X`, with reduction `U(g)`
modulo `h`.  In suitable coordinates it is `U(g)⟦h⟧` as a module, the reduction being the constant
term, and the coefficients of its structure maps form a `QUEAlgebra`.

* `Hadic.exists_coordinates`: the coordinates.
* `Hadic.exists_isCoefficients_of_classicalLimit`: the coefficients, for a given reduction.
* `Hadic.isQUEAlgebra_iff`: **the quantized universal enveloping algebras are the topological Hopf
  algebras whose coefficients form a `QUEAlgebra`**.
-/

open PowerSeries FormalHom FormalHom.Series
open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst seriesPairMul)

universe u

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Hadic

section Laws

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V] {A : Type*} [Ring A]
  [Algebra k⟦X⟧ A] {e : Coordinates k V A} {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {m : ℕ → V ⊗[k] V →ₗ[k] V} {u : ℕ → k →ₗ[k] V}
  {d : ℕ → V →ₗ[k] V ⊗[k] V} {c : ℕ → V →ₗ[k] k}

/-- The product of an algebra is a series of linear maps. -/
theorem exists_mul_eq [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (e : Coordinates k V A) :
    ∃ m : ℕ → V ⊗[k] V →ₗ[k] V, ∀ x y,
      e x * e y = e (ofHom m (FormalHom.Series.tmul k x y)) := by
  obtain ⟨m, hm⟩ := ofHom_surjective (k := k) (e.symm.toLinearMap ∘ₗ
    mulMap k LinearMap.id LinearMap.id ∘ₗ (tensorEquiv e e).toLinearMap)
  refine ⟨m, fun x y => ?_⟩
  rw [hm]
  change _ = e (e.symm (mulMap k LinearMap.id LinearMap.id (tensorEquiv e e _)))
  rw [LinearEquiv.apply_symm_apply, tensorEquiv_tmul]
  exact (completionLinearLift_toCompletion k (LinearMap.mul' k⟦X⟧ A ∘ₗ
    TensorProduct.map LinearMap.id LinearMap.id) (e x ⊗ₜ[k⟦X⟧] e y)).symm

/-- The isomorphism of `k ⊗ V` with `V` on a tensor product of formal series. -/
theorem ofHom_lid_tmul_eq_smul (r : Series k) (x : Series V) :
    ofHom (seriesConst (TensorProduct.lid k V).toLinearMap) (FormalHom.Series.tmul k r x) =
      scalarCoordinates k r • x := by
  conv_lhs => rw [eq_smul_oneSeries r]
  change ofHom _ (tmulBilin k k V (scalarCoordinates k r • oneSeries k) x) = _
  rw [LinearMap.map_smul₂, map_smul]
  exact congrArg _ (ofHom_lid_tmul x)

/-- The isomorphism of `V ⊗ k` with `V` on a tensor product of formal series. -/
theorem ofHom_rid_tmul_eq_smul (r : Series k) (x : Series V) :
    ofHom (seriesConst (TensorProduct.rid k V).toLinearMap) (FormalHom.Series.tmul k x r) =
      scalarCoordinates k r • x := by
  conv_lhs => rw [eq_smul_oneSeries r]
  change ofHom _ (tmulBilin k V k x (scalarCoordinates k r • oneSeries k)) = _
  rw [map_smul, map_smul]
  exact congrArg _ (ofHom_rid_tmul x)

/-- The multiplication is associative, in coefficients. -/
theorem seriesComp_mul_assoc (hm : ∀ x y, e x * e y = e (ofHom m (FormalHom.Series.tmul k x y))) :
    seriesComp m (seriesTensor m (seriesConst LinearMap.id)) =
      seriesComp m (seriesComp (seriesTensor (seriesConst LinearMap.id) m)
        (seriesConst (TensorProduct.assoc k V V V).toLinearMap)) := by
  refine ofHom_injective (linearMap_ext_tensor_tensor fun x y z => e.injective ?_)
  simp only [ofHom_seriesComp, ofHom_seriesTensor_tmul, ofHom_assoc_tmul, ofHom_seriesConst_id,
    ← hm, mul_assoc]

/-- The unit is a left unit, in coefficients. -/
theorem seriesComp_unit_mul (hm : ∀ x y, e x * e y = e (ofHom m (FormalHom.Series.tmul k x y)))
    (hu : 1 = e (ofHom u (oneSeries k))) :
    seriesComp m (seriesTensor u (seriesConst LinearMap.id)) =
      seriesConst (TensorProduct.lid k V).toLinearMap := by
  refine ofHom_injective (linearMap_ext_tensor fun x y => e.injective ?_)
  rw [ofHom_seriesComp, ofHom_seriesTensor_tmul, ofHom_seriesConst_id, ← hm,
    ← algebraMap_scalarCoordinates hu, ← Algebra.smul_def, ← map_smul, ofHom_lid_tmul_eq_smul]

/-- The unit is a right unit, in coefficients. -/
theorem seriesComp_mul_unit (hm : ∀ x y, e x * e y = e (ofHom m (FormalHom.Series.tmul k x y)))
    (hu : 1 = e (ofHom u (oneSeries k))) :
    seriesComp m (seriesTensor (seriesConst LinearMap.id) u) =
      seriesConst (TensorProduct.rid k V).toLinearMap := by
  refine ofHom_injective (linearMap_ext_tensor fun x y => e.injective ?_)
  rw [ofHom_seriesComp, ofHom_seriesTensor_tmul, ofHom_seriesConst_id, ← hm,
    ← algebraMap_scalarCoordinates hu, ← Algebra.commutes, ← Algebra.smul_def, ← map_smul,
    ofHom_rid_tmul_eq_smul]

/-- The coproduct is multiplicative, in coefficients. -/
theorem seriesComp_comul_mul (hm : ∀ x y, e x * e y = e (ofHom m (FormalHom.Series.tmul k x y)))
    (hd : ∀ x, Δ (e x) = tensorEquiv e e (ofHom d x)) :
    seriesComp d m = seriesComp (seriesTensor m m) (seriesComp
      (seriesConst (TensorProduct.tensorTensorTensorComm k V V V V).toLinearMap)
        (seriesTensor d d)) := by
  refine ofHom_injective (linearMap_ext_tensor fun x y => (tensorEquiv e e).injective ?_)
  have h := tensorEquiv_mul e e hm hm (ofHom d x) (ofHom d y)
  rw [seriesPairMul, ofHom_seriesComp] at h
  rw [ofHom_seriesComp, ofHom_seriesComp, ofHom_seriesComp, ofHom_seriesTensor_tmul, ← h, ← hd,
    ← hm, map_mul, hd, hd]

/-- The coproduct of the unit, in coefficients. -/
theorem seriesComp_comul_unit (hu : 1 = e (ofHom u (oneSeries k)))
    (hd : ∀ x, Δ (e x) = tensorEquiv e e (ofHom d x)) :
    seriesComp d u = seriesComp (seriesTensor u u)
      (seriesConst (TensorProduct.lid k k).symm.toLinearMap) := by
  refine eq_iff_ofHom_oneSeries.2 ((tensorEquiv e e).injective ?_)
  rw [ofHom_seriesComp, ofHom_seriesComp, ofHom_lid_symm, ofHom_seriesTensor_tmul,
    tensorEquiv_tmul, ← hd, ← hu, map_one, tmul_one_one]

/-- The counit is multiplicative, in coefficients. -/
theorem seriesComp_counit_mul (hm : ∀ x y, e x * e y = e (ofHom m (FormalHom.Series.tmul k x y)))
    (hc : ∀ x, ε (e x) = scalarCoordinates k (ofHom c x)) :
    seriesComp c m = seriesComp (seriesConst (TensorProduct.lid k k).toLinearMap)
      (seriesTensor c c) := by
  refine ofHom_injective (linearMap_ext_tensor fun x y => (scalarCoordinates k).injective ?_)
  rw [ofHom_seriesComp, ofHom_seriesComp, ofHom_seriesTensor_tmul, scalarCoordinates_lid_tmul,
    ← hc, ← hm, map_mul, hc, hc]

/-- The counit of the unit, in coefficients. -/
theorem seriesComp_counit_unit (hu : 1 = e (ofHom u (oneSeries k)))
    (hc : ∀ x, ε (e x) = scalarCoordinates k (ofHom c x)) :
    seriesComp c u = seriesConst LinearMap.id := by
  refine eq_iff_ofHom_oneSeries.2 ((scalarCoordinates k).injective ?_)
  rw [ofHom_seriesComp, ofHom_seriesConst_id, ← hc, ← hu, map_one, scalarCoordinates_oneSeries]

end Laws

section Reduction

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- A topologically free algebra whose reduction modulo `h` is the vector space `V` is `V⟦h⟧` as a
module, the reduction being the constant term. -/
theorem exists_coordinates {V : Type*} [AddCommGroup V] [Module k V] (hA : IsTopologicallyFree k A)
    (π : A →+ V) (hπ : ∀ (c : k) (a : A), π ((C c : k⟦X⟧) • a) = c • π a)
    (hsurj : Function.Surjective π) (hker : ∀ a, π a = 0 ↔ ∃ b : A, a = (X : k⟦X⟧) • b) :
    ∃ e : Coordinates k V A, ∀ x, π (e x) = x.coeff 0 := by
  obtain ⟨s, hf⟩ := hA
  have := hf.isAdicComplete
  obtain ⟨f', -⟩ := SharedLemmasB.TopologicallyFree.exists_linearEquiv_series hf
    (Finsupp.basisSingleOne (R := k))
  have hX (a : A) (ha : (X : k⟦X⟧) • a = 0) : a = 0 := by
    rw [← f'.symm.map_eq_zero_iff] at ha ⊢
    exact eq_zero_of_X_smul_eq_zero k (by rw [← map_smul, ha])
  let b := Module.Basis.ofVectorSpace k V
  choose a ha using fun i => hsurj (b i)
  have hlin (c : _ →₀ k) :
      π (Finsupp.linearCombination k⟦X⟧ a (Finsupp.mapRange C (map_zero C) c)) =
        Finsupp.linearCombination k b c := by
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (f := C) (h := fun i (r : k⟦X⟧) => r • a i)
        (fun i => zero_smul _ _),
      Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hπ, ha]
  obtain ⟨f₁, hf₁⟩ := exists_linearEquiv_of_span_of_indep hX a (fun x => by
    obtain ⟨y, hy⟩ := (hker (x - Finsupp.linearCombination k⟦X⟧ a
      (Finsupp.mapRange C (map_zero C) (b.repr (π x))))).1 (by
        rw [map_sub, hlin, b.linearCombination_repr, sub_self])
    exact ⟨b.repr (π x), y, sub_eq_iff_eq_add'.1 hy⟩) fun c hc => by
      rw [← hker, hlin] at hc
      exact linearIndependent_iff.1 b.linearIndependent c hc
  obtain ⟨e, he⟩ := SharedLemmasB.TopologicallyFree.exists_linearEquiv_series
    (SharedLemmasB.TopologicallyFree.isTopologicalBasis_map
      (SharedLemmasB.TopologicallyFree.isTopologicalBasis_const Finsupp.basisSingleOne) f₁) b
  let F : V →ₗ[k] V :=
    { toFun := fun v => π (e (Series.mk (Pi.single 0 v)))
      map_add' := fun v w => by
        rw [Pi.single_add, ← map_add, ← map_add]
        rfl
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← hπ, ← map_smul]
        congr 2
        rw [Series.ext_iff, coeff_C_smul, Pi.single_smul]
        rfl }
  have hF : F = LinearMap.id := b.ext fun i => by
    change π (e (Series.mk (Pi.single 0 (b i)))) = b i
    rw [he, Finsupp.coe_basisSingleOne, hf₁, ha]
  refine ⟨e, fun x => ?_⟩
  obtain ⟨y, hy⟩ := exists_eq_mk_single_add_X_smul k x
  conv_lhs => rw [hy]
  rw [map_add, map_add, map_smul, (hker _).2 ⟨e y, rfl⟩, add_zero]
  exact LinearMap.congr_fun hF (x.coeff 0)

/-- **The coefficients of a quantized universal enveloping algebra.**  If the reduction modulo `h`
of a topologically free topological Hopf algebra `A` is the enveloping algebra of the Lie algebra
`g`, then the structure maps of `A` have coefficients that form a `QUEAlgebra`, in coordinates whose
constant term is the reduction. -/
theorem exists_isCoefficients_of_classicalLimit {g : Type*} [LieRing g] [LieAlgebra k g]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} (hS : IsAntipode k Δ ε S)
    (hA : IsTopologicallyFree k A) (π : A →+* UniversalEnvelopingAlgebra k g)
    (hπ : ∀ (c : k) (a : A), π ((C c : k⟦X⟧) • a) = c • π a) (hsurj : Function.Surjective π)
    (hker : ∀ a, π a = 0 ↔ ∃ b : A, a = (X : k⟦X⟧) • b)
    (hprim : ∀ (x : g) (a : A), π a = UniversalEnvelopingAlgebra.ι k x →
      (∃ c : completedTensor k A A, Δ a = tmul k a 1 + tmul k 1 a + (X : k⟦X⟧) • c) ∧
      ∃ r : k⟦X⟧, ε a = X * r) :
    ∃ (Q : QUEAlgebra k g) (e : Coordinates k (UniversalEnvelopingAlgebra k g) A),
      Q.IsCoefficients e Δ ε S ∧ ∀ x, π (e x) = x.coeff 0 := by
  obtain ⟨e, he⟩ := exists_coordinates hA π.toAddMonoidHom hπ hsurj hker
  replace he : ∀ x, π (e x) = x.coeff 0 := he
  obtain ⟨m, hm⟩ := exists_mul_eq e
  obtain ⟨u, hu⟩ := ofHom_surjective (k := k) (e.symm.toLinearMap ∘ₗ
    Algebra.linearMap k⟦X⟧ A ∘ₗ (scalarCoordinates k).toLinearMap)
  obtain ⟨d, hd⟩ := ofHom_surjective (k := k) ((tensorEquiv e e).symm.toLinearMap ∘ₗ
    Δ.toLinearMap ∘ₗ e.toLinearMap)
  obtain ⟨c, hc⟩ := ofHom_surjective (k := k) ((scalarCoordinates k).symm.toLinearMap ∘ₗ
    ε.toLinearMap ∘ₗ e.toLinearMap)
  obtain ⟨s, hs⟩ := ofHom_surjective (k := k) (e.symm.toLinearMap ∘ₗ S ∘ₗ e.toLinearMap)
  replace hu : 1 = e (ofHom u (oneSeries k)) := by
    rw [hu]
    change 1 = e (e.symm (algebraMap k⟦X⟧ A (scalarCoordinates k (oneSeries k))))
    rw [LinearEquiv.apply_symm_apply, scalarCoordinates_oneSeries, map_one]
  replace hd (x : Series (UniversalEnvelopingAlgebra k g)) :
      Δ (e x) = tensorEquiv e e (ofHom d x) := by
    rw [hd]
    exact ((tensorEquiv e e).apply_symm_apply _).symm
  replace hc (x : Series (UniversalEnvelopingAlgebra k g)) :
      ε (e x) = scalarCoordinates k (ofHom c x) := by
    rw [hc]
    exact ((scalarCoordinates k).apply_symm_apply _).symm
  replace hs (x : Series (UniversalEnvelopingAlgebra k g)) : S (e x) = e (ofHom s x) := by
    rw [hs]
    exact (e.apply_symm_apply _).symm
  have hm₀ : m 0 = LinearMap.mul' k (UniversalEnvelopingAlgebra k g) := by
    refine TensorProduct.ext' fun v w => ?_
    have h₁ := congrArg π (hm (Series.mk (Pi.single 0 v)) (Series.mk (Pi.single 0 w)))
    rw [map_mul, he, he, he, coeff_zero_ofHom, tmul_mk_single] at h₁
    simpa using h₁.symm
  have hu₀ : u 0 = Algebra.linearMap k (UniversalEnvelopingAlgebra k g) := by
    refine LinearMap.ext_ring ?_
    have h₁ := congrArg π hu
    rw [map_one, he, coeff_zero_ofHom] at h₁
    simpa using h₁.symm
  have h₁ : (e.symm 1).coeff 0 = 1 := by rw [← he, e.apply_symm_apply, map_one]
  have hc₀ : c 0 = (UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k)).toLinearMap := by
    have hmul (v w : UniversalEnvelopingAlgebra k g) : c 0 (v * w) = c 0 v * c 0 w := by
      have h := LinearMap.congr_fun (congrFun (seriesComp_counit_mul hm hc) 0) (v ⊗ₜ[k] w)
      simpa [seriesComp, seriesTensor, seriesConst, hm₀] using h
    have hone : c 0 1 = 1 := by
      have h := LinearMap.congr_fun (congrFun (seriesComp_counit_unit hu hc) 0) 1
      simpa [seriesComp, seriesConst, hu₀] using h
    have h : AlgHom.ofLinearMap (c 0) hone hmul = UniversalEnvelopingAlgebra.lift k 0 := by
      refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_)
      obtain ⟨r, hr⟩ := (hprim x (e (Series.mk (Pi.single 0 (UniversalEnvelopingAlgebra.ι k x))))
        (by rw [he]; simp)).2
      have h := congrArg (PowerSeries.coeff 0) hr
      rw [hc, coeff_scalarCoordinates, coeff_zero_ofHom] at h
      simpa using h
    exact congrArg AlgHom.toLinearMap h
  have hd₀ : d 0 = (UniversalEnvelopingAlgebra.lift k
      (UniversalEnvelopingAlgebra.primitiveLieHom k g)).toLinearMap := by
    have hmul (v w : UniversalEnvelopingAlgebra k g) : d 0 (v * w) = d 0 v * d 0 w := by
      have h := LinearMap.congr_fun (congrFun (seriesComp_comul_mul hm hd) 0) (v ⊗ₜ[k] w)
      simp only [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, Pi.single_eq_same, hm₀, LinearMap.comp_apply, LinearMap.mul'_apply,
        TensorProduct.map_tmul] at h
      exact h.trans (LinearMap.congr_fun LinearMap.mul'_tensor (d 0 v ⊗ₜ[k] d 0 w)).symm
    have hone : d 0 1 = 1 := by
      have h := LinearMap.congr_fun (congrFun (seriesComp_comul_unit hu hd) 0) 1
      simpa [seriesComp, seriesTensor, seriesConst, hu₀, Algebra.TensorProduct.one_def] using h
    have h : AlgHom.ofLinearMap (d 0) hone hmul = UniversalEnvelopingAlgebra.lift k
        (UniversalEnvelopingAlgebra.primitiveLieHom k g) := by
      refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_)
      obtain ⟨r, hr⟩ := (hprim x (e (Series.mk (Pi.single 0 (UniversalEnvelopingAlgebra.ι k x))))
        (by rw [he]; simp)).1
      have h := (exists_eq_add_X_smul_iff (tensorEquiv e e) (ofHom d _)
        (FormalHom.Series.tmul k (Series.mk (Pi.single 0 (UniversalEnvelopingAlgebra.ι k x)))
          (e.symm 1) + FormalHom.Series.tmul k (e.symm 1)
            (Series.mk (Pi.single 0 (UniversalEnvelopingAlgebra.ι k x))))).1 ⟨r, by
        rw [← hd, hr, map_add, tensorEquiv_tmul, tensorEquiv_tmul, e.apply_symm_apply]⟩
      rw [coeff_zero_ofHom, coeff_add, Pi.add_apply, coeff_tmul, coeff_tmul,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.sum_singleton, h₁,
        Series.coeff_mk, Pi.single_eq_same] at h
      change d 0 (UniversalEnvelopingAlgebra.ι k x) = UniversalEnvelopingAlgebra.lift k
        (UniversalEnvelopingAlgebra.primitiveLieHom k g) (UniversalEnvelopingAlgebra.ι k x)
      rw [h, UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl
    exact congrArg AlgHom.toLinearMap h
  have hid := id_apply_coordinates e
  exact ⟨{
    mul := m
    unit := u
    comul := d
    counit := c
    mul_zero := hm₀
    unit_zero := hu₀
    comul_zero := hd₀
    counit_zero := hc₀
    mul_assoc := seriesComp_mul_assoc hm
    unit_mul := seriesComp_unit_mul hm hu
    mul_unit := seriesComp_mul_unit hm hu
    comul_mul := seriesComp_comul_mul hm hd
    comul_unit := seriesComp_comul_unit hu hd
    counit_mul := seriesComp_counit_mul hm hc
    counit_unit := seriesComp_counit_unit hu hc
    counit_comul := (counit_comul_iff hd hc).1 hS.isBialgebra.counit_comul
    comul_counit := (comul_counit_iff hd hc).1 hS.isBialgebra.comul_counit
    antipode := s
    coassoc := (isCoassociative_iff hd).1 hS.isBialgebra.coassoc
    antipode_left := (mul_comul_iff hm hu hd hc hs hid).1 fun x => (hS.mul_comul x).1
    antipode_right := (mul_comul_iff hm hu hd hc hid hs).1 fun x => (hS.mul_comul x).2 }, e,
    ⟨hm, hu, hd, hc, hs⟩, he⟩

end Reduction

/-- **Quantized universal enveloping algebras and their coefficients.**  An algebra over `k⟦X⟧` with
a coproduct, a counit and an antipode is a quantized universal enveloping algebra exactly when, in
some coordinates `U(g)⟦h⟧ ≃ A`, the coefficients of its structure maps form a `QUEAlgebra`. -/
theorem isQUEAlgebra_iff {k : Type*} [Field k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} :
    IsQUEAlgebra k Δ ε S ↔ ∃ (g : Type u) (_ : LieRing g) (_ : LieAlgebra k g) (Q : QUEAlgebra k g)
      (e : Coordinates k (UniversalEnvelopingAlgebra k g) A), Q.IsCoefficients e Δ ε S := by
  constructor
  · intro h
    obtain ⟨g, _, _, π, hπ, hsurj, hker, hprim⟩ := h.exists_classicalLimit
    obtain ⟨Q, e, hQ, -⟩ := exists_isCoefficients_of_classicalLimit h.isAntipode
      h.isTopologicallyFree π hπ hsurj hker fun x a ha => ⟨(hprim x a ha).1, (hprim x a ha).2.1⟩
    exact ⟨g, _, _, Q, e, hQ⟩
  · rintro ⟨g, _, _, Q, e, hQ⟩
    exact hQ.isQUEAlgebra

end Hadic
