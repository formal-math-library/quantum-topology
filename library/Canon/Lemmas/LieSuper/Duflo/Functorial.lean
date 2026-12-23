import Canon.Lemmas.LieSuper.Duflo.ConvGraded

/-!
# Functoriality of the enveloping algebra

A linear map of Lie superalgebras that preserves the parts and the brackets induces an algebra
map `LieSuper.UniversalEnveloping.map` of the enveloping algebras, which is a map of coalgebras;
composition with it is an algebra map `convComap` of the convolution algebras.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

section Map

variable {R : Type*} [CommRing R] {W W' : Type*} [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R W'] (s : LieSuperalgebraB R W) (s' : LieSuperalgebraB R W')

/-- The algebra map `U(s) → U(s')` induced by a linear map that preserves the parts and the
brackets. -/
noncomputable def map (p : W →ₗ[R] W') (hp : ∀ (i : ZMod 2) (x : W), x ∈ s.part i → p x ∈ s'.part i)
    (hb : ∀ x y : W, p (s.bracket x y) = s'.bracket (p x) (p y)) :
    UniversalEnveloping s →ₐ[R] UniversalEnveloping s' :=
  lift (g := s) (ι s' ∘ₗ p) fun i j x y hx hy => by
    simp only [LinearMap.comp_apply]
    rw [ι_mul_ι (hp i x hx) (hp j y hy), hb]

variable {s s'} (p : W →ₗ[R] W') (hp : ∀ (i : ZMod 2) (x : W), x ∈ s.part i → p x ∈ s'.part i)
  (hb : ∀ x y : W, p (s.bracket x y) = s'.bracket (p x) (p y))

/-- The induced map on generators. -/
@[simp] theorem map_ι (x : W) : map s s' p hp hb (ι s x) = ι s' (p x) := by
  rw [map, lift_ι]; rfl

/-- The induced map preserves the parts of the universal enveloping superalgebras. -/
theorem map_mem_part {i : ZMod 2} {u : UniversalEnveloping s} (hu : u ∈ part s i) :
    map s s' p hp hb u ∈ part s' i := by
  refine part_induction_left (P := fun i u => map s s' p hp hb u ∈ part s' i) ?_ ?_ ?_ ?_ ?_ hu
  · rw [map_one]
    exact SetLike.GradedOne.one_mem
  · intro i
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro i a b ha hb'
    rw [map_add]
    exact Submodule.add_mem _ ha hb'
  · intro i r a ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha
  · intro i j x u hx _ h
    rw [map_mul, map_ι]
    exact SetLike.GradedMul.mul_mem (ι_mem_part (hp j x hx)) h

/-- The induced map commutes with the parity automorphisms. -/
theorem map_parityHom (u : UniversalEnveloping s) :
    map s s' p hp hb (parityHom s u) = parityHom s' (map s s' p hp hb u) := by
  induction u using induction_left_of_mem_part with
  | one => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | smul r u hu => simp only [map_smul, hu]
  | ι_mul j x hx u hu =>
    rw [map_mul, map_mul, map_mul, map_mul, parityHom_ι hx, map_smul, map_ι, hu,
      parityHom_ι (hp j x hx)]

/-- The induced map commutes with the powers of the parity automorphisms. -/
theorem map_parityHom_pow (n : ℕ) (u : UniversalEnveloping s) :
    map s s' p hp hb (((parityHom s).toLinearMap ^ n) u) =
      ((parityHom s').toLinearMap ^ n) (map s s' p hp hb u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, AlgHom.toLinearMap_apply, map_parityHom, pow_succ,
      Module.End.mul_apply, AlgHom.toLinearMap_apply]

/-- The induced map is a map of coalgebras: it commutes with the coproducts. -/
theorem comul_map (u : UniversalEnveloping s) :
    comul s' (map s s' p hp hb u) =
      TensorProduct.map (map s s' p hp hb).toLinearMap (map s s' p hp hb).toLinearMap
        (comul s u) := by
  induction u using induction_left_of_mem_part with
  | one => rw [map_one, comul_one, comul_one, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      map_one]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | smul r u hu => rw [map_smul, map_smul, hu, map_smul, map_smul]
  | ι_mul j x hx u hu =>
    have key : ∀ t : UniversalEnveloping s ⊗[R] UniversalEnveloping s,
        TensorProduct.map (map s s' p hp hb).toLinearMap (map s s' p hp hb).toLinearMap
          (TensorProduct.map (LinearMap.mulLeft R (ι s x)) LinearMap.id t +
            TensorProduct.map ((parityHom s).toLinearMap ^ j.val) (LinearMap.mulLeft R (ι s x))
              t) =
          TensorProduct.map (LinearMap.mulLeft R (ι s' (p x))) LinearMap.id
              (TensorProduct.map (map s s' p hp hb).toLinearMap (map s s' p hp hb).toLinearMap
                t) +
            TensorProduct.map ((parityHom s').toLinearMap ^ j.val)
              (LinearMap.mulLeft R (ι s' (p x)))
              (TensorProduct.map (map s s' p hp hb).toLinearMap (map s s' p hp hb).toLinearMap
                t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, add_zero]
      | tmul a b =>
        simp only [TensorProduct.map_tmul, map_add, LinearMap.mulLeft_apply, LinearMap.id_apply,
          AlgHom.toLinearMap_apply, map_mul, map_ι, map_parityHom_pow]
      | add t t' ht ht' =>
        simp only [map_add] at ht ht' ⊢
        rw [add_add_add_comm, ht, ht']
        abel
    rw [map_mul, map_ι, comul_ι_mul (hp j x hx), hu, comul_ι_mul hx, key]

/-- The induced map commutes with the counits. -/
theorem counit_map (u : UniversalEnveloping s) :
    counit s' (map s s' p hp hb u) = counit s u := by
  have h : (counit s').comp (map s s' p hp hb) = counit s := by
    ext x
    simp [counit_ι]
  exact DFunLike.congr_fun h u

/-- The induced map commutes with the algebra maps `u ↦ ∑ uₙ Xⁿ` that record the degrees. -/
theorem degreeSeries_map (hs : s.bracket = 0) (hs' : s'.bracket = 0)
    (u : UniversalEnveloping s) :
    degreeSeries s' hs' (map s s' p hp hb u) =
      Polynomial.mapAlgHom (map s s' p hp hb) (degreeSeries s hs u) := by
  have h : (degreeSeries s' hs').comp (map s s' p hp hb) =
      (Polynomial.mapAlgHom (map s s' p hp hb)).comp (degreeSeries s hs) := by
    ext x
    simp [degreeSeries_ι]
  exact DFunLike.congr_fun h u

/-- The induced map commutes with the projections on the homogeneous components. -/
theorem degreeComp_map (hs : s.bracket = 0) (hs' : s'.bracket = 0) (n : ℕ)
    (u : UniversalEnveloping s) :
    degreeComp s' hs' n (map s s' p hp hb u) = map s s' p hp hb (degreeComp s hs n u) := by
  have key : ∀ q : Polynomial (UniversalEnveloping s),
      Polynomial.lsum (fun m => if m = n then (LinearMap.id : UniversalEnveloping s' →ₗ[R] _)
          else 0) (Polynomial.mapAlgHom (map s s' p hp hb) q) =
        map s s' p hp hb (Polynomial.lsum (fun m => if m = n then
          (LinearMap.id : UniversalEnveloping s →ₗ[R] _) else 0) q) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb' => rw [map_add, map_add, ha, hb', map_add, map_add]
    | monomial m a =>
      rw [Polynomial.coe_mapAlgHom, Polynomial.map_monomial, lsum_monomial, lsum_monomial]
      by_cases h : m = n
      · simp [h]
      · simp [h]
  rw [degreeComp, degreeComp, byDegree, byDegree, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, degreeSeries_map p hp hb hs hs', key]

/-- The induced map commutes with the linear parts. -/
theorem linearPart_map (hs : s.bracket = 0) (hs' : s'.bracket = 0) (u : UniversalEnveloping s) :
    linearPart s' hs' (map s s' p hp hb u) = p (linearPart s hs u) := by
  induction u using induction_left with
  | one => rw [map_one, linearPart_one, linearPart_one, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | smul r u hu => rw [map_smul, map_smul, hu, map_smul, map_smul]
  | ι_mul x u _ =>
    rw [map_mul, map_ι, linearPart_ι_mul_eq_counit_smul, linearPart_ι_mul_eq_counit_smul,
      counit_map, map_smul]

variable {A : Type*} [Ring A] [Algebra R A]

/-- Composition with the induced map, as an algebra map of convolution algebras. -/
noncomputable def convComap :
    WithConv (UniversalEnveloping s' →ₗ[R] A) →ₐ[R] WithConv (UniversalEnveloping s →ₗ[R] A) where
  toFun f := WithConv.toConv (f.ofConv ∘ₗ (map s s' p hp hb).toLinearMap)
  map_one' := by
    apply WithConv.ofConv_injective
    ext u
    change algebraMap R A (counit s' (map s s' p hp hb u)) = algebraMap R A (counit s u)
    rw [counit_map]
  map_mul' f h := by
    apply WithConv.ofConv_injective
    ext u
    change LinearMap.mul' R A (TensorProduct.map f.ofConv h.ofConv
        (comul s' (map s s' p hp hb u))) =
      LinearMap.mul' R A (TensorProduct.map (f.ofConv ∘ₗ (map s s' p hp hb).toLinearMap)
        (h.ofConv ∘ₗ (map s s' p hp hb).toLinearMap) (comul s u))
    rw [comul_map, TensorProduct.map_comp, LinearMap.comp_apply]
  map_zero' := rfl
  map_add' f h := rfl
  commutes' c := by
    apply WithConv.ofConv_injective
    ext u
    change c • algebraMap R A (counit s' (map s s' p hp hb u)) = c • algebraMap R A (counit s u)
    rw [counit_map]

/-- Composition with the induced map, on elements. -/
theorem convComap_apply (f : WithConv (UniversalEnveloping s' →ₗ[R] A))
    (u : UniversalEnveloping s) :
    (convComap p hp hb f).ofConv u = f.ofConv (map s s' p hp hb u) := rfl

/-- Composition with the induced map commutes with taking the parts in a degree. -/
theorem piece_convComap (hs : s.bracket = 0) (hs' : s'.bracket = 0) (d : ℕ)
    (f : WithConv (UniversalEnveloping s' →ₗ[R] A)) :
    piece s hs d (convComap p hp hb f) = convComap p hp hb (piece s' hs' d f) := by
  apply WithConv.ofConv_injective
  ext u
  rw [piece_apply, convComap_apply, convComap_apply, piece_apply, degreeComp_map p hp hb hs hs']

end Map

end UniversalEnveloping

end LieSuper
