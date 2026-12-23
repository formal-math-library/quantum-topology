import Canon.Lemmas.Hopf.GeneralLinearTwoDerived
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.ProductCentre

/-!
# The centre of `SL₂` is the group of the square roots of one

The scalar matrices of determinant one form the centre of `SL₂` over every field. In characteristic
two this group has no point other than `1` in any field, and still it is not the trivial subgroup.

## Main definitions and results

* `MainEquivalence.SpecialLinearTwo k`: the functions on `SL₂`.
* `MainEquivalence.signMatrices k`: the restriction of functions to the scalar matrices.
* `MainEquivalence.isCentreInclusion_signMatrices`: it is the inclusion of the centre.
* `MainEquivalence.subsingleton_points_squareRootsOfOne`: in characteristic two the centre has only
  one point in each field.
* `MainEquivalence.not_isCentreInclusion_counit_specialLinearTwo`,
  `MainEquivalence.not_isCentreInclusion_id_specialLinearTwo`: the centre is neither trivial nor
  the whole group.
-/

open HopfPoint HopfPoint.GLTwo LanglandsStatement WithConv

open scoped TensorProduct

noncomputable section

universe u

namespace MainEquivalence

variable (k : Type u) [Field k]

/-- The Hopf algebra of the functions on `SL₂`. -/
abbrev SpecialLinearTwo : Type u :=
  GLTwo k ⧸ detIdeal k

instance : (detIdeal k).IsHopfIdeal k :=
  isHopfIdeal_detIdeal k

/-- The Hopf algebra of the functions on the group `μ₂` of the square roots of one: the polynomials
in a group-like element `T` with `T² = 1`. -/
abbrev SquareRootsOfOne : Type u :=
  AddMonoidAlgebra k (ZMod 2)

namespace SpecialLinearTwo

variable {k}

/-- The matrix entries, as functions on `SL₂`. -/
def entry (i j : Fin 2) : SpecialLinearTwo k :=
  Ideal.Quotient.mkₐ k (detIdeal k) (x i j)

/-- Two maps out of the functions on `SL₂` agree if they agree on the matrix entries. -/
theorem algHom_ext {R : Type*} [CommRing R] [Algebra k R] {f g : SpecialLinearTwo k →ₐ[k] R}
    (h : ∀ i j, f (entry i j) = g (entry i j)) : f = g :=
  Ideal.Quotient.algHom_ext k (GLTwo.algHom_ext h)

/-- The point of `SL₂` with a given matrix of determinant one. -/
def lift {R : Type*} [CommRing R] [Algebra k R] (v : Fin 2 → Fin 2 → R)
    (hv : v 0 0 * v 1 1 - v 0 1 * v 1 0 = 1) : SpecialLinearTwo k →ₐ[k] R :=
  Ideal.Quotient.liftₐ (detIdeal k) (GLTwo.lift v (hv ▸ isUnit_one))
    ((forall_mem_detIdeal_iff _).2 (by simpa only [lift_x] using hv))

theorem lift_entry {R : Type*} [CommRing R] [Algebra k R] (v : Fin 2 → Fin 2 → R)
    (hv : v 0 0 * v 1 1 - v 0 1 * v 1 0 = 1) (i j : Fin 2) :
    lift (k := k) v hv (entry i j) = v i j :=
  lift_x v (hv ▸ isUnit_one) i j

end SpecialLinearTwo

open SpecialLinearTwo

/-- The group-like function `T` on `μ₂`. -/
def rootFunction : SquareRootsOfOne k :=
  AddMonoidAlgebra.single 1 1

theorem rootFunction_mul_self : rootFunction k * rootFunction k = 1 := by
  rw [rootFunction, AddMonoidAlgebra.single_mul_single, one_mul]
  rfl

theorem rootFunction_ne_one : rootFunction k ≠ 1 := fun h =>
  one_ne_zero ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 h)

variable {k} in
/-- Every element `u` with `u² = 1` is a point of `μ₂`. -/
theorem exists_apply_rootFunction {R : Type*} [CommRing R] [Algebra k R] {u : R} (hu : u * u = 1) :
    ∃ f : SquareRootsOfOne k →ₐ[k] R, f (rootFunction k) = u := by
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h2 : (1 + 1 : ZMod 2) = 0 := rfl
  let p (a : ZMod 2) : R := if a = 0 then 1 else u
  have hp (a b : ZMod 2) : p (a + b) = p a * p b := by
    obtain rfl | rfl := hz a <;> obtain rfl | rfl := hz b <;> simp [p, hu, h2]
  exact ⟨AddMonoidAlgebra.lift k R (ZMod 2)
      { toFun n := p n.toAdd, map_one' := if_pos rfl, map_mul' a b := hp a.toAdd b.toAdd }, by
    rw [rootFunction, AddMonoidAlgebra.lift_single, one_smul]
    exact show p 1 = u from if_neg one_ne_zero⟩

/-- The value of a function on `SL₂` at the scalar matrix with the entry `T`. -/
def signMatricesAlgHom : SpecialLinearTwo k →ₐ[k] SquareRootsOfOne k :=
  SpecialLinearTwo.lift (fun i j => if i = j then rootFunction k else 0) (by
    simp [rootFunction_mul_self])

theorem signMatricesAlgHom_entry (i j : Fin 2) :
    signMatricesAlgHom k (entry i j) = if i = j then rootFunction k else 0 :=
  SpecialLinearTwo.lift_entry _ _ i j

/-- The restriction of functions on `SL₂` to the subgroup `μ₂` of the scalar matrices, a map of Hopf
algebras. -/
def signMatrices : SpecialLinearTwo k →ₐc[k] SquareRootsOfOne k :=
  BialgHom.ofAlgHom (signMatricesAlgHom k)
    (SpecialLinearTwo.algHom_ext fun i j => by
      rw [AlgHom.comp_apply, signMatricesAlgHom_entry, Bialgebra.counitAlgHom_apply,
        Bialgebra.counitAlgHom_apply]
      change _ = Coalgebra.counit (R := k) (x i j : GLTwo k)
      rw [counit_x]
      split_ifs <;> simp [rootFunction])
    (SpecialLinearTwo.algHom_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        Bialgebra.comulAlgHom_apply, signMatricesAlgHom_entry]
      change Algebra.TensorProduct.map (signMatricesAlgHom k) (signMatricesAlgHom k)
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (detIdeal k))
          (Ideal.Quotient.mkₐ k (detIdeal k)) (Coalgebra.comul (x i j : GLTwo k))) = _
      rw [comul_x, Fin.sum_univ_two, map_add, map_add]
      change signMatricesAlgHom k (entry i 0) ⊗ₜ[k] signMatricesAlgHom k (entry 0 j) +
        signMatricesAlgHom k (entry i 1) ⊗ₜ[k] signMatricesAlgHom k (entry 1 j) = _
      simp only [signMatricesAlgHom_entry]
      fin_cases i <;> fin_cases j <;> simp [rootFunction])

theorem signMatrices_surjective : Function.Surjective (signMatrices k) := fun f => by
  change ∃ a, signMatricesAlgHom k a = f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    exact ⟨a + b, map_add _ a b⟩
  | single n c =>
    have h : ∃ a, signMatricesAlgHom k a = AddMonoidAlgebra.single n 1 := by
      fin_cases n
      · exact ⟨1, map_one _⟩
      · exact ⟨entry 0 0, signMatricesAlgHom_entry k 0 0⟩
    obtain ⟨a, ha⟩ := h
    exact ⟨c • a, by rw [map_smul, ha, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]⟩

/-- A point of `SL₂` as a point of `GL₂`; the product of points is preserved. -/
theorem SpecialLinearTwo.mul_comp_mk {k : Type u} [Field k] {R : Type*} [CommRing R] [Algebra k R]
    (g h : WithConv (SpecialLinearTwo k →ₐ[k] R)) :
    toConv ((g * h).ofConv.comp (Ideal.Quotient.mkₐ k (detIdeal k))) =
      toConv (g.ofConv.comp (Ideal.Quotient.mkₐ k (detIdeal k))) *
        toConv (h.ofConv.comp (Ideal.Quotient.mkₐ k (detIdeal k))) :=
  WithConv.ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib g h
    (Bialgebra.Quotient.mkBialgHom (R := k) (detIdeal k)))

/-- **The centre of `SL₂` is the group `μ₂`** of the scalar matrices of determinant one, over every
field. -/
theorem isCentreInclusion_signMatrices : IsCentreInclusion (signMatrices k) := by
  refine ⟨signMatrices_surjective k, isHopfIdeal_ker (signMatrices k), fun R _ _ g =>
    ⟨fun hg S _ _ φ h => ?_, fun hg => ?_⟩⟩
  · have h01 : g (entry 0 1) = 0 := hg _ (signMatricesAlgHom_entry k 0 1)
    have h10 : g (entry 1 0) = 0 := hg _ (signMatricesAlgHom_entry k 1 0)
    have h00 : g (entry 0 0) = g (entry 1 1) := sub_eq_zero.1 ((map_sub g _ _).symm.trans (hg _ (by
      change signMatricesAlgHom k (entry 0 0 - entry 1 1) = 0
      rw [map_sub, signMatricesAlgHom_entry, signMatricesAlgHom_entry]
      exact sub_self _)))
    have key := comp_mul_comm_of_scalar (g := g.comp (Ideal.Quotient.mkₐ k (detIdeal k))) h01 h10
      h00 φ (toConv (h.ofConv.comp (Ideal.Quotient.mkₐ k (detIdeal k))))
    refine WithConv.ofConv_injective (Ideal.Quotient.algHom_ext k ?_)
    exact congrArg ofConv ((mul_comp_mk (toConv (φ.comp g)) h).trans
      (key.trans (mul_comp_mk h (toConv (φ.comp g))).symm))
  · have hs := scalar_of_mul_comm (g := g.comp (Ideal.Quotient.mkₐ k (detIdeal k))) fun h hh => by
      let h' : SpecialLinearTwo k →ₐ[k] R :=
        Ideal.Quotient.liftₐ (detIdeal k) h.ofConv ((forall_mem_detIdeal_iff _).2 hh)
      refine (mul_comp_mk (toConv g) (toConv h')).symm.trans
        (Eq.trans ?_ (mul_comp_mk (toConv h') (toConv g)))
      exact congrArg (fun f => toConv (f.ofConv.comp (Ideal.Quotient.mkₐ k (detIdeal k))))
        (hg R (AlgHom.id k R) (toConv h'))
    have h01 : g (entry 0 1) = 0 := hs.1
    have h10 : g (entry 1 0) = 0 := hs.2.1
    have h00 : g (entry 0 0) = g (entry 1 1) := hs.2.2
    have hd : g (entry 0 0) * g (entry 1 1) - g (entry 0 1) * g (entry 1 0) = 1 :=
      (forall_mem_detIdeal_iff (g.comp (Ideal.Quotient.mkₐ k (detIdeal k)))).1 fun a ha =>
        (congrArg g (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero g)
    rw [h01, zero_mul, sub_zero, ← h00] at hd
    obtain ⟨f, hf⟩ := exists_apply_rootFunction (k := k) hd
    have hfg : f.comp (signMatricesAlgHom k) = g := SpecialLinearTwo.algHom_ext fun i j => by
      rw [AlgHom.comp_apply, signMatricesAlgHom_entry]
      fin_cases i <;> fin_cases j <;> simp [hf, h00, h01, h10]
    exact fun a ha => (AlgHom.congr_fun hfg a).symm.trans ((congrArg f ha).trans (map_zero f))

/-- In characteristic two the group `μ₂` has only one point in each field. -/
theorem subsingleton_points_squareRootsOfOne [CharP k 2] (K : Type*) [Field K] [Algebra k K] :
    Subsingleton (HopfAlgebra.Points k (SquareRootsOfOne k) K) := by
  have h2 : (2 : K) = 0 := by
    have h := congrArg (algebraMap k K) (CharP.cast_eq_zero k 2)
    rwa [map_natCast, map_zero, Nat.cast_ofNat] at h
  have key (f : SquareRootsOfOne k →ₐ[k] K) : f (rootFunction k) = 1 := by
    have h := (map_mul f _ _).symm.trans ((congrArg f (rootFunction_mul_self k)).trans (map_one f))
    refine sub_eq_zero.1 (mul_self_eq_zero.1 ?_)
    linear_combination h + (1 - f (rootFunction k)) * h2
  refine ⟨fun f g => Units.ext (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext
    (fun n => ?_) (Subsingleton.elim _ _)))⟩
  have hn : n = 0 ∨ n = 1 := by
    revert n
    decide
  obtain rfl | rfl := hn
  · exact (map_one f.1.ofConv).trans (map_one g.1.ofConv).symm
  · exact (key f.1.ofConv).trans (key g.1.ofConv).symm

/-- The centre of `SL₂` is not the trivial subgroup, in characteristic two neither. -/
theorem not_isCentreInclusion_counit_specialLinearTwo :
    ¬ IsCentreInclusion (Bialgebra.counitBialgHom k (SpecialLinearTwo k)) := fun h => by
  have hs := (h.2.2 (SquareRootsOfOne k) (signMatricesAlgHom k)).2
    (((isCentreInclusion_signMatrices k).2.2 _ (signMatricesAlgHom k)).1 fun a ha => ha)
    (entry 0 0 - 1) (by
      change Coalgebra.counit (R := k) (x 0 0 - 1 : GLTwo k) = 0
      rw [map_sub, counit_x, Bialgebra.counit_one]
      simp)
  rw [map_sub, map_one, signMatricesAlgHom_entry] at hs
  exact rootFunction_ne_one k (sub_eq_zero.1 hs)

/-- The centre of `SL₂` is not the whole group. -/
theorem not_isCentreInclusion_id_specialLinearTwo :
    ¬ IsCentreInclusion (BialgHom.id k (SpecialLinearTwo k)) := fun h => by
  let g : SpecialLinearTwo k →ₐ[k] k := SpecialLinearTwo.lift ![![1, 1], ![0, 1]] (by simp)
  have hg := ((isCentreInclusion_signMatrices k).2.2 k g).2 ((h.2.2 k g).1 fun a ha =>
    (congrArg g ha).trans (map_zero g)) (entry 0 1) (signMatricesAlgHom_entry k 0 1)
  exact one_ne_zero ((SpecialLinearTwo.lift_entry _ _ 0 1).symm.trans hg)

end MainEquivalence
