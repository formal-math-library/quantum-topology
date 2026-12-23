/-
Constant field extensions over a perfect field of constants.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Extension
import Canon.Published3.FunctionField.ConstantExtension
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Constant field extensions over a perfect field of constants

Let `F / k` be a function field whose field of constants `k` is perfect.  The composite `F' = F k'`
with an extension `k'` of `k`, if it is a function field over `k'`, is as large as possible:
functions that are linearly independent over `k` remain so over `k'`.  For finite extensions `k'`
the reason is that a primitive element keeps its minimal polynomial over `F`.  For the others `k' ⊗
F` has no zero divisors, and a nonzero kernel of its map to `F'` would contain a polynomial in one
function.

## Main results

* `Published3.FunctionField.linearDisjoint_of_isAlgebraic`: algebraic extensions of `k` are linearly
  disjoint from `F`.
* `Published3.FunctionField.isDomain_tensorProduct`: `k' ⊗ F` is a domain.
* `Published3.FunctionField.IsConstantExtension.linearIndependent`,
  `Published3.FunctionField.IsConstantExtension.linearDisjoint`: functions that are linearly
  independent over the old constants are so over the new ones.
* `Published3.FunctionField.isConstantExtension_iff_adjoin`: for algebraic extensions `k'` of `k`,
  the constant field extensions are the fields that `F` and `k'` generate.
* `Published3.FunctionField.isConstantExtension_iff_linearIndependent`: in general they are the
  fields that `F` and `k'` generate and in which linearly independent functions remain so.
-/

open IntermediateField Module Polynomial
open scoped TensorProduct

namespace Published3.FunctionField

/-! ### Linear disjointness from algebraic extensions -/

section IntermediateField

variable {k E : Type*} [Field k] [Field E] [Algebra k E] (A : IntermediateField k E)
  [IsIntegrallyClosedIn k A]

/-- The minimal polynomial over `k` of an algebraic element remains the minimal polynomial over an
extension in which `k` is algebraically closed. -/
theorem minpoly_eq_map {x : E} (hx : IsIntegral k x) :
    minpoly A x = (minpoly k x).map (algebraMap k A) := by
  have hA : IsIntegral A x := hx.tower_top
  have hd := minpoly.dvd_map_of_isScalarTower k A x
  have hc (i : ℕ) : (minpoly A x).coeff i ∈ Set.range (algebraMap k A) :=
    IsIntegrallyClosedIn.isIntegral_iff.1
      (isIntegral_coeff_of_dvd _ (minpoly A x) (minpoly.monic hx) (minpoly.monic hA) hd i)
  obtain ⟨q, hq⟩ : ∃ q : k[X], q.map (algebraMap k A) = minpoly A x :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 hc)
  have h0 : aeval x q = 0 := by rw [← minpoly.aeval A x, ← hq, aeval_map_algebraMap]
  refine eq_of_monic_of_associated (minpoly.monic hA) ((minpoly.monic hx).map _)
    (associated_of_dvd_dvd hd ?_)
  rw [← hq]
  exact Polynomial.map_dvd _ (minpoly.dvd k x h0)

/-- A finite separable extension of `k` is linearly disjoint from every field in which `k` is
algebraically closed. -/
theorem linearDisjoint_of_finite (L : Type*) [Field L] [Algebra k L] [Algebra L E]
    [IsScalarTower k L E] [FiniteDimensional k L] [Algebra.IsSeparable k L] :
    A.LinearDisjoint L := by
  let b := Field.powerBasisOfFiniteOfSeparable k L
  have hd : (minpoly A (algebraMap L E b.gen)).natDegree = b.dim := by
    rw [minpoly_eq_map A ((Algebra.IsIntegral.isIntegral b.gen).algebraMap), natDegree_map,
      minpoly.algebraMap_eq (algebraMap L E).injective, b.natDegree_minpoly]
  have he : algebraMap L E ∘ b.basis =
      (fun i : Fin _ => algebraMap L E b.gen ^ (i : ℕ)) ∘ Fin.cast hd.symm := by
    ext i
    simp
  refine .of_basis_right' b.basis ?_
  rw [he]
  exact (linearIndependent_pow (K := A) (algebraMap L E b.gen)).comp _ (Fin.cast_injective _)

/-- An algebraic extension of a perfect field `k` is linearly disjoint from every field in which
`k` is algebraically closed. -/
theorem linearDisjoint_of_isAlgebraic [PerfectField k] (L : Type*) [Field L] [Algebra k L]
    [Algebra L E] [IsScalarTower k L E] [Algebra.IsAlgebraic k L] : A.LinearDisjoint L := by
  let b := Basis.ofVectorSpace k L
  refine .of_basis_right' b (linearIndependent_iff_finset_linearIndependent.2 fun s => ?_)
  have : FiniteDimensional k (adjoin k (b '' s)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let c (i : s) : adjoin k (b '' s) := ⟨b i, subset_adjoin _ _ ⟨i, i.2, rfl⟩⟩
  have hc : LinearIndependent k c :=
    .of_comp (adjoin k (b '' s)).val.toLinearMap (b.linearIndependent.comp _ Subtype.val_injective)
  have h := (linearDisjoint_of_finite A (adjoin k (b '' s))).linearIndependent_right' hc
  have e : algebraMap (adjoin k (b '' s)) E ∘ c = fun i : s => (algebraMap L E ∘ b) i := rfl
  rwa [e] at h

end IntermediateField

/-! ### The tensor product of two extensions -/

/-- If `k` is algebraically closed in `F`, it is so in the image of `F` in a larger field. -/
theorem isIntegrallyClosedIn_fieldRange (k F E : Type*) [Field k] [Field F] [Field E] [Algebra k F]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] [IsIntegrallyClosedIn k F] :
    IsIntegrallyClosedIn k (IsScalarTower.toAlgHom k F E).fieldRange :=
  isIntegrallyClosedIn_iff.2 ⟨(algebraMap k _).injective, fun {x} hx => by
    obtain ⟨_, f, rfl⟩ := x
    have hf : IsIntegral k (algebraMap F E f) := hx.map
      (IsScalarTower.toAlgHom k F E).fieldRange.val
    obtain ⟨a, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.1
      ((isIntegral_algebraMap_iff (algebraMap F E).injective).1 hf)
    exact ⟨a, Subtype.ext (IsScalarTower.algebraMap_apply k F E a)⟩⟩

/-- A tensor product with a subalgebra is a domain if the one with the algebra is. -/
theorem isDomain_of_injective {k A B C : Type*} [Field k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] (f : A →ₐ[k] B) (hf : Function.Injective f)
    [IsDomain (B ⊗[k] C)] : IsDomain (A ⊗[k] C) :=
  Function.Injective.isDomain (Algebra.TensorProduct.map f (AlgHom.id k C)).toRingHom
    (Module.Flat.rTensor_preserves_injective_linearMap (M := C) f.toLinearMap hf)

/-- If the perfect field `k` is algebraically closed in `F`, then the tensor product of `F` with an
algebraic extension of `k` has no zero divisors. -/
theorem isDomain_of_isAlgebraic (k F K : Type*) [Field k] [Field F] [Field K] [Algebra k F]
    [Algebra k K] [PerfectField k] [IsIntegrallyClosedIn k F] [Algebra.IsAlgebraic k K] :
    IsDomain (F ⊗[k] K) := by
  let i : K →ₐ[k] AlgebraicClosure F := IsAlgClosed.lift
  let : Algebra K (AlgebraicClosure F) := i.toRingHom.toAlgebra
  have : IsScalarTower k K (AlgebraicClosure F) := .of_algebraMap_eq fun x => (i.commutes x).symm
  have := isIntegrallyClosedIn_fieldRange k F (AlgebraicClosure F)
  have h : IsDomain ((IsScalarTower.toAlgHom k F (AlgebraicClosure F)).range ⊗[k] K) :=
    (linearDisjoint_of_isAlgebraic
      (IsScalarTower.toAlgHom k F (AlgebraicClosure F)).fieldRange K).isDomain
  exact (Algebra.TensorProduct.congr (AlgEquiv.ofInjectiveField
    (IsScalarTower.toAlgHom k F (AlgebraicClosure F))) AlgEquiv.refl).toMulEquiv.isDomain

/-- The same for an extension `Ω` of an algebraic closure `K` of `k`. -/
theorem isDomain_of_isAlgClosed (k F K Ω : Type*) [Field k] [Field F] [Field K] [Field Ω]
    [Algebra k F] [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [PerfectField k]
    [IsIntegrallyClosedIn k F] [Algebra.IsAlgebraic k K] [IsAlgClosed K] : IsDomain (Ω ⊗[k] F) := by
  have h1 := isDomain_of_isAlgebraic k F K
  have h2 : IsDomain (K ⊗[k] F) := (Algebra.TensorProduct.comm k K F).toMulEquiv.isDomain
  have h3 := CurveField.Descent.isDomain_tensorProduct K Ω (FractionRing (K ⊗[k] F))
  have h4 : IsDomain ((K ⊗[k] F) ⊗[K] Ω) :=
    isDomain_of_injective (IsScalarTower.toAlgHom K _ (FractionRing (K ⊗[k] F)))
      (IsFractionRing.injective _ _)
  exact ((Algebra.TensorProduct.cancelBaseChange k K K Ω F).symm.trans
    (Algebra.TensorProduct.comm K Ω (K ⊗[k] F))).toMulEquiv.isDomain

/-- If the perfect field `k` is algebraically closed in `F`, then the tensor product of `F` with any
extension of `k` has no zero divisors. -/
theorem isDomain_tensorProduct (k F k' : Type*) [Field k] [Field F] [Field k'] [Algebra k F]
    [Algebra k k'] [PerfectField k] [IsIntegrallyClosedIn k F] : IsDomain (k' ⊗[k] F) := by
  have : IsAlgClosed (algebraicClosure k (AlgebraicClosure k')) :=
    (algebraicClosure.isAlgClosure k (AlgebraicClosure k')).1
  have := isDomain_of_isAlgClosed k F (algebraicClosure k (AlgebraicClosure k'))
    (AlgebraicClosure k')
  exact isDomain_of_injective (IsScalarTower.toAlgHom k k' (AlgebraicClosure k'))
    (algebraMap k' _).injective

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F'] [Algebra k k'] [Algebra k F]
  [Algebra k' F']

/-- A homomorphism from `k' ⊗ F` to a field is injective if it sends an element `t`, over which `F`
is algebraic, to a transcendental element. -/
theorem injective_of_transcendental [IsDomain (k' ⊗[k] F)] (φ : k' ⊗[k] F →ₐ[k'] F') {t : F}
    [Algebra.IsAlgebraic k⟮t⟯ F] (ht : Transcendental k' (φ (1 ⊗ₜ t))) : Function.Injective φ := by
  let g : F →ₐ[k] k' ⊗[k] F := Algebra.TensorProduct.includeRight
  have hg : Function.Injective g := g.toRingHom.injective
  let R := Algebra.adjoin k' {g t}
  have hR : ∀ x ∈ Algebra.adjoin k {t}, g x ∈ R := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (by rw [Set.mem_singleton_iff.1 hx]; rfl)
    | algebraMap c =>
      rw [g.commutes, IsScalarTower.algebraMap_apply k k' (k' ⊗[k] F)]
      exact R.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let f : Algebra.adjoin k {t} →+* R :=
    (g.toRingHom.comp (Algebra.adjoin k {t}).val.toRingHom).codRestrict R fun x => hR x x.2
  have hf : Function.Injective f := fun x y hxy => Subtype.ext (hg (congrArg Subtype.val hxy))
  have halg (a : k' ⊗[k] F) : IsAlgebraic R a := by
    induction a with
    | zero => exact isAlgebraic_zero
    | tmul c x =>
      have h1 : IsAlgebraic (Algebra.adjoin k {t}) x := by
        open scoped IntermediateField.algebraAdjoinAdjoin in
        exact (IsFractionRing.isAlgebraic_iff _ k⟮t⟯ F).2 (Algebra.IsAlgebraic.isAlgebraic x)
      have h2 : IsAlgebraic R (g x) := h1.ringHom_of_comp_eq f g hf rfl
      have h3 : c ⊗ₜ[k] x = algebraMap k' _ c * g x := by simp [g]
      rw [h3]
      exact (isAlgebraic_algebraMap (⟨_, R.algebraMap_mem c⟩ : R)).mul h2
    | add a b ha hb => exact ha.add hb
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra h0
  refine Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker φ) h0 ha (halg a) ?_
  rw [eq_bot_iff]
  rintro ⟨r, hr⟩ hr0
  obtain ⟨q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval k' (g t)).le hr
  have h1 : aeval (φ (g t)) q = 0 := (aeval_algHom_apply φ (g t) q).trans hr0
  have h2 : q = 0 := transcendental_iff.1 ht q h1
  exact Subtype.ext (by simp [h2])

/-! ### Constant field extensions -/

variable [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- If `F` is algebraic over `k(t)` and `F'` is a function field over `k'` that is generated by `F`,
then `t` is transcendental over `k'`. -/
theorem transcendental_of_adjoin_range [h' : IsFunctionField k' F']
    (h : adjoin k' (Set.range (algebraMap F F')) = ⊤) {t : F} [Algebra.IsAlgebraic k⟮t⟯ F] :
    Transcendental k' (algebraMap F F' t) := by
  intro ht
  let L := algebraicClosure k' F'
  have hL : k⟮t⟯ ≤ (L.restrictScalars k).comap (IsScalarTower.toAlgHom k F F') :=
    adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 ht)
  let f : k⟮t⟯ →+* L := ((algebraMap F F').comp k⟮t⟯.val.toRingHom).codRestrict L fun x => hL x.2
  have key (x : F) : algebraMap F F' x ∈ L := by
    have h1 : IsAlgebraic L (algebraMap F F' x) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := k⟮t⟯) x).ringHom_of_comp_eq f (algebraMap F F')
        f.injective rfl
    exact mem_algebraicClosure_iff.2 (h1.restrictScalars k')
  have hT : (⊤ : IntermediateField k' F') ≤ L := h ▸ adjoin_le_iff.2 (Set.range_subset_iff.2 key)
  obtain ⟨s, hs, -⟩ := h'.exists_transcendental
  exact hs (mem_algebraicClosure_iff.1 (hT mem_top))

/-- If `F` is finite over `k(t)` and generates `F'` over `k'`, and `t` is transcendental over `k'`,
then `F'` is a function field over `k'`. -/
theorem isFunctionField_of_transcendental (h : adjoin k' (Set.range (algebraMap F F')) = ⊤) {t : F}
    [FiniteDimensional k⟮t⟯ F] (ht : Transcendental k' (algebraMap F F' t)) :
    IsFunctionField k' F' := by
  refine ⟨_, ht, ?_⟩
  let M := k'⟮algebraMap F F' t⟯
  have hM : k⟮t⟯ ≤ (M.restrictScalars k).comap (IsScalarTower.toAlgHom k F F') :=
    adjoin_simple_le_iff.2 (mem_adjoin_simple_self k' _)
  let f : k⟮t⟯ →+* M := ((algebraMap F F').comp k⟮t⟯.val.toRingHom).codRestrict M fun x => hM x.2
  have hf (x : F) : IsIntegral M (algebraMap F F' x) :=
    ((Algebra.IsAlgebraic.isAlgebraic (R := k⟮t⟯) x).ringHom_of_comp_eq f (algebraMap F F')
      f.injective rfl).isIntegral
  let b := Module.finBasis k⟮t⟯ F
  let N := adjoin M (Set.range (algebraMap F F' ∘ b))
  have : FiniteDimensional M N := finiteDimensional_adjoin fun x hx => by
    obtain ⟨i, rfl⟩ := hx
    exact hf (b i)
  have hN (x : F) : algebraMap F F' x ∈ N := by
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (N.algebraMap_mem (f (b.repr x i))) (subset_adjoin _ _ ⟨i, rfl⟩)
  have hT : (⊤ : IntermediateField k' F') ≤ N.restrictScalars k' :=
    h ▸ adjoin_le_iff.2 (Set.range_subset_iff.2 hN)
  have hT' : N = ⊤ := top_le_iff.1 fun x _ => hT mem_top
  rw [hT'] at this
  exact topEquiv.toLinearEquiv.finiteDimensional

/-- Functions that are linearly independent over a perfect field of constants remain so over the new
constants of a constant field extension. -/
theorem IsConstantExtension.linearIndependent [PerfectField k] (h : IsConstantExtension k k' F F')
    {ι : Type*} {u : ι → F} (hu : LinearIndependent k u) :
    LinearIndependent k' fun i => algebraMap F F' (u i) := by
  have := h.isIntegrallyClosedIn
  have := h.isFunctionField'
  have := isDomain_tensorProduct k F k'
  obtain ⟨t, -, ht⟩ := h.isFunctionField.exists_transcendental
  let φ : k' ⊗[k] F →ₐ[k'] F' := Algebra.TensorProduct.lift (Algebra.ofId k' F')
    (IsScalarTower.toAlgHom k F F') fun _ _ => .all _ _
  have hφ (x : F) : φ (1 ⊗ₜ x) = algebraMap F F' x := by simp [φ]
  have h1 : Function.Injective φ := injective_of_transcendental φ (t := t) (by
    rw [hφ]
    exact transcendental_of_adjoin_range (k := k) h.adjoin_range)
  have h2 := (Module.Flat.linearIndependent_one_tmul (S := k') hu).map' φ.toLinearMap
    (LinearMap.ker_eq_bot.2 h1)
  exact (funext fun i => hφ (u i) : φ.toLinearMap ∘ (fun i => 1 ⊗ₜ[k] u i) = _) ▸ h2

/-- Over a perfect field of constants `k`, the new constants and the old functions are linearly
disjoint. -/
theorem IsConstantExtension.linearDisjoint [PerfectField k] (h : IsConstantExtension k k' F F') :
    (IsScalarTower.toAlgHom k F F').fieldRange.LinearDisjoint k' :=
  .of_basis_left ((Basis.ofVectorSpace k F).map
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k F F')).toLinearEquiv)
    (h.linearIndependent (Basis.ofVectorSpace k F).linearIndependent)

/-- **The case of the source**: the constant field extensions of `F` by an algebraic extension `k'`
of its field of constants are the fields that `F` and `k'` generate. -/
theorem isConstantExtension_iff_adjoin [hF : IsFunctionField k F] [IsIntegrallyClosedIn k F]
    [Algebra.IsAlgebraic k k'] :
    IsConstantExtension k k' F F' ↔ adjoin k' (Set.range (algebraMap F F')) = ⊤ := by
  refine ⟨fun h => h.adjoin_range, fun h => ⟨hF, inferInstance, ?_, h⟩⟩
  obtain ⟨t, ht, _⟩ := hF.exists_transcendental
  exact isFunctionField_of_transcendental (k := k) h fun h' =>
    ht ((isAlgebraic_algebraMap_iff (algebraMap F F').injective).1 (h'.restrictScalars k))

/-- Over a perfect field of constants, the constant field extensions are the fields that `F` and
`k'` generate and in which functions that are linearly independent over `k` are so over `k'`. -/
theorem isConstantExtension_iff_linearIndependent [PerfectField k] [hF : IsFunctionField k F]
    [IsIntegrallyClosedIn k F] :
    IsConstantExtension k k' F F' ↔ (∀ {n : ℕ} (u : Fin n → F), LinearIndependent k u →
      LinearIndependent k' fun i => algebraMap F F' (u i)) ∧
        adjoin k' (Set.range (algebraMap F F')) = ⊤ := by
  refine ⟨fun h => ⟨fun u hu => h.linearIndependent hu, h.adjoin_range⟩,
    fun h => ⟨hF, inferInstance, ?_, h.2⟩⟩
  obtain ⟨t, ht, _⟩ := hF.exists_transcendental
  refine isFunctionField_of_transcendental (k := k) (t := t) h.2
    (transcendental_iff.2 fun p hp => ?_)
  have h1 := h.1 (fun i : Fin (p.natDegree + 1) => t ^ (i : ℕ))
    ((CurveField.Descent.linearIndependent_pow_of_transcendental ht).comp _ Fin.val_injective)
  have h2 := Fintype.linearIndependent_iff.1 h1 (fun i => p.coeff i) (by
    rw [Fin.sum_univ_eq_sum_range fun i => p.coeff i • algebraMap F F' (t ^ i), ← hp,
      aeval_eq_sum_range]
    simp)
  refine Polynomial.ext fun n => ?_
  rcases lt_or_ge p.natDegree n with hn | hn
  · rw [coeff_eq_zero_of_natDegree_lt hn, coeff_zero]
  · exact h2 ⟨n, Nat.lt_succ_of_le hn⟩

end Published3.FunctionField
