/-
Coordinates at a smooth point of an affine variety.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Smooth.Flat

/-!
# Coordinates at a smooth point

Let `A` be a smooth algebra of finite type over a field `k` and `z : A → k` a point.  Functions
`y i` whose classes are a basis of the cotangent space at `z` are a regular sequence near `z` and
generate the ideal of `z` there: their differentials are independent near `z`, so that `A` is étale,
hence flat, over the polynomials in the `y i`.

## Main definitions

* `Supplements.HilbertKTheory.IsCotangentBasis z y`: the `y i` are coordinates at `z`.

## Main results

* `IsCotangentBasis.exists_mul_mem_span`: they are a regular sequence near `z`.
* `IsCotangentBasis.exists_mul_mem_span_range`: they generate the ideal of `z` near `z`.
* `exists_isCotangentBasis`: some of the generators of an algebra are coordinates.
-/

noncomputable section

namespace Supplements.HilbertKTheory

open scoped KaehlerDifferential TensorProduct
open Algebra

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

theorem sum_variables_smul {n : ℕ} (i : Fin n) {M : Type*} [AddCommMonoid M]
    [Module (MvPolynomial (Fin n) k) M] (x : Fin n → M) :
    ∑ j, (if j ≤ i then MvPolynomial.X j else 0 : MvPolynomial (Fin n) k) • x j =
      (MvPolynomial.X i : MvPolynomial (Fin n) k) • x i +
        ∑ j ∈ Finset.Iio i, (MvPolynomial.X j : MvPolynomial (Fin n) k) • x j := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic i)) fun j _ hj => by
    rw [if_neg fun h => hj (Finset.mem_Iic.2 h), zero_smul], ← Finset.Iio_insert,
    Finset.sum_insert (by simp), if_pos le_rfl]
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_Iio.1 hj).le])

/-- The functions `y i` vanish at the point `z` and their classes are a basis of the cotangent space
there. -/
structure IsCotangentBasis (z : A →ₐ[k] k) {n : ℕ} (y : Fin n → A) : Prop where
  map_eq_zero (i : Fin n) : z (y i) = 0
  exists_sub_mem (f : A) : z f = 0 → ∃ c : Fin n → k, f - ∑ i, c i • y i ∈ RingHom.ker z ^ 2
  eq_zero_of_mem (c : Fin n → k) : ∑ i, c i • y i ∈ RingHom.ker z ^ 2 → c = 0

namespace IsCotangentBasis

variable {z : A →ₐ[k] k} {n : ℕ} {y : Fin n → A} (hy : IsCotangentBasis z y)

include hy

theorem existsUnique_coordinates (f : A) :
    ∃! c : Fin n → k, f - algebraMap k A (z f) - ∑ i, c i • y i ∈ RingHom.ker z ^ 2 := by
  obtain ⟨c, hc⟩ := hy.exists_sub_mem (f - algebraMap k A (z f)) (by simp)
  refine ⟨c, hc, fun c' hc' => ?_⟩
  rw [← sub_eq_zero]
  refine hy.eq_zero_of_mem _ ?_
  have := sub_mem hc hc'
  rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib] at this
  simpa [sub_smul] using this

/-- The coordinates of the differential of a function at the point. -/
def coordinates (f : A) : Fin n → k := (hy.existsUnique_coordinates f).choose

theorem sub_coordinates_mem (f : A) :
    f - algebraMap k A (z f) - ∑ i, hy.coordinates f i • y i ∈ RingHom.ker z ^ 2 :=
  (hy.existsUnique_coordinates f).choose_spec.1

theorem coordinates_eq {f : A} {c : Fin n → k}
    (h : f - algebraMap k A (z f) - ∑ i, c i • y i ∈ RingHom.ker z ^ 2) : hy.coordinates f = c :=
  ((hy.existsUnique_coordinates f).choose_spec.2 c h).symm

theorem coordinates_self (i : Fin n) : hy.coordinates (y i) = Pi.single i 1 :=
  hy.coordinates_eq (by simp [hy.map_eq_zero, Pi.single_apply])

theorem coordinates_add (f g : A) :
    hy.coordinates (f + g) = hy.coordinates f + hy.coordinates g := by
  refine hy.coordinates_eq ?_
  convert add_mem (hy.sub_coordinates_mem f) (hy.sub_coordinates_mem g) using 1
  simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  ring

theorem coordinates_mul (f g : A) (i : Fin n) :
    hy.coordinates (f * g) i = z f * hy.coordinates g i + z g * hy.coordinates f i := by
  refine congrFun (hy.coordinates_eq
    (c := fun i => z f * hy.coordinates g i + z g * hy.coordinates f i) ?_) i
  have hm : (f - algebraMap k A (z f)) * (g - algebraMap k A (z g)) ∈ RingHom.ker z ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul (by simp [RingHom.mem_ker]) (by simp [RingHom.mem_ker])
  convert add_mem hm (add_mem
    (Ideal.mul_mem_left _ (algebraMap k A (z f)) (hy.sub_coordinates_mem g))
    (Ideal.mul_mem_left _ (algebraMap k A (z g)) (hy.sub_coordinates_mem f))) using 1
  simp only [map_mul, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
    ← Algebra.smul_def]
  simp only [Algebra.smul_def (z f), Algebra.smul_def (z g)]
  ring

theorem coordinates_algebraMap (c : k) : hy.coordinates (algebraMap k A c) = 0 :=
  hy.coordinates_eq (by simp)

/-- A linear form on the differentials with the coordinate `j` as its value at the point. -/
theorem exists_functional [Module.Projective A Ω[A⁄k]] (j : Fin n) :
    ∃ φ : Ω[A⁄k] →ₗ[A] A, ∀ f, z (φ (KaehlerDifferential.D k A f)) = hy.coordinates f j := by
  let : Module A k := Module.compHom k (z : A →+* k)
  have hs : ∀ (a : A) (c : k), a • c = z a * c := fun _ _ => rfl
  have : IsScalarTower k A k := ⟨fun a b c => by simp [hs, mul_assoc]⟩
  let D : Derivation k A k :=
    { toFun f := hy.coordinates f j
      map_add' f g := congrFun (hy.coordinates_add f g) j
      map_smul' c f := by
        rw [Algebra.smul_def, coordinates_mul, coordinates_algebraMap]
        simp
      map_one_eq_zero' := by
        show hy.coordinates 1 j = 0
        rw [← map_one (algebraMap k A), coordinates_algebraMap]
        rfl
      leibniz' f g := hy.coordinates_mul f g j }
  let π : A →ₗ[A] k := LinearMap.toSpanSingleton A k 1
  have hπ : Function.Surjective π := fun c => ⟨algebraMap k A c, by simp [π, hs]⟩
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property π D.liftKaehlerDifferential hπ
  refine ⟨φ, fun f => ?_⟩
  have h := LinearMap.congr_fun hφ (KaehlerDifferential.D k A f)
  rw [Derivation.liftKaehlerDifferential_comp_D] at h
  exact (mul_one _).symm.trans h

/-- Near the point the differentials of the functions are linearly independent. -/
theorem exists_smul_eq_zero [Module.Projective A Ω[A⁄k]] : ∃ d : A, z d = 1 ∧ ∀ a : Fin n → A,
    ∑ i, a i • KaehlerDifferential.D k A (y i) = 0 → ∀ i, d * a i = 0 := by
  choose φ hφ using fun j => hy.exists_functional j
  let N : Matrix (Fin n) (Fin n) A := Matrix.of fun j i => φ j (KaehlerDifferential.D k A (y i))
  refine ⟨N.det, ?_, fun a ha i => ?_⟩
  · have : (z : A →+* k).mapMatrix N = 1 := Matrix.ext fun j i => by
      show z (φ j (KaehlerDifferential.D k A (y i))) = _
      rw [hφ, coordinates_self, Matrix.one_apply, Pi.single_apply]
    show (z : A →+* k) N.det = 1
    rw [RingHom.map_det, this, Matrix.det_one]
  · have h : N.mulVec a = 0 := funext fun j => by
      have := congrArg (φ j) ha
      simpa [Matrix.mulVec, dotProduct, N, mul_comm] using this
    have := congrArg (N.adjugate.mulVec ·) h
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact congrFun this i

theorem exists_sub_one_mem_and_smul_kaehlerDifferential [FiniteType k A]
    [Algebra (MvPolynomial (Fin n) k) A] [IsScalarTower k (MvPolynomial (Fin n) k) A]
    (h : ∀ i, algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i) = y i) :
    ∃ s : A, z s = 1 ∧ ∀ ω : Ω[A⁄MvPolynomial (Fin n) k], s • ω = 0 := by
  have : FiniteType (MvPolynomial (Fin n) k) A := .of_restrictScalars_finiteType k _ A
  have hle : (⊤ : Submodule A Ω[A⁄MvPolynomial (Fin n) k]) ≤
      RingHom.ker z • (⊤ : Submodule A Ω[A⁄MvPolynomial (Fin n) k]) := by
    refine (KaehlerDifferential.span_range_derivation _ _).ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨f, rfl⟩
    have hD : ∀ p : MvPolynomial (Fin n) k,
        KaehlerDifferential.D (MvPolynomial (Fin n) k) A (algebraMap _ A p) = 0 :=
      fun p => Derivation.map_algebraMap _ p
    have e : f = algebraMap _ A (MvPolynomial.C (z f) +
        ∑ i, MvPolynomial.C (hy.coordinates f i) * MvPolynomial.X i) +
        (f - algebraMap k A (z f) - ∑ i, hy.coordinates f i • y i) := by
      have hC : ∀ c, algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.C c) = algebraMap k A c :=
        fun c => (IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) A c).symm
      simp only [map_add, map_sum, map_mul, h, hC, Algebra.smul_def]
      ring
    have hm : ∀ r ∈ RingHom.ker z ^ 2, KaehlerDifferential.D (MvPolynomial (Fin n) k) A r ∈
        RingHom.ker z • (⊤ : Submodule A Ω[A⁄MvPolynomial (Fin n) k]) := fun r hr => by
      rw [sq] at hr
      refine Submodule.mul_induction_on hr (fun u hu v hv => ?_) fun u v hu hv => ?_
      · rw [Derivation.leibniz]
        exact add_mem (Submodule.smul_mem_smul hu trivial) (Submodule.smul_mem_smul hv trivial)
      · rw [map_add]
        exact add_mem hu hv
    rw [e, map_add, hD, zero_add]
    exact hm _ (hy.sub_coordinates_mem f)
  obtain ⟨s, hs, hs'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (RingHom.ker z) ⊤ (Module.Finite.fg_top) hle
  refine ⟨s, ?_, fun ω => hs' ω trivial⟩
  rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hs

theorem exists_smul_h1Cotangent [FormallySmooth k A]
    [Algebra (MvPolynomial (Fin n) k) A] [IsScalarTower k (MvPolynomial (Fin n) k) A]
    (h : ∀ i, algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i) = y i) :
    ∃ s : A, z s = 1 ∧ ∀ ω : H1Cotangent (MvPolynomial (Fin n) k) A, s • ω = 0 := by
  obtain ⟨d, hd, hd'⟩ := hy.exists_smul_eq_zero
  refine ⟨d, hd, fun ω => ?_⟩
  have hinj : Function.Injective (H1Cotangent.δ k (MvPolynomial (Fin n) k) A) := by
    rw [← LinearMap.ker_eq_bot,
      (H1Cotangent.exact_map_δ k (MvPolynomial (Fin n) k) A).linearMap_ker_eq, eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  refine hinj ?_
  rw [map_smul, map_zero]
  have hx := (H1Cotangent.exact_δ_mapBaseChange k (MvPolynomial (Fin n) k) A).apply_apply_eq_zero ω
  generalize H1Cotangent.δ k (MvPolynomial (Fin n) k) A ω = x at hx
  let b := (KaehlerDifferential.mvPolynomialBasis k (Fin n)).baseChange A
  have hb : x = ∑ i, b.repr x i • (1 ⊗ₜ[MvPolynomial (Fin n) k]
      KaehlerDifferential.D k (MvPolynomial (Fin n) k) (MvPolynomial.X i)) := by
    conv_lhs => rw [← b.sum_repr x]
    simp [b]
  rw [hb, map_sum] at hx
  have := hd' (fun i => b.repr x i) (by simpa [h] using hx)
  rw [hb, Finset.smul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_smul, this i, zero_smul]

/-- Near the point the algebra is flat over the polynomials in the functions `y i`. -/
theorem exists_flat [FormallySmooth k A] [FiniteType k A]
    [Algebra (MvPolynomial (Fin n) k) A] [IsScalarTower k (MvPolynomial (Fin n) k) A]
    (h : ∀ i, algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i) = y i) :
    ∃ g : A, z g = 1 ∧ Module.Flat (MvPolynomial (Fin n) k) (Localization.Away g) := by
  obtain ⟨s, hs, hs'⟩ := hy.exists_sub_one_mem_and_smul_kaehlerDifferential h
  obtain ⟨d, hd, hd'⟩ := hy.exists_smul_h1Cotangent h
  have : FiniteType (MvPolynomial (Fin n) k) A := .of_restrictScalars_finiteType k _ A
  have : FinitePresentation (MvPolynomial (Fin n) k) A := FinitePresentation.of_finiteType.1 this
  refine ⟨s * d, by rw [map_mul, hs, hd, mul_one], ?_⟩
  have : Etale (MvPolynomial (Fin n) k) (Localization.Away (s * d)) := by
    rw [← basicOpen_subset_etaleLocus_iff_etale, etaleLocus_eq_compl_support]
    intro p hp
    have hp' : s * d ∉ p.asIdeal := hp
    refine ⟨Module.notMem_support_iff'.2 fun ω => ⟨s, fun h => hp' (p.asIdeal.mul_mem_right _ h),
      hs' ω⟩, Module.notMem_support_iff'.2 fun ω => ⟨d, fun h => hp' (p.asIdeal.mul_mem_left _ h),
      hd' ω⟩⟩
  infer_instance

/-- **Regular sequence**: if a multiple of `y i` is in the ideal of the functions `y j` before it,
then so is the other factor, near the point. -/
theorem exists_mul_mem_span [FormallySmooth k A] [FiniteType k A] (i : Fin n) (f : A)
    (hf : y i * f ∈ Ideal.span (y '' {j | j < i})) :
    ∃ s : A, z s = 1 ∧ s * f ∈ Ideal.span (y '' {j | j < i}) := by
  let : Algebra (MvPolynomial (Fin n) k) A := (MvPolynomial.aeval y).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) A :=
    .of_algebraMap_eq fun c => (MvPolynomial.algHom_C (MvPolynomial.aeval y) c).symm
  have hX : ∀ i, algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X i) = y i :=
    fun i => MvPolynomial.aeval_X y i
  obtain ⟨g, hg, hg'⟩ := hy.exists_flat hX
  have hI : ({j | j < i} : Set (Fin n)) = Finset.Iio i := by simp [Set.ext_iff]
  suffices algebraMap A (Localization.Away g) f ∈
      (Ideal.span (y '' {j | j < i})).map (algebraMap A (Localization.Away g)) by
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers g) _ _ _).1 this
    exact ⟨g ^ N, by rw [map_pow, hg, one_pow], hN⟩
  rw [hI] at hf
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' A).1 hf
  have hXs : ∀ (j : Fin n) (a : A), (MvPolynomial.X j : MvPolynomial (Fin n) k) •
      algebraMap A (Localization.Away g) a = algebraMap A _ (y j * a) := fun j a => by
    rw [← algebraMap_smul A, hX, Algebra.smul_def, map_mul]
  obtain ⟨N, a, e, hx, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (R := MvPolynomial (Fin n) k) (f := fun j => if j ≤ i then MvPolynomial.X j else 0)
    (x := fun j => algebraMap A (Localization.Away g) (if j < i then - c j else f)) (by
      rw [sum_variables_smul]
      simp only [hXs, lt_irrefl, if_false, ← map_sum, ← map_add]
      rw [← hc, ← Finset.sum_add_distrib, Finset.sum_eq_zero, map_zero]
      intro j hj
      rw [if_pos (Finset.mem_Iio.1 hj), smul_eq_mul]
      ring)
  have hfi := hx i
  simp only [lt_irrefl, if_false] at hfi
  rw [hfi]
  refine Ideal.sum_mem _ fun l _ => ?_
  have hal : a i l ∈ Ideal.span (MvPolynomial.X '' {j | j < i}) := by
    have h := ha l
    simp only [← smul_eq_mul] at h
    rw [sum_variables_smul] at h
    have hmem : MvPolynomial.X i * a i l ∈ Ideal.span (MvPolynomial.X '' {j | j < i}) := by
      rw [← smul_eq_mul, eq_neg_of_add_eq_zero_left h]
      exact neg_mem (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _
        (Ideal.subset_span ⟨j, Finset.mem_Iio.1 hj, rfl⟩))
    rw [MvPolynomial.mem_ideal_span_X_image] at hmem ⊢
    intro m hm
    obtain ⟨j, hj, hj'⟩ := hmem (Finsupp.single i 1 + m) (by
      rwa [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul, ← MvPolynomial.mem_support_iff])
    refine ⟨j, hj, ?_⟩
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_lt hj), zero_add] at hj'
  rw [Algebra.smul_def]
  refine Ideal.mul_mem_right _ _ ?_
  have := Ideal.mem_map_of_mem (algebraMap (MvPolynomial (Fin n) k) (Localization.Away g)) hal
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin n) k) A (Localization.Away g), ← Ideal.map_map,
    Ideal.map_span, ← Set.image_comp] at this
  have hXc : (algebraMap (MvPolynomial (Fin n) k) A) ∘ MvPolynomial.X = y := funext hX
  rwa [hXc, ← IsScalarTower.algebraMap_eq (MvPolynomial (Fin n) k) A (Localization.Away g)] at this

/-- Near the point the functions generate its ideal. -/
theorem exists_mul_mem_span_range [FiniteType k A] :
    ∃ s : A, z s = 1 ∧ ∀ f, z f = 0 → s * f ∈ Ideal.span (Set.range y) := by
  have : IsNoetherianRing A := FiniteType.isNoetherianRing k A
  obtain ⟨s, hs, hs'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := RingHom.ker z) (N := Ideal.span (Set.range y)) (N' := RingHom.ker z) (P := RingHom.ker z)
    (IsNoetherian.noetherian _) le_rfl fun f hf => by
      obtain ⟨c, hc⟩ := hy.exists_sub_mem f hf
      rw [smul_eq_mul, ← sq, ← sub_add_cancel f (∑ i, c i • y i)]
      exact add_mem (Submodule.mem_sup_right hc) (Submodule.mem_sup_left <| sum_mem fun i _ =>
        Submodule.smul_of_tower_mem _ (c i) (Ideal.subset_span ⟨i, rfl⟩))
  refine ⟨s, ?_, fun f hf => hs' (Submodule.smul_mem_pointwise_smul f s _ hf)⟩
  rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hs

end IsCotangentBasis

/-- Generators of the algebra that vanish at a point generate the cotangent space there. -/
theorem sub_mem_span_sup {z : A →ₐ[k] k} {ι : Type*} {c : ι → A}
    (hc : Algebra.adjoin k (Set.range c) = ⊤) (hz : ∀ i, z (c i) = 0) (f : A) :
    f - algebraMap k A (z f) ∈ Submodule.span k (Set.range c) ⊔
      (RingHom.ker z ^ 2).restrictScalars k := by
  have hf : f ∈ Algebra.adjoin k (Set.range c) := hc ▸ Algebra.mem_top
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    rw [hz, map_zero, sub_zero]
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  | algebraMap a => simp
  | add f g _ _ hf hg =>
    convert add_mem hf hg using 1
    rw [map_add, map_add]
    ring
  | mul f g _ _ hf hg =>
    have hm : (f - algebraMap k A (z f)) * (g - algebraMap k A (z g)) ∈ RingHom.ker z ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul (by simp [RingHom.mem_ker]) (by simp [RingHom.mem_ker])
    have hm' : _ ∈ Submodule.span k (Set.range c) ⊔ (RingHom.ker z ^ 2).restrictScalars k :=
      Submodule.mem_sup_right hm
    convert add_mem (add_mem (Submodule.smul_mem _ (z f) hg) (Submodule.smul_mem _ (z g) hf)) hm'
      using 1
    rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
    ring

/-- Some of the generators are coordinates at the point. -/
theorem exists_isCotangentBasis {z : A →ₐ[k] k} {ι : Type*} [Finite ι] {c : ι → A}
    (hc : Algebra.adjoin k (Set.range c) = ⊤) (hz : ∀ i, z (c i) = 0) :
    ∃ (n : ℕ) (a : Fin n → ι), IsCotangentBasis z (c ∘ a) := by
  let π : A →ₗ[k] A ⧸ RingHom.ker z ^ 2 := (Ideal.Quotient.mkₐ k _).toLinearMap
  have hπ : ∀ f, π f = 0 ↔ f ∈ RingHom.ker z ^ 2 := fun f => Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' k (π ∘ c)
  have := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, a ∘ e.symm, fun i => hz _, fun f hf => ?_, fun v hv => ?_⟩
  · have h1 : π f ∈ Submodule.span k (Set.range (π ∘ c)) := by
      have h := sub_mem_span_sup hc hz f
      rw [hf, map_zero, sub_zero] at h
      obtain ⟨g, hg, r, hr, rfl⟩ := Submodule.mem_sup.1 h
      rw [map_add, (hπ r).2 hr, add_zero, Set.range_comp, Submodule.span_image]
      exact ⟨g, hg, rfl⟩
    rw [← hspan] at h1
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 h1
    refine ⟨v ∘ e.symm, (hπ _).1 ?_⟩
    rw [map_sub, ← hv, map_sum, sub_eq_zero]
    refine (Fintype.sum_equiv e _ _ fun i => ?_)
    simp
  · have h1 := (hπ _).2 hv
    rw [map_sum] at h1
    have h2 := Fintype.linearIndependent_iff.1 (hind.comp _ e.symm.injective) v
      (by simpa using h1)
    exact funext h2

end Supplements.HilbertKTheory

end
