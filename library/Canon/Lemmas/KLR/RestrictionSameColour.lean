import Canon.Lemmas.KLR.NilHeckeTwoStrands
import Canon.Lemmas.KLR.PolynomialRank
import Canon.Lemmas.KTheory.GradedSum
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Restriction of `R(2i)` to `R(i) ⊗ R(i)`

For a vertex `i` with `i · i > 0` and a field `k`, the algebra `R(i) ⊗ R(i)` is the polynomial
ring in the two dots, and `R(2i)` is free of rank two over it, with the basis `1`, `τ`. A
finitely generated graded projective module `X` over `R(2i)` therefore has a homogeneous basis
`b` over the polynomials in the two dots, and its restriction is the direct sum of the outer
tensor products `R(i){deg bₐ} ⊠ R(i)` of free modules of rank one
(`KLRAlgebra.exists_restriction_decomposition_pair`).

Conversely, if the restriction of `X` is the direct sum of outer tensor products `M a ⊠ N a`
of finitely generated graded projective modules over `R(i)`, then homogeneous bases of the
`M a` and the `N a` over `R(i)` give a homogeneous basis of `X` over `R(i) ⊗ R(i)`
(`KLRAlgebra.isPolyBasis_pair`), so the graded rank of `X` is `∑ₐ rank (M a) rank (N a)`, and
`[M a] = rank (M a) [R(i)]` (`KLRAlgebra.K0.of_eq_sum_T_smul_unit`). Hence the map
`KLRAlgebra.K0.resPair`, `x ↦ rank x • ([R(i)] ⊗ [R(i)])`, sends the class of `X` to
`∑ₐ [M a] ⊗ [N a]` for every such decomposition (`KLRAlgebra.K0.resPair_of`): it is the map
induced by the restriction `Res_{i,i}`. It sends `[R(2i){m}]` to
`(q ^ m + q ^ (m - i · i)) [R(i)] ⊗ [R(i)]` (`KLRAlgebra.K0.resPair_unit`), and a class `x` with
`p x = [R(2i)]` to `r [R(i)] ⊗ [R(i)]`, for Laurent polynomials `p ≠ 0` and `r` with
`p r = 1 + q ^ (-(i · i))` (`KLRAlgebra.K0.resPair_eq_of_smul_eq`).
-/

universe u v

namespace KLRAlgebra

open scoped DirectSum TensorProduct

open GradedModuleCatB KTheory KTheory.GradedK0 LaurentPolynomial IdemModule

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

attribute [local instance] moduleBase isScalarTower_base

omit [Fact (IsHomogeneous c Q)] in
/-- The map out of a finite direct sum given by a family of linear maps, on the element with
given coordinates. -/
theorem toModule_linearEquivFunOnFintype_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)] {X : Type*}
    [AddCommGroup X] [Module k X] (f : ∀ a, M a →ₗ[k] X) (y : ∀ a, M a) :
    DirectSum.toModule k ι X f ((DirectSum.linearEquivFunOnFintype k ι M).symm y) =
      ∑ a, f a (y a) := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [DirectSum.linearEquivFunOnFintype_symm_single, DirectSum.toModule_lof]

/-- The free graded module of rank one `R(ν){m}` is finitely generated and projective. -/
theorem isFGProjective_unitModule (ν : Multiset I) (m : ℤ) :
    isFGProjective (grading c Q ν) (unitModule c Q ν m) :=
  ⟨IdemModule.finite (single_mul_single (mul_one 1)),
    IdemModule.projective (single_mul_single (mul_one 1))⟩

/-- The class of the free graded module of rank one `R(ν){m}` is `q ^ m [R(ν)]`. -/
theorem K0.of_unitModule (ν : Multiset I) (m : ℤ) :
    (GradedK0.of (unitModule c Q ν m) (isFGProjective_unitModule c Q ν m) : K₀ c Q ν) =
      (T m : ℤ[T;T⁻¹]) •
        GradedK0.of (unitModule c Q ν 0) (isFGProjective_unitModule c Q ν 0) := by
  let D : Datum (grading c Q ν) Unit := ⟨fun _ : Unit => 0,
    Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ν), single_mul_single (mul_one 1),
    IsHomog.single (one_mem_grading c Q ν) 0⟩
  refine Eq.trans ?_ (T_smul_ofIdem m D).symm
  exact ofMatrix_congr (funext fun _ => (zero_add m).symm) rfl (single_mul_single (mul_one 1))
    (IsHomog.single (one_mem_grading c Q ν) m) (D.shiftBy m).idem (D.shiftBy m).homog

section SameColour

variable (i : I)

omit [Fact (IsHomogeneous c Q)] in
/-- The dot of `R(i)` has degree `i · i`. -/
theorem dotHom_X_mem_grading (s : Unit) :
    dotHom Q i (MvPolynomial.X s) ∈ grading c Q {i} (c i i) := by
  rw [dotHom_X]
  exact dotSum_mem_grading_of_forall_eq Q c (fun _ hx => Multiset.mem_singleton.1 hx) _

omit [Fact (IsHomogeneous c Q)] in
/-- The dots of `R(2i)` have degree `i · i`. -/
theorem dotPairHom_X_mem_grading (s : Unit ⊕ Unit) :
    dotPairHom Q i (MvPolynomial.X s) ∈ grading c Q (({i} : Multiset I) + {i}) (c i i) := by
  have h : ∀ x ∈ ({i} : Multiset I) + {i}, x = i := fun x hx => by simpa using hx
  rcases s with s | s
  · rw [dotPairHom_X_inl]
    exact dotSum_mem_grading_of_forall_eq Q c h _
  · rw [dotPairHom_X_inr]
    exact dotSum_mem_grading_of_forall_eq Q c h _

omit [Fact (IsHomogeneous c Q)] in
/-- `R(i)` is free of rank one over the polynomials in the dot, with the basis `1`. -/
theorem dotHom_basis_bijective :
    Function.Bijective (fun z : Fin 1 → MvPolynomial Unit k =>
      ∑ l, dotHom Q i (z l) * (fun _ : Fin 1 => (1 : KLRAlgebra Q ({i} : Multiset I))) l) := by
  have h : (fun z : Fin 1 → MvPolynomial Unit k =>
      ∑ l, dotHom Q i (z l) * (fun _ : Fin 1 => (1 : KLRAlgebra Q ({i} : Multiset I))) l) =
      dotHom Q i ∘ Equiv.funUnique (Fin 1) (MvPolynomial Unit k) := by
    funext z
    rw [Fin.sum_univ_one, mul_one]
    rfl
  rw [h]
  exact (dotHom_bijective Q i).comp (Equiv.funUnique _ _).bijective

/-- The class of a finitely generated graded projective module over `R(i)` with a homogeneous
basis of degrees `δ` is `∑ⱼ q ^ (δ j) [R(i)]`. -/
theorem K0.of_eq_sum_T_smul_unit {M : GradedModuleCatB (grading c Q ({i} : Multiset I))}
    (hM : isFGProjective (grading c Q {i}) M) {J : Type} [Fintype J] {b : J → M} {δ : J → ℤ}
    (h : IsPolyBasis c Q (dotHom Q i) M b δ) :
    (GradedK0.of M hM : K₀ c Q {i}) = (∑ j, (T (δ j) : ℤ[T;T⁻¹])) •
      GradedK0.of (unitModule c Q {i} 0) (isFGProjective_unitModule c Q {i} 0) := by
  let P : J → (isFGProjective (grading c Q ({i} : Multiset I))).FullSubcategory :=
    fun j => ⟨unitModule c Q {i} (δ j), isFGProjective_unitModule c Q {i} (δ j)⟩
  let lin : ∀ j : J, unitModule c Q ({i} : Multiset I) (δ j) →ₗ[KLRAlgebra Q {i}] M := fun j =>
    { toFun := fun v => v.1 () • b j
      map_add' := fun v v' => add_smul _ _ _
      map_smul' := fun r v => mul_smul _ _ _ }
  let g : ∀ j, (P j).obj ⟶ M := fun j =>
    ofLinearMap (M := unitModule c Q {i} (δ j)) (N := M) (lin j)
      (fun d v hv => by
        have h1 := M.smul_mem (hv ()) (h.1 j)
        rwa [sub_add_cancel] at h1)
  have key := of_eq_sum_of_bijective (𝒜 := grading c Q {i}) ⟨M, hM⟩ P g (fun p hp j => ?_)
    (fun x => ?_)
  · rw [show (GradedK0.of M hM : K₀ c Q {i}) = SplitK0.of ⟨M, hM⟩ from rfl, key,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => K0.of_unitModule c Q {i} (δ j)
  · choose z hz using fun j => (dotHom_bijective Q i).2 ((p j).1 ())
    have h0 : (fun z : J → MvPolynomial Unit k => ∑ j, dotHom Q i (z j) • b j) z =
        (fun z : J → MvPolynomial Unit k => ∑ j, dotHom Q i (z j) • b j) 0 := by
      simp only [Pi.zero_apply, map_zero, zero_smul, Finset.sum_const_zero]
      rw [← hp]
      exact Finset.sum_congr rfl fun j _ => by rw [hz]; rfl
    have h1 := h.2.1 h0
    refine Subtype.ext (funext fun _ => ?_)
    rw [← hz, h1]
    exact map_zero _
  · obtain ⟨z, hz⟩ := h.2.2 x
    exact ⟨fun j => (unitEntry c Q {i} (δ j)).symm (dotHom Q i (z j)), hz⟩

omit [Fact (IsHomogeneous c Q)] in
/-- The identification of `k[x₁, x₂]` with `R(i) ⊗ R(i)`. -/
noncomputable def pairPolyEquiv : MvPolynomial (Unit ⊕ Unit) k ≃ₐ[k]
    KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({i} : Multiset I) :=
  (MvPolynomial.tensorEquivSum k Unit Unit k).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.ofBijective (dotHom Q i) (dotHom_bijective Q i))
      (AlgEquiv.ofBijective (dotHom Q i) (dotHom_bijective Q i)))

omit [Fact (IsHomogeneous c Q)] in
theorem juxt_pairPolyEquiv (p : MvPolynomial (Unit ⊕ Unit) k) :
    juxt Q {i} {i} (pairPolyEquiv Q i p) = dotPairHom Q i p := rfl

/-- The restriction of a finitely generated graded projective module over `R(2i)` is a direct
sum of outer tensor products of free modules of rank one `R(i){δ a}` and `R(i)`. -/
theorem exists_restriction_decomposition_pair (hi : 0 < c i i)
    (X : GradedModuleCatB (grading c Q (({i} : Multiset I) + {i})))
    (hX : isFGProjective (grading c Q (({i} : Multiset I) + {i})) X) :
    ∃ (n : ℕ) (δ : Fin n → ℤ) (φ : ∀ a : Fin n,
        unitModule c Q ({i} : Multiset I) (δ a) →ₗ[k] unitModule c Q ({i} : Multiset I) 0 →ₗ[k] X),
      (∀ (a : Fin n) (r s : KLRAlgebra Q ({i} : Multiset I))
        (v : unitModule c Q ({i} : Multiset I) (δ a)) (w : unitModule c Q ({i} : Multiset I) 0),
        φ a (r • v) (s • w) = juxt Q {i} {i} (r ⊗ₜ[k] s) • φ a v w) ∧
      (∀ (a : Fin n) (d d' : ℤ) (v : unitModule c Q ({i} : Multiset I) (δ a))
        (w : unitModule c Q ({i} : Multiset I) 0),
        v ∈ (unitModule c Q ({i} : Multiset I) (δ a)).deg d →
          w ∈ (unitModule c Q ({i} : Multiset I) 0).deg d' → φ a v w ∈ X.deg (d + d')) ∧
      Function.Injective (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)) ∧
      ∀ x : X, (∃ t, DirectSum.toModule k (Fin n) X (fun a => TensorProduct.lift (φ a)) t = x) ↔
        splitIdem Q {i} {i} • x = x := by
  classical
  obtain ⟨n, b, δ, hb⟩ := exists_isPolyBasis c Q (dotPairHom Q i) (dotPairHom_X_mem_grading c Q i)
    hi (dotPairHom_basis_bijective Q i) X hX
  let β : Fin n → KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({i} : Multiset I) →ₗ[k] X :=
    fun a =>
      { toFun := fun z => juxt Q {i} {i} z • b a
        map_add' := fun z z' => by rw [map_add, add_smul]
        map_smul' := fun ρ z => by rw [map_smul, smul_assoc]; rfl }
  let E : ∀ a : Fin n, unitModule c Q ({i} : Multiset I) (δ a) ⊗[k]
      unitModule c Q ({i} : Multiset I) 0 ≃ₗ[k]
      KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({i} : Multiset I) :=
    fun a => TensorProduct.congr (unitEntry c Q {i} (δ a)) (unitEntry c Q {i} 0)
  let φ : ∀ a : Fin n, unitModule c Q ({i} : Multiset I) (δ a) →ₗ[k]
      unitModule c Q ({i} : Multiset I) 0 →ₗ[k] X := fun a =>
    ((TensorProduct.mk k (KLRAlgebra Q ({i} : Multiset I)) (KLRAlgebra Q ({i} : Multiset I))).compr₂
      (β a)).compl₁₂ (unitEntry c Q {i} (δ a)).toLinearMap (unitEntry c Q {i} 0).toLinearMap
  have hlift : ∀ a t, TensorProduct.lift (φ a) t = β a (E a t) := by
    intro a t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul v w => rfl
    | add t t' ht ht' => rw [map_add, ht, ht', map_add, map_add]
  let W : (⨁ a : Fin n, unitModule c Q ({i} : Multiset I) (δ a) ⊗[k]
      unitModule c Q ({i} : Multiset I) 0) ≃ (Fin n → MvPolynomial (Unit ⊕ Unit) k) :=
    (DirectSum.linearEquivFunOnFintype k (Fin n) fun a =>
      unitModule c Q ({i} : Multiset I) (δ a) ⊗[k]
        unitModule c Q ({i} : Multiset I) 0).toEquiv.trans
      (Equiv.piCongrRight fun a => ((E a).trans
        (pairPolyEquiv Q i).symm.toLinearEquiv).toEquiv)
  have hΨ : ∀ t, DirectSum.toModule k (Fin n) X (fun a => TensorProduct.lift (φ a)) t =
      (fun z : Fin n → MvPolynomial (Unit ⊕ Unit) k => ∑ a, dotPairHom Q i (z a) • b a) (W t) := by
    intro t
    obtain ⟨y, rfl⟩ := (DirectSum.linearEquivFunOnFintype k (Fin n) fun a =>
      unitModule c Q ({i} : Multiset I) (δ a) ⊗[k]
        unitModule c Q ({i} : Multiset I) 0).symm.surjective t
    rw [toModule_linearEquivFunOnFintype_symm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hlift]
    change juxt Q {i} {i} (E a (y a)) • b a = dotPairHom Q i ((pairPolyEquiv Q i).symm
      (E a ((DirectSum.linearEquivFunOnFintype k (Fin n) _)
        ((DirectSum.linearEquivFunOnFintype k (Fin n) _).symm y) a))) • b a
    rw [LinearEquiv.apply_symm_apply, ← juxt_pairPolyEquiv, AlgEquiv.apply_symm_apply]
  have hbij : Function.Bijective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)) := by
    have h : ⇑(DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)) =
        (fun z : Fin n → MvPolynomial (Unit ⊕ Unit) k => ∑ a, dotPairHom Q i (z a) • b a) ∘ W :=
      funext hΨ
    rw [h]
    exact hb.2.comp W.bijective
  refine ⟨n, δ, φ, fun a r s v w => ?_, fun a d d' v w hv hw => ?_, hbij.1, fun x =>
    ⟨fun _ => by rw [splitIdem_single_single, one_smul], fun _ => hbij.2 x⟩⟩
  · change juxt Q {i} {i} ((r * v.1 ()) ⊗ₜ[k] (s * w.1 ())) • b a =
      juxt Q {i} {i} (r ⊗ₜ[k] s) • juxt Q {i} {i} (v.1 () ⊗ₜ[k] w.1 ()) • b a
    rw [← mul_smul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
  · have h1 := X.smul_mem (juxt_mem_grading Q c (hv ()) (hw ())) (hb.1 a)
    have h3 : d - δ a + (d' - 0) + δ a = d + d' := by ring
    rwa [h3] at h1

/-- If the restriction of a module `X` over `R(2i)` is the direct sum of outer tensor products
of modules `M a`, `N a` over `R(i)` with homogeneous bases over the polynomials in the dot, the
images of the pairs of basis elements are a homogeneous basis of `X` over the polynomials in
the two dots. -/
theorem isPolyBasis_pair {X : GradedModuleCatB (grading c Q (({i} : Multiset I) + {i}))} {n : ℕ}
    {M N : Fin n → GradedModuleCatB (grading c Q ({i} : Multiset I))}
    (φ : ∀ a, M a →ₗ[k] N a →ₗ[k] X)
    (hsmul : ∀ (a : Fin n) (r s : KLRAlgebra Q ({i} : Multiset I)) (m : M a) (x : N a),
      φ a (r • m) (s • x) = juxt Q {i} {i} (r ⊗ₜ[k] s) • φ a m x)
    (hdeg : ∀ (a : Fin n) (d d' : ℤ) (m : M a) (x : N a), m ∈ (M a).deg d → x ∈ (N a).deg d' →
      φ a m x ∈ X.deg (d + d'))
    (hbij : Function.Bijective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)))
    {J L : Fin n → Type} [∀ a, Fintype (J a)] [∀ a, Fintype (L a)]
    {bM : ∀ a, J a → M a} {δM : ∀ a, J a → ℤ} {bN : ∀ a, L a → N a} {δN : ∀ a, L a → ℤ}
    (hM : ∀ a, IsPolyBasis c Q (dotHom Q i) (M a) (bM a) (δM a))
    (hN : ∀ a, IsPolyBasis c Q (dotHom Q i) (N a) (bN a) (δN a)) :
    IsPolyBasis c Q (dotPairHom Q i) X
      (fun s : Σ a, J a × L a => φ s.1 (bM s.1 s.2.1) (bN s.1 s.2.2))
      (fun s => δM s.1 s.2.1 + δN s.1 s.2.2) := by
  classical
  refine ⟨fun s => hdeg _ _ _ _ _ ((hM s.1).1 s.2.1) ((hN s.1).1 s.2.2), ?_⟩
  let fM : ∀ a, (J a → MvPolynomial Unit k) →ₗ[k] M a := fun a =>
    { toFun := fun z => ∑ j, dotHom Q i (z j) • bM a j
      map_add' := fun z z' => by
        simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun ρ z => by
        simp only [Pi.smul_apply, map_smul, smul_assoc, RingHom.id_apply, Finset.smul_sum] }
  let fN : ∀ a, (L a → MvPolynomial Unit k) →ₗ[k] N a := fun a =>
    { toFun := fun z => ∑ l, dotHom Q i (z l) • bN a l
      map_add' := fun z z' => by
        simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun ρ z => by
        simp only [Pi.smul_apply, map_smul, smul_assoc, RingHom.id_apply, Finset.smul_sum] }
  let EM : ∀ a, (J a → MvPolynomial Unit k) ≃ₗ[k] M a := fun a =>
    LinearEquiv.ofBijective (fM a) (hM a).2
  let EN : ∀ a, (L a → MvPolynomial Unit k) ≃ₗ[k] N a := fun a =>
    LinearEquiv.ofBijective (fN a) (hN a).2
  have hEM : ∀ a z, EM a z = ∑ j, dotHom Q i (z j) • bM a j := fun a z => rfl
  have hEN : ∀ a z, EN a z = ∑ l, dotHom Q i (z l) • bN a l := fun a z => rfl
  let C : ∀ a, M a ⊗[k] N a ≃ₗ[k] (J a × L a → MvPolynomial (Unit ⊕ Unit) k) := fun a =>
    (TensorProduct.congr
      ((EM a).symm.trans (Finsupp.linearEquivFunOnFinite k (MvPolynomial Unit k) (J a)).symm)
      ((EN a).symm.trans (Finsupp.linearEquivFunOnFinite k (MvPolynomial Unit k) (L a)).symm)).trans
    ((finsuppTensorFinsupp k k (MvPolynomial Unit k) (MvPolynomial Unit k) (J a) (L a)).trans
      ((Finsupp.mapRange.linearEquiv
        (MvPolynomial.tensorEquivSum k Unit Unit k).toLinearEquiv).trans
        (Finsupp.linearEquivFunOnFinite k (MvPolynomial (Unit ⊕ Unit) k) (J a × L a))))
  have hC : ∀ a (m : M a) (x : N a) (j : J a) (l : L a), C a (m ⊗ₜ[k] x) (j, l) =
      MvPolynomial.tensorEquivSum k Unit Unit k ((EM a).symm m j ⊗ₜ[k] (EN a).symm x l) := by
    intro a m x j l
    simp [C]
  let H : ∀ a, (J a × L a → MvPolynomial (Unit ⊕ Unit) k) →ₗ[k] X := fun a =>
    { toFun := fun y => ∑ s : J a × L a, dotPairHom Q i (y s) • φ a (bM a s.1) (bN a s.2)
      map_add' := fun y y' => by
        simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun ρ y => by
        simp only [Pi.smul_apply, map_smul, smul_assoc, RingHom.id_apply, Finset.smul_sum] }
  have key : ∀ a t, H a (C a t) = TensorProduct.lift (φ a) t := by
    intro a t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul m x =>
      change ∑ s : J a × L a, dotPairHom Q i (C a (m ⊗ₜ[k] x) s) • φ a (bM a s.1) (bN a s.2) =
        φ a m x
      rw [Fintype.sum_prod_type]
      simp only [hC, dotPairHom_tensorEquivSum, ← hsmul]
      conv_rhs => rw [← (EM a).apply_symm_apply m, ← (EN a).apply_symm_apply x, hEM, hEN]
      simp only [map_sum, LinearMap.sum_apply]
      exact Finset.sum_comm
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add]
  let W : ((Σ a, J a × L a) → MvPolynomial (Unit ⊕ Unit) k) ≃ ⨁ a, M a ⊗[k] N a :=
    (Equiv.piCurry fun (a : Fin n) (_ : J a × L a) => MvPolynomial (Unit ⊕ Unit) k).trans
      ((Equiv.piCongrRight fun a => (C a).symm.toEquiv).trans
        (DirectSum.linearEquivFunOnFintype k (Fin n) fun a => M a ⊗[k] N a).symm.toEquiv)
  have hH : (fun z : (Σ a, J a × L a) → MvPolynomial (Unit ⊕ Unit) k =>
      ∑ s, dotPairHom Q i (z s) • φ s.1 (bM s.1 s.2.1) (bN s.1 s.2.2)) =
      ⇑(DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)) ∘ W := by
    funext z
    change _ = DirectSum.toModule k (Fin n) X (fun a => TensorProduct.lift (φ a))
      ((DirectSum.linearEquivFunOnFintype k (Fin n) fun a => M a ⊗[k] N a).symm
        fun a => (C a).symm (fun s => z ⟨a, s⟩))
    rw [toModule_linearEquivFunOnFintype_symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← key, LinearEquiv.apply_symm_apply]
    rfl
  rw [hH]
  exact hbij.comp W.bijective

namespace K0

/-- The graded rank of a module over `R(2i)` as a free module over the polynomials in the two
dots, for a vertex `i` with `i · i > 0`, on the Grothendieck group. -/
noncomputable def pairRank (hi : 0 < c i i) :
    K₀ c Q (({i} : Multiset I) + {i}) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  polyRank c Q (dotPairHom Q i) (dotPairHom_X_mem_grading c Q i) hi
    (dotPairHom_basis_bijective Q i)

/-- The map `x ↦ rank x • ([R(i)] ⊗ [R(i)])` from `K₀(R(2i))`, for a vertex `i` with
`i · i > 0`, where `rank` is the graded rank over the polynomials in the two dots; it is the
map induced by the restriction `Res_{i,i}`. -/
noncomputable def resPair (hi : 0 < c i i) : K₀ c Q (({i} : Multiset I) + {i}) →ₗ[ℤ[T;T⁻¹]]
    K₀ c Q ({i} : Multiset I) ⊗[ℤ[T;T⁻¹]] K₀ c Q ({i} : Multiset I) :=
  (pairRank c Q i hi).smulRight
    ((GradedK0.of (unitModule c Q {i} 0) (isFGProjective_unitModule c Q {i} 0) : K₀ c Q {i})
      ⊗ₜ[ℤ[T;T⁻¹]]
      (GradedK0.of (unitModule c Q {i} 0) (isFGProjective_unitModule c Q {i} 0) : K₀ c Q {i}))

/-- The graded rank of the class of a module with a homogeneous basis of degrees `δ` over the
polynomials in the two dots. -/
theorem pairRank_of (hi : 0 < c i i)
    (X : GradedModuleCatB (grading c Q (({i} : Multiset I) + {i})))
    (hX : isFGProjective (grading c Q (({i} : Multiset I) + {i})) X) {J : Type} [Fintype J]
    {b : J → X} {δ : J → ℤ} (h : IsPolyBasis c Q (dotPairHom Q i) X b δ) :
    pairRank c Q i hi (GradedK0.of X hX) = ∑ j, T (δ j) :=
  polyRank_of c Q (dotPairHom Q i) (dotPairHom_X_mem_grading c Q i) hi
    (dotPairHom_basis_bijective Q i) X hX h

theorem resPair_apply (hi : 0 < c i i)
    (x : K₀ c Q (({i} : Multiset I) + ({i} : Multiset I))) :
    resPair c Q i hi x = pairRank c Q i hi x •
      ((GradedK0.of (unitModule c Q {i} 0) (isFGProjective_unitModule c Q {i} 0) : K₀ c Q {i})
        ⊗ₜ[ℤ[T;T⁻¹]]
        (GradedK0.of (unitModule c Q {i} 0) (isFGProjective_unitModule c Q {i} 0) :
          K₀ c Q {i})) :=
  LinearMap.smulRight_apply _ _ _

/-- If the restriction of a finitely generated graded projective module `X` over `R(2i)` is
the direct sum of the outer tensor products of finitely generated graded projective modules
`M a` and `N a` over `R(i)`, through bilinear maps that add degrees, then `K0.resPair` sends
the class of `X` to `∑ₐ [M a] ⊗ [N a]`. -/
theorem resPair_of (hi : 0 < c i i) {n : ℕ}
    (X : GradedModuleCatB (grading c Q (({i} : Multiset I) + {i})))
    (hX : isFGProjective (grading c Q (({i} : Multiset I) + {i})) X)
    (M N : Fin n → GradedModuleCatB (grading c Q ({i} : Multiset I)))
    (hM : ∀ a, isFGProjective (grading c Q {i}) (M a))
    (hN : ∀ a, isFGProjective (grading c Q {i}) (N a)) (φ : ∀ a, M a →ₗ[k] N a →ₗ[k] X)
    (hsmul : ∀ (a : Fin n) (r s : KLRAlgebra Q ({i} : Multiset I)) (m : M a) (x : N a),
      φ a (r • m) (s • x) = juxt Q {i} {i} (r ⊗ₜ[k] s) • φ a m x)
    (hdeg : ∀ (a : Fin n) (d d' : ℤ) (m : M a) (x : N a), m ∈ (M a).deg d → x ∈ (N a).deg d' →
      φ a m x ∈ X.deg (d + d'))
    (hinj : Function.Injective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)))
    (hsurj : ∀ x : X, (∃ t, DirectSum.toModule k (Fin n) X
      (fun a => TensorProduct.lift (φ a)) t = x) ↔ splitIdem Q {i} {i} • x = x) :
    resPair c Q i hi (GradedK0.of X hX) =
      ∑ a, (GradedK0.of (M a) (hM a) : K₀ c Q {i}) ⊗ₜ[ℤ[T;T⁻¹]]
        (GradedK0.of (N a) (hN a) : K₀ c Q {i}) := by
  have hbij : Function.Bijective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)) :=
    ⟨hinj, fun x => (hsurj x).2 (by rw [splitIdem_single_single, one_smul])⟩
  choose nM bM δM hbM using fun a => exists_isPolyBasis c Q (dotHom Q i)
    (dotHom_X_mem_grading c Q i) hi (dotHom_basis_bijective Q i) (M a) (hM a)
  choose nN bN δN hbN using fun a => exists_isPolyBasis c Q (dotHom Q i)
    (dotHom_X_mem_grading c Q i) hi (dotHom_basis_bijective Q i) (N a) (hN a)
  have hX' := isPolyBasis_pair c Q i φ hsmul hdeg hbij hbM hbN
  rw [resPair_apply, pairRank_of c Q i hi X hX hX', Fintype.sum_sigma, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [of_eq_sum_T_smul_unit c Q i (hM a) (hbM a), of_eq_sum_T_smul_unit c Q i (hN a) (hbN a),
    TensorProduct.smul_tmul_smul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => T_add _ _

end K0

/-- The free module of rank one `R(2i){m}` has the homogeneous basis `1`, `τ` over the
polynomials in the two dots, of the degrees `m` and `m - i · i`. -/
theorem isPolyBasis_unitModule_pair (m : ℤ) :
    IsPolyBasis c Q (dotPairHom Q i) (unitModule c Q (({i} : Multiset I) + ({i} : Multiset I)) m)
      (fun l : Fin 2 => (unitEntry c Q (({i} : Multiset I) + ({i} : Multiset I)) m).symm
        (![1, crossSum Q (pairCross i)] l))
      ![m, m - c i i] := by
  refine ⟨fun l _ => ?_, ?_⟩
  · fin_cases l
    · change (1 : KLRAlgebra Q (({i} : Multiset I) + ({i} : Multiset I))) ∈ grading c Q _ (m - m)
      rw [sub_self]
      exact one_mem_grading c Q _
    · change crossSum Q (pairCross i) ∈ grading c Q _ (m - c i i - m)
      have h : m - c i i - m = -c i i := by ring
      rw [h]
      exact crossSum_mem_grading_of_forall_eq Q c (fun x hx => by simpa using hx) _
  · have h : (fun z : Fin 2 → MvPolynomial (Unit ⊕ Unit) k =>
        ∑ l, dotPairHom Q i (z l) • (unitEntry c Q (({i} : Multiset I) + ({i} : Multiset I)) m).symm
          (![1, crossSum Q (pairCross i)] l)) =
        (unitEntry c Q (({i} : Multiset I) + ({i} : Multiset I)) m).symm ∘
          fun z : Fin 2 → MvPolynomial (Unit ⊕ Unit) k =>
            ∑ l, dotPairHom Q i (z l) * ![1, crossSum Q (pairCross i)] l := by
      funext z
      rw [Function.comp_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      rfl
    exact (congrArg Function.Bijective h).mpr
      ((unitEntry c Q (({i} : Multiset I) + ({i} : Multiset I)) m).symm.bijective.comp
        (dotPairHom_basis_bijective Q i))

namespace K0

/-- The map `K0.resPair` sends the class of `R(2i){m}` to
`(q ^ m + q ^ (m - i · i)) [R(i)] ⊗ [R(i)]`. -/
theorem resPair_unit (hi : 0 < c i i) (m : ℤ) :
    resPair c Q i hi (GradedK0.of (unitModule c Q (({i} : Multiset I) + ({i} : Multiset I)) m)
        (isFGProjective_unitModule c Q _ m)) =
      ((T m + T (m - c i i) : ℤ[T;T⁻¹])) •
        ((GradedK0.of (unitModule c Q {i} 0) (isFGProjective_unitModule c Q {i} 0) : K₀ c Q {i})
          ⊗ₜ[ℤ[T;T⁻¹]]
          (GradedK0.of (unitModule c Q {i} 0) (isFGProjective_unitModule c Q {i} 0) :
            K₀ c Q {i})) := by
  rw [resPair_apply, pairRank_of c Q i hi _ _ (isPolyBasis_unitModule_pair c Q i m),
    Fin.sum_univ_two]
  rfl

/-- If `p x = [R(2i)]` in `K₀(R(2i))` for a Laurent polynomial `p ≠ 0` with
`p r = 1 + q ^ (-(i · i))`, then the map `K0.resPair` sends `x` to `r [R(i)] ⊗ [R(i)]`: the
graded rank over the polynomials in the two dots takes values in a domain. -/
theorem resPair_eq_of_smul_eq (hi : 0 < c i i)
    (x : K₀ c Q (({i} : Multiset I) + ({i} : Multiset I))) {p r : ℤ[T;T⁻¹]} (hp : p ≠ 0)
    (h : p • x = GradedK0.of (unitModule c Q (({i} : Multiset I) + ({i} : Multiset I)) 0)
      (isFGProjective_unitModule c Q _ 0))
    (hpr : p * r = 1 + T (-c i i)) :
    resPair c Q i hi x = r •
      ((GradedK0.of (unitModule c Q {i} 0) (isFGProjective_unitModule c Q {i} 0) : K₀ c Q {i})
        ⊗ₜ[ℤ[T;T⁻¹]]
        (GradedK0.of (unitModule c Q {i} 0) (isFGProjective_unitModule c Q {i} 0) :
          K₀ c Q {i})) := by
  have h1 : p * pairRank c Q i hi x = p * r := by
    rw [← smul_eq_mul, ← map_smul, h,
      pairRank_of c Q i hi _ _ (isPolyBasis_unitModule_pair c Q i 0), Fin.sum_univ_two, hpr]
    simp
  rw [resPair_apply, mul_left_cancel₀ hp h1]

end K0

end SameColour

end KLRAlgebra
