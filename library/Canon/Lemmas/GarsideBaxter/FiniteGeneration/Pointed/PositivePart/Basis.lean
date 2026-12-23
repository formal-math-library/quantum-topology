import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Form
import Canon.Lemmas.QuantumGroup.DCK.Finite
import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationLeading
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Mathlib.Data.Fintype.EquivFin

/-!
# The positive part of one component

For a braiding of finite Cartan type whose diagonal is `ζ ^ (2 d i)`, `ζ` a primitive root of unity
of odd order `l > 1` prime to the symmetrizers, where `l = 3` needs that the ends of a double bond
have no further neighbour, the free algebra modulo the Serre elements is the twist of the positive
part of `U_ζ`.  So it has a basis by the ordered monomials in homogeneous
root vectors with leading products, the `l`-th powers of the root vectors commute with everything
up to scalars and the skew derivations kill them.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.PositiveDatum`: the data of one component.
* `PositiveDatum.rootVector`, `monomial`, `z`, `basis`, `order`: root vectors, monomials, powers,
  the basis and its order.

## Main statements

* `PositiveDatum.monomial_mul_sub_mem`: the leading term of a product.
* `PositiveDatum.z_mul`: the powers are normal.
* `PositiveDatum.rightD_z`, `PositiveDatum.leftD_z`: the derivations kill the powers.
-/

noncomputable section

open QuantumGroup

namespace GarsideBaxter.FiniteGeneration.Pointed

/-- One component of a braiding of finite Cartan type at a root of unity, with a longest word. -/
structure PositiveDatum (k ι : Type*) [Field k] [Fintype ι] [DecidableEq ι] where
  /-- The Cartan datum. -/
  C : CartanDatum ι
  /-- It is of finite type. -/
  finite : C.IsFiniteType
  /-- The order of the root of unity. -/
  l : ℕ
  /-- It is larger than one. -/
  one_lt : 1 < l
  /-- It is odd. -/
  odd : Odd l
  /-- It is prime to the symmetrizers. -/
  coprime : ∀ i, l.Coprime (C.d i)
  /-- The root of unity. -/
  ζ : kˣ
  /-- It is primitive. -/
  primitive : IsPrimitiveRoot (ζ : k) l
  /-- For the order three the ends of a double bond have no further neighbour. -/
  isolated : l = 3 → ∀ i j, C.cartan i j = -2 →
    ∀ m, m ≠ i → m ≠ j → C.cartan i m = 0 ∧ C.cartan j m = 0
  /-- A word. -/
  w : List ι
  /-- It is a longest word. -/
  longest : C.IsLongestWord w
  /-- The braiding. -/
  q : ι → ι → k
  /-- The diagonal. -/
  diag : ∀ i, q i i = (ζ : k) ^ (2 * C.d i)
  /-- The edges. -/
  edge : ∀ i j, q i j * q j i = q i i ^ C.cartan i j

namespace PositiveDatum

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] (P : PositiveDatum k ι)

/-- The parameter is a good value for the De Concini–Kac form. -/
theorem isGoodValue : Uq.IsGoodValue P.C P.ζ :=
  Uq.isGoodValue_of_isPrimitiveRoot P.finite P.one_lt P.odd P.coprime P.primitive

/-- The braiding has no zero entry. -/
theorem q_ne_zero (i j : ι) : P.q i j ≠ 0 := fun h => by
  have h1 := P.edge i j
  rw [h, zero_mul, eq_comm, P.diag] at h1
  exact zpow_ne_zero _ (pow_ne_zero _ P.ζ.ne_zero) h1

/-- The edge is that of the braiding of `U_ζ`. -/
theorem edge_eq_base (i j : ι) :
    P.q i j * P.q j i = baseBraiding P.C P.ζ i j * baseBraiding P.C P.ζ j i := by
  rw [P.edge, P.diag, baseBraiding_comm (C := P.C) (ζ := P.ζ) j i, baseBraiding,
    ← Units.val_mul, ← zpow_add, ← Units.val_pow_eq_pow_val, ← Units.val_zpow_eq_zpow_val,
    ← zpow_natCast, ← zpow_mul]
  congr 2
  push_cast
  ring

/-- The braiding of `U_ζ` has order dividing `l`. -/
theorem base_pow_eq_one (i j : ι) : baseBraiding P.C P.ζ i j ^ P.l = 1 := by
  rw [baseBraiding, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast, (IsPrimitiveRoot.coe_units_iff.1 P.primitive).pow_eq_one, one_zpow,
    Units.val_one]

/-- The quotient map. -/
abbrev proj : FreeAlgebra k ι →ₐ[k] SerreQuotient P.q P.C.serreExp :=
  serreMk P.q P.C.serreExp

/-- A bicharacter taking the braiding of `U_ζ` to the braiding. -/
def gamma (a b : ι) : k :=
  if Fintype.equivFin ι a < Fintype.equivFin ι b then baseBraiding P.C P.ζ a b / P.q a b else 1

/-- The twisting scalars are non-zero. -/
theorem gamma_ne_zero (a b : ι) : P.gamma a b ≠ 0 := by
  unfold gamma
  split_ifs
  · exact div_ne_zero (baseBraiding_ne_zero a b) (P.q_ne_zero a b)
  · exact one_ne_zero

/-- The twist by `gamma` takes the braiding of `U_ζ` to the braiding. -/
theorem q_mul_gamma (a b : ι) :
    P.q a b * P.gamma a b = baseBraiding P.C P.ζ a b * P.gamma b a := by
  rcases lt_trichotomy (Fintype.equivFin ι a) (Fintype.equivFin ι b) with h | h | h
  · rw [gamma, if_pos h, gamma, if_neg h.asymm, mul_one, mul_div_cancel₀ _ (P.q_ne_zero a b)]
  · obtain rfl := (Fintype.equivFin ι).injective h
    rw [baseBraiding_self, ← P.diag]
  · rw [gamma, if_neg h.asymm, gamma, if_pos h, mul_one, mul_div_assoc', ← P.edge_eq_base,
      mul_div_assoc, div_self (P.q_ne_zero b a), mul_one]

/-- **The twist identifies the two quotients.** -/
theorem proj_twist_eq_zero_iff {x : FreeAlgebra k ι} :
    P.proj (twist P.gamma x) = 0 ↔ toSpec P.C P.ζ x = 0 := by
  rw [toSpec_eq_zero_iff P.finite P.one_lt P.odd P.coprime P.primitive P.isolated]
  refine ⟨fun h => ?_, serreMk_twist_eq_zero P.q_mul_gamma⟩
  let δ : ι → ι → k := fun a b => (P.gamma a b)⁻¹
  have hδ : ∀ a b, baseBraiding P.C P.ζ a b * δ a b = P.q a b * δ b a := by
    intro a b
    have h1 := P.q_mul_gamma a b
    have h2 := P.gamma_ne_zero a b
    have h3 := P.gamma_ne_zero b a
    simp only [δ]
    field_simp
    linear_combination -h1
  have h4 := serreMk_twist_eq_zero hδ h
  rwa [twist_twist, show δ * P.gamma = 1 from funext fun a => funext fun b =>
    inv_mul_cancel₀ (P.gamma_ne_zero a b), twist_one_matrix] at h4

/-- The degree of the root at a position of the word. -/
def rootDegree (r : Fin P.w.length) (i : ι) : ℕ :=
  (P.C.wordRoot P.w r i).toNat

/-- The degree of a root vector is its root. -/
theorem cast_rootDegree (r : Fin P.w.length) (i : ι) :
    (P.rootDegree r i : ℤ) = P.C.wordRoot P.w r i :=
  Int.toNat_of_nonneg (CartanDatum.IsReducedWord.wordRoot_nonneg P.C P.longest.1 r i)

/-- A root has non-zero degree. -/
theorem rootDegree_ne_zero (r : Fin P.w.length) : P.rootDegree r ≠ 0 := fun h => by
  refine P.C.wordRoot_ne_zero P.w r (Finsupp.ext fun i => ?_)
  rw [← P.cast_rootDegree, h]
  rfl

/-- A homogeneous preimage of a root vector of `U_ζ`. -/
def baseRootVector (r : Fin P.w.length) : FreeAlgebra k ι :=
  (exists_toSpec_eq_posRootVector P.finite P.isGoodValue P.longest r).choose

/-- A base root vector is homogeneous of the degree of its root. -/
theorem baseRootVector_mem (r : Fin P.w.length) :
    P.baseRootVector r ∈ freePiece k (fun i => (P.rootDegree r i : ℤ)) := by
  simp only [cast_rootDegree]
  exact (exists_toSpec_eq_posRootVector P.finite P.isGoodValue P.longest r).choose_spec.1

/-- A base root vector maps to the root vector of the quantum group. -/
theorem toSpec_baseRootVector (r : Fin P.w.length) :
    toSpec P.C P.ζ (P.baseRootVector r) =
      Uq.deConciniKacSpecialization.posRootVector k P.C P.ζ P.w r :=
  (exists_toSpec_eq_posRootVector P.finite P.isGoodValue P.longest r).choose_spec.2

/-- The root vector at a position of the word. -/
def rootVector (r : Fin P.w.length) : FreeAlgebra k ι :=
  twist P.gamma (P.baseRootVector r)

/-- A root vector is homogeneous of the degree of its root. -/
theorem rootVector_mem (r : Fin P.w.length) :
    P.rootVector r ∈ freePiece k (fun i => (P.rootDegree r i : ℤ)) :=
  twist_mem_freePiece (P.baseRootVector_mem r)

/-- The ordered monomial in the root vectors. -/
def monomial (e : Fin P.w.length → ℕ) : FreeAlgebra k ι :=
  (List.ofFn fun r => P.rootVector r ^ e r).prod

/-- The same monomial in the preimages from `U_ζ`. -/
def baseMonomial (e : Fin P.w.length → ℕ) : FreeAlgebra k ι :=
  (List.ofFn fun r => P.baseRootVector r ^ e r).prod

/-- A base monomial maps to the PBW monomial of the quantum group. -/
theorem toSpec_baseMonomial (e : Fin P.w.length → ℕ) :
    toSpec P.C P.ζ (P.baseMonomial e) =
      Uq.specMonomial P.finite P.isGoodValue P.longest (0, 0, e) := by
  rw [specMonomial_pos_eq, spec_K_zero, one_mul, baseMonomial, map_list_prod, List.map_ofFn]
  simp [Function.comp_def, toSpec_baseRootVector]

/-- A monomial is homogeneous. -/
theorem monomial_mem (e : Fin P.w.length → ℕ) :
    P.monomial e ∈ freePiece k (fun i => ((∑ r, e r * P.rootDegree r i : ℕ) : ℤ)) := by
  have h := prod_ofFn_mem_freePiece fun r => pow_mem_freePiece (P.rootVector_mem r) (e r)
  have h0 : (∑ r, e r • fun i => (P.rootDegree r i : ℤ)) =
      fun i => ((∑ r, e r * P.rootDegree r i : ℕ) : ℤ) := by
    funext i
    simp
  exact h0 ▸ h

/-- A scaling on a monomial. -/
theorem scaleHom_monomial (c : ι → k) (e : Fin P.w.length → ℕ) :
    scaleHom c (P.monomial e) =
      (∏ i, c i ^ ∑ r, e r * P.rootDegree r i) • P.monomial e := by
  rw [scaleHom_of_mem c (P.monomial_mem e)]
  simp only [zpow_natCast]

/-- A monomial is a twisted base monomial, up to a unit. -/
theorem exists_twist_baseMonomial (e : Fin P.w.length → ℕ) :
    ∃ c : kˣ, twist P.gamma (P.baseMonomial e) = (c : k) • P.monomial e := by
  obtain ⟨c, hc⟩ := exists_twist_prod_ofFn P.gamma_ne_zero fun r =>
    pow_mem_freePiece (P.baseRootVector_mem r) (e r)
  choose a ha using fun r => exists_twist_pow P.gamma_ne_zero (P.baseRootVector_mem r) (e r)
  have h : ∀ (n : ℕ) (a : Fin n → kˣ) (u : Fin n → FreeAlgebra k ι),
      (List.ofFn fun r => (a r : k) • u r).prod = ((∏ r, a r : kˣ) : k) • (List.ofFn u).prod := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro a u
      rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
        Units.val_mul, smul_mul_smul_comm]
  refine ⟨c * ∏ r, a r, ?_⟩
  rw [baseMonomial, hc, funext ha, h, smul_smul, monomial, Units.val_mul]
  rfl

/-- The preimages of the positive monomials are independent in the quotient. -/
theorem linearIndependent_proj_twist :
    LinearIndependent k fun e : Fin P.w.length → ℕ =>
      P.proj (twist P.gamma (P.baseMonomial e)) := by
  have hli := (Uq.linearIndependent_specMonomial P.finite P.isGoodValue P.longest).comp
    (fun e : Fin P.w.length → ℕ => ((0, 0, e) : (Fin P.w.length → ℕ) × (ι →₀ ℤ) × _))
    (fun _ _ h => congrArg (fun p => p.2.2) h)
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hg
  refine hli s g ?_
  simp only [← map_smul, ← map_sum] at hg
  have := P.proj_twist_eq_zero_iff.1 hg
  simpa [toSpec_baseMonomial] using this

/-- The preimages of the positive monomials span the quotient. -/
theorem span_proj_twist :
    ⊤ ≤ Submodule.span k (Set.range fun e : Fin P.w.length → ℕ =>
      P.proj (twist P.gamma (P.baseMonomial e))) := by
  rintro y -
  obtain ⟨u, rfl⟩ := serreMk_surjective P.q P.C.serreExp y
  obtain ⟨x, rfl⟩ := (twist_bijective P.gamma_ne_zero).2 u
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (toSpec_mem_span P.finite P.isGoodValue P.longest x)
  have h0 : toSpec P.C P.ζ (x - c.sum fun e a => a • P.baseMonomial e) = 0 := by
    rw [map_sub, map_finsuppSum, sub_eq_zero, ← hc]
    simp only [map_smul, toSpec_baseMonomial]
  have h1 := P.proj_twist_eq_zero_iff.2 h0
  rw [map_sub, map_sub, sub_eq_zero, map_finsuppSum, map_finsuppSum] at h1
  refine Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, ?_⟩
  simp only [map_smul] at h1
  exact h1.symm

/-- **The basis of the monomials in the root vectors.** -/
def basis : Module.Basis (Fin P.w.length → ℕ) k (SerreQuotient P.q P.C.serreExp) :=
  (Module.Basis.mk P.linearIndependent_proj_twist P.span_proj_twist).unitsSMul
    fun e => (P.exists_twist_baseMonomial e).choose⁻¹

/-- The basis consists of the classes of the monomials. -/
theorem basis_apply (e : Fin P.w.length → ℕ) : P.basis e = P.proj (P.monomial e) := by
  rw [basis, Module.Basis.unitsSMul_apply, Module.Basis.mk_apply]
  have h := (P.exists_twist_baseMonomial e).choose_spec
  generalize (P.exists_twist_baseMonomial e).choose = c at h ⊢
  rw [h, map_smul, Units.smul_def, smul_smul, Units.inv_mul, one_smul]

/-- The order of an exponent: the height, then lexicographically. -/
def order : (Fin P.w.length → ℕ) →+ ℤ ×ₗ Lex (Fin P.w.length → ℤ) where
  toFun e := toLex (Uq.dckHeight P.C P.w (0, 0, e), toLex fun r => (e r : ℤ))
  map_zero' := by
    simp only [show ((0, 0, 0) : (Fin P.w.length → ℕ) × (ι →₀ ℤ) × (Fin P.w.length → ℕ)) = 0
      from rfl, map_zero, Pi.zero_apply, Nat.cast_zero]
    rfl
  map_add' e e' := by
    rw [show ((0, 0, e + e') : (Fin P.w.length → ℕ) × (ι →₀ ℤ) × (Fin P.w.length → ℕ)) =
      (0, 0, e) + (0, 0, e') by simp, map_add]
    simp only [Pi.add_apply, Nat.cast_add]
    rfl

/-- The order on exponents separates them. -/
theorem order_injective : Function.Injective P.order := fun e e' h => funext fun r => by
  have := congrFun (congrArg (fun p => ofLex (ofLex p).2) h) r
  simpa [order] using this

/-- **The leading term of a product of monomials.** -/
theorem monomial_mul_sub_mem (e e' : Fin P.w.length → ℕ) :
    ∃ c : k, c ≠ 0 ∧ P.proj (P.monomial e * P.monomial e') - c • P.basis (e + e') ∈
      Submodule.span k (P.basis '' {f | P.order f < P.order (e + e')}) := by
  classical
  set S := Uq.specMonomial P.finite P.isGoodValue P.longest
  let p : (Fin P.w.length → ℕ) → (Fin P.w.length → ℕ) × (ι →₀ ℤ) × (Fin P.w.length → ℕ) :=
    fun f => (0, 0, f)
  set c₀ : k := ((P.ζ ^ Uq.dckTwist P.C P.w (p e) (p e') : kˣ) : k)
  have hlow : toSpec P.C P.ζ
      (P.baseMonomial e * P.baseMonomial e' - c₀ • P.baseMonomial (e + e')) ∈
        Submodule.span k (S '' (p '' {f | P.order f < P.order (e + e')})) := by
    have h1 := Uq.specMonomial_mul_sub_mem P.finite P.isGoodValue P.longest (p e) (p e')
    have h2 := toSpec_mem_span P.finite P.isGoodValue P.longest
      (P.baseMonomial e * P.baseMonomial e' - c₀ • P.baseMonomial (e + e'))
    rw [show p e + p e' = p (e + e') by simp [p]] at h1
    rw [map_sub, map_mul, map_smul, toSpec_baseMonomial, toSpec_baseMonomial,
      toSpec_baseMonomial] at h2 ⊢
    obtain ⟨b, hb⟩ := Uq.exists_basis_specMonomial P.finite P.isGoodValue P.longest
    simp only [S] at ⊢
    rw [show (Set.range fun f => Uq.specMonomial P.finite P.isGoodValue P.longest (0, 0, f)) =
      b '' Set.range p by rw [hb, ← Set.range_comp]; rfl] at h2
    rw [← hb] at h1 h2 ⊢
    rw [b.mem_span_image] at h1 h2 ⊢
    intro c hc
    obtain ⟨f, rfl⟩ := h2 hc
    refine ⟨f, ?_, rfl⟩
    have hl := h1 hc
    change P.order f < P.order (e + e')
    simp only [order, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.Lex.toLex_lt_toLex]
    rcases hl with hl | ⟨hl, hl' | ⟨-, r, hr, hr'⟩⟩
    · exact Or.inl hl
    · exact absurd hl' (lt_irrefl _)
    · exact Or.inr ⟨hl, r,
        fun s hs => show (f s : ℤ) = ((e + e') s : ℕ) from congrArg Nat.cast (hr s hs),
        show (f r : ℤ) < ((e + e') r : ℕ) by exact_mod_cast hr'⟩
  rw [← Set.image_comp, Finsupp.mem_span_image_iff_linearCombination] at hlow
  obtain ⟨g, hg, hgeq⟩ := hlow
  have h0 : toSpec P.C P.ζ (P.baseMonomial e * P.baseMonomial e' - c₀ • P.baseMonomial (e + e') -
      g.sum fun f a => a • P.baseMonomial f) = 0 := by
    rw [map_sub, map_finsuppSum, sub_eq_zero, ← hgeq, Finsupp.linearCombination_apply]
    simp only [map_smul, toSpec_baseMonomial]
    rfl
  have h1 := P.proj_twist_eq_zero_iff.2 h0
  choose a ha using P.exists_twist_baseMonomial
  have hm : ∀ f, P.baseMonomial f ∈
      freePiece k (∑ r, f r • fun i => (P.rootDegree r i : ℤ)) := fun f =>
    prod_ofFn_mem_freePiece fun r => pow_mem_freePiece (P.baseRootVector_mem r) (f r)
  simp only [map_sub, map_smul, map_finsuppSum, twist_mul_of_mem (hm e) (hm e'), ha,
    smul_mul_smul_comm, smul_smul, ← P.basis_apply, sub_eq_zero] at h1
  set B := bichar P.gamma (∑ r, e r • fun i => (P.rootDegree r i : ℤ))
    (∑ r, e' r • fun i => (P.rootDegree r i : ℤ)) * ((a e : k) * (a e' : k)) with hB
  have hB0 : B ≠ 0 := mul_ne_zero (bichar_ne_zero P.gamma_ne_zero _ _)
    (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
  refine ⟨B⁻¹ * (c₀ * a (e + e')),
    mul_ne_zero (inv_ne_zero hB0) (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)), ?_⟩
  have hkey : P.proj (P.monomial e * P.monomial e') - (B⁻¹ * (c₀ * a (e + e'))) • P.basis (e + e') =
      B⁻¹ • g.sum fun f b => (b * (a f : k)) • P.basis f := by
    rw [← h1, smul_sub, inv_smul_smul₀ hB0, smul_smul]
  rw [hkey]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun f hf =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hg hf, rfl⟩))

/-- The power of a root vector that is normal. -/
def z (r : Fin P.w.length) : FreeAlgebra k ι :=
  P.rootVector r ^ P.l

/-- The scaling by which a power commutes with a generator. -/
def zChar (r : Fin P.w.length) (j : ι) : k :=
  ∏ a, P.q a j ^ (P.l * P.rootDegree r a)

/-- A preimage of a power is central in `U_ζ`. -/
theorem toSpec_pow_mem_center (r : Fin P.w.length) :
    toSpec P.C P.ζ (P.baseRootVector r ^ P.l) ∈ Subalgebra.center k
      (Uq.deConciniKacSpecialization k P.C P.ζ) := by
  rw [map_pow, toSpec_baseRootVector]
  exact Uq.lCenter_le_center P.finite P.one_lt P.odd P.coprime P.primitive P.w
    (Uq.rootVector_pow_mem_lCenter_self P.w r).1

/-- **The powers are normal.** -/
theorem z_mul (r : Fin P.w.length) (u : FreeAlgebra k ι) :
    P.proj (P.z r * u) = P.proj (scaleHom (P.zChar r) u * P.z r) := by
  induction u using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes, ← Algebra.commutes]
  | add a b ha hb => simp only [mul_add, map_add, add_mul, ha, hb]
  | mul a b ha hb =>
    rw [map_mul (scaleHom _), ← mul_assoc, map_mul P.proj, ha, map_mul P.proj (scaleHom _ a),
      mul_assoc, ← map_mul P.proj, hb, ← map_mul P.proj, ← mul_assoc]
  | grade1 i =>
    obtain ⟨c, hc⟩ := exists_twist_pow P.gamma_ne_zero (P.baseRootVector_mem r) P.l
    have hmem := pow_mem_freePiece (P.baseRootVector_mem r) P.l
    have h0 : toSpec P.C P.ζ (P.baseRootVector r ^ P.l * FreeAlgebra.ι k i -
        FreeAlgebra.ι k i * P.baseRootVector r ^ P.l) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact (Subalgebra.mem_center_iff.1 (P.toSpec_pow_mem_center r) _).symm
    have h := P.proj_twist_eq_zero_iff.2 h0
    rw [map_sub, twist_mul_ι, twist_ι_mul, twist_scaleHom, hc, map_smul, map_smul,
      show twist P.gamma (P.baseRootVector r) = P.rootVector r from rfl,
      scaleHom_of_mem _ (pow_mem_freePiece (P.rootVector_mem r) P.l),
      scaleHom_of_mem _ (pow_mem_freePiece (P.rootVector_mem r) P.l), smul_smul, smul_smul,
      smul_mul_assoc, mul_smul_comm, map_sub, map_smul, map_smul, sub_eq_zero] at h
    simp only [Pi.smul_apply, nsmul_eq_mul, ← Nat.cast_mul, zpow_natCast] at h
    have key : P.zChar r i * ∏ a, P.gamma a i ^ (P.l * P.rootDegree r a) =
        ∏ a, P.gamma i a ^ (P.l * P.rootDegree r a) := by
      rw [zChar, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← mul_pow, P.q_mul_gamma, mul_pow, pow_mul (baseBraiding P.C P.ζ a i),
        P.base_pow_eq_one, one_pow, one_mul]
    rw [← key] at h
    rw [scaleHom_ι, smul_mul_assoc, map_smul]
    refine smul_right_injective _ (r := (c : k) * ∏ a, P.gamma a i ^ (P.l * P.rootDegree r a))
      (mul_ne_zero (Units.ne_zero _) (Finset.prod_ne_zero_iff.2 fun a _ =>
        pow_ne_zero _ (P.gamma_ne_zero a i))) ?_
    simp only [smul_smul, z]
    rw [h]
    congr 1
    ring

/-- The right derivations kill the preimage of a power in `U_ζ`, the left ones as well. -/
theorem toSpec_derivations_pow (r : Fin P.w.length) (i : ι) :
    toSpec P.C P.ζ (rightD (baseBraiding P.C P.ζ) i (P.baseRootVector r ^ P.l)) = 0 ∧
      toSpec P.C P.ζ (leftD (baseBraiding P.C P.ζ) i (P.baseRootVector r ^ P.l)) = 0 := by
  obtain ⟨h1, h2⟩ := toSpec_derivations_eq_zero P.finite P.isGoodValue P.longest
    (P.toSpec_pow_mem_center r) i
  refine ⟨?_, h2⟩
  have hiff := fun x =>
    toSpec_eq_zero_iff (x := x) P.finite P.one_lt P.odd P.coprime P.primitive P.isolated
  have h3 := serreMk_scaleHom_eq_zero (baseBraiding P.C P.ζ i) ((hiff _).1 h1)
  rw [scaleHom_scaleHom, show baseBraiding P.C P.ζ i * (fun j => (baseBraiding P.C P.ζ i j)⁻¹) = 1
    from funext fun j => mul_inv_cancel₀ (baseBraiding_ne_zero i j), scaleHom_one] at h3
  exact (hiff _).2 h3

/-- **The right derivations kill the powers.** -/
theorem rightD_z (r : Fin P.w.length) (i : ι) : P.proj (rightD P.q i (P.z r)) = 0 := by
  obtain ⟨c, hc⟩ := exists_twist_pow P.gamma_ne_zero (P.baseRootVector_mem r) P.l
  have e : P.z r = ((c⁻¹ : kˣ) : k) • twist P.gamma (P.baseRootVector r ^ P.l) := by
    rw [hc, smul_smul, Units.inv_mul, one_smul]; rfl
  rw [e, map_smul, rightD_twist P.q_mul_gamma, twist_scaleHom, map_smul,
    serreMk_scaleHom_eq_zero _ (P.proj_twist_eq_zero_iff.2 (P.toSpec_derivations_pow r i).1),
    smul_zero]

/-- **The left derivations kill the powers.** -/
theorem leftD_z (r : Fin P.w.length) (i : ι) : P.proj (leftD P.q i (P.z r)) = 0 := by
  obtain ⟨c, hc⟩ := exists_twist_pow P.gamma_ne_zero (P.baseRootVector_mem r) P.l
  have e : P.z r = ((c⁻¹ : kˣ) : k) • twist P.gamma (P.baseRootVector r ^ P.l) := by
    rw [hc, smul_smul, Units.inv_mul, one_smul]; rfl
  rw [e, map_smul, leftD_twist P.q_mul_gamma, twist_scaleHom, map_smul,
    serreMk_scaleHom_eq_zero _ (P.proj_twist_eq_zero_iff.2 (P.toSpec_derivations_pow r i).2),
    smul_zero]

end PositiveDatum

end GarsideBaxter.FiniteGeneration.Pointed
