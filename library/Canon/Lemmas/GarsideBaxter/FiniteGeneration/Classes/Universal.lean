import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Coaction
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Exact
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.FiniteOver
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# The universal classes

When the powers of exponent `p ^ r` of the entries of the matrix of a coaction are those of the
identity, the complex of the `r` directions consists of modules, its cycles of degree zero are
trivial, and a cocycle gives a class of the cohomology: composing the classes of the short exact
sequences `0 → Z N → T N → Z (N + 1) → 0` leads down to `Z 0`.  The cocycle
`x(v, (1, 0, …, 0)) ^ (p ^ r)` in degree `2 p ^ (r - 1)`, read at `x(l, 0) ^ (p ^ r)`, gives the
universal class with indices `(v, l)`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Universal.T`, `Z`: the modules.
* `GarsideBaxter.FiniteGeneration.Universal.iterated`: the composed classes.
* `GarsideBaxter.FiniteGeneration.universalClass`: the universal classes.
-/

noncomputable section

universe u

open MvPolynomial CategoryTheory Abelian Limits
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

namespace Universal

variable {k H : Type u} [Field k] [Ring H] [Algebra k H] {O : Type u} [CommRing O]
  [Bialgebra k O] {ι : Type} [Fintype ι] [DecidableEq ι] (c : MatrixCoaction k H O ι)
  (p r : ℕ) [Fact p.Prime] [CharP k p] (m : ℕ)

/-- The action on the forms, place by place. -/
def formsAct : H →ₐ[k] Module.End k (Forms k p ι r) where
  toFun h := LinearMap.pi fun a => c.act (Fin r → Fin p) h ∘ₗ LinearMap.proj a
  map_one' := LinearMap.ext fun f => funext fun a => by simp
  map_mul' g h := LinearMap.ext fun f => funext fun a => by simp
  map_zero' := LinearMap.ext fun f => funext fun a => by simp
  map_add' g h := LinearMap.ext fun f => funext fun a => by simp
  commutes' t := LinearMap.ext fun f => funext fun a => by
    simp [Algebra.algebraMap_eq_smul_one]

/-- The forms as a module over `H`. -/
def FormsModule (_c : MatrixCoaction k H O ι) (p r : ℕ) : Type u :=
  Forms k p ι r

instance : AddCommGroup (FormsModule c p r) :=
  inferInstanceAs (AddCommGroup (Forms k p ι r))

instance : Module k (FormsModule c p r) :=
  inferInstanceAs (Module k (Forms k p ι r))

instance : Module H (FormsModule c p r) :=
  Module.compHom (Forms k p ι r) (formsAct c p r).toRingHom

instance : IsScalarTower k H (FormsModule c p r) :=
  .of_algebraMap_smul fun t f => LinearMap.congr_fun ((formsAct c p r).commutes t) f

/-- The polynomial at a place. -/
def value (a : Fin r → ℕ) : FormsModule c p r →ₗ[k] MvPolynomial (ι × (Fin r → Fin p)) k :=
  LinearMap.proj a

omit [Fact p.Prime] [CharP k p] in
/-- The operators of the directions commute with the action. -/
theorem commute_act_stepOp (l : Fin r) (a : ℕ) (h : H) :
    Commute (c.act (Fin r → Fin p) h) (stepOp k p ι l a) := by
  have h1 : Commute (c.act (Fin r → Fin p) h) (directionOp k p ι l) :=
    c.commute_act_expOp (Fin r → Fin p) p _ _ h
  unfold stepOp
  split_ifs
  exacts [h1, h1.pow_right _]

omit [Fact p.Prime] [CharP k p] in
/-- The differential commutes with the action. -/
theorem differential_formsAct (h : H) (f : Forms k p ι r) :
    differential k p ι r (formsAct c p r h f) = formsAct c p r h (differential k p ι r f) := by
  funext b
  show _ = c.act (Fin r → Fin p) h (differential k p ι r f b)
  rw [differential_apply, differential_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · rw [map_smul (c.act (Fin r → Fin p) h)]
    congr 1
    exact (LinearMap.congr_fun (commute_act_stepOp c p r l _ h).eq _).symm
  · rw [map_zero]

/-- The differential as a map of modules. -/
def differentialHom : FormsModule c p r →ₗ[H] FormsModule c p r where
  toFun := differential k p ι r
  map_add' := map_add _
  map_smul' h f := differential_formsAct c p r h f

/-- The term of degree `N` as a submodule. -/
def termSubmodule (N : ℕ) : Submodule H (FormsModule c p r) where
  carrier := {f | (show Forms k p ι r from f) ∈ term k p ι r m N}
  zero_mem' := Submodule.zero_mem (term k p ι r m N)
  add_mem' := Submodule.add_mem (term k p ι r m N)
  smul_mem' h f hf a := by
    refine ⟨c.isWeightedHomogeneous_act (Fin r → Fin p)
      (fun u => ((1 : ℕ), fun l => (u l : ℕ))) h (hf a).1, fun ha => ?_⟩
    show c.act (Fin r → Fin p) h ((show Forms k p ι r from f) a) = 0
    rw [(hf a).2 ha, map_zero]

/-- The cycles of degree `N`. -/
def cycleSubmodule (N : ℕ) : Submodule H (FormsModule c p r) :=
  termSubmodule c p r m N ⊓ LinearMap.ker (differentialHom c p r)

/-- **The terms.** -/
def T (N : ℕ) : ModuleCat.{u} H :=
  ModuleCat.of H (termSubmodule c p r m N)

/-- **The cycles.** -/
def Z (N : ℕ) : ModuleCat.{u} H :=
  ModuleCat.of H (cycleSubmodule c p r m N)

/-- A term as a form. -/
def form (N : ℕ) : T c p r m N →ₗ[H] FormsModule c p r :=
  (termSubmodule c p r m N).subtype

/-- A cycle as a form. -/
def cycleForm (N : ℕ) : Z c p r m N →ₗ[H] FormsModule c p r :=
  (cycleSubmodule c p r m N).subtype

/-- The inclusion of the cycles. -/
def i (N : ℕ) : Z c p r m N ⟶ T c p r m N :=
  ModuleCat.ofHom (Submodule.inclusion
    (inf_le_left : cycleSubmodule c p r m N ≤ termSubmodule c p r m N))

/-- The map onto the next cycles. -/
def d (N : ℕ) : T c p r m N ⟶ Z c p r m (N + 1) :=
  ModuleCat.ofHom (((differentialHom c p r).comp (termSubmodule c p r m N).subtype).codRestrict
    (cycleSubmodule c p r m (N + 1))
    fun f => ⟨differential_mem_term f.2, differential_differential _⟩)

/-- The differential kills the cycles. -/
theorem i_comp_d (N : ℕ) : i c p r m N ≫ d c p r m N = 0 := by
  ext z
  exact Subtype.ext z.2.2

/-- **The sequences are short exact.** -/
theorem shortExact (N : ℕ) :
    (ShortComplex.mk (i c p r m N) (d c p r m N) (i_comp_d c p r m N)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun f => ?_
    refine ⟨fun hf => ⟨⟨f.1, f.2, congrArg Subtype.val hf⟩, Subtype.ext rfl⟩, ?_⟩
    rintro ⟨z, rfl⟩
    exact Subtype.ext z.2.2
  · exact (ModuleCat.mono_iff_injective _).2 (Submodule.inclusion_injective inf_le_left)
  · refine (ModuleCat.epi_iff_surjective _).2 fun z => ?_
    obtain ⟨g, hg, e⟩ := exists_differential_eq z.2.1 z.2.2
    exact ⟨⟨g, hg⟩, Subtype.ext e⟩

/-- The class of a short exact sequence. -/
def connecting (N : ℕ) : Ext.{u} (Z c p r m (N + 1)) (Z c p r m N) 1 :=
  (shortExact c p r m N).extClass

/-- **The composed classes.** -/
def iterated : ∀ N, Ext.{u} (Z c p r m N) (Z c p r m 0) N
  | 0 => Ext.mk₀ (𝟙 _)
  | N + 1 => (connecting c p r m N).comp (iterated N) (add_comm 1 N)

/-- The composed class of length zero is the identity. -/
theorem iterated_zero : iterated c p r m 0 = Ext.mk₀ (𝟙 _) :=
  rfl

/-- The composed classes grow by one connecting class. -/
theorem iterated_succ (N : ℕ) :
    iterated c p r m (N + 1) = (connecting c p r m N).comp (iterated c p r m N) (add_comm 1 N) :=
  rfl

end Universal

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {O : Type u} [CommRing O]
  [Bialgebra k O] {ι : Type} [Fintype ι] [DecidableEq ι] (c : MatrixCoaction k H O ι)
  (p r : ℕ) [Fact p.Prime] [CharP k p] (m : ℕ)

/-- The functionals restrict to the counit at the unit of `O`. -/
def MatrixCoaction.IsUnital : Prop :=
  ∀ h : H, c.functional h 1 = Coalgebra.counit (R := k) h

variable (hc : c.IsUnital)
  (hg : ∀ a b, c.matrix a b ^ p ^ r = (1 : Matrix ι ι O) a b)

include hc hg in
/-- The powers of exponent `p ^ r` of the polynomials are fixed by `H`. -/
theorem act_expand (h : H) (f : MvPolynomial (ι × (Fin r → Fin p)) k) :
    c.act (Fin r → Fin p) h (expand (p ^ r) f) =
      Coalgebra.counit (R := k) h • expand (p ^ r) f := by
  rw [MatrixCoaction.act_apply]
  nth_rw 1 [← mul_one (expand (p ^ r) f)]
  rw [Substitution.op_mul_of_fixed _ _ (c.subst_eq_map (Fin r → Fin p) p r hg (expand (p ^ r))
    (fun x => expand_X _ x) f), Substitution.op_apply, map_one, ← C_1, C_apply,
    Substitution.coeffMap_monomial, ← C_apply]
  show expand (p ^ r) f * C (c.functional h 1) = _
  rw [hc h, mul_comm, C_mul']

omit [Fintype ι] [DecidableEq ι] [CharP k p] in
/-- `frobeniusPower` takes values in the powers of exponent `p ^ r`. -/
theorem frobeniusPower_eq_expand (q : MvPolynomial ι k) :
    frobeniusPower k p ι r q =
      expand (p ^ r) (rename (fun i => (i, fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)) q) := by
  have h : frobeniusPower k p ι r = (expand (p ^ r)).comp
      (rename fun i => (i, fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)) :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h q

include hc hg in
/-- **The cycles of degree zero are trivial.** -/
theorem smul_Z_zero (h : H) (z : Universal.Z c p r m 0) :
    h • z = Coalgebra.counit (R := k) h • z := by
  obtain ⟨q, -, e⟩ := exists_eq_frobeniusPower z.2.1 z.2.2
  refine Subtype.ext (funext fun a => ?_)
  show c.act (Fin r → Fin p) h ((show Forms k p ι r from z.1) a) =
    (algebraMap k H (Coalgebra.counit (R := k) h) • z.1 : Universal.FormsModule c p r) a
  rw [show (algebraMap k H (Coalgebra.counit (R := k) h) • z.1 : Universal.FormsModule c p r) =
    Coalgebra.counit (R := k) h • z.1 from algebraMap_smul H _ _]
  show _ = Coalgebra.counit (R := k) h • (show Forms k p ι r from z.1) a
  rw [e]
  dsimp only
  split_ifs
  · rw [frobeniusPower_eq_expand, act_expand c p r hc hg]
  · rw [map_zero, smul_zero]

/-- The coefficient of `x(l, 0) ^ (p ^ r m)` at the place `0` of a cycle, as a map of modules. -/
def coefficientHom (l : ι) : Universal.Z c p r m 0 ⟶ Bialgebra.trivialModule k H :=
  let f : Universal.Z c p r m 0 →ₗ[k] Bialgebra.trivialModule k H :=
    (Bialgebra.trivialModuleEquiv k H).symm.toLinearMap ∘ₗ
      (MvPolynomial.lcoeff k
        (Finsupp.single (l, fun _ => ⟨0, (Fact.out : p.Prime).pos⟩) (p ^ r * m))) ∘ₗ
      Universal.value c p r 0 ∘ₗ (Universal.cycleForm c p r m 0).restrictScalars k
  ModuleCat.ofHom (X := ↥(Universal.cycleSubmodule c p r m 0))
    (Y := Bialgebra.trivialModule k H)
    { toFun := f
      map_add' := map_add f
      map_smul' := fun h z => by
        refine (congrArg f (smul_Z_zero c p r m hc hg h z)).trans ((map_smul f _ _).trans ?_)
        refine (Bialgebra.trivialModuleEquiv k H).injective ?_
        rw [RingHom.id_apply]
        refine ((Bialgebra.trivialModuleEquiv k H).map_smul _ _).trans ?_
        exact (smul_eq_mul _ _).trans (Bialgebra.trivialModuleEquiv_smul h (f z)).symm }

/-- The value of the coefficient map. -/
theorem coefficientHom_apply (l : ι) (z : Universal.Z c p r m 0) :
    Bialgebra.trivialModuleEquiv k H (coefficientHom c p r m hc hg l z) =
      coeff (Finsupp.single (l, fun _ => ⟨0, (Fact.out : p.Prime).pos⟩) (p ^ r * m))
        (Universal.value c p r 0 (Universal.cycleForm c p r m 0 z)) :=
  (Bialgebra.trivialModuleEquiv k H).apply_symm_apply _

/-- The map from the trivial module given by a fixed element. -/
def homOfFixed {M : ModuleCat.{u} H} (z : M)
    (hz : ∀ h : H, h • z = Coalgebra.counit (R := k) h • z) :
    Bialgebra.trivialModule k H ⟶ M :=
  ModuleCat.ofHom (X := Bialgebra.trivialModule k H) (Y := M)
    { toFun := fun t => Bialgebra.trivialModuleEquiv k H t • z
      map_add' := fun s t => by rw [map_add, add_smul]
      map_smul' := fun h t => (congrArg (· • z) (Bialgebra.trivialModuleEquiv_smul h t)).trans (by
        rw [RingHom.id_apply, smul_comm h, hz, smul_smul, mul_comm]) }

section Cocycle

variable (hr : 0 < r)

/-- The variable of the cocycle. -/
def cocycleVariable (v : ι) : ι × (Fin r → Fin p) :=
  (v, Function.update (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩) ⟨0, hr⟩
    ⟨1, (Fact.out : p.Prime).one_lt⟩)

/-- The place of the cocycle. -/
def cocyclePlace : Fin r → ℕ :=
  Pi.single ⟨0, hr⟩ (2 * (p ^ (r - 1) * m))

/-- The cocycle `x(v, (1, 0, …, 0)) ^ (p ^ r m)`. -/
def cocycleForm (v : ι) : Forms k p ι r :=
  Pi.single (cocyclePlace p r m hr) (expand (p ^ r) (X (cocycleVariable p r hr v) ^ m))

omit [Fintype ι] [DecidableEq ι] [CharP k p] in
/-- The cocycle lies in the term of degree `2 p ^ (r - 1) m`. -/
theorem cocycleForm_mem_term (v : ι) :
    cocycleForm (k := k) p r m hr v ∈ term k p ι r m (2 * (p ^ (r - 1) * m)) := by
  intro a
  by_cases ha : a = cocyclePlace p r m hr
  · subst ha
    rw [cocycleForm, Pi.single_eq_same]
    refine ⟨?_, fun h => absurd (by simp [cocyclePlace]) h⟩
    have hpow : p ^ r = p * p ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
    have hwt : pieceWeight p m (cocyclePlace p r m hr) =
        (p ^ r * m) • variableWeight p ι (cocycleVariable p r hr v) := by
      refine Prod.ext (by simp [pieceWeight, variableWeight]) (funext fun l => ?_)
      by_cases hl : l = ⟨0, hr⟩
      · subst hl
        simp [pieceWeight, variableWeight, cocycleVariable, cocyclePlace, position, hpow]
        ring
      · simp [pieceWeight, variableWeight, cocycleVariable, cocyclePlace, position, hl]
    rw [hwt, map_pow, expand_X, ← pow_mul]
    exact (isWeightedHomogeneous_X k _ _).pow _
  · rw [cocycleForm, Pi.single_eq_of_ne ha]
    exact ⟨isWeightedHomogeneous_zero k _ _, fun _ => rfl⟩

/-- The operators of the directions kill the powers of exponent `p ^ r`. -/
theorem directionOp_expand (l : Fin r) (f : MvPolynomial (ι × (Fin r → Fin p)) k) :
    directionOp k p ι l (expand (p ^ r) f) = 0 := by
  classical
  let φ : Polynomial k →ₐ[k] Polynomial k := Polynomial.aeval (Polynomial.X ^ p ^ r)
  have hp := (Fact.out : p.Prime).pos
  have hφ : ∀ n : ℕ, φ (Polynomial.X ^ n) = (Polynomial.X ^ p ^ r) ^ n := fun n => by
    rw [map_pow]
    exact congrArg (· ^ n) (Polynomial.aeval_X _)
  have hlc : Polynomial.lcoeff k (p ^ (l : ℕ)) ∘ₗ φ.toLinearMap = 0 := by
    refine LinearMap.ext fun q => ?_
    show (Polynomial.expand k (p ^ r) q).coeff _ = 0
    rw [Polynomial.coeff_expand (pow_pos hp r), if_neg]
    exact fun h => (Nat.le_of_dvd (pow_pos hp _) h).not_gt
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt l.isLt)
  rw [directionOp, expOp]
  refine (Substitution.op_comm_algHom (expand (p ^ r)) _
    (expMat p (variableShift k p ι l) Polynomial.X) φ (fun x => ?_) _ f).trans ?_
  · have : CharP (MvPolynomial (ι × (Fin r → Fin p)) (Polynomial k)) p :=
      charP_of_injective_algebraMap
        (algebraMap k (MvPolynomial (ι × (Fin r → Fin p)) (Polynomial k))).injective p
    rw [expand_X, map_pow, Substitution.subst_X, ← iterateFrobenius_def, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [iterateFrobenius_def, mul_pow, ← C.map_pow, expand_X]
    simp only [map_pow, map_X]
    rw [← C.map_pow,
      expMat_variableShift, apply_ite φ, map_zero, map_smul, hφ, ite_pow,
      zero_pow (pow_pos hp r).ne', _root_.smul_pow, ← pow_mul, ← pow_mul, mul_comm (p ^ r),
      inv_pow]
    congr 3
    refine congrArg (fun t : k => t⁻¹ • _) ?_
    exact map_natCast (iterateFrobenius k p r) _
  · rw [hlc, Substitution.op_apply]
    refine (congrArg (expand (p ^ r)) ?_).trans (map_zero _)
    ext
    rfl

/-- The cocycle is killed by the differential. -/
theorem differential_cocycleForm (v : ι) :
    differential k p ι r (cocycleForm p r m hr v) = 0 := by
  funext b
  rw [differential_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs with hb
  · by_cases h : Function.update b l (b l - 1) = cocyclePlace p r m hr
    · rw [h, cocycleForm, Pi.single_eq_same]
      have hp1 : stepOp k p ι l (b l - 1) (expand (p ^ r) (X (cocycleVariable p r hr v) ^ m)) =
          0 := by
        obtain ⟨n, hn⟩ : ∃ n, p - 1 = n + 1 :=
          ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
        unfold stepOp
        split_ifs
        · exact directionOp_expand p r l _
        · rw [hn, pow_succ, Module.End.mul_apply, directionOp_expand, map_zero]
      rw [hp1, smul_zero]
    · rw [cocycleForm, Pi.single_eq_of_ne h, map_zero, smul_zero]
  · rfl

/-- The cocycle as an element of the cycles. -/
def cocycle (v : ι) : Universal.Z c p r m (2 * (p ^ (r - 1) * m)) :=
  ⟨cocycleForm p r m hr v, cocycleForm_mem_term p r m hr v, differential_cocycleForm p r m hr v⟩

include hc hg in
/-- The cocycle is fixed by the action. -/
theorem smul_cocycle (v : ι) (h : H) :
    h • cocycle c p r m hr v = Coalgebra.counit (R := k) h • cocycle c p r m hr v := by
  refine Subtype.ext (funext fun a => ?_)
  show c.act (Fin r → Fin p) h (cocycleForm p r m hr v a) =
    (algebraMap k H (Coalgebra.counit (R := k) h) • (cocycle c p r m hr v).1 :
      Universal.FormsModule c p r) a
  rw [show (algebraMap k H (Coalgebra.counit (R := k) h) • (cocycle c p r m hr v).1 :
      Universal.FormsModule c p r) = Coalgebra.counit (R := k) h • (cocycle c p r m hr v).1
    from algebraMap_smul H _ _]
  show _ = Coalgebra.counit (R := k) h • cocycleForm p r m hr v a
  by_cases ha : a = cocyclePlace p r m hr
  · rw [ha, cocycleForm, Pi.single_eq_same]
    exact act_expand c p r hc hg h _
  · rw [cocycleForm, Pi.single_eq_of_ne ha, map_zero, smul_zero]

/-- The map of the trivial module onto the cocycle. -/
def cocycleHom (v : ι) :
    Bialgebra.trivialModule k H ⟶ Universal.Z c p r m (2 * (p ^ (r - 1) * m)) :=
  homOfFixed (cocycle c p r m hr v) (smul_cocycle c p r m hc hg hr v)

/-- **The universal class** with the indices `(v, l)`, of degree `2 p ^ (r - 1)`. -/
def universalClass (v l : ι) : EvenClass k H :=
  ⟨2 * (p ^ (r - 1) * 1), ⟨p ^ (r - 1) * 1, by ring⟩,
    ((Ext.mk₀ (cocycleHom c p r 1 hc hg hr v)).comp
      (Universal.iterated c p r 1 (2 * (p ^ (r - 1) * 1))) (zero_add _)).comp
        (Ext.mk₀ (coefficientHom c p r 1 hc hg l)) (add_zero _)⟩

end Cocycle

end GarsideBaxter.FiniteGeneration
