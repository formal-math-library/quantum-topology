import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# An ordinary algebra extended by a complex of modules

For a commutative algebra `T` and a complex `C` of `T`-modules in nonnegative degrees the algebra
`T ⊕ C` with `T` in degree zero, square-zero, with the differential of `C`, is a commutative dg
algebra, functorial in chain maps that are semilinear along maps of algebras.

## Main definitions

* `LanglandsSpectral.complexExtension`: the algebra.
* `LanglandsSpectral.complexExtensionMap`, `LanglandsSpectral.complexExtensionFst`: the maps.
* `LanglandsSpectral.complexExtensionFunctor`: the functor of complexes over one algebra.
-/

universe u

open CategoryTheory DirectSum TrivSqZeroExt

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k] {T : Type u} [CommRing T] [Algebra k T]
  (C : ChainComplex (ModuleCat.{u} T) ℕ)

/-- The sum of the degrees of a complex of `T`-modules. -/
def ComplexTotal : Type u :=
  ⨁ n, C.X n

namespace ComplexTotal

instance : AddCommGroup (ComplexTotal C) :=
  inferInstanceAs (AddCommGroup (⨁ n, C.X n))

instance : Module T (ComplexTotal C) :=
  inferInstanceAs (Module T (⨁ n, C.X n))

instance : Module k (ComplexTotal C) :=
  Module.compHom _ (algebraMap k T)

instance : Module Tᵐᵒᵖ (ComplexTotal C) :=
  Module.compHom _ ((RingHom.id T).fromOpposite fun x y => mul_comm x y)

instance : IsCentralScalar T (ComplexTotal C) := ⟨fun _ _ => rfl⟩

instance : IsScalarTower k T (ComplexTotal C) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable {C}

/-- The summand of degree `n`. -/
def of (n : ℕ) : C.X n →ₗ[T] ComplexTotal C :=
  DirectSum.lof T ℕ (fun n => C.X n) n

/-- The value in degree `n`. -/
def component (n : ℕ) : ComplexTotal C →ₗ[T] C.X n :=
  DirectSum.component T ℕ (fun n => C.X n) n

/-- The value of a summand in its degree. -/
@[simp]
theorem component_of (n : ℕ) (c : C.X n) : component n (of n c) = c :=
  DirectSum.component.lof_self T (M := fun n => C.X n) n c

/-- The value of a summand in another degree. -/
theorem component_of_ne {m n : ℕ} (h : m ≠ n) (c : C.X m) :
    component n (of m c) = 0 :=
  DFinsupp.single_eq_of_ne h.symm

/-- Elements with equal values are equal. -/
theorem ext {x y : ComplexTotal C} (h : ∀ n, component n x = component n y) : x = y :=
  DirectSum.ext_component T h

/-- Induction over the summands. -/
theorem induction_on {P : ComplexTotal C → Prop} (x : ComplexTotal C) (h₀ : P 0)
    (hof : ∀ n c, P (of n c)) (hadd : ∀ x y, P x → P y → P (x + y)) : P x :=
  DirectSum.induction_on x h₀ hof hadd

variable (C)

/-- The differential, summand by summand. -/
def dOf : ∀ n, C.X n →ₗ[T] ComplexTotal C
  | 0 => 0
  | n + 1 => (of n).comp (C.d (n + 1) n).hom

/-- The differential of the sum. -/
def d : ComplexTotal C →ₗ[T] ComplexTotal C :=
  DirectSum.toModule T ℕ _ (dOf C)

variable {C}

/-- The differential on a summand. -/
@[simp]
theorem d_of (n : ℕ) (c : C.X n) : d C (of n c) = dOf C n c :=
  DirectSum.toModule_lof T (M := fun n => C.X n) (φ := dOf C) n c

/-- The values of the differential. -/
theorem component_d (n : ℕ) (x : ComplexTotal C) :
    component n (d C x) = (C.d (n + 1) n).hom (component (n + 1) x) := by
  induction x using induction_on with
  | h₀ => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hof m c =>
    rw [d_of]
    cases m with
    | zero => simp [dOf, component_of_ne (Nat.succ_ne_zero n).symm]
    | succ m =>
      by_cases h : m = n
      · subst h; simp [dOf]
      · simp [dOf, component_of_ne h, component_of_ne (mt Nat.succ.inj h)]

/-- The differential squares to zero. -/
theorem d_d (x : ComplexTotal C) : d C (d C x) = 0 :=
  ext fun n => by
    rw [component_d, component_d, map_zero]
    exact congrArg (fun f => f.hom (component (n + 1 + 1) x)) (C.d_comp_d (n + 1 + 1) (n + 1) n)

end ComplexTotal

open ComplexTotal (component)

/-- The elements of degree `n`. -/
def complexDeg (n : ℤ) : Submodule k (TrivSqZeroExt T (ComplexTotal C)) where
  carrier := {x | (n ≠ 0 → x.fst = 0) ∧ ∀ i : ℕ, (i : ℤ) ≠ n → component i x.snd = 0}
  zero_mem' := ⟨fun _ => rfl, fun _ _ => map_zero _⟩
  add_mem' {x y} hx hy := ⟨fun h => by simp [hx.1 h, hy.1 h], fun i h => by
    rw [snd_add, map_add, hx.2 i h, hy.2 i h, add_zero]⟩
  smul_mem' c x hx := ⟨fun h => by simp [hx.1 h], fun i h => by
    rw [snd_smul, ← algebraMap_smul T c x.snd, LinearMap.map_smul, hx.2 i h, smul_zero]⟩

instance complexDeg.gradedMonoid : SetLike.GradedMonoid (complexDeg k C) where
  one_mem := ⟨fun h => absurd rfl h, fun _ _ => map_zero _⟩
  mul_mem m n x y hx hy := by
    refine ⟨fun h => ?_, fun i h => ?_⟩
    · rw [fst_mul]
      by_cases hm : m = 0
      · rw [hy.1 (by omega), mul_zero]
      · rw [hx.1 hm, zero_mul]
    · rw [snd_mul, op_smul_eq_smul, map_add, LinearMap.map_smul, LinearMap.map_smul]
      have e₁ : x.fst • component i y.snd = 0 := by
        by_cases hm : m = 0
        · rw [hy.2 i (by omega), smul_zero]
        · rw [hx.1 hm, zero_smul]
      have e₂ : y.fst • component i x.snd = 0 := by
        by_cases hn : n = 0
        · rw [hx.2 i (by omega), smul_zero]
        · rw [hy.1 hn, zero_smul]
      rw [e₁, e₂, add_zero]

variable {k C} in
/-- The base part lies in degree zero. -/
theorem inl_mem_complexDeg (t : T) :
    (inl t : TrivSqZeroExt T (ComplexTotal C)) ∈ complexDeg k C 0 :=
  ⟨fun h => absurd rfl h, fun _ _ => by rw [snd_inl, map_zero]⟩

variable {k C} in
/-- The summand of degree `n` lies in degree `n`. -/
theorem inr_of_mem_complexDeg (n : ℕ) (c : C.X n) :
    (inr (ComplexTotal.of n c) : TrivSqZeroExt T (ComplexTotal C)) ∈ complexDeg k C n :=
  ⟨fun _ => fst_inr _ _, fun i h => by
    rw [snd_inr, ComplexTotal.component_of_ne (fun e => h (by rw [e]))]⟩

/-- The degrees of the extension by a complex decompose it. -/
theorem isInternal_complexDeg : DirectSum.IsInternal (complexDeg k C) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    let P : Submodule k (TrivSqZeroExt T (ComplexTotal C)) :=
      { carrier := {y | (n = 0 → y.fst = 0) ∧ ∀ i : ℕ, (i : ℤ) = n → component i y.snd = 0}
        zero_mem' := ⟨fun _ => rfl, fun _ _ => map_zero _⟩
        add_mem' := fun hx hy => ⟨fun h => by simp [hx.1 h, hy.1 h], fun i h => by
          rw [snd_add, map_add, hx.2 i h, hy.2 i h, add_zero]⟩
        smul_mem' := fun c y hy => ⟨fun h => by simp [hy.1 h], fun i h => by
          rw [snd_smul, ← algebraMap_smul T c y.snd, LinearMap.map_smul, hy.2 i h, smul_zero]⟩ }
    have hle : (⨆ (m) (_ : m ≠ n), complexDeg k C m) ≤ P :=
      iSup₂_le fun m hm y hy =>
        ⟨fun h => hy.1 (h ▸ hm), fun i h => hy.2 i fun e => hm (e.symm.trans h)⟩
    obtain ⟨h₁, h₂⟩ := hle hx'
    refine TrivSqZeroExt.ext ?_ (ComplexTotal.ext fun i => ?_)
    · exact (em (n = 0)).elim h₁ hx.1
    · rw [snd_zero, map_zero]
      exact (em ((i : ℤ) = n)).elim (h₂ i) (hx.2 i)
  · refine Submodule.eq_top_iff'.2 fun x => ?_
    rw [← inl_fst_add_inr_snd_eq x]
    refine add_mem (Submodule.mem_iSup_of_mem 0 (inl_mem_complexDeg _)) ?_
    induction x.snd using ComplexTotal.induction_on with
    | h₀ => rw [inr_zero]; exact zero_mem _
    | hadd y z hy hz => rw [inr_add]; exact add_mem hy hz
    | hof n c => exact Submodule.mem_iSup_of_mem (n : ℤ) (inr_of_mem_complexDeg n c)

instance complexDeg.gradedAlgebra : GradedAlgebra (complexDeg k C) :=
  { complexDeg.gradedMonoid k C with
    toDecomposition := (isInternal_complexDeg k C).chooseDecomposition }

/-- The differential of `T ⊕ C`. -/
def complexDifferential :
    TrivSqZeroExt T (ComplexTotal C) →ₗ[k] TrivSqZeroExt T (ComplexTotal C) where
  toFun x := inr (ComplexTotal.d C x.snd)
  map_add' x y := by rw [snd_add, map_add, inr_add]
  map_smul' c x := by
    rw [snd_smul, ← algebraMap_smul T c x.snd, LinearMap.map_smul, algebraMap_smul, inr_smul]
    rfl

/-- `T ⊕ C`, square-zero with the differential of `C`, as a commutative dg algebra. -/
def complexExtension : CommDGAlgCat.{u} k where
  obj :=
    { carrier := TrivSqZeroExt T (ComplexTotal C)
      deg := complexDeg k C
      d := complexDifferential k C
      d_mem := fun {n x} hx => ⟨fun _ => fst_inr _ _, fun i h => by
        show component i (inr (M := ComplexTotal C) (ComplexTotal.d C x.snd)).snd = 0
        rw [snd_inr, ComplexTotal.component_d, hx.2 (i + 1) (by push_cast; omega), map_zero]⟩
      d_d := fun x => by
        show inr (ComplexTotal.d C (inr (M := ComplexTotal C) _).snd) = 0
        rw [snd_inr, ComplexTotal.d_d, inr_zero]
      d_mul := fun {m x} y hx => by
        show inr (ComplexTotal.d C (x * y).snd) =
          inr (ComplexTotal.d C x.snd) * y + (m.negOnePow : ℤ) •
            (x * inr (ComplexTotal.d C y.snd))
        refine TrivSqZeroExt.ext (by simp) ?_
        simp only [snd_inr, snd_mul, op_smul_eq_smul, map_add, LinearMap.map_smul, snd_add,
          snd_smul, fst_inr, zero_smul, zero_add, add_zero]
        by_cases hm : m = 0
        · subst hm
          rw [Int.negOnePow_zero, Units.val_one, one_smul, add_comm]
        · simp [hx.1 hm] }
  property := fun {m n} x y hx hy => by
    rw [mul_comm x y]
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    · have e : y * x = 0 := by
        ext <;> simp [hx.1 hm, hy.1 hn]
      rw [e, smul_zero]

/-- The algebra is connective. -/
theorem complexExtension_connective :
    ∀ i < 0, (complexExtension k C).obj.deg i = ⊥ := fun i hi =>
  (Submodule.eq_bot_iff _).2 fun x hx => TrivSqZeroExt.ext (hx.1 hi.ne)
    (ComplexTotal.ext fun j => (hx.2 j (by omega)).trans (map_zero _).symm)

variable {k C} {T' : Type u} [CommRing T'] [Algebra k T'] {C' : ChainComplex (ModuleCat.{u} T') ℕ}
  (φ : T →ₐ[k] T') (f : ∀ n, C.X n →+ C'.X n) (hf : ∀ n t c, f n (t • c) = φ t • f n c)
  (hd : ∀ n c, f n ((C.d (n + 1) n).hom c) = (C'.d (n + 1) n).hom (f (n + 1) c))

/-- A semilinear map of complexes on the sums. -/
def totalMap : ComplexTotal C →+ ComplexTotal C' :=
  DirectSum.toAddMonoid fun n => (ComplexTotal.of n).toAddMonoidHom.comp (f n)

/-- The map of sums on a summand. -/
@[simp]
theorem totalMap_of (n : ℕ) (c : C.X n) :
    totalMap f (ComplexTotal.of n c) = ComplexTotal.of n (f n c) :=
  DirectSum.toAddMonoid_of (β := fun n => C.X n) _ n c

/-- The values of the map of sums. -/
theorem component_totalMap (n : ℕ) (x : ComplexTotal C) :
    component n (totalMap f x) = f n (component n x) := by
  induction x using ComplexTotal.induction_on with
  | h₀ => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hof m c =>
    by_cases h : m = n
    · subst h; simp
    · simp [ComplexTotal.component_of_ne h]

include hf in
/-- The map of sums is semilinear. -/
theorem totalMap_smul (t : T) (x : ComplexTotal C) :
    totalMap f (t • x) = φ t • totalMap f x :=
  ComplexTotal.ext fun n => by
    rw [component_totalMap, LinearMap.map_smul, hf, LinearMap.map_smul, component_totalMap]

include hd in
/-- The map of sums commutes with the differentials. -/
theorem totalMap_d (x : ComplexTotal C) :
    totalMap f (ComplexTotal.d C x) = ComplexTotal.d C' (totalMap f x) :=
  ComplexTotal.ext fun n => by
    rw [component_totalMap, ComplexTotal.component_d, hd, ComplexTotal.component_d,
      component_totalMap]

/-- The map of underlying algebras. -/
def complexAlgHom : TrivSqZeroExt T (ComplexTotal C) →ₐ[k] TrivSqZeroExt T' (ComplexTotal C') :=
  AlgHom.ofLinearMap
    { toFun := fun x => inl (φ x.fst) + inr (totalMap f x.snd)
      map_add' := fun x y => TrivSqZeroExt.ext (by simp) (by simp)
      map_smul' := fun c x => TrivSqZeroExt.ext (by simp) (by
        simp only [snd_add, snd_inl, snd_inr, zero_add, snd_smul, RingHom.id_apply]
        rw [← algebraMap_smul T c x.snd, totalMap_smul φ f hf, AlgHom.commutes, algebraMap_smul]) }
    (TrivSqZeroExt.ext (by simp) (by simp))
    fun x y => TrivSqZeroExt.ext (by simp) (by simp [totalMap_smul φ f hf])

/-- The first coefficient of an image. -/
@[simp]
theorem fst_complexAlgHom (x : TrivSqZeroExt T (ComplexTotal C)) :
    (complexAlgHom φ f hf x).fst = φ x.fst := by
  simp [complexAlgHom]

/-- The second coefficient of an image. -/
@[simp]
theorem snd_complexAlgHom (x : TrivSqZeroExt T (ComplexTotal C)) :
    (complexAlgHom φ f hf x).snd = totalMap f x.snd := by
  simp [complexAlgHom]

/-- The map `T ⊕ C → T' ⊕ C'` of a semilinear chain map. -/
def complexExtensionMap : complexExtension k C ⟶ complexExtension k C' :=
  ObjectProperty.homMk
    { toAlgHom := complexAlgHom φ f hf
      map_mem := fun {_ x} hx => ⟨fun h => (fst_complexAlgHom φ f hf x).trans
          ((congrArg φ (hx.1 h)).trans (map_zero φ)), fun i h =>
          (congrArg (component i) (snd_complexAlgHom φ f hf x)).trans
            ((component_totalMap f i _).trans ((congrArg (f i) (hx.2 i h)).trans (map_zero _)))⟩
      map_d := fun x => TrivSqZeroExt.ext
        ((fst_complexAlgHom φ f hf _).trans ((congrArg φ (fst_inr _ _)).trans
          ((map_zero φ).trans (fst_inr _ _).symm)))
        ((snd_complexAlgHom φ f hf _).trans ((congrArg _ (snd_inr _ _)).trans
          ((totalMap_d f hd _).trans ((congrArg _ (snd_complexAlgHom φ f hf x).symm).trans
            (snd_inr _ _).symm)))) }

/-- Maps along identities are identities. -/
theorem complexExtensionMap_eq_id (φ : T →ₐ[k] T) (f : ∀ n, C.X n →+ C.X n)
    (hf : ∀ n t c, f n (t • c) = φ t • f n c)
    (hd : ∀ n c, f n ((C.d (n + 1) n).hom c) = (C.d (n + 1) n).hom (f (n + 1) c))
    (hφ : ∀ t, φ t = t) (hf' : ∀ n c, f n c = c) : complexExtensionMap φ f hf hd = 𝟙 _ :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
    TrivSqZeroExt.ext ((fst_complexAlgHom φ f hf x).trans (hφ _))
      (ComplexTotal.ext fun n => (congrArg (component n) (snd_complexAlgHom φ f hf x)).trans
        ((component_totalMap f n _).trans (hf' n _)))))

/-- Maps compose. -/
theorem complexExtensionMap_eq_comp {T'' : Type u} [CommRing T''] [Algebra k T'']
    {C'' : ChainComplex (ModuleCat.{u} T'') ℕ} (φ' : T' →ₐ[k] T'') (f' : ∀ n, C'.X n →+ C''.X n)
    (hf' : ∀ n t c, f' n (t • c) = φ' t • f' n c)
    (hd' : ∀ n c, f' n ((C'.d (n + 1) n).hom c) = (C''.d (n + 1) n).hom (f' (n + 1) c))
    (φ'' : T →ₐ[k] T'') (f'' : ∀ n, C.X n →+ C''.X n)
    (hf'' : ∀ n t c, f'' n (t • c) = φ'' t • f'' n c)
    (hd'' : ∀ n c, f'' n ((C.d (n + 1) n).hom c) = (C''.d (n + 1) n).hom (f'' (n + 1) c))
    (hφ : ∀ t, φ'' t = φ' (φ t)) (hff : ∀ n c, f'' n c = f' n (f n c)) :
    complexExtensionMap φ'' f'' hf'' hd'' =
      complexExtensionMap φ f hf hd ≫ complexExtensionMap φ' f' hf' hd' :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
    TrivSqZeroExt.ext
      ((fst_complexAlgHom φ'' f'' hf'' x).trans ((hφ _).trans
        ((congrArg φ' (fst_complexAlgHom φ f hf x)).symm.trans
          (fst_complexAlgHom φ' f' hf' (complexAlgHom φ f hf x)).symm)))
      (ComplexTotal.ext fun n => (congrArg (component n) (snd_complexAlgHom φ'' f'' hf'' x)).trans
        ((component_totalMap f'' n _).trans ((hff n _).trans
          ((congrArg (f' n) ((congrArg (component n) (snd_complexAlgHom φ f hf x)).trans
            (component_totalMap f n _))).symm.trans
            ((congrArg (component n) (snd_complexAlgHom φ' f' hf' (complexAlgHom φ f hf x))).trans
              (component_totalMap f' n _)).symm))))))

variable (k C) in
/-- The augmentation `T ⊕ C → T`. -/
def complexExtensionFst : complexExtension k C ⟶ CommDGAlgCat.ofAlgebra k T :=
  ObjectProperty.homMk
    { toAlgHom := TrivSqZeroExt.fstHom k T (ComplexTotal C)
      map_mem := fun {m x} hx => by
        rcases eq_or_ne m 0 with rfl | hm
        · exact CommDGAlgCat.mem_degreeZeroDeg_zero _
        · show TrivSqZeroExt.fst x ∈ CommDGAlgCat.degreeZeroDeg k T m
          rw [hx.1 hm]
          exact zero_mem _
      map_d := fun x =>
        fst_inr T (ComplexTotal.d C (x : TrivSqZeroExt T (ComplexTotal C)).snd) }

variable (k) in
/-- The extensions by complexes of `T`-modules, as a functor. -/
def complexExtensionFunctor : ChainComplex (ModuleCat.{u} T) ℕ ⥤ CommDGAlgCat.{u} k where
  obj C := complexExtension k C
  map g := complexExtensionMap (AlgHom.id k T) (fun n => (g.f n).hom.toAddMonoidHom)
    (fun n t c => (g.f n).hom.map_smul t c)
    (fun n c => congrArg (fun h => h.hom c) (g.comm (n + 1) n).symm)
  map_id _ := complexExtensionMap_eq_id _ _ _ _ (fun _ => rfl) fun _ _ => rfl
  map_comp _ _ :=
    complexExtensionMap_eq_comp _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) fun _ _ => rfl

end LanglandsSpectral

end
