import Canon.DerivedGeometry.DG.ModuleTensor
import Canon.DerivedGeometry.DG.TensorProduct

/-!
# The tensor product of two semifree modules

Over a commutative dg algebra `R` the tensor product `E ⊗ F` of two semifree modules is semifree on
the pairs of generators.

## Main definitions

* `FurtherTheory.SemifreeProduct.product E F`, with `pair E F`: the semifree module and its
  comparison with the tensor product of dg modules;
* `FurtherTheory.SemifreeProduct.assoc N E F` and `FurtherTheory.SemifreeProduct.swap E F`: the
  associativity and the symmetry;
* `FurtherTheory.SemifreeProduct.onLeft` and `FurtherTheory.SemifreeProduct.onRight`: the classes
  `a ⊗ 1` and `1 ⊗ a`, for a class `a` of maps with values in `N ⊗ -`.
-/

universe u v

open CategoryTheory DirectSum DerivedGeometry DerivedGeometry.DGModule DerivedGeometry.Twist

namespace FurtherTheory.SemifreeProduct

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} (N : DGModule R.obj)
  (E F : SemifreeModule R.obj)

/-- The differential of a generator. -/
theorem d_gen (i : E.basis) : E.toDGModule.d (E.gen i).val = E.differential i := by
  refine (SemifreeModule.extendD_single _ i 1).trans ?_
  rw [DGAlgCat.d_unit, Finsupp.single_zero, zero_add,
    twist_apply (SetLike.one_mem_graded R.obj.deg), Int.negOnePow_zero, Units.val_one, one_smul,
    one_smul]

/-- Combinations of pairs of generators with coefficients in `R` are combinations of generators of
`F` with coefficients in `E`. -/
noncomputable def curry :
    (F.basis × E.basis →₀ R.obj.carrier) ≃+ (F.basis →₀ E.toDGModule.carrier) :=
  (Finsupp.curryAddEquiv : _ ≃+ (F.basis →₀ E.basis →₀ R.obj.carrier))

theorem curry_smul (c : R.obj.carrier) (x : F.basis × E.basis →₀ R.obj.carrier) :
    curry E F (c • x) = c • curry E F x :=
  Finsupp.ext fun _ => Finsupp.ext fun _ => rfl

theorem curry_single (p : F.basis × E.basis) (c : R.obj.carrier) :
    curry E F (Finsupp.single p c) = c • Finsupp.single p.1 (E.gen p.2).val := by
  refine (Finsupp.curry_single p c).trans ?_
  rw [Finsupp.smul_single]
  refine congrArg (Finsupp.single p.1) ?_
  refine Eq.trans ?_ (Finsupp.smul_single (M := R.obj.carrier) c p.2 1).symm
  rw [smul_eq_mul, mul_one]

/-- The differential of `e_i ⊗ f_j`, as a combination of such elements. -/
noncomputable def differential (p : F.basis × E.basis) : F.basis × E.basis →₀ R.obj.carrier :=
  (curry E F).symm (E.toDGModule.tensorDiff F (Finsupp.single p.1 (E.gen p.2).val))

open scoped Classical in
theorem differential_apply (j l : F.basis) (i m : E.basis) :
    differential E F (j, i) (l, m) = (if j = l then E.differential i m else 0) +
      if i = m then ((E.degree i).negOnePow : ℤ) •
        twistPow R.obj (E.degree i) (F.differential j l) else 0 := by
  have h : differential E F (j, i) (l, m) =
      (show E.basis →₀ R.obj.carrier from
        E.toDGModule.tensorDiff F (Finsupp.single j (E.gen i).val) l) m := rfl
  rw [h, tensorDiff_single j (E.gen i).mem, d_gen]
  change (show E.basis →₀ R.obj.carrier from Finsupp.single j (E.differential i) l) m +
    ((E.degree i).negOnePow : ℤ) • (twistPow R.obj (E.degree i) (F.differential j l) *
      (Finsupp.single i 1 : E.basis →₀ R.obj.carrier) m) = _
  congr 1
  · rw [Finsupp.single_apply]
    split <;> rfl
  · rw [Finsupp.single_apply]
    split <;> simp

/-- The combinations of pairs of generators have the differential of `E ⊗ F`. -/
theorem curry_extendD (x : F.basis × E.basis →₀ R.obj.carrier) :
    curry E F (SemifreeModule.extendD R.obj (differential E F) x) =
      E.toDGModule.tensorDiff F (curry E F x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p c =>
    rw [SemifreeModule.extendD_single, map_add, curry_single, curry_single]
    refine Eq.trans ?_ ((E.toDGModule.tensorSemifree F).d_smul_twist c
      (Finsupp.single p.1 (E.gen p.2).val)).symm
    rw [curry_smul, differential, AddEquiv.apply_symm_apply]
    rfl

/-- The *tensor product* of two semifree modules, semifree on the pairs of generators. -/
noncomputable abbrev product : SemifreeModule R.obj where
  basis := F.basis × E.basis
  degree p := E.degree p.2 + F.degree p.1
  rank p := E.rank p.2 + F.rank p.1
  differential := differential E F
  differential_mem := by
    classical
    rintro ⟨j, i⟩ ⟨l, m⟩
    rw [differential_apply]
    refine add_mem ?_ ?_
    · split
      · next h =>
        subst h
        have := E.differential_mem i m
        rwa [show E.degree i + F.degree j - 1 - (E.degree m + F.degree j) =
          E.degree i - 1 - E.degree m by ring]
      · exact zero_mem _
    · split
      · next h =>
        subst h
        refine zsmul_mem (twistPow_mem _ ?_) _
        have := F.differential_mem j l
        rwa [show E.degree i + F.degree j - 1 - (E.degree i + F.degree l) =
          F.degree j - 1 - F.degree l by ring]
      · exact zero_mem _
  rank_lt := by
    classical
    rintro ⟨j, i⟩ ⟨l, m⟩ h
    rw [differential_apply] at h
    change E.rank m + F.rank l < E.rank i + F.rank j
    by_cases hE : j = l ∧ E.differential i m ≠ 0
    · obtain ⟨rfl, hE⟩ := hE
      exact Nat.add_lt_add_right (E.rank_lt i m hE) _
    by_cases hF : i = m ∧ F.differential j l ≠ 0
    · obtain ⟨rfl, hF⟩ := hF
      exact Nat.add_lt_add_left (F.rank_lt j l hF) _
    refine absurd ?_ h
    rw [not_and_not_right] at hE hF
    have h1 : (if j = l then E.differential i m else 0) = 0 := by
      split
      · next h' => exact hE h'
      · rfl
    have h2 : (if i = m then ((E.degree i).negOnePow : ℤ) •
        twistPow R.obj (E.degree i) (F.differential j l) else 0) = 0 := by
      split
      · next h' => rw [hF h', map_zero, smul_zero]
      · rfl
    rw [h1, h2, add_zero]
  differential_sq p := (curry E F).injective (by
    rw [curry_extendD, differential, AddEquiv.apply_symm_apply, map_zero]
    exact (E.toDGModule.tensorSemifree F).d_d _)

/-- A linear map of degree zero that commutes with the differentials is a cycle. -/
theorem mem_homCycles {M N : DGModule R.obj} {f : M.carrier →+ N.carrier}
    (hdeg : ∀ {n x}, x ∈ M.deg n → f x ∈ N.deg n)
    (hsmul : ∀ (a : R.obj.carrier) (x : M.carrier), f (a • x) = a • f x)
    (hd : ∀ x, N.d (f x) = f (M.d x)) : f ∈ homCycles M N 0 := by
  refine ⟨⟨fun hx => by rw [add_zero]; exact hdeg hx, fun _ x => ?_⟩, AddMonoidHom.ext fun x => ?_⟩
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, hsmul]
  · exact (homD_apply ..).trans (by
      rw [Int.negOnePow_zero, Units.val_one, one_smul, hd, sub_self]; rfl)

/-- The semifree tensor product is the tensor product `E ⊗ F` of dg modules. -/
noncomputable def pair : homCycles (product E F).toDGModule (E.toDGModule.tensorSemifree F) 0 :=
  ⟨(curry E F).toAddMonoidHom, mem_homCycles
    (fun {n} (x : F.basis × E.basis →₀ R.obj.carrier) hx j i => by
      have h := hx (j, i)
      change x (j, i) ∈ R.obj.deg (n - F.degree j - E.degree i)
      rwa [show n - F.degree j - E.degree i = n - (E.degree i + F.degree j) by ring])
    (curry_smul E F) fun x => (curry_extendD E F x).symm⟩

/-- The element `c ⊗ e_i` of `N ⊗ E`. -/
noncomputable def tmul (c : N.carrier) (i : E.basis) : (N.tensorSemifree E).carrier :=
  (Finsupp.single i c : E.basis →₀ N.carrier)

/-- The associativity `N ⊗ (E ⊗ F) = (N ⊗ E) ⊗ F` on elements. -/
noncomputable def assocEquiv : ((product E F).basis →₀ N.carrier) ≃+
    (F.basis →₀ (N.tensorSemifree E).carrier) :=
  (Finsupp.curryAddEquiv : (F.basis × E.basis →₀ N.carrier) ≃+ (F.basis →₀ E.basis →₀ N.carrier))

theorem assocEquiv_single (j : F.basis) (i : E.basis) (c : N.carrier) :
    assocEquiv N E F (Finsupp.single (j, i) c) = Finsupp.single j (tmul N E c i) :=
  Finsupp.curry_single (j, i) c

theorem assocEquiv_tensorDiff (x : (product E F).basis →₀ N.carrier) :
    (N.tensorSemifree E).tensorDiff F (assocEquiv N E F x) =
      assocEquiv N E F (N.tensorDiff (product E F) x) := by
  classical
  induction x using tensor_induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single p m c hc =>
    obtain ⟨j, i⟩ := p
    have hi : tmul N E c i ∈ (N.tensorSemifree E).deg (m + E.degree i) := tensor_single_mem hc rfl
    let y : E.basis →₀ N.carrier :=
      Finsupp.single i (N.d c) + (m.negOnePow : ℤ) • N.rightMulVec m c (E.differential i)
    have hd : (N.tensorSemifree E).d (tmul N E c i) = y := tensorDiff_single i hc
    rw [assocEquiv_single, tensorDiff_single j hi, tensorDiff_single (F := product E F) (j, i) hc,
      hd]
    refine Finsupp.ext fun l => Finsupp.ext fun n => ?_
    change (Finsupp.single j y : F.basis →₀ E.basis →₀ N.carrier) l n +
        ((m + E.degree i).negOnePow : ℤ) • twistPow R.obj (m + E.degree i) (F.differential j l) •
          (Finsupp.single i c : E.basis →₀ N.carrier) n =
      (Finsupp.single (j, i) (N.d c) : F.basis × E.basis →₀ N.carrier) (l, n) +
        (m.negOnePow : ℤ) • twistPow R.obj m (differential E F (j, i) (l, n)) • c
    have hy : y n = (Finsupp.single i (N.d c) : E.basis →₀ N.carrier) n +
      (m.negOnePow : ℤ) • twistPow R.obj m (E.differential i n) • c := rfl
    rw [differential_apply]
    by_cases hj : j = l <;> by_cases hi : i = n
    · subst hj hi
      rw [Finsupp.single_eq_same, hy, Finsupp.single_eq_same, Finsupp.single_eq_same,
        Finsupp.single_eq_same, if_pos rfl, if_pos rfl, map_add, map_zsmul, twistPow_twistPow,
        Int.negOnePow_add, Units.val_mul, add_smul, smul_add, smul_assoc, mul_smul, add_assoc]
    · subst hj
      rw [Finsupp.single_eq_same, hy, Finsupp.single_eq_of_ne' hi, Finsupp.single_eq_of_ne' hi,
        Finsupp.single_eq_of_ne' fun h => hi (congrArg Prod.snd h), if_pos rfl, if_neg hi,
        smul_zero, smul_zero, add_zero, add_zero]
    · subst hi
      rw [Finsupp.single_eq_of_ne' hj, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne' fun h => hj (congrArg Prod.fst h), if_pos rfl, if_neg hj,
        Finsupp.zero_apply, zero_add, zero_add, zero_add, map_zsmul, twistPow_twistPow,
        Int.negOnePow_add, Units.val_mul, smul_assoc, mul_smul]
    · rw [Finsupp.single_eq_of_ne' hj, Finsupp.single_eq_of_ne' hi,
        Finsupp.single_eq_of_ne' fun h => hj (congrArg Prod.fst h), if_neg hi, if_neg hj,
        add_zero, map_zero, zero_smul, smul_zero, smul_zero, smul_zero]
      rfl

theorem assocEquiv_smul (a : R.obj.carrier) (x : (product E F).basis →₀ N.carrier) :
    assocEquiv N E F (a • x) = a • assocEquiv N E F x :=
  Finsupp.ext fun _ => Finsupp.ext fun _ => rfl

/-- The associativity `(N ⊗ E) ⊗ F = N ⊗ (E ⊗ F)`. -/
noncomputable def assoc :
    homCycles ((N.tensorSemifree E).tensorSemifree F) (N.tensorSemifree (product E F)) 0 := by
  let e := assocEquiv N E F
  refine ⟨e.symm.toAddMonoidHom, mem_homCycles (fun {n} x hx => ?_) (fun a x => ?_) fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective x
    rintro ⟨j, i⟩
    have h : y (j, i) ∈ N.deg (n - F.degree j - E.degree i) := hx j i
    change e.symm (e y) (j, i) ∈ N.deg (n - (E.degree i + F.degree j))
    rwa [e.symm_apply_apply, show n - (E.degree i + F.degree j) = n - F.degree j - E.degree i by
      ring]
  · obtain ⟨y, rfl⟩ := e.surjective x
    refine (congrArg e.symm (assocEquiv_smul N E F a y).symm).trans ?_
    refine (e.symm_apply_apply _).trans (congrArg (a • ·) (e.symm_apply_apply y).symm)
  · obtain ⟨y, rfl⟩ := e.surjective x
    refine (congrArg (N.tensorDiff (product E F)) (e.symm_apply_apply y)).trans ?_
    refine ((e.symm_apply_apply _).symm.trans (congrArg e.symm ?_))
    exact (assocEquiv_tensorDiff N E F y).symm

/-- The sign of the exchange of two generators. -/
def sign (p : F.basis × E.basis) : ℤ := (E.degree p.2 * F.degree p.1).negOnePow

/-- The exchange `x ⊗ y ↦ (-1)^(|x||y|) y ⊗ x`, on combinations of pairs of generators. -/
noncomputable def exchange (C : Type u) [AddCommGroup C] :
    (F.basis × E.basis →₀ C) →+ (E.basis × F.basis →₀ C) :=
  Finsupp.liftAddHom fun p => sign E F p • Finsupp.singleAddHom p.swap

theorem exchange_single {C : Type u} [AddCommGroup C] (p : F.basis × E.basis) (c : C) :
    exchange E F C (Finsupp.single p c) = sign E F p • Finsupp.single p.swap c := by
  simp [exchange]

theorem exchange_apply {C : Type u} [AddCommGroup C] (x : F.basis × E.basis →₀ C)
    (p : F.basis × E.basis) : exchange E F C x p.swap = sign E F p • x p := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single q c =>
    rw [exchange_single, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : q = p
    · simp [h]
    · simp [h, Prod.swap_injective.eq_iff]

theorem exchange_smul (a : R.obj.carrier) (x : F.basis × E.basis →₀ N.carrier) :
    exchange E F N.carrier (a • x) = a • exchange E F N.carrier x :=
  Finsupp.ext fun p => by
    rw [← p.swap_swap, exchange_apply, Finsupp.smul_apply, Finsupp.smul_apply, exchange_apply,
      smul_comm]

/-- The exchange turns the differential of `E ⊗ F` into that of `F ⊗ E`. -/
theorem exchange_differential (p : F.basis × E.basis) :
    exchange E F R.obj.carrier (differential E F p) =
      sign E F p • differential F E p.swap := by
  classical
  refine Finsupp.ext fun q => ?_
  obtain ⟨m, l⟩ := q
  obtain ⟨j, i⟩ := p
  refine (exchange_apply E F _ (l, m)).trans ?_
  rw [Finsupp.smul_apply, differential_apply]
  change _ = sign E F (j, i) • differential F E (i, j) (m, l)
  rw [differential_apply, smul_add, smul_add, add_comm]
  congr 1
  · split
    · next h =>
      subst h
      rw [twistPow_apply _ (F.differential_mem j l), smul_smul, smul_smul]
      congr 1
      simp only [sign, ← Units.val_mul, ← Int.negOnePow_add]
      congr 1
      rw [Int.negOnePow_eq_iff]
      exact ⟨0, by ring⟩
    · rw [smul_zero, smul_zero]
  · split
    · next h =>
      subst h
      rw [twistPow_apply _ (E.differential_mem i m), smul_smul, smul_smul]
      congr 1
      simp only [sign, ← Units.val_mul, ← Int.negOnePow_add]
      congr 1
      rw [Int.negOnePow_eq_iff]
      exact ⟨E.degree m * F.degree j - E.degree i * F.degree j, by ring⟩
    · rw [smul_zero, smul_zero]

/-- The exchange has the right degree. -/
theorem exchange_mem {n : ℤ} {x : (product E F).basis →₀ N.carrier}
    (hx : x ∈ N.tensorDegree (product E F) n) :
    exchange E F N.carrier x ∈ N.tensorDegree (product F E) n := by
  rintro ⟨i, j⟩
  have h : x (j, i) ∈ N.deg (n - (E.degree i + F.degree j)) := hx (j, i)
  rw [add_comm] at h
  exact (exchange_apply E F x (j, i)).symm ▸ zsmul_mem h _

/-- The symmetry `E ⊗ F = F ⊗ E`. -/
noncomputable def swap : homCycles (product E F).toDGModule (product F E).toDGModule 0 := by
  let T := exchange E F R.obj.carrier
  refine ⟨T, mem_homCycles (exchange_mem (DGModule.self R.obj) E F)
    (exchange_smul (DGModule.self R.obj) E F) fun x => ?_⟩
  let y : F.basis × E.basis →₀ R.obj.carrier := x
  change SemifreeModule.extendD R.obj (differential F E) (T y) =
    T (SemifreeModule.extendD R.obj (differential E F) y)
  induction y using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p c =>
    have hT : ∀ c, T (Finsupp.single p c) = sign E F p • Finsupp.single p.swap c :=
      exchange_single E F p
    rw [SemifreeModule.extendD_single, map_add, hT, hT, map_zsmul, SemifreeModule.extendD_single,
      smul_add, show T (twist R.obj c • differential E F p) = twist R.obj c • T (differential E F p)
      from exchange_smul (DGModule.self R.obj) E F _ _,
      show T (differential E F p) = _ from exchange_differential E F p, smul_comm (sign E F p)]

theorem exchange_rightMulVec (m : ℤ) (c : N.carrier) (y : F.basis × E.basis →₀ R.obj.carrier) :
    exchange E F N.carrier (N.rightMulVec m c y) =
      N.rightMulVec m c (exchange E F R.obj.carrier y) :=
  Finsupp.ext fun p => by
    rw [← p.swap_swap, exchange_apply, rightMulVec_apply, rightMulVec_apply, exchange_apply,
      map_zsmul, smul_assoc]

/-- The symmetry `N ⊗ E ⊗ F = N ⊗ F ⊗ E`. -/
noncomputable def tensorSwap :
    homCycles (N.tensorSemifree (product E F)) (N.tensorSemifree (product F E)) 0 := by
  let T := exchange E F N.carrier
  refine ⟨T, mem_homCycles (exchange_mem N E F) (exchange_smul N E F) fun x => ?_⟩
  let y : (product E F).basis →₀ N.carrier := x
  change N.tensorDiff (product F E) (T y) = T (N.tensorDiff (product E F) y)
  induction y using tensor_induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p m c hc =>
    have hT : ∀ c, T (Finsupp.single p c) = sign E F p • Finsupp.single p.swap c :=
      exchange_single E F p
    have hD : T (N.rightMulVec m c (differential E F p)) =
        sign E F p • N.rightMulVec m c (differential F E p.swap) :=
      (exchange_rightMulVec N E F m c _).trans
        ((congrArg _ (exchange_differential E F p)).trans (map_zsmul _ _ _))
    rw [hT, map_zsmul, tensorDiff_single (F := product F E) p.swap hc,
      tensorDiff_single (F := product E F) p hc, map_add, map_zsmul, hT, hD, smul_add,
      smul_comm (sign E F p)]

variable {n : ℤ}

/-- The class `a ⊗ 1` of maps `E ⊗ F → N ⊗ E ⊗ F`, for a class `a` of maps `E → N ⊗ E`. -/
noncomputable def onLeft (a : homHomology E.toDGModule (N.tensorSemifree E) n) :
    homHomology (product E F).toDGModule (N.tensorSemifree (product E F)) n :=
  homComp (zero_add n) (homComp (add_zero n) (homClass (assoc N E F)) (tensorHom F n a))
    (homClass (pair E F))

/-- The class `1 ⊗ a` of maps `E ⊗ F → N ⊗ E ⊗ F`, for a class `a` of maps `F → N ⊗ F`. -/
noncomputable def onRight (a : homHomology F.toDGModule (N.tensorSemifree F) n) :
    homHomology (product E F).toDGModule (N.tensorSemifree (product E F)) n :=
  homComp (zero_add n) (homComp (add_zero n) (homClass (tensorSwap N F E)) (onLeft N F E a))
    (homClass (swap E F))

end FurtherTheory.SemifreeProduct
