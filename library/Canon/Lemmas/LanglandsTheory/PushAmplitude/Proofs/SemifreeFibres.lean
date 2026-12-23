import Canon.Lemmas.DerivedGeometry.ProperPushforward.TensorDiscrete
import Canon.Lemmas.DerivedGeometry.SingularSupport.AcyclicTransfer
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.LanglandsTheory.PushAmplitude.CodimFibres
import Canon.Lemmas.LanglandsTheory.PushAmplitude.FibreDetection
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldBound

/-!
# Fields detect bounds on the homology of semifree modules

A semifree module over a semifree algebra without higher homology and with Noetherian homology in
degree zero has no homology above a degree if none of its base changes to semifree algebras that
are fields in degree zero has.

## Main results

* `LanglandsTheory.homologyVanishes_of_residueField`: the fibres at residue fields.
* `LanglandsTheory.homologyVanishes_of_fieldAlgebras`: the fibres at semifree field algebras;
* `LanglandsTheory.homologyVanishes_of_fieldAlgebras_height`: the bounds with the codimension.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry DerivedGeometry.SemifreeModule

namespace LanglandsTheory

section Coefficients

variable {k : Type u} [CommRing k] {A B : Type u} [CommRing A] [CommRing B] [Algebra k B]
  [Algebra A B] {L : SemifreeModule (ofAlgebra k B).obj} {c : L.basis → L.basis →₀ A}
  (hc : ∀ i j, (L.differential i j : B) = algebraMap A B (c i j))

include hc

/-- Over an ordinary algebra the differential is that of the matrix. -/
theorem d_eq_coeffDiff (z : L.basis →₀ B) :
    (L.toDGModule.d z : L.basis →₀ B) = coeffDiff c B z := by
  change (extendD (ofAlgebra k B).obj L.differential z : L.basis →₀ B) = _
  induction z using Finsupp.induction_linear with
  | zero => exact (map_zero (extendD (ofAlgebra k B).obj L.differential)).trans (map_zero _).symm
  | add x y hx hy =>
    exact (map_add (extendD (ofAlgebra k B).obj L.differential) x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add (coeffDiff c B) x y).symm)
  | single i x =>
    classical
    refine (extendD_single (A := (ofAlgebra k B).obj) L.differential i x).trans ?_
    rw [show Twist.twist (ofAlgebra k B).obj x = x from
      (Twist.twist_apply (mem_degreeZeroDeg_zero x)).trans (by simp), coeffDiff_single]
    refine (add_eq_right.2 (Finsupp.single_zero i)).trans (Finsupp.ext fun j => ?_)
    show x * (L.differential i j : B) = _
    rw [hc, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single j
      (fun l _ hl => Finsupp.single_eq_of_ne' hl) fun hj => by
        rw [Finsupp.notMem_support_iff.1 hj, zero_smul, Finsupp.single_zero, Finsupp.zero_apply],
      Finsupp.single_eq_same, Algebra.smul_def, mul_comm]

omit hc in
/-- Over an ordinary algebra the degree is read on the generators. -/
theorem mem_deg_iff (L : SemifreeModule (ofAlgebra k B).obj) {n : ℤ} (z : L.basis →₀ B) :
    z ∈ L.toDGModule.deg n ↔ z ∈ degPart (A := A) L.degree B n := by
  refine Iff.trans ?_ (Finsupp.mem_supported A z).symm
  refine ⟨fun h i hi => ?_, fun h i => ?_⟩
  · by_contra hne
    exact Finsupp.mem_support_iff.1 hi (eq_zero_of_mem_degreeZeroDeg (k := k)
      (fun e => hne (show L.degree i = n by omega)) (h i))
  · by_cases hi : L.degree i = n
    · show z i ∈ degreeZeroDeg k B (n - L.degree i)
      rw [show n - L.degree i = 0 by omega]
      exact mem_degreeZeroDeg_zero _
    · show z i ∈ degreeZeroDeg k B (n - L.degree i)
      rw [Finsupp.notMem_support_iff.1 fun hs => hi (h hs)]
      exact zero_mem _

/-- Over an ordinary algebra vanishing above a degree is exactness of the complex of the matrix. -/
theorem exactAbove_iff {m : ℤ} :
    ExactAbove c L.degree m B ↔ ∀ n, m < n → L.toDGModule.HomologyVanishes n := by
  refine forall₂_congr fun n _ => ⟨fun h z hz => ?_, fun h z hz hdz => ?_⟩
  · obtain ⟨hzn, hdz⟩ := AddSubgroup.mem_inf.1 hz
    obtain ⟨w, hw, hdw⟩ := h z ((mem_deg_iff L z).1 hzn) ((d_eq_coeffDiff hc z).symm.trans hdz)
    exact DGModule.mem_boundaries.2 ⟨w, (mem_deg_iff L w).2 hw, (d_eq_coeffDiff hc w).trans hdw⟩
  · obtain ⟨w, hw, hdw⟩ := DGModule.mem_boundaries.1 (h (AddSubgroup.mem_inf.2
      ⟨(mem_deg_iff L z).2 hz, (d_eq_coeffDiff hc z).trans hdz⟩))
    exact ⟨w, (mem_deg_iff (A := A) L _).1 hw, (d_eq_coeffDiff hc _).symm.trans hdw⟩

end Coefficients

section Fibres

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
  (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0)

/-- The map of a connective algebra to a residue field of its homology in degree zero. -/
noncomputable def residueFibreMap (P : PrimeSpectrum R.zeroHomology) :
    R ⟶ ofAlgebra k P.asIdeal.ResidueField :=
  toHomologyAlgebra hR ≫
    ofAlgebraMap (IsScalarTower.toAlgHom k R.zeroHomology P.asIdeal.ResidueField)

/-- Bounds on a semifree module over an algebra without higher homology are those of the
complex of its matrix over the homology in degree zero. -/
theorem homologyVanishes_of_exactAbove
    (hd : ∀ q : ℤ, q ≠ 0 → homogeneousCycles R q ≤ homogeneousBoundaries R q)
    (M : SemifreeModule R.obj) {m : ℤ}
    (hA : ExactAbove (A := R.zeroHomology) (M.baseChange (toHomologyAlgebra hR).hom).differential
      (M.baseChange (toHomologyAlgebra hR).hom).degree m R.zeroHomology)
    {n : ℤ} (hn : m < n) :
    M.toDGModule.HomologyVanishes n := by
  let L := M.baseChange (toHomologyAlgebra hR).hom
  let c : L.basis → L.basis →₀ R.zeroHomology := L.differential
  have hc : ∀ i j, (L.differential i j : R.zeroHomology) =
      algebraMap R.zeroHomology R.zeroHomology (c i j) := fun _ _ => rfl
  intro x hx
  obtain ⟨hxn, hdx⟩ := AddSubgroup.mem_inf.1 hx
  let g := DGModule.toBaseChangeHom (toHomologyAlgebra hR).hom M
  refine ((DGModule.isAcyclicSurjection_toBaseChangeHom_of_kernel (toHomologyAlgebra hR).hom
    (fun l a ha => exists_toHomologyAlgebra_eq hR l a ha)
    (fun q b hb hb₀ hdb => ?_) M).quasiIsomorphisms n).2 x hx ?_
  · rcases lt_trichotomy (q - 1) 0 with hq | hq | hq
    · exact ⟨0, zero_mem _, map_zero _, by rw [map_zero, hR _ hq b hb]⟩
    · obtain rfl : q = 1 := by omega
      obtain ⟨z, hz, e⟩ := exists_primitive_of_toHomologyAlgebra_eq_zero hR (by simpa using hb) hb₀
      exact ⟨z, hz, toHomologyAlgebra_of_pos hR one_pos hz, e⟩
    · obtain ⟨z, hz, e⟩ := hd (q - 1) hq.ne' ⟨hb, hdb⟩
      rw [sub_add_cancel] at hz
      exact ⟨z, hz, toHomologyAlgebra_of_pos hR (by omega) hz, e⟩
  · obtain ⟨w, hw, hdw⟩ := DGModule.mem_boundaries.1 ((exactAbove_iff hc).1 hA n hn
      (AddSubgroup.mem_inf.2 ⟨g.map_mem hxn, (g.map_d x).symm.trans
        ((congrArg g.toLinearMap hdx).trans (map_zero g.toLinearMap))⟩))
    exact DGModule.mem_boundaries.2 ⟨w, hw, hdw⟩

/-- The matrix over the homology in degree zero squares to zero and lowers the degree by one. -/
theorem matrix_laws (M : SemifreeModule R.obj) :
    (∀ i, coeffDiff (A := R.zeroHomology) (M.baseChange (toHomologyAlgebra hR).hom).differential
      R.zeroHomology ((M.baseChange (toHomologyAlgebra hR).hom).differential i) = 0) ∧
    ∀ i j, (M.baseChange (toHomologyAlgebra hR).hom).differential i j ≠ 0 →
      (M.baseChange (toHomologyAlgebra hR).hom).degree j =
        (M.baseChange (toHomologyAlgebra hR).hom).degree i - 1 := by
  let L := M.baseChange (toHomologyAlgebra hR).hom
  let c : L.basis → L.basis →₀ R.zeroHomology := L.differential
  have hc : ∀ i j, (L.differential i j : R.zeroHomology) =
      algebraMap R.zeroHomology R.zeroHomology (c i j) := fun _ _ => rfl
  have hsq : ∀ i, coeffDiff c R.zeroHomology (c i) = 0 := fun i =>
    (d_eq_coeffDiff hc (c i)).symm.trans (L.differential_sq i)
  refine ⟨hsq, ?_⟩
  show ∀ i j, c i j ≠ 0 → L.degree j = L.degree i - 1
  intro i j hij
  by_contra hne
  exact hij (eq_zero_of_mem_degreeZeroDeg (k := k)
    (fun e => hne (by omega)) (L.differential_mem i j))

/-- Exactness of the matrix at a residue field is the bound on the fibre. -/
theorem exactAbove_residueField_iff (M : SemifreeModule R.obj) (P : PrimeSpectrum R.zeroHomology)
    {m : ℤ} :
    ExactAbove (A := R.zeroHomology) (M.baseChange (toHomologyAlgebra hR).hom).differential
        (M.baseChange (toHomologyAlgebra hR).hom).degree m P.asIdeal.ResidueField ↔
      ∀ n, m < n → (M.baseChange (residueFibreMap hR P).hom).toDGModule.HomologyVanishes n :=
  exactAbove_iff (L := M.baseChange (residueFibreMap hR P).hom) fun _ _ => rfl

/-- **Residue fields detect bounds**: over an algebra without higher homology and with Noetherian
homology in degree zero. -/
theorem homologyVanishes_of_residueField [IsNoetherianRing R.zeroHomology]
    (hd : ∀ q : ℤ, q ≠ 0 → homogeneousCycles R q ≤ homogeneousBoundaries R q)
    (M : SemifreeModule R.obj) {m : ℤ}
    (h : ∀ P : PrimeSpectrum R.zeroHomology, ∀ n, m < n →
      (M.baseChange (residueFibreMap hR P).hom).toDGModule.HomologyVanishes n) {n : ℤ}
    (hn : m < n) :
    M.toDGModule.HomologyVanishes n :=
  homologyVanishes_of_exactAbove hR hd M (exactAbove_of_residueField (matrix_laws hR M).1
    (matrix_laws hR M).2 (fun P => (exactAbove_residueField_iff hR M P).2 (h P)) _) hn

/-- **Residue fields detect bounds with the codimension**, over a regular homology ring. -/
theorem homologyVanishes_of_residueField_height [IsNoetherianRing R.zeroHomology]
    (hreg : ∀ Q : PrimeSpectrum R.zeroHomology,
      IsRegularLocalRing (Localization.AtPrime Q.asIdeal))
    (hd : ∀ q : ℤ, q ≠ 0 → homogeneousCycles R q ≤ homogeneousBoundaries R q)
    (M : SemifreeModule R.obj) {m : ℤ}
    (h : ∀ (P : PrimeSpectrum R.zeroHomology) (d : ℕ), P.asIdeal.height = d → ∀ n, m + d < n →
      (M.baseChange (residueFibreMap hR P).hom).toDGModule.HomologyVanishes n) {n : ℤ}
    (hn : m < n) :
    M.toDGModule.HomologyVanishes n :=
  homologyVanishes_of_exactAbove hR hd M (exactAbove_of_residueField_height (matrix_laws hR M).1
    (matrix_laws hR M).2 hreg fun P d hP => (exactAbove_residueField_iff hR M P).2 (h P d hP)) hn

end Fibres

variable {k : Type u} [Field k] [CharZero k]

/-- The fibre at a residue field is bounded by that at a semifree field algebra under which the
kernel on homology in degree zero is the prime. -/
theorem homologyVanishes_residueFibreMap (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.1.obj.deg e, a = 0)
    (M : SemifreeModule R.1.obj) (P : PrimeSpectrum R.1.zeroHomology) {n : ℤ}
    (h : ∀ (F : {F : CommDGAlgCat.{u} k // IsSemifree F}) (φ : R.1 ⟶ F.1), IsFieldAlgebra F →
      RingHom.ker (zeroHomologyMap φ) = P.asIdeal →
        (M.baseChange φ.hom).toDGModule.HomologyVanishes n) :
    (M.baseChange (residueFibreMap hR P).hom).toDGModule.HomologyVanishes n := by
  let κ := P.asIdeal.ResidueField
  let r := residueFibreMap hR P
  have hC : ∀ e : ℤ, e < 0 → ∀ a ∈ (ofAlgebra k κ).obj.deg e, a = 0 := fun e he a ha =>
    eq_zero_of_mem_degreeZeroDeg he.ne ha
  let E := CellExtension.Factorization.extension r
  let p := CellExtension.Factorization.proj r
  have hsurj := CellExtension.Factorization.exists_proj_eq r hC
  have hprim := CellExtension.Factorization.exists_primitive r hR
  obtain ⟨hzero, e, he⟩ := exists_zeroHomology_equiv_of_resolution p
    (surjective_of_forall_mem p hsurj) (exists_kernel_primitive p hprim)
  have hF : IsFieldAlgebra ⟨E.total, CellExtension.isSemifree_total E R.2⟩ :=
    ⟨e.toMulEquiv.isField (Field.toIsField κ), fun q hq => subsingleton_of_forall_eq 0 fun x => by
      obtain ⟨z, rfl⟩ := toHomologyModule_surjective q x
      exact (toHomologyModule_eq_zero_iff z).2 (hzero q hq z.2)⟩
  have hker : RingHom.ker (zeroHomologyMap E.incl) = P.asIdeal := by
    ext t
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    refine RingHom.mem_ker.trans ?_
    refine ((map_eq_zero_iff e e.injective).symm.trans (Iff.of_eq (congrArg (· = 0) ?_))).trans
      Ideal.algebraMap_residueField_eq_zero
    refine (he (zeroCyclesMap E.incl z)).trans ?_
    refine (congrArg (fun f : R.1 ⟶ _ => f.hom.toAlgHom z.1)
      (CellExtension.Factorization.incl_proj r)).trans ?_
    show algebraMap _ κ (R.1.toZeroHomology (zeroPartHom hR z.1)) = _
    exact congrArg (algebraMap _ κ) (congrArg R.1.toZeroHomology
      (Subtype.ext (DirectSum.decompose_of_mem_same _ z.2.1)))
  exact M.homologyVanishes_baseChange_of_acyclicKernel E.incl.hom r.hom p.hom
    (congrArg InducedCategory.Hom.hom (CellExtension.Factorization.incl_proj r)) hsurj
    (fun q b hb hb₀ hdb => by simpa using hprim (q - 1) b hb hb₀ hdb)
    (h ⟨E.total, CellExtension.isSemifree_total E R.2⟩ E.incl hF hker)

/-- **Semifree field algebras detect bounds**: over a semifree algebra without higher homology and
with Noetherian homology in degree zero. -/
theorem homologyVanishes_of_fieldAlgebras (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    [IsNoetherianRing R.1.zeroHomology]
    (hd : ∀ q : ℤ, q ≠ 0 → homogeneousCycles R.1 q ≤ homogeneousBoundaries R.1 q)
    (M : SemifreeModule R.1.obj) {m : ℤ}
    (h : ∀ (F : {F : CommDGAlgCat.{u} k // IsSemifree F}) (φ : R.1 ⟶ F.1), IsFieldAlgebra F →
      ∀ n, m < n → (M.baseChange φ.hom).toDGModule.HomologyVanishes n) {n : ℤ} (hn : m < n) :
    M.toDGModule.HomologyVanishes n := by
  have hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.1.obj.deg e, a = 0 := fun e he a ha =>
    (Submodule.eq_bot_iff _).1 (R.2.deg_eq_bot e he) a ha
  exact homologyVanishes_of_residueField hR hd M (fun P j hj =>
    homologyVanishes_residueFibreMap R hR M P fun F φ hF _ => h F φ hF j hj) hn

/-- **Semifree field algebras detect bounds with the codimension**: over a semifree algebra
without higher homology whose homology in degree zero is regular. -/
theorem homologyVanishes_of_fieldAlgebras_height (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    [IsNoetherianRing R.1.zeroHomology]
    (hreg : ∀ Q : PrimeSpectrum R.1.zeroHomology,
      IsRegularLocalRing (Localization.AtPrime Q.asIdeal))
    (hd : ∀ q : ℤ, q ≠ 0 → homogeneousCycles R.1 q ≤ homogeneousBoundaries R.1 q)
    (M : SemifreeModule R.1.obj) {m : ℤ}
    (h : ∀ (F : {F : CommDGAlgCat.{u} k // IsSemifree F}) (φ : R.1 ⟶ F.1), IsFieldAlgebra F →
      ∀ d : ℕ, (RingHom.ker (zeroHomologyMap φ)).height = d → ∀ n, m + d < n →
        (M.baseChange φ.hom).toDGModule.HomologyVanishes n) {n : ℤ} (hn : m < n) :
    M.toDGModule.HomologyVanishes n := by
  have hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.1.obj.deg e, a = 0 := fun e he a ha =>
    (Submodule.eq_bot_iff _).1 (R.2.deg_eq_bot e he) a ha
  exact homologyVanishes_of_residueField_height hR hreg hd M (fun P d hP j hj =>
    homologyVanishes_residueFibreMap R hR M P fun F φ hF hker =>
      h F φ hF d (hker ▸ hP) j hj) hn

end LanglandsTheory
