import Canon.Lemmas.LanglandsSatake.Exact.DualityLevel
import Canon.Lemmas.LanglandsSatake.Fibre.WeightSupported
import Canon.Lemmas.LanglandsSatake.Pinning.OppositeBorel
import Canon.LanglandsStatement.Satake.Cohomology
import Canon.Lemmas.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.LanglandsStatement.Satake.ClosureWeights

/-!
# The weight subspaces are classes supported on the opposite closures

For a Satake module the classes of weight `l` are those that, on each part of pure dimension,
factor through complexes supported on the closure of the opposite semi-infinite orbit of `l`: such
classes restrict to zero on the closures of the other cocharacters of that degree, and they span
because restriction to the opposite closures is injective on the cohomology of the dual.

## Main results

* `LanglandsSatake.restrict_eq_zero_of_classesOutside`
* `LanglandsSatake.mem_classesOutside_of_mem_closureWeights`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  TopologicalSpace LanglandsStatement Opposite
open scoped DirectSum

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

/-- An element of a sum of subgroups, each with one coordinate, lies in the subgroup of its only
coordinate. -/
theorem mem_of_mem_iSup_of_coord {E : Type*} [AddCommGroup E] {L : Type*} [DecidableEq L]
    {V : L → Type*} [∀ l, AddCommGroup (V l)] {φ : E →+ ⨁ l, V l} (hφ : Function.Injective φ)
    {S : L → AddSubgroup E} (hS : ∀ m, ∀ x ∈ S m, ∀ p, p ≠ m → φ x p = 0) {l : L} {x : E}
    (hx : x ∈ ⨆ m, S m) (hl : ∀ p, p ≠ l → φ x p = 0) : x ∈ S l := by
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ S l, φ x l = φ y l := by
    refine AddSubgroup.iSup_induction S (C := fun x => ∃ y ∈ S l, φ x l = φ y l) hx ?_
      ⟨0, zero_mem _, rfl⟩ ?_
    · intro m z hz
      by_cases hm : m = l
      · subst hm
        exact ⟨z, hz, rfl⟩
      · exact ⟨0, zero_mem _, by rw [hS m z hz l (Ne.symm hm), map_zero, DirectSum.zero_apply]⟩
    · rintro z z' ⟨y, hy, h⟩ ⟨y', hy', h'⟩
      exact ⟨y + y', add_mem hy hy', by
        rw [map_add, map_add, DirectSum.add_apply, DirectSum.add_apply, h, h']⟩
  suffices x = y by rwa [this]
  refine hφ (DFinsupp.ext fun p => ?_)
  by_cases hp : p = l
  · subst hp
    exact hxy
  · rw [hl p hp, hS l y hy p hp]

/-- Composition in integer degrees, on the natural numbers they name. -/
theorem intExtComp_eq {k : Type*} [CommRing k] {C : Type*} [Category C] [Abelian C] [Linear k C]
    [HasExt.{u} C] (O M : C) {p q : ℤ} {r j i : ℕ} (hj : (j : ℤ) = p) (hi : (i : ℤ) = q)
    (h : p + q = r) (h' : j + i = r) (a : IntExt O M p) (b : IntExt M O q) :
    IntExt.comp (k := k) O M p q r h a b = (a ⟨j, hj⟩).comp (b ⟨i, hi⟩) h' := by
  subst hj hi
  simp [IntExt.comp]

section Component

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {e : ℤ}

/-- The class with one component. -/
def singleClass (n j : ℕ) (hj : (j : ℤ) = n + e) :
    Ext (structureModuleOfDim X n) M j →+ (pointPushforward X e).obj M where
  toFun x := Pi.single (M := fun n => IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) n
    fun m => (Int.ofNat_inj.1 (hj.trans m.2.symm)) ▸ x
  map_zero' := by
    refine (congrArg (Pi.single n) (funext fun m => ?_)).trans (Pi.single_zero n)
    obtain rfl : j = m.1 := Int.ofNat_inj.1 (hj.trans m.2.symm)
    rfl
  map_add' x y := by
    refine (congrArg (Pi.single n) (funext fun m => ?_)).trans (Pi.single_add n _ _)
    obtain rfl : j = m.1 := Int.ofNat_inj.1 (hj.trans m.2.symm)
    rfl

theorem singleClass_apply_self (n j : ℕ) (hj : (j : ℤ) = n + e)
    (x : Ext (structureModuleOfDim X n) M j) : singleClass X n j hj x n ⟨j, hj⟩ = x :=
  congr_fun (Pi.single_eq_same (M := fun n => IntExt (structureModuleOfDim X n) M ((n : ℤ) + e))
    n _) _

theorem singleClass_injective (n j : ℕ) (hj : (j : ℤ) = n + e) :
    Function.Injective (singleClass X n j hj (M := M)) := fun x y hxy => by
  rw [← singleClass_apply_self X n j hj x, ← singleClass_apply_self X n j hj y, hxy]

/-- The other components of the class with one component vanish. -/
theorem singleClass_apply_of_ne (n j : ℕ) (hj : (j : ℤ) = n + e) {n' : ℕ} (hn : n' ≠ n)
    (x : Ext (structureModuleOfDim X n) M j) : singleClass X n j hj x n' = 0 :=
  Pi.single_eq_of_ne (M := fun n => IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) hn _

variable [IsProper X.hom]

/-- Restriction of a class with one component is composition with that component. -/
theorem deRhamRestriction_singleClass_eq_zero_iff {Z : Set X.left} (hZ : IsClosed Z) {n i j : ℕ}
    (hj : (j : ℤ) = n + e) (h : j + i = 2 * n) (x : Ext (structureModuleOfDim X n) M j) :
    ((deRhamRestriction X hZ e).app M).hom (singleClass X n j hj x) = 0 ↔
      ∀ b : Ext ((extendByZero hZ.isLocallyClosed).obj M) (structureModuleOfDim X n) i,
        x.comp ((Ext.mk₀ (restrictToClosed M hZ)).comp b (zero_add i)) h = 0 := by
  have hi : (i : ℤ) = n - e := by omega
  have key : ∀ b : IntExt ((extendByZero hZ.isLocallyClosed).obj M) (structureModuleOfDim X n)
      ((n : ℤ) - e), ((((deRhamRestriction X hZ e).app M).hom (singleClass X n j hj x)) n).1 b =
        x.comp ((Ext.mk₀ (restrictToClosed M hZ)).comp (b ⟨i, hi⟩) (zero_add i)) h := fun b =>
    (intExtComp_eq (k := k) (structureModuleOfDim X n) M hj hi (by omega) h (singleClass X n j hj x n)
      (IntExt.precomp (k := k) (restrictToClosed M hZ) _ _ b)).trans
      (by rw [singleClass_apply_self]; rfl)
  constructor
  · intro h0 b
    have := key fun m => (Int.ofNat_inj.1 (hi.trans m.2.symm)) ▸ b
    rw [h0] at this
    exact this.symm
  · intro h0
    refine funext fun n' => ?_
    by_cases hn : n' = n
    · subst hn
      exact Subtype.ext (LinearMap.ext fun b => (key b).trans (h0 _))
    · change ((SupportDual.equivariantOfExt (k := k) (R := differentialOperatorSheaf X) _ hZ n' e).app
        M).hom (singleClass X n j hj x n') = _
      rw [singleClass_apply_of_ne X n j hj hn x, map_zero]
      rfl

/-- Restriction is computed on each component. -/
theorem deRhamRestriction_singleClass_of_eq_zero {Z : Set X.left} (hZ : IsClosed Z)
    (a : (pointPushforward X e).obj M) (h0 : ((deRhamRestriction X hZ e).app M).hom a = 0)
    (n j : ℕ) (hj : (j : ℤ) = n + e) :
    ((deRhamRestriction X hZ e).app M).hom (singleClass X n j hj (a n ⟨j, hj⟩)) = 0 := by
  refine funext fun n' => ?_
  change ((SupportDual.equivariantOfExt (k := k) (R := differentialOperatorSheaf X) _ hZ n' e).app
    M).hom (singleClass X n j hj (a n ⟨j, hj⟩) n') = _
  by_cases hn : n' = n
  · subst hn
    have : singleClass X n' j hj (a n' ⟨j, hj⟩) n' = a n' := funext fun m => by
      obtain ⟨m, hm⟩ := m
      obtain rfl : j = m := Int.ofNat_inj.1 (hj.trans hm.symm)
      exact singleClass_apply_self X n' j hj _
    rw [this]
    exact congr_fun h0 n'
  · rw [singleClass_apply_of_ne X n j hj hn, map_zero]
    rfl

attribute [local instance] HasDerivedCategory.standard in
/-- A class outside an open restricts to zero on the closed subsets inside it. -/
theorem restrict_eq_zero_of_classesOutside {U : X.left.Opens} {Z : Set X.left} (hZ : IsClosed Z)
    (hZU : Z ⊆ U) {n i j : ℕ} (hj : (j : ℤ) = n + e) (h : j + i = 2 * n)
    {x : Ext (structureModuleOfDim X n) M j}
    (hx : x ∈ classesOutside U (structureModuleOfDim X n) M j) :
    ((deRhamRestriction X hZ e).app M).hom (singleClass X n j hj x) = 0 := by
  refine (deRhamRestriction_singleClass_eq_zero_iff X hZ hj h x).2 fun b => ?_
  rw [← Ext.comp_assoc x _ b (add_zero j) (zero_add i) (by omega),
    comp_restrictToClosed_eq_zero hZ hZU x hx, Ext.zero_comp]

attribute [local instance] HasDerivedCategory.standard in
/-- On a smooth proper variety let `f` take coordinates of `Hᵉ(M)` vanishing where restrictions to
closed subsets `S q` do, and let restriction to closed subsets `T q` be injective on the dual. If
`S p` misses `T q` for `p ≠ q`, a class restricting to zero on all `S p` but one has components
supported on the `T` of that index. -/
theorem mem_classesOutside_of_coordinates [IsAlgClosed k]
    {M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (hM' : IsHolonomicDModule M')
    (d : (duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      (DerivedCategory.singleFunctor _ 0).obj M')
    {L : Type*} [DecidableEq L] {V : L → Type*} [∀ q, AddCommGroup (V q)] [∀ q, Module k (V q)]
    {S T : L → Set X.left} (hS : ∀ q, IsClosed (S q)) (hT : ∀ q, IsClosed (T q))
    (f : ((pointPushforward X e).obj M) ≃ₗ[k] ⨁ q, V q)
    (hf : ∀ q c, ((deRhamRestriction X (hS q) e).app M).hom c = 0 → f c q = 0)
    (hST : ∀ p q, p ≠ q → S p ⊆ (T q)ᶜ)
    (hinj : ∀ (n i j : ℕ) (_ : (i : ℤ) = n - e) (h : i + j = 2 * n)
      (a : Ext (structureModuleOfDim X n) M' i),
      (∀ q b, a.comp (precompRestrict k (structureModuleOfDim X n) M' hT j q b) h = 0) → a = 0)
    (l : L) {w : (pointPushforward X e).obj M}
    (hw : ∀ p, p ≠ l → ((deRhamRestriction X (hS p) e).app M).hom w = 0) (n : ℕ)
    (m : {m : ℕ // (m : ℤ) = n + e}) :
    w n m ∈ classesOutside (⟨(T l)ᶜ, (hT l).isOpen_compl⟩ : X.left.Opens)
      (structureModuleOfDim X n) M m.1 := by
  obtain ⟨j, hj⟩ := m
  by_cases hn : 2 * n < j
  · have := subsingleton_ext_structureModuleOfDim X hM hn
    rw [Subsingleton.elim (w n ⟨j, hj⟩) 0]
    exact zero_mem _
  have hij : (2 * n - j) + j = 2 * n := by omega
  refine mem_of_mem_iSup_of_coord (φ := f.toLinearMap.toAddMonoidHom.comp (singleClass X n j hj))
    (f.injective.comp (singleClass_injective X n j hj)) (fun q x hx p hp => ?_)
    (mem_iSup_classesOutside X hT hij hM hM' d (hinj n (2 * n - j) j (by omega) hij) (w n ⟨j, hj⟩))
    fun p hp => ?_
  · exact hf p _ (restrict_eq_zero_of_classesOutside X (hS p) (hST p q hp) hj (i := 2 * n - j) (by omega) hx)
  · exact hf p _ (deRhamRestriction_singleClass_of_eq_zero X (hS p) w (hw p hp) n j hj)

end Component

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {P P' : HopfAlgebra.BorelTorus k H X} {N : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (htorus : P'.torus = P.torus) (hneg : P'.twoRho = -P.twoRho)
  (hdisj : ∀ m p : X →+ ℤ, p ≠ m → p P.twoRho = m P.twoRho →
    Disjoint (ρ.semiInfiniteClosure P' N m) (ρ.semiInfiniteClosure P N p))

include hG htorus hneg in
/-- Restriction to the opposite closures of one degree is injective on each component. -/
theorem eq_zero_of_comp_opposite_eq_zero {A' : SheafOfModules.{u}
      (differentialOperatorSheaf (ρ.latticeAmbient N k))} (hA' : ρ.IsSatakeModule P N A') (d : ℤ)
    {n i j : ℕ} (hi : (i : ℤ) = n - d) (h : i + j = 2 * n)
    (a : Ext (structureModuleOfDim (ρ.latticeAmbient N k) n) A' i)
    (ha : ∀ (m : {m : X →+ ℤ // m P.twoRho = d}) b,
      a.comp (precompRestrict k (structureModuleOfDim (ρ.latticeAmbient N k) n) A'
        (fun m : {m : X →+ ℤ // m P.twoRho = d} => ρ.isClosed_semiInfiniteClosure P' N m.1) j m b)
          h = 0) : a = 0 := by
  have : Algebra.Smooth k H := hG.1
  have hA'' : ρ.IsSatakeModule P' N A' := by
    obtain ⟨h₁, ⟨S, hS⟩, h₃⟩ := hA'
    refine ⟨h₁, ⟨S, fun V hV => hS V ?_⟩, h₃⟩
    simpa only [schubertVariety_eq_of_torus_eq ρ htorus] using hV
  obtain ⟨-, hb, f, hf⟩ := weightClauses hG ρ P' N hA''
  have hi' : (i : ℤ) = n + -d := by omega
  have h0 : ∀ m : {m : X →+ ℤ // m P'.twoRho = -d},
      f (-d) (singleClass (ρ.latticeAmbient N k) n i hi' a) m = 0 := by
    rintro ⟨m, hm⟩
    have key : ∀ (e : ℤ) (hm : m P'.twoRho = e)
        (c : (pointPushforward (ρ.latticeAmbient N k) e).obj A'),
        ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P' N m)
          e).app A').hom c = 0 → f e c ⟨m, hm⟩ = 0 := by
      rintro e rfl c hc
      exact (map_eq_zero_iff _ (hb m).1).1 ((hf m c).trans hc)
    refine key _ hm _ ((deRhamRestriction_singleClass_eq_zero_iff _ _ hi' h a).2 fun b => ?_)
    refine ha ⟨m, ?_⟩ b
    rw [hneg, map_neg] at hm
    omega
  have hz : singleClass (ρ.latticeAmbient N k) n i hi' a = 0 :=
    (f _).map_eq_zero_iff.1 (DFinsupp.ext h0)
  rw [← singleClass_apply_self (ρ.latticeAmbient N k) n i hi' a, hz]
  rfl

set_option maxHeartbeats 400000 in
-- the index sets and closures of the general statement are matched with those of the level
attribute [local instance] HasDerivedCategory.standard in
include hG htorus hneg hdisj in
/-- **Classes of weight `l` are supported on the opposite closure of `l`.** -/
theorem mem_classesOutside_of_mem_closureWeights (hA : ρ.IsSatakeModule P N A) {l : X →+ ℤ}
    {w : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A}
    (hw : w ∈ ρ.closureWeights P N l A) (n : ℕ) (m : {m : ℕ // (m : ℤ) = n + l P.twoRho}) :
    w n m ∈ classesOutside ⟨(ρ.semiInfiniteClosure P' N l)ᶜ,
        (ρ.isClosed_semiInfiniteClosure P' N l).isOpen_compl⟩
      (structureModuleOfDim (ρ.latticeAmbient N k) n) A m.1 := by
  classical
  have : Algebra.Smooth k H := hG.1
  obtain ⟨A', hA', ⟨e⟩⟩ := exists_isSatakeModule_iso_duality ρ P N hA
  obtain ⟨-, hb, f, hf⟩ := weightClauses hG ρ P N hA
  have key : ∀ (e : ℤ) (q : X →+ ℤ) (hq : q P.twoRho = e)
      (c : (pointPushforward (ρ.latticeAmbient N k) e).obj A),
      ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N q)
        e).app A).hom c = 0 → f e c ⟨q, hq⟩ = 0 := by
    rintro e q rfl c hc
    exact (map_eq_zero_iff _ (hb q).1).1 ((hf q c).trans hc)
  replace hw := hw.2
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker] at hw
  exact mem_classesOutside_of_coordinates (ρ.latticeAmbient N k) hA.1 hA'.1 e
    (fun q : {q : X →+ ℤ // q P.twoRho = l P.twoRho} => ρ.isClosed_semiInfiniteClosure P N q.1)
    (fun q : {q : X →+ ℤ // q P.twoRho = l P.twoRho} => ρ.isClosed_semiInfiniteClosure P' N q.1)
    (f (l P.twoRho)) (fun q c hc => key _ q.1 q.2 c hc)
    (fun p q hpq => Set.subset_compl_iff_disjoint_left.2
      (hdisj q.1 p.1 (fun h => hpq (Subtype.ext h)) (p.2.trans q.2.symm)))
    (fun n i j hi h a ha => eq_zero_of_comp_opposite_eq_zero hG ρ htorus hneg hA' _ hi h a ha)
    ⟨l, rfl⟩ (fun p hp => hw p.1 (fun h => hp (Subtype.ext h)) p.2) n m

end LanglandsSatake

end
