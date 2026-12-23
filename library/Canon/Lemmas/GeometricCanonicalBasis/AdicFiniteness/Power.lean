import Canon.Lemmas.GeometricCanonicalBasis.Comparison.SheafProduct
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Center.Basic

/-!
# Completeness of cohomology

Let `a` be an endomorphism of the identity functor of an abelian category with exact countable
products. An object `M` is complete with respect to `a` if every sequence `y` of elements has just
one sequence of sums `y n + a y (n + 1) + a ^ 2 y (n + 2) + ⋯`. We prove that then the cohomology of
`M` has this property for every functor to abelian groups that preserves countable products.

## Main definitions

* `countablePower`: the functor `M ↦ M ^ ℕ`.
* `towerMap a`: the endomorphism `x ↦ (x n - a x (n + 1))` of `M ^ ℕ`.

## Main results

* `homotopyEquivalences_towerMap`: if the tower map of an object is an isomorphism, then the one of
  its injective resolution is a homotopy equivalence.
* `exists_eq_add_add`, `exists_eq_d`: existence and uniqueness of sums in the cohomology.
-/

universe w

open CategoryTheory Limits

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type*} [Category* C] [HasLimitsOfShape (Discrete ℕ) C]

section Power

variable (C) in
/-- The functor that sends an object to its countable power. -/
def countablePower : C ⥤ C := Functor.const (Discrete ℕ) ⋙ lim

/-- The projections of a countable power. -/
def countablePowerπ (n : ℕ) (M : C) : (countablePower C).obj M ⟶ M :=
  limit.π ((Functor.const (Discrete ℕ)).obj M) ⟨n⟩

/-- The projections of countable powers are natural. -/
@[reassoc]
theorem countablePower_map_π {M N : C} (f : M ⟶ N) (n : ℕ) :
    (countablePower C).map f ≫ countablePowerπ n N = countablePowerπ n M ≫ f :=
  limMap_π _ _

/-- Morphisms to a countable power agree if their components agree. -/
theorem countablePower_hom_ext {M N : C} {f g : M ⟶ (countablePower C).obj N}
    (h : ∀ n, f ≫ countablePowerπ n N = g ≫ countablePowerπ n N) : f = g :=
  limit.hom_ext fun n ↦ h n.as

/-- A sequence of morphisms is a morphism to the countable power. -/
def countablePowerLift {M N : C} (f : ℕ → (M ⟶ N)) : M ⟶ (countablePower C).obj N :=
  limit.lift ((Functor.const (Discrete ℕ)).obj N)
    ⟨M, Discrete.natTrans (F := (Functor.const _).obj M) fun n ↦ f n.as⟩

/-- The components of the morphism given by a sequence. -/
@[reassoc (attr := simp)]
theorem countablePowerLift_π {M N : C} (f : ℕ → (M ⟶ N)) (n : ℕ) :
    countablePowerLift f ≫ countablePowerπ n N = f n :=
  limit.lift_π _ _

instance (M : C) [Injective M] : Injective ((countablePower C).obj M) :=
  ⟨fun f g _ ↦ ⟨countablePowerLift fun n ↦ Injective.factorThru (f ≫ countablePowerπ n M) g,
    countablePower_hom_ext fun n ↦ by simp⟩⟩

/-- Elements of a countable power are sequences of elements. -/
theorem existsUnique_countablePowerπ_eq (F : C ⥤ AddCommGrpCat.{w})
    [PreservesLimitsOfShape (Discrete ℕ) F] {M : C} (x : ℕ → F.obj M) :
    ∃! y : F.obj ((countablePower C).obj M), ∀ n, F.map (countablePowerπ n M) y = x n := by
  obtain ⟨y, hy, h⟩ := existsUnique_π_app_eq (isLimitOfPreserves (F ⋙ forget _)
    (limit.isLimit ((Functor.const (Discrete ℕ)).obj M))) fun n ↦ x n.as
  exact ⟨y, fun n ↦ hy ⟨n⟩, fun y' hy' ↦ h y' fun n ↦ hy' n.as⟩

end Power

variable [Abelian C]

instance : (countablePower C).Additive where
  map_add := countablePower_hom_ext fun n ↦ by
    simp only [Preadditive.add_comp, Preadditive.comp_add, countablePower_map_π]

variable (a : CatCenter C)

/-- The endomorphism `x ↦ (x n - a x (n + 1))` of the countable power of an object. -/
def towerMap : countablePower C ⟶ countablePower C where
  app M := countablePowerLift fun n ↦ countablePowerπ n M - countablePowerπ (n + 1) M ≫ a.app M
  naturality M N f := countablePower_hom_ext fun n ↦ by
    simp only [Category.assoc, countablePowerLift_π, Preadditive.comp_sub, countablePower_map_π,
      countablePower_map_π_assoc, countablePowerLift_π_assoc, Preadditive.sub_comp]
    congr 2
    exact a.naturality f

/-- The components of the tower map. -/
theorem towerMap_app_π (M : C) (n : ℕ) : (towerMap a).app M ≫ countablePowerπ n M =
    countablePowerπ n M - countablePowerπ (n + 1) M ≫ a.app M := by
  simp [towerMap]

variable {a}

section Resolution

variable [HasExactLimitsOfShape (Discrete ℕ) C]

instance : PreservesFiniteLimits (countablePower C) := by
  unfold countablePower
  infer_instance

instance : PreservesFiniteColimits (countablePower C) := by
  unfold countablePower
  infer_instance

/-- If the tower map of an object is an isomorphism, then the one of its injective resolution is a
homotopy equivalence. -/
theorem homotopyEquivalences_towerMap {M : C} (R : InjectiveResolution M)
    (h : IsIso ((towerMap a).app M)) : HomologicalComplex.homotopyEquivalences C (.up ℤ)
      ((NatTrans.mapHomologicalComplex (towerMap a) (.up ℤ)).app R.cochainComplex) := by
  let P := (countablePower C).mapHomologicalComplex (.up ℤ)
  let φ := NatTrans.mapHomologicalComplex (towerMap a) (.up ℤ)
  have (n : ℤ) : Injective ((P.obj R.cochainComplex).X n) :=
    inferInstanceAs (Injective ((countablePower C).obj (R.cochainComplex.X n)))
  have : CochainComplex.IsStrictlyGE (P.obj R.cochainComplex) 0 := inferInstance
  have := CochainComplex.isKInjective_of_injective (P.obj R.cochainComplex) 0
  rw [← CochainComplex.IsKInjective.quasiIso_iff]
  have : IsIso (φ.app ((CochainComplex.singleFunctor C 0).obj M)) := by
    have (n : ℤ) : IsIso ((φ.app ((CochainComplex.singleFunctor C 0).obj M)).f n) := by
      change IsIso ((towerMap a).app (((HomologicalComplex.single C (.up ℤ) 0).obj M).X n))
      by_cases hn : n = 0
      · subst hn
        rwa [NatTrans.isIso_app_iff_of_iso _ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)]
      · have h₀ := (countablePower C).map_isZero
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n hn)
        exact h₀.isIso h₀ _
    exact HomologicalComplex.Hom.isIso_of_components _
  have : QuasiIso (P.map R.ι') := inferInstance
  have h : QuasiIso (P.map R.ι' ≫ φ.app R.cochainComplex) := by
    rw [φ.naturality]
    infer_instance
  exact quasiIso_of_comp_left (P.map R.ι') (φ.app R.cochainComplex)

end Resolution

variable (F : C ⥤ AddCommGrpCat.{w}) {p q r : ℤ} (hpq : p + 1 = q) (hqr : q + 1 = r)

section Homotopy

variable {K L : CochainComplex C ℤ}

omit [HasLimitsOfShape (Discrete ℕ) C]

/-- The differential commutes with maps of complexes. -/
theorem map_d_map_f (f : K ⟶ L) (q r : ℤ) (x : F.obj (K.X q)) :
    F.map (L.d q r) (F.map (f.f q) x) = F.map (f.f r) (F.map (K.d q r) x) := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, f.comm, F.map_comp]
  rfl

include hpq hqr

variable [F.Additive]

/-- Homotopic maps agree on cocycles up to coboundaries. -/
theorem exists_map_f_eq_add {f g : K ⟶ L} (h : Homotopy f g) {x : F.obj (K.X q)}
    (hx : F.map (K.d q r) x = 0) :
    ∃ w, F.map (f.f q) x = F.map (g.f q) x + F.map (L.d p q) w := by
  refine ⟨F.map (h.hom q p) x, ?_⟩
  rw [h.comm q, dNext_eq _ (show (ComplexShape.up ℤ).Rel q r from hqr),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel p q from hpq), F.map_add, F.map_add, F.map_comp,
    F.map_comp]
  change F.map (h.hom r q) (F.map (K.d q r) x) + F.map (L.d p q) _ + F.map (g.f q) x = _
  rw [hx, map_zero, zero_add, add_comm]
  rfl

/-- A homotopy equivalence is surjective on cocycles up to coboundaries. -/
theorem exists_map_hom_eq (e : HomotopyEquiv K L) {y : F.obj (L.X q)}
    (hy : F.map (L.d q r) y = 0) :
    ∃ x, F.map (K.d q r) x = 0 ∧ ∃ w, F.map (e.hom.f q) x = y + F.map (L.d p q) w := by
  obtain ⟨w, hw⟩ := exists_map_f_eq_add F hpq hqr e.homotopyInvHomId hy
  refine ⟨F.map (e.inv.f q) y, by rw [map_d_map_f, hy, map_zero], w, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  refine hw.trans ?_
  rw [HomologicalComplex.id_f, F.map_id]
  rfl

/-- A homotopy equivalence is injective on cocycles up to coboundaries. -/
theorem exists_eq_map_d (e : HomotopyEquiv K L) {x : F.obj (K.X q)} (hx : F.map (K.d q r) x = 0)
    {w : F.obj (L.X p)} (h : F.map (e.hom.f q) x = F.map (L.d p q) w) :
    ∃ v, x = F.map (K.d p q) v := by
  obtain ⟨v, hv⟩ := exists_map_f_eq_add F hpq hqr e.homotopyHomInvId hx
  refine ⟨F.map (e.inv.f p) w - v, ?_⟩
  rw [map_sub, map_d_map_f, ← h, eq_sub_iff_add_eq]
  refine Eq.trans ?_ (hv.symm.trans ?_)
  · rw [HomologicalComplex.id_f, F.map_id]
    rfl
  · rw [HomologicalComplex.comp_f, F.map_comp]
    rfl

end Homotopy

section Tower

variable {K : CochainComplex C ℤ} (hK : HomologicalComplex.homotopyEquivalences C (.up ℤ)
  ((NatTrans.mapHomologicalComplex (towerMap a) (.up ℤ)).app K))

variable (K) in
/-- The projections of the countable power of a complex. -/
@[simps]
def complexPowerπ (n : ℕ) : ((countablePower C).mapHomologicalComplex (.up ℤ)).obj K ⟶ K where
  f q := countablePowerπ n (K.X q)
  comm' _ _ _ := (countablePower_map_π _ _).symm

/-- Elements of the countable power of a complex are sequences of elements. -/
theorem existsUnique_complexPowerπ_eq [PreservesLimitsOfShape (Discrete ℕ) F]
    (y : ℕ → F.obj (K.X q)) :
    ∃! y' : F.obj ((((countablePower C).mapHomologicalComplex (.up ℤ)).obj K).X q),
      ∀ n, F.map ((complexPowerπ K n).f q) y' = y n :=
  existsUnique_countablePowerπ_eq F y

variable [F.Additive]

/-- The effect of the tower map on elements. -/
theorem map_countablePowerπ_towerMap (n : ℕ) {M : C} (x : F.obj ((countablePower C).obj M)) :
    F.map (countablePowerπ n M) (F.map ((towerMap a).app M) x) =
      F.map (countablePowerπ n M) x - F.map (a.app M) (F.map (countablePowerπ (n + 1) M) x) := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, towerMap_app_π, F.map_sub, F.map_comp]
  rfl

/-- The tower map is bijective if and only if sequences of elements have unique sums. -/
theorem bijective_map_towerMap [PreservesLimitsOfShape (Discrete ℕ) F] {M : C} :
    Function.Bijective (F.map ((towerMap a).app M)) ↔
      ∀ y : ℕ → F.obj M, ∃! x : ℕ → F.obj M, ∀ n, x n = y n + F.map (a.app M) (x (n + 1)) := by
  have h := existsUnique_countablePowerπ_eq F (M := M)
  have h' {x y : F.obj ((countablePower C).obj M)} : F.map ((towerMap a).app M) x = y ↔
      ∀ n, F.map (countablePowerπ n M) x = F.map (countablePowerπ n M) y +
        F.map (a.app M) (F.map (countablePowerπ (n + 1) M) x) := by
    simp only [← sub_eq_iff_eq_add, ← map_countablePowerπ_towerMap]
    exact ⟨fun h n ↦ h ▸ rfl, fun h₁ ↦ (h _).unique h₁ fun _ ↦ rfl⟩
  rw [Function.bijective_iff_existsUnique]
  refine ⟨fun h₁ y ↦ ?_, fun h₁ y ↦ ?_⟩
  · obtain ⟨y', hy', -⟩ := h y
    obtain ⟨x, hx, hx'⟩ := h₁ y'
    refine ⟨fun n ↦ F.map (countablePowerπ n M) x, fun n ↦ hy' n ▸ h'.1 hx n, fun z hz ↦ ?_⟩
    obtain ⟨z', hz', -⟩ := h z
    refine (funext hz').symm.trans (funext fun n ↦ ?_)
    rw [hx' z' (h'.2 fun n ↦ by rw [hz', hz', hy', hz])]
  · obtain ⟨x, hx, hx'⟩ := h₁ fun n ↦ F.map (countablePowerπ n M) y
    obtain ⟨x', hx'', -⟩ := h x
    refine ⟨x', h'.2 fun n ↦ by rw [hx'', hx'', hx], fun z hz ↦ (h x).unique (fun n ↦ ?_) hx''⟩
    exact congrFun (hx' (fun n ↦ F.map (countablePowerπ n M) z) (h'.1 hz)) n

/-- The effect of the tower map on elements of a complex. -/
theorem map_complexPowerπ_towerMap (n : ℕ)
    (x : F.obj ((((countablePower C).mapHomologicalComplex (.up ℤ)).obj K).X q)) :
    F.map ((complexPowerπ K n).f q)
        (F.map (((NatTrans.mapHomologicalComplex (towerMap a) (.up ℤ)).app K).f q) x) =
      F.map ((complexPowerπ K n).f q) x -
        F.map (a.app (K.X q)) (F.map ((complexPowerπ K (n + 1)).f q) x) :=
  map_countablePowerπ_towerMap F n x

include hK hpq hqr

variable [PreservesLimitsOfShape (Discrete ℕ) F]

/-- Sequences of cocycles have sums up to coboundaries. -/
theorem exists_eq_add_add {y : ℕ → F.obj (K.X q)} (hy : ∀ n, F.map (K.d q r) (y n) = 0) :
    ∃ (x : ℕ → F.obj (K.X q)) (w : ℕ → F.obj (K.X p)), (∀ n, F.map (K.d q r) (x n) = 0) ∧
      ∀ n, x n = y n + F.map (a.app _) (x (n + 1)) + F.map (K.d p q) (w n) := by
  obtain ⟨e, he⟩ := hK
  obtain ⟨y', hy', -⟩ := existsUnique_complexPowerπ_eq F y
  obtain ⟨x, hx, w, hw⟩ := exists_map_hom_eq F hpq hqr e (y := y')
    ((existsUnique_complexPowerπ_eq F 0).unique (fun n ↦ by
      rw [← map_d_map_f, hy', hy]
      rfl) fun n ↦ map_zero _)
  refine ⟨fun n ↦ F.map ((complexPowerπ K n).f q) x, fun n ↦ F.map ((complexPowerπ K n).f p) w,
    fun n ↦ by rw [map_d_map_f, hx, map_zero], fun n ↦ ?_⟩
  have h := congrArg (F.map ((complexPowerπ K n).f q)) hw
  rw [he, map_complexPowerπ_towerMap, map_add, hy', ← map_d_map_f, sub_eq_iff_eq_add] at h
  exact h.trans (add_right_comm _ _ _)

/-- The sums of a sequence of cocycles are unique up to coboundaries. -/
theorem exists_eq_d {x : ℕ → F.obj (K.X q)} (hx : ∀ n, F.map (K.d q r) (x n) = 0)
    {w : ℕ → F.obj (K.X p)} (h : ∀ n, x n = F.map (a.app _) (x (n + 1)) + F.map (K.d p q) (w n))
    (n : ℕ) : ∃ v, x n = F.map (K.d p q) v := by
  obtain ⟨e, he⟩ := hK
  obtain ⟨x', hx', -⟩ := existsUnique_complexPowerπ_eq F x
  obtain ⟨w', hw', -⟩ := existsUnique_complexPowerπ_eq F w
  obtain ⟨v, hv⟩ := exists_eq_map_d F hpq hqr e (x := x') (w := w')
    ((existsUnique_complexPowerπ_eq F 0).unique (fun n ↦ by
      rw [← map_d_map_f, hx', hx]
      rfl) fun n ↦ map_zero _)
    ((existsUnique_complexPowerπ_eq F fun n ↦ F.map (K.d p q) (w n)).unique (fun n ↦ by
      rw [he, map_complexPowerπ_towerMap, hx', hx', h, add_sub_cancel_left]) fun n ↦ by
        rw [← map_d_map_f, hw'])
  refine ⟨F.map ((complexPowerπ K n).f p) v, ?_⟩
  rw [map_d_map_f, ← hv, hx']

end Tower

end ComparisonTheorems.GeometricCanonicalBasis
