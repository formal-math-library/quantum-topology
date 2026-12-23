import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreHomology
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PairComplexIso

/-!
# Base change along the quotient by an ideal of idempotents is onto on homology

Let the maps of rings of a lift of tuples be surjective, each element of their kernels being killed
by a scalar that is one in the target.  Then a cycle of the target lifts to a chain whose boundary
is killed by such a scalar, so the lift is surjective on total homology.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.surjective_homologyHom`, with the case
  `surjective_homologyHom_of_isStronglyCocartesian` of coCartesian maps.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul SimplicialDifferential

noncomputable section

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- Multiplication of the simplicial module at a position by a scalar. -/
def scalarAt (X : SimplicialModuleTuple k) (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) (c : k) :
    X.moduleAt a ⟶ X.moduleAt a :=
  PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom
        ((X.obj.obj n).obj (X.positionAt a n)).carrier
        (algebraMap k (X.obj.obj n).alg.obj.carrier c))
      naturality := fun _ _ f => AddCommGrpCat.ext fun x =>
        (congrArg (· • X.levelMap a f x) ((X.obj.map f).algHom.hom.toAlgHom.commutes c)).symm.trans
          (X.levelMap_smul a f _ x).symm }
    fun n r x => by
      let M := ((X.obj.obj n).obj (X.positionAt a n)).carrier
      let s : (X.obj.obj n).alg.obj.carrier := r
      let y : M := x
      change algebraMap k (X.obj.obj n).alg.obj.carrier c • s • y =
        s • algebraMap k (X.obj.obj n).alg.obj.carrier c • y
      rw [smul_smul, smul_smul, Algebra.commutes]

/-- Multiplication by a scalar commutes with the differential. -/
theorem differentialAt_comp_scalarAt (X : SimplicialModuleTuple k)
    (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) (c : k) :
    X.differentialAt a ≫ scalarAt X a c = scalarAt X a c ≫ X.differentialAt a :=
  PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (DGModule.d_smul_of_cycle _ (X.mem_deg_zero n _) (X.alg_d_eq_zero n _) x).symm)

variable {X Y : SimplicialModuleTuple k} {a : Fin (X.obj.obj (op ⦋0⦌)).index.card}
  {b : Fin (Y.obj.obj (op ⦋0⦌)).index.card} (h : X ⟶ Y)
  (ha : fibre (h.hom.app (op ⦋0⦌)).indexHom b = {a})

/-- The scalars that are one at every level of a tuple. -/
def unitScalars (Y : SimplicialModuleTuple k) : Submonoid k :=
  ⨅ n, (⊥ : Submonoid (Y.obj.obj n).alg.obj.carrier).comap (algebraMap k _)

theorem mem_unitScalars {c : k} :
    c ∈ unitScalars Y ↔ ∀ n, algebraMap k (Y.obj.obj n).alg.obj.carrier c = 1 := by
  simp [unitScalars, Submonoid.mem_iInf]

section Level

variable (hl : ∀ n, ModuleTuple.IsLevelLift (h.hom.app n))
  (hs : ∀ n, Function.Surjective (h.hom.app n).algHom.hom.toAlgHom)
  (hk : ∀ n r, (h.hom.app n).algHom.hom.toAlgHom r = 0 →
    ∃ c ∈ unitScalars Y, algebraMap k _ c * r = 0)
include hl

include hs in
/-- The lift is surjective at every level. -/
theorem surjective_levelHom (n : SimplexCategoryᵒᵖ) : Function.Surjective (levelHom h ha n) := by
  obtain ⟨ι, e, b', hb⟩ := ModuleTuple.exists_basis_of_fibre_eq_singleton (X.property.2.2 n) _
    (hl n) (fibre_app_positionAt h ha n)
  intro y
  have hy : y ∈ Submodule.span (Y.obj.obj n).alg.obj.carrier (Set.range b') :=
    b'.span_eq ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨e i, (hb i).symm⟩
  | zero => exact ⟨0, map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨⟨x, rfl⟩, x', rfl⟩ := hy, hz
    exact ⟨x + x', map_add _ _ _⟩
  | smul r y _ hy =>
    obtain ⟨⟨x, rfl⟩, s, rfl⟩ := hy, hs n r
    exact ⟨s • x, MultilinearMap.extend_smul _ (fibre_app_positionAt h ha n) s x⟩

include hk in
/-- An element that the lift kills is killed by a scalar that is one in the target. -/
theorem exists_smul_eq_zero (n : SimplexCategoryᵒᵖ)
    (x : ((X.obj.obj n).obj (X.positionAt a n)).carrier) (hx : levelHom h ha n x = 0) :
    ∃ c ∈ unitScalars Y, algebraMap k (X.obj.obj n).alg.obj.carrier c • x = 0 := by
  classical
  obtain ⟨ι, e, b', hb⟩ := ModuleTuple.exists_basis_of_fibre_eq_singleton (X.property.2.2 n) _
    (hl n) (fibre_app_positionAt h ha n)
  have key : ∀ i, b'.repr (levelHom h ha n x) i =
      (h.hom.app n).algHom.hom.toAlgHom (e.repr x i) := by
    have hy : x ∈ Submodule.span (X.obj.obj n).alg.obj.carrier (Set.range e) :=
      e.span_eq ▸ Submodule.mem_top
    clear hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      intro i
      have : levelHom h ha n (e j) = b' j := (hb j).symm
      rw [this, b'.repr_self, e.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
    | zero => simp
    | add y z _ _ hy hz => intro i; simp [hy, hz]
    | smul r y _ hy =>
      intro i
      have : levelHom h ha n (r • y) =
          (h.hom.app n).algHom.hom.toAlgHom r • levelHom h ha n y :=
        MultilinearMap.extend_smul _ (fibre_app_positionAt h ha n) r y
      rw [this]
      simp [hy]
  choose c hc hc₀ using fun i => hk n (e.repr x i) ((key i).symm.trans (by rw [hx]; simp))
  refine ⟨∏ i ∈ (e.repr x).support, c i, Submonoid.prod_mem _ fun i _ => hc i, ?_⟩
  refine e.ext_elem fun i => ?_
  rw [map_smul, map_zero, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply]
  by_cases hi : i ∈ (e.repr x).support
  · rw [← Finset.prod_erase_mul _ _ hi, map_mul, mul_assoc, hc₀, mul_zero]
  · rw [Finsupp.notMem_support_iff.1 hi, mul_zero]

end Level

/-- **A lift is surjective on total homology** when its maps of rings are surjective and each
element of their kernels is killed by a scalar that is one in the target. -/
theorem surjective_homologyHom (hl : ∀ n, ModuleTuple.IsLevelLift (h.hom.app n))
    (hs : ∀ n, Function.Surjective (h.hom.app n).algHom.hom.toAlgHom)
    (hk : ∀ n r, (h.hom.app n).algHom.hom.toAlgHom r = 0 →
      ∃ c ∈ unitScalars Y, algebraMap k _ c * r = 0) :
    Function.Surjective (homologyHom h ha) := by
  classical
  intro v
  induction v using QuotientAddGroup.induction_on with
  | H y =>
    obtain ⟨x, hx⟩ : ∃ x, totalHomAt h ha x = y.1 := (DirectSum.map_surjective _).2
      (fun p => surjective_levelHom h ha hl hs (op ⦋p⦌)) y.1
    let z := X.totalDifferential a x
    have hz : ∀ p, levelHom h ha (op ⦋p⦌) (z p) = 0 := fun p => by
      have : totalHomAt h ha z = 0 :=
        (totalHomAt_totalDifferential h ha x).trans ((congrArg _ hx).trans y.2)
      exact (totalHom_apply _ _ z p).symm.trans (congrArg (fun w : Y.Totalization b => w p) this)
    choose c hc hc₀ using fun p => exists_smul_eq_zero h ha hl hk _ _ (hz p)
    let s := ∏ p ∈ DFinsupp.support z, c p
    have hs : s ∈ unitScalars Y := Submonoid.prod_mem _ fun p _ => hc p
    let w := totalHom (X.moduleAt a) (scalarAt X a s) x
    have hw : X.totalDifferential a w = 0 := by
      refine (totalHom_totalMap _ _ _ _ (differentialAt_comp_scalarAt X a s) x).symm.trans
        (DFinsupp.ext fun p => (totalHom_apply _ _ z p).trans ?_)
      let u : ((X.obj.obj (op ⦋p⦌)).obj (X.positionAt a (op ⦋p⦌))).carrier := z p
      change algebraMap k (X.obj.obj (op ⦋p⦌)).alg.obj.carrier s • u = 0
      by_cases hp : p ∈ DFinsupp.support z
      · rw [show s = _ from (Finset.prod_erase_mul _ _ hp).symm, map_mul, mul_smul]
        exact (congrArg _ (hc₀ p)).trans (smul_zero _)
      · rw [show u = 0 from DFinsupp.notMem_support_iff.1 hp, smul_zero]
    have hw' : totalHomAt h ha w = y.1 := by
      refine Eq.trans (DFinsupp.ext fun p => ?_) hx
      refine (totalHom_apply _ _ w p).trans (Eq.trans ?_ (totalHom_apply _ _ x p).symm)
      refine (congrArg (levelHom h ha (op ⦋p⦌)) (totalHom_apply _ (scalarAt X a s) x p)).trans ?_
      refine (MultilinearMap.extend_smul _ (fibre_app_positionAt h ha _) _ _).trans ?_
      rw [AlgHom.commutes, mem_unitScalars.1 hs]
      exact one_smul _ _
    exact ⟨QuotientAddGroup.mk ⟨w, hw⟩, congrArg QuotientAddGroup.mk (Subtype.ext hw')⟩

/-- A coCartesian map of tuples over a surjective map of algebras is surjective on total homology
when each element of the kernel is killed by a scalar that is one in the target. -/
theorem surjective_homologyHom_of_isStronglyCocartesian
    {i i' : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}} (f : i ⟶ i')
    [(base k).IsStronglyCocartesian f h] (hs : ∀ n, Function.Surjective (f.1.app n).hom)
    (hk : ∀ n r, (f.1.app n).hom r = 0 →
      ∃ c : k, (∀ m, algebraMap k (i'.1.obj m) c = 1) ∧ algebraMap k (i.1.obj n) c * r = 0) :
    Function.Surjective (homologyHom h ha) := by
  obtain rfl := IsHomLift.domain_eq (base k) f h
  obtain rfl := IsHomLift.codomain_eq (base k) f h
  have hl := isLevelLift_of_isStronglyCocartesian f h
  obtain rfl := IsHomLift.eq_of_isHomLift (base k) f h
  exact surjective_homologyHom h ha hl hs fun n r hr =>
    (hk n r hr).imp fun c hc => ⟨mem_unitScalars.2 hc.1, hc.2⟩

end DerivedGeometry.SimplicialModuleTuple

end
