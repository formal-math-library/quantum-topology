/-
The weight decomposition of the cohomology of a Satake module at a level.
-/
import Canon.LanglandsStatement.Satake.Cohomology
import Canon.Lemmas.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.LanglandsStatement.Satake.ClosureWeights

/-!
# Weight subspaces at a level

For a Satake module at a level restriction to the closures of the semi-infinite orbits of degree
`e` identifies `Hᵉ` with the sum of their weight functors, so the classes of weight `l`, which
restrict to zero on the other closures, are the summand of `l`: the weight subspaces decompose
the total cohomology, those of degree `e` making up the part of degree `e`. They are functorial in
the module.

## Main results

* `LanglandsSatake.map_mem_closureWeightsTotal`: functoriality.
* `LanglandsSatake.isInternal_closureWeightsTotal`: the decomposition.
* `LanglandsSatake.biSup_closureWeightsTotal_eq`: the parts of one degree.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement
open scoped DirectSum

namespace LanglandsSatake

section LinearAlgebra

variable {R : Type*} [CommRing R] {L : Type*} {E : Type*} [DecidableEq E] (d : L → E)
  {V : E → Type*} [∀ e, AddCommGroup (V e)] [∀ e, Module R (V e)]
  {T : L → Type*} [∀ l, AddCommGroup (T l)] [∀ l, Module R (T l)]
  (U : ∀ l, Submodule R (V (d l))) (f : ∀ e, V e ≃ₗ[R] ⨁ l : {l // d l = e}, T l.1)
  (hf : ∀ l a, a ∈ U l ↔ ∀ m : {m // d m = d l}, m.1 ≠ l → f (d l) a m = 0)

include hf

/-- Submodules cut out by coordinates span the part of their degree. -/
private theorem biSup_map_lof_eq (e : E) :
    ⨆ (l) (_ : d l = e), (U l).map (DirectSum.lof R E V (d l)) =
      LinearMap.range (DirectSum.lof R E V e) := by
  classical
  refine le_antisymm (iSup₂_le fun l hl => ?_) ?_
  · subst hl
    exact LinearMap.map_le_range
  · rintro _ ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := (f e).symm.surjective a
    induction b using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | of l z =>
      obtain ⟨l, rfl⟩ := l
      refine Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem rfl
        ⟨_, (hf l _).2 fun m hm => ?_, rfl⟩)
      rw [LinearEquiv.apply_symm_apply]
      exact DFinsupp.single_eq_of_ne fun h => hm (congrArg Subtype.val h)

/-- Submodules cut out by coordinates decompose the direct sum. -/
private theorem isInternal_map_lof [DecidableEq L] :
    DirectSum.IsInternal fun l => (U l).map (DirectSum.lof R E V (d l)) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun l => ?_) ?_
  · rw [Submodule.disjoint_def]
    rintro _ ⟨a, ha, rfl⟩ hmem
    let c : (⨁ e, V e) →ₗ[R] T l :=
      (DFinsupp.lapply (R := R) (M := fun m : {m // d m = d l} => T m.1) ⟨l, rfl⟩).comp
        ((f (d l)).toLinearMap.comp (DirectSum.component R E V (d l)))
    have hc : ⨆ (m) (_ : m ≠ l), (U m).map (DirectSum.lof R E V (d m)) ≤ LinearMap.ker c := by
      refine iSup₂_le fun m hm => ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [LinearMap.mem_ker]
      by_cases hd : d m = d l
      · have key : ∀ (e : E) (he : d m = e), ∀ q : {q // d q = e}, q.1 ≠ m →
            f e (DirectSum.component R E V e (DirectSum.lof R E V (d m) y)) q = 0 := by
          rintro e rfl q hq
          rw [DirectSum.component.lof_self]
          exact (hf m y).1 hy q hq
        exact key _ hd ⟨l, rfl⟩ hm.symm
      · simp only [c, LinearMap.comp_apply]
        rw [DirectSum.component.of, dif_neg hd, map_zero, map_zero]
    have h0 := LinearMap.mem_ker.1 (hc hmem)
    simp only [c, LinearMap.comp_apply, DirectSum.component.lof_self] at h0
    have : f (d l) a = 0 := DFinsupp.ext fun q => by
      by_cases hq : q.1 = l
      · obtain ⟨q, hq'⟩ := q
        obtain rfl : q = l := hq
        exact h0
      · exact (hf l a).1 ha q hq
    rw [LinearEquiv.map_eq_zero_iff] at this
    rw [this, map_zero]
  · refine eq_top_iff.2 fun x _ => ?_
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | of e z =>
      have hz : DirectSum.lof R E V e z ∈
          ⨆ (l) (_ : d l = e), (U l).map (DirectSum.lof R E V (d l)) := by
        rw [biSup_map_lof_eq d U f hf e]
        exact ⟨z, rfl⟩
      exact iSup₂_le (fun l _ => le_iSup (fun l => (U l).map (DirectSum.lof R E V (d l))) l) hz

end LinearAlgebra

section ObjectFamilies

/-! The two facts for values of functors, the degree being the value at `x`: the objects are then
written as the weight functors write them. -/

variable {R : Type u} [CommRing R] {C : Type*} [Category C] {W : Type*} [AddCommGroup W] (x : W)
  (F : ℤ → C ⥤ ModuleCat.{u} R) (G : (W →+ ℤ) → C ⥤ ModuleCat.{u} R) (A : C)
  (U : ∀ l : W →+ ℤ, Submodule R ((F (l x)).obj A))
  (f : ∀ e, (F e).obj A ≃ₗ[R] ⨁ l : {l : W →+ ℤ // l x = e}, (G l.1).obj A)
  (hf : ∀ (l : W →+ ℤ) a, a ∈ U l ↔
    ∀ m : {m : W →+ ℤ // m x = l x}, m.1 ≠ l → f (l x) a m = 0)

include hf

private theorem biSup_map_lof_obj_eq (e : ℤ) :
    ⨆ (l : W →+ ℤ) (_ : l x = e),
        (U l).map (DirectSum.lof R ℤ (fun e => ((F e).obj A : Type u)) (l x)) =
      LinearMap.range (DirectSum.lof R ℤ (fun e => ((F e).obj A : Type u)) e) :=
  biSup_map_lof_eq (R := R) (fun l : W →+ ℤ => l x) (V := fun e => ((F e).obj A : Type u))
    (T := fun l => ((G l).obj A : Type u)) U f hf e

private theorem isInternal_map_lof_obj [DecidableEq (W →+ ℤ)] :
    DirectSum.IsInternal fun l : W →+ ℤ =>
      (U l).map (DirectSum.lof R ℤ (fun e => ((F e).obj A : Type u)) (l x)) :=
  isInternal_map_lof (R := R) (fun l : W →+ ℤ => l x) (V := fun e => ((F e).obj A : Type u))
    (T := fun l => ((G l).obj A : Type u)) U f hf

end ObjectFamilies

/-- The submodules cut out by restriction to closed subsets are cut out by coordinates, for any
functors that restrict and split as cohomology does. -/
private theorem exists_equiv_of_clauses {R : Type u} [CommRing R] {C : Type*} [Category C]
    {W : Type*} [AddCommGroup W] {x : W} {F : ℤ → C ⥤ ModuleCat.{u} R}
    {G : (W →+ ℤ) → C ⥤ ModuleCat.{u} R} {T : Type*} [TopologicalSpace T]
    {D : ∀ Z : Set T, IsLocallyClosed Z → ℤ → C ⥤ ModuleCat.{u} R}
    (r : ∀ (Z : Set T) (hZ : IsClosed Z) (e : ℤ), F e ⟶ D Z hZ.isLocallyClosed e)
    {Z : (W →+ ℤ) → Set T} {hZ : ∀ l, IsClosed (Z l)}
    (t : ∀ l, G l ⟶ D (Z l) (hZ l).isLocallyClosed (l x)) {A : C} {p : Prop}
    {U : ∀ l : W →+ ℤ, Submodule R ((F (l x)).obj A)}
    (h : p ∧ (∀ l, Function.Bijective ((t l).app A).hom) ∧
      ∃ f : ∀ e : ℤ, ((F e).obj A) ≃ₗ[R] ⨁ l : {l : W →+ ℤ // l x = e}, (G l.1).obj A,
        ∀ (l : W →+ ℤ) (a : (F (l x)).obj A), ((t l).app A).hom (f (l x) a ⟨l, rfl⟩) =
          ((r (Z l) (hZ l) (l x)).app A).hom a)
    (hU : ∀ l, Function.Surjective ((t l).app A).hom →
      U l = ⨅ (m : W →+ ℤ) (_ : m ≠ l) (_ : m x = l x),
        LinearMap.ker ((r (Z m) (hZ m) (l x)).app A).hom) :
    ∃ f : ∀ e : ℤ, ((F e).obj A) ≃ₗ[R] ⨁ l : {l : W →+ ℤ // l x = e}, (G l.1).obj A,
      ∀ (l : W →+ ℤ) (a : (F (l x)).obj A),
        a ∈ U l ↔ ∀ m : {m : W →+ ℤ // m x = l x}, m.1 ≠ l → f (l x) a m = 0 := by
  obtain ⟨-, hbij, f, hf⟩ := h
  refine ⟨f, fun l a => ?_⟩
  have key : ∀ (e : ℤ) (m : W →+ ℤ) (hm : m x = e) (a : (F e).obj A),
      f e a ⟨m, hm⟩ = 0 ↔ ((r (Z m) (hZ m) e).app A).hom a = 0 := by
    rintro e m rfl a
    rw [← hf m a, map_eq_zero_iff _ (hbij m).1]
  rw [hU l (hbij l).2]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  exact ⟨fun h m hm => (key _ m.1 m.2 a).2 (h m.1 hm m.2),
    fun h m hm hd => (key _ m hd a).1 (h ⟨m, hd⟩ hm)⟩

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- Maps of modules preserve the weight subspaces. -/
theorem map_mem_closureWeightsTotal (n : ℕ) (l : X →+ ℤ)
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))} (f : M ⟶ M')
    {x : (totalPointPushforward (ρ.latticeAmbient n k)).obj M}
    (hx : x ∈ ρ.closureWeightsTotal P n l M) :
    ((totalPointPushforward (ρ.latticeAmbient n k)).map f).hom x ∈
      ρ.closureWeightsTotal P n l M' := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨((pointPushforward (ρ.latticeAmbient n k) (l P.twoRho)).map f).hom y, ?_,
    (DirectSum.lmap_lof (fun e => ((pointPushforward (ρ.latticeAmbient n k) e).map f).hom) _
      y).symm⟩
  simp only [MatrixRealisation.closureWeights, Submodule.mem_inf, Submodule.mem_comap,
    Submodule.mem_iInf, LinearMap.mem_range, LinearMap.mem_ker, SetLike.mem_coe] at hy ⊢
  obtain ⟨⟨z, hz⟩, hy⟩ := hy
  refine ⟨⟨((ρ.weightFunctor P n l).map f).hom z, ?_⟩, fun m hm hd => ?_⟩
  · have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((deRhamRestriction (ρ.latticeAmbient n k) (ρ.isClosed_semiInfiniteClosure P n l)
        (l P.twoRho)).naturality f)) y
    have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((ρ.weightFunctorToClosure P n l).naturality f)) z
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h h'
    exact h'.trans ((congrArg _ hz).trans h.symm)
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((deRhamRestriction (ρ.latticeAmbient n k) (ρ.isClosed_semiInfiniteClosure P n m)
      (l P.twoRho)).naturality f)) y
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [h, hy m hm hd, map_zero]

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) {N : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

include hG

/-- In degree `e` the classes of the weights of that degree decompose the cohomology, each weight
subspace being the classes with one component only. -/
theorem exists_closureWeights_equiv (hA : ρ.IsSatakeModule P N A) :
    ∃ f : ∀ e : ℤ, ((pointPushforward (ρ.latticeAmbient N k) e).obj A) ≃ₗ[k]
        ⨁ l : {l : X →+ ℤ // l P.twoRho = e}, (ρ.weightFunctor P N l.1).obj A,
      ∀ (l : X →+ ℤ) (a : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A),
        a ∈ ρ.closureWeights P N l A ↔
          ∀ m : {m : X →+ ℤ // m P.twoRho = l P.twoRho}, m.1 ≠ l → f (l P.twoRho) a m = 0 :=
  exists_equiv_of_clauses (x := P.twoRho)
    (D := @compactDeRham k _ (ρ.latticeAmbient N k) _ _ _)
    (@deRhamRestriction k _ (ρ.latticeAmbient N k) _ _ _)
    (hZ := ρ.isClosed_semiInfiniteClosure P N) (ρ.weightFunctorToClosure P N)
    (weightClauses hG ρ P N hA) fun l => ρ.closureWeights_eq_of_surjective P N l A

/-- **The parts of one degree.** -/
theorem biSup_closureWeightsTotal_eq (hA : ρ.IsSatakeModule P N A) (e : ℤ) :
    ⨆ (l : X →+ ℤ) (_ : l P.twoRho = e), ρ.closureWeightsTotal P N l A =
      (totalPointPushforwardGrading (ρ.latticeAmbient N k)).part A e := by
  obtain ⟨f, hf⟩ := exists_closureWeights_equiv ρ P hG hA
  exact biSup_map_lof_obj_eq P.twoRho (pointPushforward (ρ.latticeAmbient N k))
    (ρ.weightFunctor P N) A (fun l => ρ.closureWeights P N l A) f hf e

/-- **The weight subspaces decompose the cohomology.** -/
theorem isInternal_closureWeightsTotal [DecidableEq (X →+ ℤ)] (hA : ρ.IsSatakeModule P N A) :
    DirectSum.IsInternal fun l => ρ.closureWeightsTotal P N l A := by
  obtain ⟨f, hf⟩ := exists_closureWeights_equiv ρ P hG hA
  exact isInternal_map_lof_obj P.twoRho (pointPushforward (ρ.latticeAmbient N k))
    (ρ.weightFunctor P N) A (fun l => ρ.closureWeights P N l A) f hf

end LanglandsSatake

end
