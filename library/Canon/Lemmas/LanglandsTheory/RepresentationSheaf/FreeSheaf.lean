import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.RanContractible.BaseChangeSection
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.FreeGenerators
import Canon.Lemmas.LanglandsStatement.UnitTupleClasses

/-!
# Free sheaves and the classes of their generators

The base changes of a free complex on generators of degree zero are the free sheaf of that rank
on every prestack.  Its generators are cycles that generate freely, and along every edge the
combinations of them with constant coefficients go to themselves.

## Main definitions and results

* `LanglandsTheory.FreeSheafClasses.freeSheaf Y m`: the free sheaf of rank `m`.
* `LanglandsTheory.FreeSheafClasses.isFreelyGenerated_freeCycle`.
* `LanglandsTheory.FreeSheafClasses.free_single_sub_mem`.
-/

namespace LanglandsTheory.FreeSheafClasses

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory DerivedGeometry CommDGAlgCat InfinityCat SSet
open LanglandsStatement LanglandsStatement.UnitTupleClasses MonoidalCategory CartesianMonoidalCategory
open RanContractible

noncomputable section

section FreeSheaves

variable {k : Type u} [Field k] (m : ℕ)

/-- The free complex on `m` generators of degree zero over the ground ring. -/
abbrev freeComplex (k : Type u) [Field k] (m : ℕ) : SemifreeModule (groundAlgebra k).obj :=
  SemifreeModule.free (groundAlgebra k).obj fun _ : ULift.{u} (Fin m) => (0 : ℤ)

variable {m} {R : {A : CommDGAlgCat.{u} k // IsSemifree A}}
  (j : Fin (coefficientTuple (freeComplex k m) R).index.card)

/-- The differential acts on each coefficient. -/
theorem free_d_apply (x : ULift.{u} (Fin m) →₀ ((tensorForms R.1).obj (op ⦋0⦌)).obj.carrier)
    (i : ULift.{u} (Fin m)) :
    (show ULift.{u} (Fin m) →₀ ((tensorForms R.1).obj (op ⦋0⦌)).obj.carrier from
      (levelModule (coefficientTuple (freeComplex k m) R) j).d x) i =
      ((tensorForms R.1).obj (op ⦋0⦌)).obj.d (x i) := by
  refine Eq.trans ?_ (LanglandsTheory.d_freeGenerators_apply (A := (tensorForms R.1).obj (op ⦋0⦌)) x i)
  refine congrArg (fun δ => (SemifreeModule.extendD _ δ x : _ →₀ _) i) (funext fun l => ?_)
  exact (congrArg (Finsupp.mapRange _ (map_zero _)) (Finsupp.mapRange_zero (hf := map_zero _))).trans
    (Finsupp.mapRange_zero (hf := map_zero _))

/-- The coefficients of a generator are closed. -/
theorem d_single_one (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) (i : Fin m) (l : ULift.{u} (Fin m)) :
    ((tensorForms R.1).obj (op ⦋0⦌)).obj.d ((Finsupp.single (⟨i⟩ : ULift.{u} (Fin m)) 1 :
      ULift.{u} (Fin m) →₀ ((tensorForms R.1).obj (op ⦋0⦌)).obj.carrier) l) = 0 := by
  rw [Finsupp.single_apply]
  split
  · exact DGAlgCat.d_unit _
  · exact map_zero _

/-- The generators of the free tuple, as cycles. -/
def freeCycle (i : Fin m) : (levelModule (coefficientTuple (freeComplex k m) R) j).cycles 0 :=
  ⟨Finsupp.single ⟨i⟩ 1, SemifreeModule.single_mem _ (SetLike.one_mem_graded _) (zero_add _),
    Finsupp.ext fun l => (free_d_apply j _ l).trans (d_single_one R i l)⟩

/-- A combination of the generators has the given coefficients. -/
theorem sum_smul_freeCycle (r : Fin m → ((tensorForms R.1).obj (op ⦋0⦌)).obj.carrier) :
    ∑ i, r i • (freeCycle j i).1 = Finsupp.equivFunOnFinite.symm fun l : ULift.{u} (Fin m) => r l.down := by
  refine Finsupp.ext fun l => ?_
  refine (Finsupp.finsetSum_apply _ _ _).trans ?_
  refine (Finset.sum_eq_single l.down (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · exact (congrArg (r i * ·) (Finsupp.single_eq_of_ne fun h => hi (congrArg ULift.down h).symm)).trans (mul_zero _)
  · exact (congrArg (r l.down * ·) Finsupp.single_eq_same).trans (mul_one _)

/-- The generators generate freely. -/
theorem isFreelyGenerated_freeCycle : IsFreelyGenerated _ (freeCycle (R := R) j) := by
  refine fun n => ⟨fun z hz => ?_, fun r hr hb i => ?_⟩
  · change ULift.{u} (Fin m) →₀ ((tensorForms R.1).obj (op ⦋0⦌)).obj.carrier at z
    refine ⟨fun i => z ⟨i⟩, fun i => ⟨(sub_zero n) ▸ hz.1 ⟨i⟩, (free_d_apply j z ⟨i⟩).symm.trans
      (DFunLike.congr_fun (show _ = (0 : ULift.{u} (Fin m) →₀ _) from hz.2) ⟨i⟩)⟩, ?_⟩
    rw [sum_smul_freeCycle, show (Finsupp.equivFunOnFinite.symm fun l : ULift.{u} (Fin m) => z ⟨l.down⟩) = z
      from Finsupp.ext fun _ => rfl]
    exact (sub_eq_zero.2 (Eq.refl (show (levelModule (coefficientTuple (freeComplex k m) R) j).carrier from z))).symm ▸ zero_mem _
  · obtain ⟨w, hw, h⟩ := hb
    change ULift.{u} (Fin m) →₀ ((tensorForms R.1).obj (op ⦋0⦌)).obj.carrier at w
    refine ⟨w ⟨i⟩, (sub_zero (n + 1)) ▸ hw ⟨i⟩, ?_⟩
    rw [← free_d_apply j w ⟨i⟩]
    exact DFunLike.congr_fun (show _ = (Finsupp.equivFunOnFinite.symm fun l : ULift.{u} (Fin m) => r l.down) from h.trans (sum_smul_freeCycle j r)) ⟨i⟩


/-- The classes of the generators with given coefficients. -/
def freeClasses (M : SemifreeTuple k) (R : {A : CommDGAlgCat.{u} k // IsSemifree A})
    (h : M = coefficientTuple (freeComplex k m) R) (j : Fin M.index.card) :
    (Fin m → k) →+ (levelModule M j).homology 0 := by
  subst h
  exact AddMonoidHom.mk'
    (fun a => ∑ i, algebraMap k ((tensorForms R.1).obj (op ⦋0⦌)).zeroHomology (a i) •
      (QuotientAddGroup.mk (freeCycle j i) : (levelModule _ j).homology 0))
    fun a b => by simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]

/-- Their value. -/
theorem freeClasses_apply (a : Fin m → k) :
    freeClasses (coefficientTuple (freeComplex k m) R) R rfl j a =
      ∑ i, algebraMap k ((tensorForms R.1).obj (op ⦋0⦌)).zeroHomology (a i) •
        (QuotientAddGroup.mk (freeCycle j i) : (levelModule _ j).homology 0) :=
  rfl

/-- The classes are linear in the coefficients. -/
theorem freeClasses_smul (M : SemifreeTuple k) (R : {A : CommDGAlgCat.{u} k // IsSemifree A})
    (h : M = coefficientTuple (freeComplex k m) R) (j : Fin M.index.card) (a : k) (v : Fin m → k) :
    freeClasses M R h j (a • v) =
      algebraMap k ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology a • freeClasses M R h j v := by
  subst h
  erw [freeClasses_apply, freeClasses_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul]

/-- The combination of the generators with given coefficients, as a cycle. -/
def freeCombination (a : Fin m → k) :
    (levelModule (coefficientTuple (freeComplex k m) R) j).cycles 0 :=
  ∑ i, scaled _ (a i) (freeCycle j i)

/-- It has the class of the combination. -/
theorem mk_freeCombination (a : Fin m → k) :
    (QuotientAddGroup.mk (freeCombination j a) : (levelModule _ j).homology 0) =
      freeClasses (coefficientTuple (freeComplex k m) R) R rfl j a :=
  (map_sum (QuotientAddGroup.mk' _) (fun i => scaled _ (a i) (freeCycle j i)) Finset.univ).trans
    (Finset.sum_congr rfl fun i _ => (algebraMap_smul_mk _ (a i) _).symm)

end FreeSheaves

section FreeEdges

variable {k : Type u} [Field k] {m : ℕ}

/-- An edge of the section of free tuples is that of a map of algebras. -/
theorem freeSection_edge (T : (DGAlgebra k) _⦋1⦌) :
    ∃ σ, moduleEdgeMap ((baseChangeSection (freeComplex k m)).app _ T) =
      coefficientLevelHom (freeComplex k m) σ := by
  let T' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (semifreeAlgebras k).Obj := T
  let φ := (CoherentNerve.underlying T').map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  refine ⟨φ.1.app (op ⦋0⦌), Eq.trans ?_ (underlying_baseChangeFunctor_app (freeComplex k m) φ (op ⦋0⦌))⟩
  have hmap : ∀ {X Y : SimplicialThickening (ULift.{u} (Fin 2))} (p : X ⟶ Y),
      (CoherentNerve.underlying
        (EnrichedFunctor.comp SSet T' (baseChangeFunctor (freeComplex k m)))).map p =
        (CoherentNerve.underlying (baseChangeFunctor (freeComplex k m))).map
          ((CoherentNerve.underlying T').map p) := by
    intro X Y p
    rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map, CoherentNerve.underlying_map]
    exact (congrArg (fun z => (homEquiv' _ _).symm (((baseChangeFunctor (freeComplex k m)).map _ _).app _ z))
      (Equiv.apply_symm_apply _ _)).symm
  exact congrArg (fun h : (show (moduleTuples k).Obj from
      coefficientTuple (freeComplex k m) (T'.obj ⟨⟨0⟩⟩)) ⟶
    (show (moduleTuples k).Obj from coefficientTuple (freeComplex k m) (T'.obj ⟨⟨1⟩⟩)) =>
      h.1.app (op ⦋0⦌)) (hmap _)

/-- A map of free tuples is the map of algebras on the coefficients. -/
theorem single_coefficientLevelHom {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}}
    (σ : (tensorForms R.1).obj (op ⦋0⦌) ⟶ (tensorForms S.1).obj (op ⦋0⦌))
    (i : Fin ((coefficientTuple (freeComplex k m) R).level (op ⦋0⦌)).index.card)
    (j : Fin ((coefficientTuple (freeComplex k m) S).level (op ⦋0⦌)).index.card)
    (hij : (coefficientLevelHom (freeComplex k m) σ).indexHom i = some j)
    (x : (((coefficientTuple (freeComplex k m) R).level (op ⦋0⦌)).obj i).cycles 0) :
    ((coefficientLevelHom (freeComplex k m) σ).maps j).single i 0 x.1 x.2.1 =
      levelPush (freeComplex k m) σ x.1 := by
  obtain rfl : i = j := Option.some_injective _ hij
  exact congrArg (levelPush (freeComplex k m) σ) (by simp [DGModule.slot]; rfl)

/-- Along an edge of the free sheaf the combinations of the generators go to themselves. -/
theorem free_single_sub_mem (T : (DGAlgebra k) _⦋1⦌) (S : (moduleFamily k) _⦋1⦌)
    (hS : S = (baseChangeSection (freeComplex k m)).app _ T)
    {R R' : {A : CommDGAlgCat.{u} k // IsSemifree A}}
    (h : tupleOf ((moduleFamily k).δ 1 S) = coefficientTuple (freeComplex k m) R)
    (h' : tupleOf ((moduleFamily k).δ 0 S) = coefficientTuple (freeComplex k m) R')
    (i : Fin (tupleOf ((moduleFamily k).δ 1 S)).index.card)
    (j : Fin (tupleOf ((moduleFamily k).δ 0 S)).index.card)
    (hij : (moduleEdgeMap S).indexHom i = some j) (a : Fin m → k)
    (x : (levelModule (tupleOf ((moduleFamily k).δ 1 S)) i).cycles 0)
    (x' : (levelModule (tupleOf ((moduleFamily k).δ 0 S)) j).cycles 0)
    (hx : QuotientAddGroup.mk x = freeClasses _ R h i a)
    (hx' : QuotientAddGroup.mk x' = freeClasses _ R' h' j a) :
    ((moduleEdgeMap S).maps j).single i 0 x.1 x.2.1 - x'.1 ∈
      (levelModule (tupleOf ((moduleFamily k).δ 0 S)) j).boundaries 0 := by
  subst hS
  obtain rfl : R = (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (semifreeAlgebras k).Obj from T).obj ⟨⟨0⟩⟩ :=
    congrArg SemifreeTuple.alg (h.symm.trans rfl)
  obtain rfl : R' = (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (semifreeAlgebras k).Obj from T).obj ⟨⟨1⟩⟩ :=
    congrArg SemifreeTuple.alg (h'.symm.trans rfl)
  replace hx : QuotientAddGroup.mk x = QuotientAddGroup.mk (freeCombination i a) :=
    hx.trans (mk_freeCombination i a).symm
  replace hx' : QuotientAddGroup.mk x' = QuotientAddGroup.mk (freeCombination j a) :=
    hx'.trans (mk_freeCombination j a).symm
  obtain ⟨σ, hσ⟩ := freeSection_edge (m := m) T
  generalize moduleEdgeMap ((baseChangeSection (freeComplex k m)).app _ T) = f at hσ hij ⊢
  subst hσ
  refine Eq.mpr (congrArg (fun z => z - x'.1 ∈ _) (single_coefficientLevelHom σ i j hij x))
    (map_sub_mem_boundaries (levelPush (freeComplex k m) σ) (fun h l => σ.hom.map_mem (h l))
      (fun v => levelPush_d (freeComplex k m) σ v) hx hx' ?_)
  unfold freeCombination
  rw [AddSubgroup.val_finsetSum, AddSubgroup.val_finsetSum]
  refine (map_sum (levelPush (freeComplex k m) σ) _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
  refine (SemifreeModule.toBaseChange_smul _ σ.hom _ _).trans
    (congrArg₂ (· • ·) (σ.hom.toAlgHom.commutes (a l)) ?_)
  exact levelPush_gen (freeComplex k m) σ ⟨l⟩

end FreeEdges

section Sheaf

variable {k : Type u} [Field k] [Algebra ℚ k]

/-- The free modules of rank `m` are a sheaf. -/
theorem freeSheaf_mem (Y : Prestack k) (m : ℕ) :
    ((InfinityCat.homVertexEquiv _ _ (Prestack.dgPoints.algebra Y ≫ baseChangeSection (freeComplex k m)),
        InfinityCat.NFin.pt.{u + 1} 1) :
      ((ihom (Prestack.dgPoints Y : SSet.{u + 1})).obj (moduleFamily k) ⊗
        InfinityCat.NFin.{u + 1}) _⦋0⦌) ∈ (Prestack.QCohTensor Y).obj (op ⦋0⦌) :=
  Prestack.vertex_mem_QCohTensor Y _ _
    (by rw [Category.assoc, baseChangeSection_algebra, Category.comp_id])
    (by rw [Category.assoc, baseChangeSection_toNFin, SSet.comp_const])
    (fun _ => isCoCartesianEdge_baseChangeSection _ _)

/-- The free sheaf of rank `m`. -/
def freeSheaf (Y : Prestack k) (m : ℕ) : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨_, freeSheaf_mem Y m⟩, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-- The section of the free sheaf. -/
theorem sectionMap_freeSheaf (Y : Prestack k) (m : ℕ) :
    Prestack.sectionMap Y (freeSheaf Y m) =
      Prestack.dgPoints.algebra Y ≫ baseChangeSection (freeComplex k m) :=
  (InfinityCat.homVertexEquiv _ _).symm_apply_apply _

end Sheaf

end

end LanglandsTheory.FreeSheafClasses
