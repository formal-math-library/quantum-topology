import Canon.Lemmas.AlgebraicTopology.MooreElements
import Canon.Lemmas.InfinityCat.NerveBarConstants
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Classes of values without faces

The values without faces of a simplicial diagram of modules represent the elements of its
normalised homology: every such value has a class, every class has a representative, and a value
bounds exactly when its class is zero.

## Main definitions and results

* `InfinityCat.RelativeNerve.IsClassOf`
* `InfinityCat.RelativeNerve.exists_class_of_hasNoFaces`
* `InfinityCat.RelativeNerve.IsClassOf.bounds_iff`
-/

universe v

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology DerivedGeometry
  CategoryTheory.SimplicialObject

noncomputable section

namespace InfinityCat.RelativeNerve

variable {k : Type v} [Ring k] {I : Type (v + 1)} [SmallCategory I]
  (G : SimplicialObject (I ⥤ ModuleCat.{v + 1} k))

/-- The values without faces at an object. -/
def noFaceSubmodule (i : I) : ∀ m : ℕ, Submodule k ((G _⦋m⦌).obj i)
  | 0 => ⊤
  | m + 1 => ⨅ l : Fin (m + 2), LinearMap.ker ((G.δ l).app i).hom

theorem mem_noFaceSubmodule {i : I} : ∀ {m : ℕ} (y : (G _⦋m⦌).obj i),
    y ∈ noFaceSubmodule G i m ↔ HasNoFaces (A := valuesAt G i) y
  | 0, _ => iff_of_true Submodule.mem_top trivial
  | _ + 1, _ => (Submodule.mem_iInf _).trans (forall_congr' fun _ => LinearMap.mem_ker)

/-- Values without faces go to values without faces. -/
theorem map_mem_noFaceSubmodule {i i' : I} (g : i ⟶ i') {m : ℕ} {y : (G _⦋m⦌).obj i}
    (hy : y ∈ noFaceSubmodule G i m) : (G _⦋m⦌).map g y ∈ noFaceSubmodule G i' m :=
  (mem_noFaceSubmodule G _).2
    (hasNoFaces_map (valuesRestrict G g) ((mem_noFaceSubmodule G y).1 hy))

/-- The values without faces, as a functor. -/
def noFaceValues (m : ℕ) : I ⥤ ModuleCat.{v + 1} k where
  obj i := ModuleCat.of k (noFaceSubmodule G i m)
  map g := ModuleCat.ofHom (((G _⦋m⦌).map g).hom.restrict fun _ => map_mem_noFaceSubmodule G g)
  map_id i := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (congr($((G _⦋m⦌).map_id i) x.1)))
  map_comp g g' := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (congr($((G _⦋m⦌).map_comp g g') x.1)))

/-- The inclusion of the values without faces. -/
def noFaceIncl (m : ℕ) : noFaceValues G m ⟶ G _⦋m⦌ where
  app _ := ModuleCat.ofHom (Submodule.subtype _)
  naturality _ _ _ := rfl

/-- A value without faces has no faces, as a map. -/
theorem noFaceIncl_δ {m : ℕ} (l : Fin (m + 2)) : noFaceIncl G (m + 1) ≫ G.δ l = 0 :=
  NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (mem_noFaceSubmodule G x.1).1 x.2 l))

/-- The values without faces are normalised. -/
theorem noFaceIncl_factors : ∀ m : ℕ,
    (NormalizedMooreComplex.objX G m).Factors (noFaceIncl G m)
  | 0 => Subobject.top_factors _
  | _ + 1 => factors_objX _ _ fun l => noFaceIncl_δ G l.succ

/-- The values without faces are cycles. -/
theorem toMoore_noFaceIncl_d : ∀ m : ℕ,
    toMoore G (noFaceIncl G m) (noFaceIncl_factors G m) ≫
      (mooreChains G).d m ((ComplexShape.down ℕ).next m) = 0
  | 0 => (congrArg (_ ≫ ·) ((mooreChains G).shape _ _ (by simp))).trans comp_zero
  | m + 1 => by
    rw [ChainComplex.next_nat_succ, ← cancel_mono (mooreSimplex G m), zero_comp, Category.assoc,
      d_mooreSimplex, toMoore_simplex_assoc, noFaceIncl_δ]

/-- The cycle of a value without faces. -/
def noFaceCycle (m : ℕ) : noFaceValues G m ⟶ (mooreChains G).cycles m :=
  (mooreChains G).liftCycles (toMoore G (noFaceIncl G m) (noFaceIncl_factors G m))
    ((ComplexShape.down ℕ).next m) rfl (toMoore_noFaceIncl_d G m)

/-- The simplex of a cycle. -/
abbrev cycleSimplex (m : ℕ) : (mooreChains G).cycles m ⟶ G _⦋m⦌ :=
  (mooreChains G).iCycles m ≫ mooreSimplex G m

/-- The cycle of a value has that value. -/
theorem noFaceCycle_simplex (m : ℕ) : noFaceCycle G m ≫ cycleSimplex G m = noFaceIncl G m :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ mooreSimplex G m) ((mooreChains G).liftCycles_i _ _ _ _)).trans
      (toMoore_simplex _ _ _))

/-- A cycle is determined by its simplex. -/
theorem cycleSimplex_app_injective (m : ℕ) (i : I) :
    Function.Injective ((cycleSimplex G m).app i) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- An element of the homology is the class of a value. -/
def IsClassOf {i : I} {m : ℕ} (y : (valuesAt G i) _⦋m⦌)
    (h : ((mooreChains G).homology m).obj i) : Prop :=
  ∃ x : ((mooreChains G).cycles m).obj i,
    (cycleSimplex G m).app i x = y ∧ ((mooreChains G).homologyπ m).app i x = h

variable {G}

/-- A value without faces has a class. -/
theorem exists_class_of_hasNoFaces {i : I} {m : ℕ} {y : (valuesAt G i) _⦋m⦌}
    (hy : HasNoFaces (A := valuesAt G i) y) : ∃ h, IsClassOf G y h :=
  ⟨_, (noFaceCycle G m).app i ⟨y, (mem_noFaceSubmodule G y).2 hy⟩,
    congr(($(noFaceCycle_simplex G m)).app i
      (⟨y, (mem_noFaceSubmodule G y).2 hy⟩ : (noFaceValues G m).obj i)), rfl⟩

/-- The simplex of a cycle has no faces. -/
theorem hasNoFaces_cycleSimplex {i : I} {m : ℕ} (x : ((mooreChains G).cycles m).obj i) :
    HasNoFaces (A := valuesAt G i) ((cycleSimplex G m).app i x) := by
  cases m with
  | zero => trivial
  | succ m =>
    intro l
    have h : cycleSimplex G (m + 1) ≫ G.δ l = 0 :=
      (Category.assoc _ _ _).trans (iCycles_mooreSimplex_δ G l)
    exact congr(($h).app i x)

/-- Every class has a representative without faces. -/
theorem exists_representative {i : I} {m : ℕ} (h : ((mooreChains G).homology m).obj i) :
    ∃ y, HasNoFaces (A := valuesAt G i) y ∧ IsClassOf G y h := by
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (((mooreChains G).homologyπ m).app i)).1
    inferInstance h
  exact ⟨_, hasNoFaces_cycleSimplex x, x, rfl, hx⟩

/-- The class of a difference. -/
theorem IsClassOf.sub {i : I} {m : ℕ} {y y' : (valuesAt G i) _⦋m⦌}
    {h h' : ((mooreChains G).homology m).obj i} (hy : IsClassOf G y h) (hy' : IsClassOf G y' h') :
    IsClassOf G (y - y') (h - h') := by
  obtain ⟨x, rfl, rfl⟩ := hy
  obtain ⟨x', rfl, rfl⟩ := hy'
  exact ⟨x - x', map_sub ((cycleSimplex G m).app i).hom x x',
    map_sub (((mooreChains G).homologyπ m).app i).hom x x'⟩

/-- Classes are natural in the object. -/
theorem IsClassOf.restrict {i i' : I} (g : i ⟶ i') {m : ℕ} {y : (valuesAt G i) _⦋m⦌}
    {h : ((mooreChains G).homology m).obj i} (hy : IsClassOf G y h) :
    IsClassOf G ((valuesRestrict G g).app (op ⦋m⦌) y)
      (((mooreChains G).homology m).map g h) := by
  obtain ⟨x, rfl, rfl⟩ := hy
  exact ⟨((mooreChains G).cycles m).map g x, congr($((cycleSimplex G m).naturality g) x),
    congr($(((mooreChains G).homologyπ m).naturality g) x)⟩

/-- Classes are natural in the diagram. -/
theorem IsClassOf.map {G' : SimplicialObject (I ⥤ ModuleCat.{v + 1} k)} (f : G ⟶ G')
    {φ : mooreChains G ⟶ mooreChains G'} (hφ : φ = (normalizedMooreComplex _).map f) {i : I}
    {m : ℕ} {y : (valuesAt G i) _⦋m⦌} {h : ((mooreChains G).homology m).obj i}
    (hy : IsClassOf G y h) :
    IsClassOf G' ((valuesMap f i).app (op ⦋m⦌) y)
      ((HomologicalComplex.homologyMap φ m).app i h) := by
  obtain ⟨x, rfl, rfl⟩ := hy
  have e : HomologicalComplex.cyclesMap φ m ≫ cycleSimplex G' m =
      cycleSimplex G m ≫ f.app (op ⦋m⦌) := by
    rw [cycleSimplex, ← Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc, hφ,
      map_mooreSimplex, Category.assoc]
  exact ⟨(HomologicalComplex.cyclesMap φ m).app i x, congr(($e).app i x),
    congr(($(HomologicalComplex.homologyπ_naturality φ m)).app i x).symm⟩

variable (G) in
/-- The boundary of a chain, as a cycle, has as simplex the zeroth face of its simplex. -/
theorem toCycles_cycleSimplex (m : ℕ) :
    (mooreChains G).toCycles (m + 1) m ≫ cycleSimplex G m = mooreSimplex G (m + 1) ≫ G.δ 0 :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ mooreSimplex G m) ((mooreChains G).toCycles_i (m + 1) m)).trans
      (d_mooreSimplex G m))

/-- A cycle with zero class is a boundary, at every object. -/
theorem exists_toCycles_eq {i : I} {m : ℕ} {x : ((mooreChains G).cycles m).obj i}
    (hx : ((mooreChains G).homologyπ m).app i x = 0) :
    ∃ b : ((mooreChains G).X (m + 1)).obj i, ((mooreChains G).toCycles (m + 1) m).app i b = x := by
  let K := mooreChains G
  let S : ShortComplex (I ⥤ ModuleCat.{v + 1} k) :=
    ShortComplex.mk (K.toCycles (m + 1) m) (K.homologyπ m)
      (K.toCycles_comp_homologyπ (m + 1) m)
  have hS : S.Exact :=
    S.exact_of_g_is_cokernel (K.homologyIsCokernel (m + 1) m (ChainComplex.prev ℕ m))
  exact (ShortComplex.moduleCat_exact_iff _).1 (hS.map ((evaluation I _).obj i)) x hx

/-- **A value bounds exactly when its class is zero.** -/
theorem IsClassOf.bounds_iff {i : I} {m : ℕ} {y : (valuesAt G i) _⦋m⦌}
    {h : ((mooreChains G).homology m).obj i} (hy : IsClassOf G y h) :
    Bounds (A := valuesAt G i) y ↔ h = 0 := by
  obtain ⟨x, hxy, rfl⟩ := hy
  refine ⟨fun ⟨e, he₀, he⟩ => ?_, fun hx => ?_⟩
  · obtain ⟨b, hb⟩ := exists_mooreSimplex_eq G i e he
    have hbx : ((mooreChains G).toCycles (m + 1) m).app i b = x :=
      cycleSimplex_app_injective G m i ((congr(($(toCycles_cycleSimplex G m)).app i b)).trans
        ((congrArg ((G.δ 0).app i) hb).trans (he₀.trans hxy.symm)))
    rw [← hbx]
    exact congr(($((mooreChains G).toCycles_comp_homologyπ (m + 1) m)).app i b)
  · obtain ⟨b, hb⟩ := exists_toCycles_eq hx
    refine ⟨(mooreSimplex G (m + 1)).app i b, ?_, fun l =>
      congr(($(mooreSimplex_δ_succ G l)).app i b)⟩
    exact (congr(($(toCycles_cycleSimplex G m)).app i b)).symm.trans
      ((congrArg ((cycleSimplex G m).app i) hb).trans hxy)

end InfinityCat.RelativeNerve

end
