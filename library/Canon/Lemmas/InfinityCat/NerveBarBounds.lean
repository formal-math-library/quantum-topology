import Canon.Lemmas.InfinityCat.NerveBarContraction
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The values of sections without faces form natural classes

A simplex of a simplicial group bounds if it is the zeroth face of a simplex whose other faces
vanish.  A section without faces takes, at the constant chains on two objects joined by a
morphism, values that differ by a simplex that bounds: for vertices the edge of the morphism is
the bound, and a section of higher dimension is moved to the loops.

## Main definitions and results

* `InfinityCat.RelativeNerve.Bounds`
* `InfinityCat.RelativeNerve.valuesRestrict`, `InfinityCat.RelativeNerve.valuesMap`: the maps of
  groups of values of a morphism and of a map of diagrams.
* `InfinityCat.RelativeNerve.exists_path_loop`: a section without faces as the end of a path.
* `InfinityCat.RelativeNerve.bounds_map_sectionAt_sub`: the classes of the values are natural.
* `InfinityCat.RelativeNerve.bounds_loop`: classes of loops.
-/

universe v u

open CategoryTheory Limits SSet Simplicial Opposite AlgebraicTopology InfinityCat.Monadicity
  DerivedGeometry CategoryTheory.SimplicialObject

noncomputable section

namespace InfinityCat.RelativeNerve

/-- A simplex bounds if it is the zeroth face of a simplex with all other faces zero. -/
def Bounds {A : SimplicialObject AddCommGrpCat.{u}} {m : ℕ} (x : A _⦋m⦌) : Prop :=
  ∃ e : A _⦋m + 1⦌, A.δ 0 e = x ∧ ∀ l : Fin (m + 1), A.δ l.succ e = 0

variable {k : Type v} [Ring k] {I : Type u} [SmallCategory I]
  {G : SimplicialObject (I ⥤ ModuleCat.{max u v} k)}

/-- A map of sections commutes with faces. -/
theorem δ_sectionsMap {G' : SimplicialObject (I ⥤ ModuleCat.{max u v} k)} (f : G ⟶ G') {m : ℕ}
    (l : Fin (m + 2)) (y : (sectionsGroup G) _⦋m + 1⦌) :
    (sectionsGroup G').δ l ((sectionsMap f).app (op ⦋m + 1⦌) y) =
      (sectionsMap f).app (op ⦋m⦌) ((sectionsGroup G).δ l y) :=
  congr($((sectionsMap f).naturality (SimplexCategory.δ l).op) y).symm

/-- Evaluation commutes with faces. -/
theorem δ_sectionAt {i : I} {m : ℕ} (l : Fin (m + 2)) (y : (sectionsGroup G) _⦋m + 1⦌) :
    (valuesAt G i).δ l ((sectionAt G i).app (op ⦋m + 1⦌) y) =
      (sectionAt G i).app (op ⦋m⦌) ((sectionsGroup G).δ l y) :=
  congr($((sectionAt G i).naturality (SimplexCategory.δ l).op) y).symm

variable (G) in
/-- The map of the groups of values of a morphism of `I`. -/
def valuesRestrict {i i' : I} (g : i ⟶ i') : valuesAt G i ⟶ valuesAt G i' :=
  Functor.whiskerRight (Functor.whiskerLeft G ((evaluation I _).map g))
    (forget₂ (ModuleCat.{max u v} k) AddCommGrpCat.{max u v})

/-- The map of the groups of values of a map of diagrams. -/
def valuesMap {G' : SimplicialObject (I ⥤ ModuleCat.{max u v} k)} (f : G ⟶ G') (i : I) :
    valuesAt G i ⟶ valuesAt G' i :=
  Functor.whiskerRight (Functor.whiskerRight f ((evaluation I _).obj i))
    (forget₂ (ModuleCat.{max u v} k) AddCommGrpCat.{max u v})

/-- A map of groups of values commutes with restriction. -/
theorem valuesMap_restrict {G' : SimplicialObject (I ⥤ ModuleCat.{max u v} k)} (f : G ⟶ G')
    {i i' : I} (g : i ⟶ i') {j : SimplexCategoryᵒᵖ} (x : (valuesAt G i).obj j) :
    (valuesMap f i').app j ((valuesRestrict G g).app j x) =
      (valuesRestrict G' g).app j ((valuesMap f i).app j x) :=
  congr($((f.app j).naturality g) x)

/-- A map of simplicial groups commutes with faces. -/
theorem δ_map {A B : SimplicialObject AddCommGrpCat.{u}} (f : A ⟶ B) {m : ℕ}
    (l : Fin (m + 2)) (x : A _⦋m + 1⦌) :
    B.δ l (f.app (op ⦋m + 1⦌) x) = f.app (op ⦋m⦌) (A.δ l x) :=
  congr($(f.naturality (SimplexCategory.δ l).op) x).symm

/-- A map of simplicial groups sends zero to zero. -/
theorem app_apply_zero {A B : SimplicialObject AddCommGrpCat.{u}} (f : A ⟶ B)
    (j : SimplexCategoryᵒᵖ) : f.app j (0 : A.obj j) = 0 :=
  map_zero (f.app j).hom

/-- The faces of zero are zero. -/
theorem δ_apply_zero {A : SimplicialObject AddCommGrpCat.{u}} {m : ℕ} (l : Fin (m + 2)) :
    A.δ l (0 : A _⦋m + 1⦌) = 0 :=
  map_zero (A.δ l).hom

/-- The end of a loop at an object is zero. -/
theorem valuesMap_pathEnd_loopIncl {i : I} {j : SimplexCategoryᵒᵖ}
    (w : (valuesAt (loopObject G) i).obj j) :
    (valuesMap (pathEnd G) i).app j ((valuesMap (loopIncl G) i).app j w) = 0 :=
  congr(($(NatTrans.congr_app (loopIncl_pathEnd G) j)).app i w)

/-- Evaluation of the image of a section. -/
theorem sectionAt_sectionsMap {G' : SimplicialObject (I ⥤ ModuleCat.{max u v} k)} (f : G ⟶ G')
    {i : I} {j : SimplexCategoryᵒᵖ} (y : (sectionsGroup G).obj j) :
    (sectionAt G' i).app j ((sectionsMap f).app j y) =
      (valuesMap f i).app j ((sectionAt G i).app j y) :=
  rfl

/-- A section of paths that ends at zero is a section of loops. -/
theorem exists_loop_eq {j : SimplexCategoryᵒᵖ} (y : (sectionsGroup (pathObject G)).obj j)
    (hy : (sectionsMap (pathEnd G)).app j y = 0) :
    ∃ a, (sectionsMap (loopIncl G)).app j a = y :=
  ⟨kernel.lift (pathEnd G) y hy, kernel.lift_ι (pathEnd G) y hy⟩

/-- A lift to the paths of a normalised null homotopy. -/
theorem exists_path_lift {j : SimplexCategory} (z : (sectionsGroup G).obj (op j))
    (h : Nonempty (_root_.Homotopy
      ((normalizedMooreComplex _).map (show (barTimes k I).obj j ⟶ G from z)) 0)) :
    ∃ y, (sectionsMap (pathEnd G)).app (op j) y = z :=
  h.elim fun H => exists_pathEnd_eq G _ H

/-- **A section without faces of positive dimension is the end of a path** whose faces are a loop
without faces and zeros. -/
theorem exists_path_loop {m : ℕ} (z : (sectionsGroup G) _⦋m + 1⦌)
    (hz : HasNoFaces (A := sectionsGroup G) z) :
    ∃ (y : (sectionsGroup (pathObject G)) _⦋m + 1⦌) (a : (sectionsGroup (loopObject G)) _⦋m⦌),
      (sectionsMap (pathEnd G)).app (op ⦋m + 1⦌) y = z ∧
        (∀ l : Fin (m + 1), (sectionsGroup (pathObject G)).δ l.succ y = 0) ∧
          (sectionsMap (loopIncl G)).app (op ⦋m⦌) a = (sectionsGroup (pathObject G)).δ 0 y ∧
            HasNoFaces (A := sectionsGroup (loopObject G)) a := by
  have hvertex : (sectionsGroup G).map (SimplexCategory.const ⦋m + 1⦌ ⦋m + 1⦌ 0).op z = 0 :=
    section_ext fun n a x s => (value_map _ z x s).trans
      (value_eq_zero_of_avoid z (Fin.last (m + 1)) (hz _) x _ fun t => by
        simp)
  obtain ⟨y₀, hy₀⟩ := exists_path_lift z (nullHomotopic_of_vertex z hvertex)
  have hend (l : Fin (m + 2)) :
      (sectionsMap (pathEnd G)).app (op ⦋m⦌) ((sectionsGroup (pathObject G)).δ l y₀) = 0 := by
    rw [← δ_sectionsMap, hy₀, hz l]
  choose x hx using fun l => exists_loop_eq _ (hend l)
  have hinj (j : SimplexCategoryᵒᵖ) :
      Function.Injective ((sectionsMap (loopIncl G)).app j) := sectionsMap_injective _ j
  have hhorn : IsHorn (A := sectionsGroup (loopObject G)) 0 x := by
    cases m with
    | zero => trivial
    | succ p =>
      intro a b hab _ _
      apply hinj
      rw [← δ_sectionsMap, ← δ_sectionsMap, hx, hx]
      exact isSphere_faces y₀ a b hab
  obtain ⟨w₁, hw₁⟩ := exists_horn_eq hhorn
  let y := y₀ - (sectionsMap (loopIncl G)).app _ w₁
  have hy : ∀ l : Fin (m + 1), (sectionsGroup (pathObject G)).δ l.succ y = 0 := fun l => by
    rw [map_sub, δ_sectionsMap, hw₁ _ (Fin.succ_ne_zero l), hx, sub_self]
  have hpy : (sectionsMap (pathEnd G)).app (op ⦋m + 1⦌) y = z := by
    have hpl : (sectionsMap (pathEnd G)).app (op ⦋m + 1⦌)
        ((sectionsMap (loopIncl G)).app _ w₁) = 0 :=
      (Category.assoc _ _ _).trans ((congrArg _ (loopIncl_pathEnd G)).trans comp_zero)
    rw [map_sub, hy₀, hpl, sub_zero]
  obtain ⟨a, ha⟩ := exists_loop_eq ((sectionsGroup (pathObject G)).δ 0 y) (by
    rw [← δ_sectionsMap, hpy, hz 0])
  refine ⟨y, a, hpy, hy, ha, ?_⟩
  cases m with
  | zero => trivial
  | succ p =>
    intro l
    apply hinj
    rw [← δ_sectionsMap, ha, app_apply_zero]
    have := isSphere_faces y 0 l (Fin.zero_le _)
    simp only [hy, δ_apply_zero, Fin.castSucc_zero] at this
    exact this.symm

section Pointwise

variable (i : I) {m : ℕ}

/-- A simplex of one dimension more with last face zero is a path. -/
theorem exists_path_eq (e : (valuesAt G i) _⦋m + 1⦌)
    (he : (valuesAt G i).δ (Fin.last (m + 1)) e = 0) :
    ∃ p : (valuesAt (pathObject G) i) _⦋m⦌, (pathSimplex G m).app i p = e := by
  let E := (evaluation I (ModuleCat.{max u v} k)).obj i
  have hex : Function.Exact ((pathSimplex G m).app i)
      (((consObjectVertex G).app (op ⦋m⦌)).app i) := by
    have h := (ShortComplex.mk ((pathIncl G).app (op ⦋m⦌)) ((consObjectVertex G).app (op ⦋m⦌))
      (NatTrans.congr_app (kernel.condition _) _)).exact_of_f_is_kernel
        (KernelFork.mapIsLimit _ (kernelIsKernel (consObjectVertex G))
          ((evaluation SimplexCategoryᵒᵖ _).obj (op ⦋m⦌)))
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      ((ShortComplex.mk _ _ (NatTrans.congr_app (kernel.condition _) _)).map E)).1 (h.map E)
  refine (hex e).1 ?_
  have hfac : SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0 =
      SimplexCategory.const ⦋0⦌ ⦋m⦌ 0 ≫ SimplexCategory.δ (Fin.last (m + 1)) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => (by
      simp : (0 : Fin (m + 2)) = (Fin.last (m + 1)).succAbove 0)))
  change (G.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op).app i e = 0
  rw [hfac, op_comp, G.map_comp]
  exact (congrArg ((G.map _).app i) he).trans (map_zero ((G.map _).app i).hom)

/-- The faces of a path at an object. -/
theorem pathSimplex_δ (l : Fin (m + 2)) (p : (valuesAt (pathObject G) i) _⦋m + 1⦌) :
    (pathSimplex G m).app i ((valuesAt (pathObject G) i).δ l p) =
      (valuesAt G i).δ l.succ ((pathSimplex G (m + 1)).app i p) :=
  congr(($(pathObject_δ G l)).app i p)

/-- A path at an object is determined by its simplex. -/
theorem pathSimplex_app_injective : Function.Injective ((pathSimplex G m).app i) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- A loop at an object is determined by its path. -/
theorem loopIncl_app_injective (j : SimplexCategoryᵒᵖ) :
    Function.Injective (((loopIncl G).app j).app i) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- A path at an object that ends at zero is a loop. -/
theorem exists_loopIncl_eq (y : (valuesAt (pathObject G) i) _⦋m⦌)
    (hy : (valuesMap (pathEnd G) i).app (op ⦋m⦌) y = 0) :
    ∃ w : (valuesAt (loopObject G) i) _⦋m⦌, (valuesMap (loopIncl G) i).app (op ⦋m⦌) w = y := by
  let E := (evaluation I (ModuleCat.{max u v} k)).obj i
  have h := (ShortComplex.mk ((loopIncl G).app (op ⦋m⦌)) ((pathEnd G).app (op ⦋m⦌))
    (NatTrans.congr_app (loopIncl_pathEnd G) _)).exact_of_f_is_kernel
      (KernelFork.mapIsLimit _ (kernelIsKernel (pathEnd G))
        ((evaluation SimplexCategoryᵒᵖ _).obj (op ⦋m⦌)))
  exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    ((ShortComplex.mk _ _ (NatTrans.congr_app (loopIncl_pathEnd G) _)).map E)).1 (h.map E) y).1 hy

variable {i}

/-- **A loop bounds if the end of a path over it does.** -/
theorem bounds_loop (u : (valuesAt (pathObject G) i) _⦋m + 1⦌)
    (a : (valuesAt (loopObject G) i) _⦋m⦌)
    (hu : ∀ l : Fin (m + 1), (valuesAt (pathObject G) i).δ l.succ u = 0)
    (ha : (valuesMap (loopIncl G) i).app (op ⦋m⦌) a = (valuesAt (pathObject G) i).δ 0 u)
    (h : Bounds (A := valuesAt G i) ((valuesMap (pathEnd G) i).app (op ⦋m + 1⦌) u)) :
    Bounds (A := valuesAt (loopObject G) i) a := by
  obtain ⟨e, he₀, he⟩ := h
  obtain ⟨p, hp⟩ := exists_path_eq i e (he (Fin.last (m + 1)))
  have hpy : (valuesMap (pathEnd G) i).app (op ⦋m + 1⦌) (u - p) = 0 := by
    refine (map_sub _ u p).trans (sub_eq_zero.2 ?_)
    refine he₀.symm.trans (Eq.trans ?_ (congr(($(pathEnd_app G (m + 1))).app i p)).symm)
    exact (congrArg ((valuesAt G i).δ 0) hp).symm
  obtain ⟨w, hw⟩ := exists_loopIncl_eq i _ hpy
  have hp0 (l : Fin (m + 2)) : (valuesAt (pathObject G) i).δ l p = 0 := by
    apply pathSimplex_app_injective i
    rw [pathSimplex_δ, hp, he]
    exact (map_zero ((pathSimplex G m).app i).hom).symm
  have hδ (l : Fin (m + 2)) :
      (valuesMap (loopIncl G) i).app (op ⦋m⦌) ((valuesAt (loopObject G) i).δ l w) =
        (valuesAt (pathObject G) i).δ l u := by
    rw [← δ_map, hw, map_sub, hp0, sub_zero]
  refine ⟨w, loopIncl_app_injective i _ ?_, fun l => loopIncl_app_injective i _ ?_⟩
  · exact (hδ 0).trans ha.symm
  · exact ((hδ l.succ).trans (hu l)).trans
      (map_zero ((valuesMap (loopIncl G) i).app (op ⦋m⦌)).hom).symm

/-- The end of a path without faces bounds. -/
theorem bounds_pathEnd (q : (valuesAt (pathObject G) i) _⦋m + 1⦌)
    (hq : ∀ l, (valuesAt (pathObject G) i).δ l q = 0) :
    Bounds (A := valuesAt G i) ((valuesMap (pathEnd G) i).app (op ⦋m + 1⦌) q) := by
  refine ⟨(pathSimplex G (m + 1)).app i q, (congr(($(pathEnd_app G (m + 1))).app i q)).symm,
    fun l => ?_⟩
  rw [← pathSimplex_δ, hq]
  exact map_zero ((pathSimplex G m).app i).hom

end Pointwise

/-- The two ends of the edge of a morphism, as a bound of the difference of vertex values. -/
theorem bounds_map_sectionAt_sub_zero (z : (sectionsGroup G) _⦋0⦌) {i i' : I} (g : i ⟶ i') :
    Bounds (A := valuesAt G i') ((valuesRestrict G g).app (op ⦋0⦌) ((sectionAt G i).app (op ⦋0⦌) z) -
      (sectionAt G i').app (op ⦋0⦌) z) := by
  let z' : (sectionsGroup G) _⦋0⦌ := z
  let x : OverSimplex (𝟙 (nerve I)) i' ⦋1⦌ := ⟨ComposableArrows.mk₁ g, 𝟙 i'⟩
  let s := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  let e : (valuesAt G i') _⦋1⦌ := value z' x s
  have hs (l : Fin 2) : SimplexCategory.δ l ≫ s = 𝟙 ⦋0⦌ := SimplexCategory.hom_zero_zero _
  have h0 : (valuesAt G i').δ 0 e = (sectionAt G i').app (op ⦋0⦌) z := by
    refine (map_value z' (SimplexCategory.δ 0) x s).trans ?_
    rw [hs]
    refine congrArg (fun y => value z' y (𝟙 ⦋0⦌)) ?_
    refine OverSimplex.ext (ComposableArrows.ext₀ rfl) ?_
    change (𝟙 i' ≫ 𝟙 i') ≫ 𝟙 i' = 𝟙 i' ≫ (𝟙 i' ≫ 𝟙 i') ≫ 𝟙 i'
    simp
  have h1 : (valuesAt G i').δ 1 e =
      (valuesRestrict G g).app (op ⦋0⦌) ((sectionAt G i).app (op ⦋0⦌) z) := by
    refine (map_value z' (SimplexCategory.δ 1) x s).trans ?_
    rw [hs]
    refine Eq.trans ?_ (obj_map_value z' g (pointSimplex i ⦋0⦌) (𝟙 ⦋0⦌)).symm
    refine congrArg (fun y => value z' y (𝟙 ⦋0⦌)) ?_
    refine OverSimplex.ext (ComposableArrows.ext₀ rfl) ?_
    change (𝟙 i ≫ g) ≫ 𝟙 i' = 𝟙 i ≫ ((𝟙 i ≫ 𝟙 i) ≫ 𝟙 i) ≫ g
    simp
  refine ⟨(valuesAt G i').σ 0 ((valuesAt G i').δ 1 e) - e, ?_, fun l => ?_⟩
  · rw [map_sub, ← ConcreteCategory.comp_apply, (valuesAt G i').δ_comp_σ_self' (by rfl), h1]
    exact congrArg (_ - ·) h0
  · obtain rfl := Fin.eq_zero l
    rw [map_sub, ← ConcreteCategory.comp_apply, (valuesAt G i').δ_comp_σ_succ' (by rfl)]
    exact sub_self _

/-- **The classes of the values of a section without faces are natural.** -/
theorem bounds_map_sectionAt_sub : ∀ {m : ℕ} {G : SimplicialObject (I ⥤ ModuleCat.{max u v} k)}
    (z : (sectionsGroup G) _⦋m⦌), HasNoFaces (A := sectionsGroup G) z → ∀ {i i' : I} (g : i ⟶ i'),
      Bounds (A := valuesAt G i') ((valuesRestrict G g).app (op ⦋m⦌) ((sectionAt G i).app (op ⦋m⦌) z) -
        (sectionAt G i').app (op ⦋m⦌) z)
  | 0, _, z, _, _, _, g => bounds_map_sectionAt_sub_zero z g
  | m + 1, G, z, hz, i, i', g => by
    obtain ⟨y, a, hpy, hy, ha, han⟩ := exists_path_loop z hz
    obtain ⟨w, hw₀, hw⟩ := bounds_map_sectionAt_sub a han g
    let P := pathObject G
    let u₁ : (valuesAt P i') _⦋m + 1⦌ :=
      (valuesRestrict P g).app _ ((sectionAt P i).app _ y) - (sectionAt P i').app _ y
    let q := u₁ - (valuesMap (loopIncl G) i').app _ w
    have hq : ∀ l, (valuesAt P i').δ l q = 0 := fun l => by
      rw [map_sub, map_sub, δ_map (valuesMap (loopIncl G) i'), δ_map (valuesRestrict P g),
        δ_sectionAt, δ_sectionAt, sub_eq_zero]
      induction l using Fin.cases with
      | zero =>
        rw [← ha, hw₀, sectionAt_sectionsMap, sectionAt_sectionsMap, map_sub, valuesMap_restrict]
      | succ l =>
        rw [hy, hw, app_apply_zero, app_apply_zero, app_apply_zero, app_apply_zero, sub_zero]
    have hend : (valuesMap (pathEnd G) i').app (op ⦋m + 1⦌) q =
        (valuesRestrict G g).app _ ((sectionAt G i).app _ z) - (sectionAt G i').app _ z := by
      rw [map_sub, map_sub, valuesMap_pathEnd_loopIncl, sub_zero, valuesMap_restrict,
        ← sectionAt_sectionsMap, ← sectionAt_sectionsMap, hpy]
    rw [← hend]
    exact bounds_pathEnd q hq

end InfinityCat.RelativeNerve
