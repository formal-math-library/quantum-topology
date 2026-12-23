import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedClasses
import Canon.Lemmas.InfinityCat.CompactObjects.HomotopyCocone
import Canon.Lemmas.LanglandsSpectral.ICN.FormsFamilyClasses

/-!
# Classes along the legs of filtered diagrams of semifree algebras

Let a filtered diagram of semifree algebras with a cocone generate and separate the homology of
the end in a degree.  When a functor on semifree algebras that is constant on edges has its
values naturally the classes of that degree, the cocone of its values is a colimit on elements.

## Main definitions and results

* `LanglandsSpectral.LegsGenerate`, `LanglandsSpectral.LegsSeparate`: the conditions.
* `LanglandsSpectral.exists_stage_of_classes`, `LanglandsSpectral.exists_eq_later_of_classes`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat
open CommDGAlgCat (homogeneousCycles toHomologyModule homologyModuleMap map_mem_cycles)
open SSet (ι₀ ι₁)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- Every class of degree `p` at the end of a cocone comes from a leg. -/
def LegsGenerate {K : SSet.{u + 1}} (g : K ⊗ Δ[1] ⟶ DGAlgebra k)
    {R : (DGAlgebra k).obj (op ⦋0⦌)} (hg : ι₁ ≫ g = SSet.const R) (p : ℕ) : Prop :=
  ∀ y : (simplexAlgebra R (0 : Fin 1)).1.homologyModule (p : ℤ),
    ∃ (v : K _⦋0⦌)
      (x : (simplexAlgebra (cylinderLeg g hg v).edge (0 : Fin 2)).1.homologyModule (p : ℤ)),
      homologyModuleMap (simplexMap (cylinderLeg g hg v).edge (Fin.zero_le (1 : Fin 2))) (p : ℤ) x
        ≍ y

/-- Classes of degree `p` with one image at the end of a cocone agree at a later stage. -/
def LegsSeparate {K : SSet.{u + 1}} (g : K ⊗ Δ[1] ⟶ DGAlgebra k)
    {R : (DGAlgebra k).obj (op ⦋0⦌)} (hg : ι₁ ≫ g = SSet.const R) (p : ℕ) : Prop :=
  ∀ (v : K _⦋0⦌)
    (x x' : (simplexAlgebra (cylinderLeg g hg v).edge (0 : Fin 2)).1.homologyModule (p : ℤ)),
    homologyModuleMap (simplexMap (cylinderLeg g hg v).edge (Fin.zero_le (1 : Fin 2))) (p : ℤ) x =
      homologyModuleMap (simplexMap (cylinderLeg g hg v).edge (Fin.zero_le (1 : Fin 2))) (p : ℤ)
        x' →
      ∃ (w : K _⦋0⦌) (e : SSet.Edge v w)
        (z z' : (simplexAlgebra (e.map (ι₀ ≫ g)).edge (0 : Fin 2)).1.homologyModule (p : ℤ)),
        z ≍ x ∧ z' ≍ x' ∧
          homologyModuleMap (simplexMap (e.map (ι₀ ≫ g)).edge (Fin.zero_le (1 : Fin 2))) (p : ℤ) z =
          homologyModuleMap (simplexMap (e.map (ι₀ ≫ g)).edge (Fin.zero_le (1 : Fin 2))) (p : ℤ) z'

/-- The algebra at a vertex of an edge. -/
theorem simplexAlgebra_eq_of_vertex {m m' : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    (j : Fin (m.unop.len + 1)) (τ : (DGAlgebra k).obj m') (l : Fin (m'.unop.len + 1))
    (h : (DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ =
      (DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m'.unop l).op τ) :
    simplexAlgebra σ j = simplexAlgebra τ l :=
  show simplexAlgebra ((DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ) (0 : Fin 1) =
    simplexAlgebra ((DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m'.unop l).op τ) (0 : Fin 1) from
  congrArg (fun P => simplexAlgebra P (0 : Fin 1)) h

variable {D : Type (u + 1)} [Category.{u} D] {J : Type (u + 1)} [Category.{u} J]
  {Q : (semifreeAlgebras k).Obj ⥤ D}

/-- A map equal to that of an arrow acts as the arrow. -/
theorem heq_act_of_mk₁_eq {U : D → Type u} (act : ∀ {X Y : D}, (X ⟶ Y) → U X → U Y) {X Y : D}
    (a : X ⟶ Y) (z : ComposableArrows D 1) (e : ComposableArrows.mk₁ a = z) :
    X = z.left ∧ Y = z.right ∧
      ∀ (s : U X) (s' : U z.left), s ≍ s' → act a s ≍ act z.hom s' := by
  subst e
  exact ⟨rfl, rfl, fun s s' h => by cases h; rfl⟩

variable {F : J ⥤ D} (c : Cocone F) {g : nerve J ⊗ Δ[1] ⟶ DGAlgebra k}
  {R : (DGAlgebra k).obj (op ⦋0⦌)} (hg : ι₁ ≫ g = SSet.const R)

/-- The leg of a cocone of values is the value of the leg. -/
theorem mk₁_app_eq_classNerve (hQ : CoherentNerve.IsConstantOnEdges Q)
    (hc : nerveCocone c = g ≫ classNerve hQ) (j : J) :
    ComposableArrows.mk₁ (c.ι.app j) =
      (classNerve hQ).app (op ⦋1⦌) (cylinderLeg g hg (nerveEquiv.symm j)).edge := by
  refine (component_nerveHomotopy c.ι j).symm.trans ?_
  show SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ nerveCocone c) = _
  rw [hc]
  rfl

/-- An arrow of the diagram of values is the value of the arrow. -/
theorem mk₁_map_eq_classNerve (hQ : CoherentNerve.IsConstantOnEdges Q)
    (hc : nerveCocone c = g ≫ classNerve hQ) {i l : J} (f : i ⟶ l) :
    ComposableArrows.mk₁ (F.map f) =
      (classNerve hQ).app (op ⦋1⦌) ((nerve.edgeMk f).map (ι₀ ≫ g)).edge := by
  have h : nerveMap F = ι₀ ≫ g ≫ classNerve hQ := by rw [← hc, ι₀_nerveCocone]
  exact (CategoryTheory.nerveMap_app_mk₁ F f).symm.trans
    (congrArg (fun φ : nerve J ⟶ nerve D => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) h)

section Elements

variable {U : D → Type u} (act : ∀ {X Y : D}, (X ⟶ Y) → U X → U Y) {p : ℕ}
  (φ : ∀ R : (semifreeAlgebras k).Obj, homogeneousCycles R.1 (p : ℤ) → U (Q.obj R))
  (hiff : ∀ (R : (semifreeAlgebras k).Obj) (z z' : homogeneousCycles R.1 (p : ℤ)),
    φ R z = φ R z' ↔ toHomologyModule R.1 (p : ℤ) z = toHomologyModule R.1 (p : ℤ) z')

include hiff in
/-- Equal classes give equal values. -/
theorem heq_classes {S S' : (semifreeAlgebras k).Obj} (h : S = S')
    (z : homogeneousCycles S.1 (p : ℤ)) (z' : homogeneousCycles S'.1 (p : ℤ))
    (hz : toHomologyModule S.1 (p : ℤ) z ≍ toHomologyModule S'.1 (p : ℤ) z') :
    φ S z ≍ φ S' z' := by
  subst h
  exact heq_of_eq ((hiff S z z').2 (eq_of_heq hz))

variable (hsurj : ∀ R, Function.Surjective (φ R))
  (hnat : ∀ {R S : (semifreeAlgebras k).Obj} (f : R ⟶ S) (z : homogeneousCycles R.1 (p : ℤ)),
    act (Q.map f) (φ R z) =
      φ S ⟨(underlyingAlgMap f).hom.toAlgHom z.1, map_mem_cycles (underlyingAlgMap f) z.2⟩)

include hiff hsurj hnat in
/-- **Every value at the end comes from a stage.** -/
theorem exists_stage_of_classes [Nonempty J] (hQ : CoherentNerve.IsConstantOnEdges Q)
    (hc : nerveCocone c = g ≫ classNerve hQ) (hgen : LegsGenerate g hg p) (t : U c.pt) :
    ∃ (j : J) (s : U (F.obj j)), act (c.ι.app j) s = t := by
  let R₀ := simplexAlgebra R (0 : Fin 1)
  have hpt : ∀ j, simplexAlgebra (cylinderLeg g hg (nerveEquiv.symm j)).edge (1 : Fin 2) = R₀ :=
    fun j => by
    refine simplexAlgebra_eq_of_vertex _ _ R (0 : Fin 1) ?_
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id, ← SimplexCategory.δ_zero_eq_const]
    exact (cylinderLeg g hg (nerveEquiv.symm j)).tgt_eq
  have hY : c.pt = Q.obj R₀ :=
    ((heq_act_of_mk₁_eq (U := U) act _ _
      (mk₁_app_eq_classNerve c hg hQ hc (Classical.arbitrary J))).2.1).trans
      (congrArg Q.obj (hpt _))
  obtain ⟨cR, hcR⟩ := hsurj R₀ (cast (congrArg U hY) t)
  obtain ⟨v, x, hx⟩ := hgen (toHomologyModule R₀.1 (p : ℤ) cR)
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨cx, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective _ x
  obtain ⟨hX, -, hact⟩ := heq_act_of_mk₁_eq (U := U) act _ _ (mk₁_app_eq_classNerve c hg hQ hc j)
  let s : U (F.obj j) := cast (congrArg U hX.symm)
    (φ (simplexAlgebra (cylinderLeg g hg (nerveEquiv.symm j)).edge (0 : Fin 2)) cx)
  refine ⟨j, s, eq_of_heq ((hact s _ (cast_heq _ _)).trans
    ((heq_of_eq (hnat _ cx)).trans ?_))⟩
  refine (heq_classes φ hiff (hpt j) _ cR ?_).trans ((heq_of_eq hcR).trans (cast_heq _ _))
  rw [CommDGAlgCat.homologyModuleMap_toHomologyModule] at hx
  exact hx

include hiff hsurj hnat in
/-- **Values with one image at the end agree at a later stage.** -/
theorem exists_eq_later_of_classes (hQ : CoherentNerve.IsConstantOnEdges Q)
    (hc : nerveCocone c = g ≫ classNerve hQ) (hsep : LegsSeparate g hg p) {i : J}
    (s s' : U (F.obj i)) (h : act (c.ι.app i) s = act (c.ι.app i) s') :
    ∃ (l : J) (f : i ⟶ l), act (F.map f) s = act (F.map f) s' := by
  let σ := (cylinderLeg g hg (nerveEquiv.symm i)).edge
  obtain ⟨hX, hY, hact⟩ := heq_act_of_mk₁_eq (U := U) act _ _ (mk₁_app_eq_classNerve c hg hQ hc i)
  obtain ⟨cx, hcx⟩ := hsurj (simplexAlgebra σ (0 : Fin 2)) (cast (congrArg U hX) s)
  obtain ⟨cx', hcx'⟩ := hsurj (simplexAlgebra σ (0 : Fin 2)) (cast (congrArg U hX) s')
  have hs : φ (simplexAlgebra σ (0 : Fin 2)) cx ≍ s := (heq_of_eq hcx).trans (cast_heq _ _)
  have hs' : φ (simplexAlgebra σ (0 : Fin 2)) cx' ≍ s' := (heq_of_eq hcx').trans (cast_heq _ _)
  let m := simplexHom σ (Fin.zero_le (1 : Fin 2))
  have key := ((hact s _ hs.symm).trans (heq_of_eq (hnat m cx))).symm.trans
    ((heq_of_eq h).trans ((hact s' _ hs'.symm).trans (heq_of_eq (hnat m cx'))))
  have hx := (hiff _ _ _).1 (eq_of_heq key)
  obtain ⟨w, e, z, z', hz, hz', he⟩ := hsep _
    (toHomologyModule (simplexAlgebra σ (0 : Fin 2)).1 (p : ℤ) cx)
    (toHomologyModule (simplexAlgebra σ (0 : Fin 2)).1 (p : ℤ) cx')
    ((CommDGAlgCat.homologyModuleMap_toHomologyModule _ _ cx).trans
      (hx.trans (CommDGAlgCat.homologyModuleMap_toHomologyModule _ _ cx').symm))
  obtain ⟨l, rfl⟩ := nerveEquiv.symm.surjective w
  obtain ⟨f, rfl⟩ : ∃ f : i ⟶ l, nerve.edgeMk f = e :=
    ⟨nerve.homEquiv e, nerve.homEquiv.left_inv e⟩
  let τ := ((nerve.edgeMk f).map (ι₀ ≫ g)).edge
  have hτ : simplexAlgebra τ (0 : Fin 2) = simplexAlgebra σ (0 : Fin 2) := by
    refine simplexAlgebra_eq_of_vertex _ _ _ _ ?_
    rw [← SimplexCategory.δ_one_eq_const]
    exact ((nerve.edgeMk f).map (ι₀ ≫ g)).src_eq.trans
      (cylinderLeg g hg (nerveEquiv.symm i)).src_eq.symm
  obtain ⟨cz, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective _ z
  obtain ⟨cz', rfl⟩ := CommDGAlgCat.toHomologyModule_surjective _ z'
  replace he := (CommDGAlgCat.homologyModuleMap_toHomologyModule
      (simplexMap τ (Fin.zero_le (1 : Fin 2))) (p : ℤ) cz).symm.trans
    (he.trans (CommDGAlgCat.homologyModuleMap_toHomologyModule
      (simplexMap τ (Fin.zero_le (1 : Fin 2))) (p : ℤ) cz'))
  obtain ⟨-, -, hactF⟩ := heq_act_of_mk₁_eq (U := U) act _ _ (mk₁_map_eq_classNerve c hQ hc f)
  let n := simplexHom τ (Fin.zero_le (1 : Fin 2))
  refine ⟨l, f, eq_of_heq ?_⟩
  refine (hactF s _ (hs.symm.trans (heq_classes φ hiff hτ.symm cx cz hz.symm))).trans ?_
  refine (heq_of_eq ((hnat n cz).trans (((hiff _ _ _).2 he).trans (hnat n cz').symm))).trans ?_
  exact (hactF s' _ (hs'.symm.trans (heq_classes φ hiff hτ.symm cx' cz' hz'.symm))).symm

end Elements

end LanglandsSpectral

end
