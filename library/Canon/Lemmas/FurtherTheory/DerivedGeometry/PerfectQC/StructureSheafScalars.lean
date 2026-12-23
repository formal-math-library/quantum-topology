import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafDetection
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.NilpotentLocus
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.ScalarHomotopy

/-!
# Scalars on the structure sheaf of a formal completion

Elements of the ground ring act on the structure sheaf of every prestack.  On the completion of
`Spec k` along `c = 0` the action of `c` is nilpotent at every simplicial point, but nilpotent on
the sheaf itself only if some power of `c` is a multiple of the next.

## Main results

* `DerivedGeometry.FurtherTheory.scalarClass Y c`: the action of `c` on the structure sheaf.
* `DerivedGeometry.FurtherTheory.exists_valueScalar_pow_eq`: it is nilpotent at every point of
  the completion.
* `DerivedGeometry.FurtherTheory.scalarClass_pow_ne`: it is not nilpotent on the completion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat InfinityCat.RelativeLocalization SimplicialDifferential
  DerivedGeometry.SimplicialModuleTuple
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.FurtherTheory

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- The modules over a simplicial algebra form a quasicategory. -/
theorem quasicategory_fibreVertex (B : SimplicialObject (CommAlgCat.{u} k)) :
    Quasicategory (fibre (simplicialModuleFamilyProj k) (fibreVertex B) : SSet.{u + 1}) := by
  have := (isCoCartesianFamily_simplicialModuleFamilyProj k).1.1
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have := quasicategory_of_iso (asIso (nerveBase k))
  exact quasicategory_fibre (simplicialModuleFamilyProj k) (fibreVertex B)

/-- Evaluation on homotopy categories. -/
abbrev evalHo (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    {B : SimplicialObject (CommAlgCat.{u} k)}
    (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B) :=
  mapHomotopyCategory ((truncation 2).map (evalFibre y hy))

/-- The structure sheaf in the homotopy category. -/
abbrev hoStructureSheaf : ((truncation 2).obj (Prestack.QC Y : SSet.{u + 1})).HomotopyCategory :=
  HomotopyCategory.mk (freeSheaf PUnit.{u + 1} Y)

/-- Evaluation takes the structure sheaf to the free module of rank one. -/
theorem evalHo_hoStructureSheaf (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    {B : SimplicialObject (CommAlgCat.{u} k)}
    (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B) :
    (evalHo Y y hy).obj (hoStructureSheaf Y) =
      (fibreHo B).obj (HomotopyCategory.mk (nerveEquiv.symm (freeObj PUnit.{u + 1} B))) :=
  congrArg hoObj (evalFibre_freeSheaf y hy _)

/-- A scalar over an algebra, acting on the value of the structure sheaf. -/
def valueScalar (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    {B : SimplicialObject (CommAlgCat.{u} k)}
    (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B) (c : k) :
    End ((evalHo Y y hy).obj (hoStructureSheaf Y)) :=
  eqToHom (evalHo_hoStructureSheaf Y y hy) ≫ fibreHoMap (fibreScalar PUnit.{u + 1} B c) ≫
    eqToHom (evalHo_hoStructureSheaf Y y hy).symm

/-- Scalars compose by multiplying. -/
theorem valueScalar_comp (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    {B : SimplicialObject (CommAlgCat.{u} k)}
    (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B) (c d : k) :
    valueScalar Y y hy c ≫ valueScalar Y y hy d = valueScalar Y y hy (c * d) := by
  simp only [valueScalar, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← fibreScalar_comp, fibreHoMap_comp, Category.assoc]

/-- An edge of the structure sheaf to itself with value a scalar acts as the scalar. -/
theorem evalHo_map_homMk_eq (ε : Edge (freeSheaf PUnit.{u + 1} Y) (freeSheaf PUnit.{u + 1} Y))
    (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    {B : SimplicialObject (CommAlgCat.{u} k)}
    (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B) {c : k}
    (hε : ((evalFibre y hy).app _ ε.edge).1 =
      (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((scalarEnd (k := k) (fun _ : Fin 1 => PUnit.{u + 1}) c).app B))) :
    (evalHo Y y hy).map (HomotopyCategory.homMk ε.toTruncated) = valueScalar Y y hy c := by
  have key : ∀ {a b : (fibre (simplicialModuleFamilyProj k) (fibreVertex B) : SSet.{u + 1}) _⦋0⦌}
      (hab : a = b) (d : Edge a a) (d' : Edge b b), d.edge = d'.edge →
      HomotopyCategory.homMk d.toTruncated =
        eqToHom (congrArg HomotopyCategory.mk hab) ≫ HomotopyCategory.homMk d'.toTruncated ≫
          eqToHom (congrArg HomotopyCategory.mk hab.symm) := by
    rintro a _ rfl d d' hd
    rw [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext hd]
  refine (Truncated.mapHomotopyCategory_homMk _ _).trans
    ((key (evalFibre_freeSheaf y hy _) (ε.map (evalFibre y hy))
      ((nerve.edgeMk (fibreScalar PUnit.{u + 1} B c)).map (fibreUnit B))
      (Subtype.ext (hε.trans ?_))).trans
        (congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _)
          (Truncated.mapHomotopyCategory_homMk _ _).symm))
  exact (congrArg ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌))
    (nerveMap_app_mk₁ (F := Functor.Fiber.fiberInclusion) (fibreScalar PUnit.{u + 1} B c))).symm

/-- Scalars act on the structure sheaf, with their values. -/
theorem exists_scalarClass (c : k) : ∃ t : End (hoStructureSheaf Y),
    ∀ (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
      (B : SimplicialObject (CommAlgCat.{u} k))
      (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B),
      (evalHo Y y hy).map t = valueScalar Y y hy c := by
  let ι : Fin 1 → Type u := fun _ => PUnit.{u + 1}
  obtain ⟨e, he, he₁, he₀, hev⟩ := exists_edge_freeSheaves (scalarEnd (k := k) ι c)
    (𝟙 (FinPtd.of.{u + 1} 1)) rfl (fun _ => rfl) Y
  let O := freeSheaf PUnit.{u + 1} Y
  have hmem : e ∈ (Prestack.QC Y).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0,
      (he.trans (congrArg Edge.edge (nerve.edgeMk_id _))).symm⟩
  let ε : Edge O O := Edge.mk ⟨e, hmem⟩ (Subtype.ext he₁) (Subtype.ext he₀)
  exact ⟨HomotopyCategory.homMk ε.toTruncated,
    fun y B hy => evalHo_map_homMk_eq Y ε y hy (hev y B hy)⟩

/-- Multiplication by a scalar on the structure sheaf. -/
def scalarClass (c : k) : End (hoStructureSheaf Y) :=
  (exists_scalarClass Y c).choose

/-- The values of the action of a scalar on the structure sheaf. -/
theorem evalHo_map_scalarClass (c : k) (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    {B : SimplicialObject (CommAlgCat.{u} k)}
    (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B) :
    (evalHo Y y hy).map (scalarClass Y c) = valueScalar Y y hy c :=
  (exists_scalarClass Y c).choose_spec y B hy

/-- At every simplicial point of the completion some power of `c` acts as zero on the structure
sheaf. -/
theorem exists_valueScalar_pow_eq (c : k)
    (y : (Prestack.simplicialPointsOf (nilpotentLocus c) : SSet.{u + 1}) _⦋0⦌)
    {B : SimplicialObject (CommAlgCat.{u} k)}
    (hy : (Prestack.simplicialPointsOf.algebra (nilpotentLocus c)).app _ y = nerveEquiv.symm B) :
    ∃ M : ℕ, valueScalar (nilpotentLocus c) y hy (c ^ M) =
      valueScalar (nilpotentLocus c) y hy 0 := by
  obtain ⟨M, h, h₁, h₀⟩ := exists_pow_homotopic_zero c B y hy
  exact ⟨M, congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _)
    (fibreHoMap_fibreScalar_eq_of_homotopic PUnit.{u + 1} h h₁ h₀)⟩

/-- An action of a scalar that agrees with that of zero is by zero at every constant point. -/
theorem algebraMap_eq_zero_of_scalarClass_eq {a : k} (h : scalarClass Y a = scalarClass Y 0)
    {R : CommAlgCat.{u} k} (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y =
      nerveEquiv.symm ((constAlgebras k).obj R)) : algebraMap k R a = 0 := by
  have e := congrArg (evalHo Y y hy).map h
  rw [evalHo_map_scalarClass, evalHo_map_scalarClass] at e
  exact algebraMap_eq_zero_of_fibreHoMap_fibreScalar_eq ((cancel_mono _).1 ((cancel_epi _).1 e))

/-- On the completion no power of `c` acts as zero on the structure sheaf, unless some power of
`c` is a multiple of the next. -/
theorem scalarClass_pow_ne (c : k) (hc : ∀ N : ℕ, c ^ N ∉ Ideal.span {c ^ (N + 1)}) (N : ℕ) :
    scalarClass (nilpotentLocus c) (c ^ N) ≠ scalarClass (nilpotentLocus c) 0 := by
  intro h
  let R : CommAlgCat.{u} k := CommAlgCat.of k (k ⧸ Ideal.span {c ^ (N + 1)})
  have hR : ∀ a : k, algebraMap k R a = Ideal.Quotient.mk _ a := fun _ => rfl
  obtain ⟨y, hy⟩ := exists_simplicialPoint_nilpotentLocus c (R := R) ⟨N + 1, by
    rw [← map_pow, hR]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)⟩
  exact hc N (Ideal.Quotient.eq_zero_iff_mem.1
    ((hR _).symm.trans (algebraMap_eq_zero_of_scalarClass_eq _ h y hy)))

end DerivedGeometry.FurtherTheory

end
