import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.FurtherNotions.PerfectStacks.MultiplesCocone
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ModuleScalars

/-!
# Sheaves as colimits of their multiples

The multiple of a quasi-coherent sheaf by a scalar acts on the value at a dg point as the class of
the scalar in the homology in degree zero of its algebra.  So a sheaf is the colimit of its
multiples by a sequence of scalars when at every dg point these classes are one from some step on.

## Main results

* `FurtherNotions.homMk_scalarHom`: multiplication by a scalar in the homotopy category of modules.
* `FurtherNotions.isColimitCocone_sheafCocone`: a sheaf as a colimit of its multiples.
* `FurtherNotions.homId_eq_zero_of_factor`: the values of a sheaf that one multiple determines.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.DGModule DerivedGeometry.Prestack SatakeTheory
open DerivedGeometry.FurtherTheory (Steps leg isColimitCocone_sectionsAt_of_invertible_tail)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {P : SemifreeModule R.1.obj}

variable (P) in
/-- In the homotopy category of modules, multiplication by a scalar is that by its class. -/
theorem homMk_scalarHom (c : k) :
    HomotopyCategory.homMk
        (chainMapEdge (R := R) (homCycleOfHom (scalarHom P.toDGModule c))).toTruncated =
      hoClass (algebraMap k R.1.zeroHomology c • homId P.toDGModule) :=
  congrArg hoClass (congrArg homClass (Subtype.ext rfl) :
    homClass (homCycleOfHom (scalarHom P.toDGModule c)) =
      algebraMap k R.1.zeroHomology c • homId P.toDGModule)

variable {Y : Prestack k} {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (hR : (dgPoints.algebra Y).app _ v = algebraVertex R) {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

variable (Y) in
/-- The multiples of the simplices of sheaves. -/
abbrev sheafScaling : Scaling k ((QCoh Y).ι ≫ qcohProj Y) :=
  (sectionScaling (dgPoints.algebra Y)).onFibre (NFin.pt 1)

variable (x) in
/-- The multiple of the identity of a sheaf by a scalar. -/
abbrev sheafMultiple (c : k) : Edge x x :=
  (sheafScaling Y).scaleEdge (Edge.id x) (extendScalars fun _ : Fin 1 => c)

/-- **The value of a multiple** at a dg point is multiplication by the scalar. -/
theorem pointValue_app_sheafMultiple (hP : (pointValue hR).app _ x = moduleObject R P) (c : k) :
    (pointValue hR).app _ (sheafMultiple x c).edge =
      (chainMapEdge (R := R) (homCycleOfHom (scalarHom P.toDGModule c))).edge :=
  app_scaleEdge P c v ((pointValue_incl hR).trans (by ext d z; rfl)) hP rfl

/-- Multiples by a scalar are invertible at the dg points where its class is one. -/
theorem isInvertibleEdge_sheafMultiple {c : k} (hc : algebraMap k R.1.zeroHomology c = 1) :
    (moduleFamily k).IsInvertibleEdge
      ((pointValue hR ≫ moduleCategoryIncl R).app _ (sheafMultiple x c).edge) := by
  obtain ⟨P, hP⟩ := exists_eq_moduleObject ((pointValue hR).app _ x)
  have := quasicategory_moduleCategory R
  have h : HomotopyCategory.homMk (chainMapEdge (R := R)
      (homCycleOfHom (scalarHom P.toDGModule c))).toTruncated = 𝟙 _ :=
    (homMk_scalarHom P c).trans ((congrArg hoClass (by rw [hc, one_smul])).trans hoClass_homId)
  obtain ⟨I⟩ := (isInvertibleEdge_iff_isIso_homMk (chainMapEdge (R := R)
      (homCycleOfHom (scalarHom P.toDGModule c)))).2 ((congrArg IsIso h).mpr inferInstance)
  exact ⟨(I.map (moduleCategoryIncl R)).ofEq
    (congrArg ((moduleCategoryIncl R).app _) (pointValue_app_sheafMultiple hR hP c)).symm⟩

/-- The modules at a dg point of a diagram of sheaves. -/
theorem lift_whiskerLeft_qcohFamily {L : SSet.{u + 1}} (m : L ⟶ (QCoh Y : SSet.{u + 1})) :
    lift (SSet.const v) (𝟙 L) ≫ (dgPoints Y : SSet.{u + 1}) ◁ m ≫ qcohFamily Y =
      m ≫ pointValue hR ≫ moduleCategoryIncl R := by
  rw [pointValue_incl, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ qcohFamily Y) ?_
  rw [lift_whiskerLeft, comp_lift, SSet.comp_const, Category.id_comp, Category.comp_id]

variable {e : ℕ → k} (he : ∀ i j, i < j → e j * e i = e i)

variable (x) in
/-- The cocone of the multiples of a sheaf by a sequence of scalars. -/
abbrev sheafCocone : nerve Steps.{u} ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1}) :=
  (sheafScaling Y).multiplesCocone ((vertex_mem_fibre_iff _ _ _).1 x.2) he

/-- The leg of the cocone at a step multiplies by the scalar of the step. -/
theorem leg_sheafCocone (i : Steps.{u}) :
    leg (sheafCocone x he) (nerveEquiv.symm i) = (sheafMultiple x (e i.down)).edge :=
  (sheafScaling Y).leg_multiplesCocone _ he i

/-- The modules at a dg point of the leg at a step. -/
theorem leg_qcohFamily (i : Steps.{u}) :
    leg (lift (SSet.const v) (𝟙 _) ≫ (dgPoints Y : SSet.{u + 1}) ◁ sheafCocone x he ≫
        qcohFamily Y) (nerveEquiv.symm i) =
      (pointValue hR ≫ moduleCategoryIncl R).app _ (sheafMultiple x (e i.down)).edge := by
  rw [lift_whiskerLeft_qcohFamily hR]
  exact (component_comp (sheafCocone x he) (pointValue hR ≫ moduleCategoryIncl R) _).trans
    (congrArg ((pointValue hR ≫ moduleCategoryIncl R).app (op ⦋1⦌)) (leg_sheafCocone he i))

variable (x) in
/-- **A sheaf is the colimit of its multiples** by scalars whose classes at each dg point are one
from some step on. -/
theorem isColimitCocone_sheafCocone (h : ∀ v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, ∃ n, ∀ i, n ≤ i →
      algebraMap k (algebraOf ((dgPoints.algebra Y).app _ v)).1.zeroHomology (e i) = 1) :
    IsColimitCocone (sheafCocone x he) x := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  refine isColimitCocone_sectionsAt_of_invertible_tail (isCoCartesianFamily_moduleFamilyProj k).1
    (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt 1)
    ((sheafScaling Y).ι₁_multiplesCocone _ he) fun v => ?_
  obtain ⟨n, hn⟩ := h v
  have hR := (algebraVertex_algebraOf ((dgPoints.algebra Y).app _ v)).symm
  exact ⟨⟨n⟩, fun i hi => (congrArg (moduleFamily k).IsInvertibleEdge
    (leg_qcohFamily hR he i)).mpr (isInvertibleEdge_sheafMultiple hR (hn i.down hi))⟩

/-- If the identity of a sheaf factors through its multiple by a scalar, then the value of the
sheaf is zero at the dg points where the class of the scalar is zero. -/
theorem homId_eq_zero_of_factor {a : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (ha : a = x)
    (hP : (pointValue hR).app _ x = moduleObject R P) {c : k}
    (hc : algebraMap k R.1.zeroHomology c = 0) (g : Edge x a) (ℓ : Edge a x)
    (hℓ : ℓ.edge = (sheafMultiple x c).edge)
    (h : HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk ℓ.toTruncated =
      HomotopyCategory.homMk (Edge.id x).toTruncated) : homId P.toDGModule = 0 := by
  subst ha
  have key : ∀ (z : (moduleCategory R) _⦋0⦌) (g' ℓ' : Edge z z), z = moduleObject R P →
      ℓ'.edge = (chainMapEdge (R := R) (homCycleOfHom (scalarHom P.toDGModule c))).edge →
      HomotopyCategory.homMk g'.toTruncated ≫ HomotopyCategory.homMk ℓ'.toTruncated = 𝟙 _ →
        homId P.toDGModule = 0 := by
    rintro _ g' ℓ' rfl hℓ' hg
    obtain rfl := Edge.ext hℓ'
    obtain ⟨y, hy⟩ := hoClass_bijective.2 (HomotopyCategory.homMk g'.toTruncated)
    have h₀ : HomotopyCategory.homMk (chainMapEdge (R := R)
        (homCycleOfHom (scalarHom P.toDGModule c))).toTruncated = hoClass 0 :=
      (homMk_scalarHom P c).trans (congrArg hoClass
        ((congrArg (· • homId P.toDGModule) hc).trans (zero_smul R.1.zeroHomology _)))
    have h₁ : homComp (add_zero 0) (0 : homHomology P.toDGModule P.toDGModule 0) y = 0 := by
      rw [map_zero, AddMonoidHom.zero_apply]
    exact hoClass_bijective.1 (hoClass_homId.trans (hg.symm.trans
      ((congrArg₂ (· ≫ ·) hy.symm h₀).trans
        ((hoClass_homComp _ _).symm.trans (congrArg hoClass h₁)))))
  refine key _ (g.map (pointValue hR)) (ℓ.map (pointValue hR)) hP
    ((congrArg ((pointValue hR).app _) hℓ).trans (pointValue_app_sheafMultiple hR hP c)) ?_
  let F := SSet.Truncated.mapHomotopyCategory ((truncation 2).map (pointValue hR))
  have h₂ := congrArg F.map h
  rw [F.map_comp] at h₂
  exact h₂.trans ((congrArg F.map (HomotopyCategory.homMk_id _)).trans (F.map_id _))

end FurtherNotions

end
