import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.ClosedSupport.KoszulCells
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.LanglandsSpectral.SL.OddCellDetection
import Canon.Lemmas.LanglandsSpectral.SL.SlicePushoutDetection

/-!
# Trivial fibrations detected on two parts of an affine

Let `K` be a left fibration over dg algebras with a strongly initial vertex over `R` and let `g`,
`h` be cycles of degree zero of `R` whose product has nilpotent class.  A left fibration over `K`
with a strongly initial vertex that is a trivial fibration over parts, closed under targets of
edges, containing the points of `R[e_g]` and of `R[e_h]` is a trivial fibration: its algebra
receives a map from `R` that is bijective on homology.

## Main results

* `LanglandsSpectral.isHomologyBijective_oneCellMap`: cobase change of one odd cell.
* `LanglandsSpectral.trivialFibrations_of_isNilpotent_mul`: the detection.
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite Limits CoherentNerve InfinityCat
  CommDGAlgCat DerivedGeometry DerivedGeometry.CellExtension

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The map of extensions by one odd cell is the cobase change, up to isomorphism, so it is
bijective on homology when the cobase change is. -/
theorem isHomologyBijective_oneCellMap {B B' : CommDGAlgCat.{u} k} (φ : B ⟶ B')
    {a : B.obj.carrier} {a' : B'.obj.carrier} (ha : a ∈ B.obj.deg 0) (hda : B.obj.d a = 0)
    (ha' : a' ∈ B'.obj.deg 0) (hda' : B'.obj.d a' = 0) (h : φ.hom.toAlgHom a = a')
    (hb : IsHomologyBijective ((oneCell ha hda).pushHom φ)) :
    IsHomologyBijective (oneCellMap φ ha hda ha' hda' h) := by
  let C := oneCell ha hda
  let C' := oneCell ha' hda'
  let G : (C.push φ).total ⟶ C'.total :=
    C.pushDesc φ C'.incl (oneCellMap φ ha hda ha' hda' h) (incl_oneCellMap φ ha hda ha' hda' h)
  have hd : ∀ _ : PUnit.{u + 1},
      (C.push φ).total.obj.d ((C.pushHom φ).hom.toAlgHom (oneCellGen ha hda)) =
        (C.push φ).incl.hom.toAlgHom a' := fun _ => by
    rw [← (C.pushHom φ).hom.map_d, d_oneCellGen, ← h]
    exact congrArg (fun F : B ⟶ (C.push φ).total => F.hom.toAlgHom a) (C.incl_pushHom φ)
  let H : C'.total ⟶ (C.push φ).total :=
    CellExtension.liftCycles _ _ _ _ (C.push φ).incl
      (y := fun _ => (C.pushHom φ).hom.toAlgHom (oneCellGen ha hda))
      (fun _ => by simpa using (C.pushHom φ).hom.map_mem (oneCellGen_mem ha hda)) hd
  have hHi : C'.incl ≫ H = (C.push φ).incl := CellExtension.incl_liftCycles _ _ _ _ _ _ _
  have hHg : H.hom.toAlgHom (oneCellGen ha' hda') =
      (C.pushHom φ).hom.toAlgHom (oneCellGen ha hda) :=
    CellExtension.liftCycles_gen _ _ _ _ _ _ _ PUnit.unit
  have hGg : G.hom.toAlgHom ((C.pushHom φ).hom.toAlgHom (oneCellGen ha hda)) =
      oneCellGen ha' hda' :=
    (congrArg (fun F : C.total ⟶ C'.total => F.hom.toAlgHom (oneCellGen ha hda))
      (C.pushHom_pushDesc φ C'.incl _ (incl_oneCellMap φ ha hda ha' hda' h))).trans
        (oneCellMap_gen φ ha hda ha' hda' h)
  have h₁ : G ≫ H = 𝟙 _ := by
    refine CellExtension.hom_ext (E := C.push φ) ?_ fun i => ?_
    · rw [← Category.assoc, C.incl_pushDesc, hHi, Category.comp_id]
    · rw [← C.pushHom_gen φ i]
      exact (congrArg H.hom.toAlgHom hGg).trans hHg
  have h₂ : H ≫ G = 𝟙 _ := by
    refine CellExtension.hom_ext (E := C') ?_ fun i => ?_
    · rw [← Category.assoc, hHi, C.incl_pushDesc, Category.comp_id]
    · exact (congrArg G.hom.toAlgHom hHg).trans hGg
  rw [← C.pushHom_pushDesc φ C'.incl (oneCellMap φ ha hda ha' hda' h)
    (incl_oneCellMap φ ha hda ha' hda' h)]
  exact hb.trans (isHomologyBijective_of_inverse h₁ h₂)

variable {R : (semifreeAlgebras k).Obj} {K E : SSet.{u + 1}}
  {v : K ⟶ (DGAlgebra k : SSet.{u + 1})} {q : E ⟶ K}

/-- **Detection on two parts.**  A left fibration over an affine with a strongly initial vertex
that is trivial over the parts of two functions with nilpotent product is trivial. -/
theorem trivialFibrations_of_isNilpotent_mul (hv : leftFibrations v) {x : K _⦋0⦌}
    (hx : IsStronglyInitial x) (hxR : v.app _ x = vertexOf R) (g h : zeroCycles R.1)
    (hgh : IsNilpotent (toZeroHomology R.1 (g * h)))
    {P Q : Set (K _⦋0⦌)} (hP : ∀ a b, Edge a b → a ∈ P → b ∈ P)
    (hQ : ∀ a b, Edge a b → a ∈ Q → b ∈ Q) {y z : K _⦋0⦌} (εy : Edge x y) (εz : Edge x z)
    (hεy : (εy.map v).edge = (morphismEdge (homOfMap (X := R)
      (Y := semifreeTotal (oneCell g.2.1 g.2.2)) (oneCell g.2.1 g.2.2).incl)).edge)
    (hεz : (εz.map v).edge = (morphismEdge (homOfMap (X := R)
      (Y := semifreeTotal (oneCell h.2.1 h.2.2)) (oneCell h.2.1 h.2.2).incl)).edge)
    (hy : y ∈ P) (hz : z ∈ Q) (hq : leftFibrations q) {e : E _⦋0⦌} (he : IsStronglyInitial e)
    (hqP : trivialFibrations (pullback.snd q (InfinityCat.fullSubcomplex K P).ι))
    (hqQ : trivialFibrations (pullback.snd q (InfinityCat.fullSubcomplex K Q).ι)) :
    trivialFibrations q := by
  have hS : SSet.Quasicategory (DGAlgebra k : SSet.{u + 1}) := quasicategory_dgAlgebra k
  have := hv.innerFibration
  have : Quasicategory K := quasicategory_of_innerFibration v
  obtain ⟨T, hT⟩ := exists_vertexOf_eq (v.app _ (q.app _ e))
  obtain ⟨α⟩ := hx.nonempty_edge (q.app _ e)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (R := R) (S := T) ((α.map v).ofEq hxR hT.symm)
  obtain ⟨F, r, hFr, -, hr, -⟩ := exists_semifree_factorization φ
  have hα : (α.map v).edge = (morphismEdge (homOfMap (X := R) (Y := T) (F.incl ≫ r))).edge := by
    rw [hFr]
    exact hφ.symm
  have hF : IsHomologyBijective F.incl := by
    refine isHomologyBijective_of_isOddCell (φ := F.incl) (g := g) (h := h)
      (oneCell_isOddCell g.2.1 g.2.2) ?_
      (incl_oneCellMap F.incl g.2.1 g.2.2 (zeroCyclesMap F.incl g).2.1
        (zeroCyclesMap F.incl g).2.2 rfl)
      (isHomologyBijective_oneCellMap F.incl _ _ _ _ rfl
        (isHomologyBijective_pushHom hv hx hxR hq he hT.symm α F hr hα _ hP hqP εy hεy hy))
      (oneCell_isOddCell h.2.1 h.2.2) ?_
      (incl_oneCellMap F.incl h.2.1 h.2.2 (zeroCyclesMap F.incl h).2.1
        (zeroCyclesMap F.incl h).2.2 rfl)
      (isHomologyBijective_oneCellMap F.incl _ _ _ _ rfl
        (isHomologyBijective_pushHom hv hx hxR hq he hT.symm α F hr hα _ hQ hqQ εz hεz hz)) hgh
    · exact (oneCellMap_gen F.incl g.2.1 g.2.2 (zeroCyclesMap F.incl g).2.1
        (zeroCyclesMap F.incl g).2.2 rfl).symm ▸ oneCell_isOddCell _ _
    · exact (oneCellMap_gen F.incl h.2.1 h.2.2 (zeroCyclesMap F.incl h).2.1
        (zeroCyclesMap F.incl h).2.2 rfl).symm ▸ oneCell_isOddCell _ _
  have hinv : InfinityCat.IsInvertibleEdge (algebraEdge φ) :=
    (hFr ▸ hF.trans hr : IsHomologyBijective φ).isInvertibleEdge_algebraEdge
  have hα' : K.IsInvertibleEdge α.edge := hv.isInvertibleEdge_of_map
    (Eq.mp (congrArg (DGAlgebra k : SSet.{u + 1}).IsInvertibleEdge hφ)
      ((InfinityCat.isInvertibleEdge_iff_edge _).1 hinv))
  obtain ⟨I⟩ := ((InfinityCat.isInvertibleEdge_iff_edge α).2 hα').nonempty_invStruct
  exact trivialFibrations_of_isStronglyInitial hq he (hx.of_invStruct I)

end LanglandsSpectral

end
