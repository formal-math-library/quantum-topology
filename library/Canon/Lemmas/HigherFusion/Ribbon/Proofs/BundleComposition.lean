import Canon.Lemmas.HigherFusion.Ribbon.Proofs.ConstructibleBundles

/-!
# The bundle of a composite is the composite of the bundles

Composition with a framed picture between standard cells corresponds to composition with its bundle,
up to homotopy over the parameters.

## Main definitions

* `HigherFusion.intoPostcomp J b hb`: composition with the picture `b`.
* `HigherFusion.standardBundle b hb`: the bundle of `b`.

## Main results

* `HigherFusion.fibreHomotopic_pictureBundle_comp`
-/

open CategoryTheory Simplicial Opposite HigherBord Set

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex halfLine)

open Region

variable {J : Cell} {len len' : Fin 3 → ℕ}
  (b : PictureCell.mk (Cell.standard len) ⟶ PictureCell.mk (Cell.standard len')) (hb : b.rot = 1)

include hb in
/-- A framed picture between standard cells is a framed map of strand regions. -/
theorem isFramedMap_standard : IsFramedMap (Cell.standard len).fatRegion
    (Cell.standard len').fatRegion b.tube.U b.tube.ψ b.frame := by
  have h := (isFramedMap_fatRegion_pull_iff (Cell.standard len) (Cell.standard len') _ _ _ _).2
    ⟨b, hb, rfl, rfl, rfl, rfl⟩
  have e : ExtSimplex.map b.tube.param = id :=
    funext fun s => Subsingleton.elim (α := ExtSimplex 0) _ _
  exact (congrArg (fun g => IsFramedMap (Cell.standard len).fatRegion
    ((Cell.standard len').fatRegion.pull g) b.tube.U b.tube.ψ b.frame) e).mp h

/-- The framed map of strand regions of a framed picture between standard cells. -/
def standardMap : Map (Cell.standard len).fatRegion (Cell.standard len').fatRegion :=
  ⟨_, _, _, isFramedMap_standard b hb⟩

variable (J) in
/-- Composition with a framed picture between standard cells. -/
def intoPostcomp : intoSSet J len ⟶ intoSSet J len' where
  app L := TypeCat.ofHom fun a : IntoSimplex len J L.unop.len =>
    { param := a.param
      picture := a.picture ≫ b
      rot_eq := ContinuousMap.ext fun s => by
        change b.rot _ * a.picture.rot s = 1
        rw [hb, a.rot_eq]
        exact one_mul 1 }
  naturality L L' f := by
    ext a : 3
    have h := Category.assoc (restrictPictureTo a.param f.unop.toOrderHom) a.picture b
    exact IntoSimplex.ext' rfl (congrArg (fun g => g.tube.U) h) (congrArg (fun g => g.tube.ψ) h)
      (congrArg (fun g => g.frame) h)

/-- Composites of pictures are composites of framed maps. -/
theorem intoPostcomp_pictureMaps (E : ParameterSpace) :
    intoPostcomp J b hb ≫ pictureMaps J len' E =
      pictureMaps J len E ≫ postcomp (standardMap b hb) := by
  ext L a : 5
  let f : Map _ _ := (standardMap b hb).pull (P := (simplex L.unop.len).prod E)
    (overSimplex E (OrderHom.const _ 0)) (isSmooth_overSimplex E _)
  let g := MapSimplex.toMap ((pictureMaps J len E).app L a)
  have e : ∀ x : ((simplex L.unop.len).prod E).Space,
      (IntoSimplex.picture a).tube.toTarget (x.1, x.2.1) =
        ((IntoSimplex.picture a).tube.ψ (x.1, x.2.1), overSimplex E (OrderHom.const _ 0) x.2) :=
    fun x => Prod.ext rfl (Subsingleton.elim (α := ExtSimplex 0) _ _)
  have hU : ∀ x : ((simplex L.unop.len).prod E).Space,
      (x.1, x.2.1) ∈ TubeMap.compSet (IntoSimplex.picture a).tube b.tube ↔ x ∈ Map.compSet g f :=
    fun x => and_congr_right fun _ => iff_of_eq (congrArg (· ∈ b.tube.U) (e x))
  refine MapSimplex.ext_of_mem rfl (Set.ext hU) (fun x hx => ?_) fun x hx t => ?_
  · refine (TubeMap.compMap_of_mem _ _ hx).trans
      (Eq.trans (congrArg b.tube.ψ (e x)) (Map.comp_ψ g f ((hU x).1 hx)).symm)
  · refine (Picture.compFrame_of_mem _ _ hx t).trans (Eq.trans ?_
      (Map.comp_frame g f ((hU x).1 hx) t).symm)
    exact congrArg (fun y => b.frame y t * _) (e x)

/-- The bundle of a framed picture between standard cells, the same at all times. -/
def standardBundle : Map (Cell.standard len).region (Cell.standard len').region :=
  (Cell.standard len).inclusionMap.comp
    ((standardMap b hb).comp (Cell.standard len').collapseMap)

/-- **The bundle of a composite is the composite of the bundles**, up to homotopy over the
parameters. -/
theorem fibreHomotopic_pictureBundle_comp :
    FibreHomotopic (intoProj J len) (bundleProj J len')
      (intoPostcomp J b hb ≫ pictureBundle J len')
      (pictureBundle J len ≫ postcomp (standardBundle b hb)) := by
  have h := (fibreHomotopic_conj (E := halfLine)
    ((Cell.standard len).slide_atTime_zero (Cell.standard len).isVertical_slide_fat)
      (Cell.standard len).slide_atTime_one_fat J.inclusionMap (standardMap b hb)
        (Cell.standard len').collapseMap).precomp (π := intoProj J len)
          (pictureMaps J len halfLine) rfl
  refine (congrArg₂ (FibreHomotopic _ _) ?_ ?_).mp h
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (intoPostcomp_pictureMaps b hb halfLine).symm).trans (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm

end HigherFusion

end
