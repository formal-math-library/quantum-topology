import Canon.HigherFusion.Ribbon.Proofs.BeadPictures
import Canon.Lemmas.HigherFusion.Ribbon.Cells.FramedPictures
import Canon.Lemmas.HigherFusion.Ribbon.Regions.CellMaps
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Reparametrisation

/-!
# Framed pictures are framed maps of regions

The pictures with the rotation `1` from a cell to a standard cell are the framed maps of their
strand regions, with the slabs of the last direction as walls.  So they are the framed maps that do
not depend on the further parameters.

## Main definitions

* `HigherFusion.pictureMaps`: pictures as framed maps.
* `HigherFusion.evalPicture`: the picture of a framed map at one value of the further parameters.

## Main results

* `HigherFusion.isFramedMap_fatRegion_iff`: the conditions on pictures and on framed maps agree.
* `HigherFusion.isFibreHomotopyEquivalence_pictureMaps`
-/

open CategoryTheory Simplicial Opposite HigherBord Set

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex)

open Region

variable (J : Cell) (len : Fin 3 → ℕ)

/-- The conditions on a picture with the rotation `1` into a standard cell are those on a framed map
of regions with fat walls. -/
theorem isFramedMap_fatRegion_iff {p : ℕ} (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (U : Set (SpacePoint p)) (ψ : SpacePoint p → Fin 3 → ℝ)
    (frame : SpacePoint p → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) :
    IsFramedMap (P := simplex p) (J.fatRegion.pull (ExtSimplex.map θ))
        ((Cell.standard len).fatRegion.pull (ExtSimplex.map (OrderHom.const _ 0))) U ψ frame ↔
      ∃ a : IntoSimplex len J p, a.param = θ ∧ a.picture.tube.U = U ∧ a.picture.tube.ψ = ψ ∧
        a.picture.frame = frame := by
  refine (isFramedMap_fatRegion_pull_iff (J.restrictParam θ) (Cell.standard len) _ U ψ frame).trans
    ⟨?_, ?_⟩
  · rintro ⟨f, hf, -, h⟩
    exact ⟨⟨θ, f, hf⟩, rfl, h⟩
  · rintro ⟨⟨_, f, hf⟩, rfl, h⟩
    exact ⟨f, hf, OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _), h⟩

variable {J len} {E : ParameterSpace} {p : ℕ}

/-- The framed map of a picture. -/
def IntoSimplex.toMap (a : IntoSimplex len J p) :
    Map (P := simplex p) (J.fatRegion.pull (ExtSimplex.map a.param))
      ((Cell.standard len).fatRegion.pull (ExtSimplex.map (OrderHom.const _ 0))) :=
  ⟨_, _, _, (isFramedMap_fatRegion_iff J len a.param a.picture.tube.U a.picture.tube.ψ
    a.picture.frame).2 ⟨a, rfl, rfl, rfl, rfl⟩⟩

/-- The picture of a framed map at one value of the further parameters exists. -/
theorem exists_picture_eval (e : E.Point)
    (a : MapSimplex J.fatRegion (Cell.standard len).fatRegion E p) :
    ∃ b : IntoSimplex len J p, b.param = a.param ∧
      b.picture.tube.U = {x | (x.1, x.2, e) ∈ a.U} ∧
      b.picture.tube.ψ = (fun x => a.ψ (x.1, x.2, e)) ∧
      b.picture.frame = fun x => a.frame (x.1, x.2, e) :=
  (isFramedMap_fatRegion_iff J len a.param _ _ _).1 (Map.isFramedMap_pull (P := simplex p) a.toMap
    (g := fun s => (s, e)) ((contDiff_retractToSimplex p).prodMk contDiff_const))

variable (J len) (E : ParameterSpace)

/-- The framed maps of pictures, constant in the further parameters. -/
def pictureMaps : intoSSet J len ⟶ mapSSet J.fatRegion (Cell.standard len).fatRegion E where
  app L := TypeCat.ofHom fun a : IntoSimplex len J L.unop.len =>
    { param := a.param
      U := {x | (x.1, x.2.1) ∈ a.picture.tube.U}
      ψ := fun x => a.picture.tube.ψ (x.1, x.2.1)
      frame := fun x => a.picture.frame (x.1, x.2.1)
      isFramedMap := Map.isFramedMap_pull (P := (simplex _).prod E) a.toMap (g := Prod.fst)
        ((contDiff_retractToSimplex _).comp contDiff_fst) }
  naturality L L' f := by
    ext a : 3
    exact MapSimplex.ext rfl
      (Set.ext fun x => Set.ext_iff.1 (a.restrict_U f.unop.toOrderHom) (x.1, x.2.1))
      (funext fun x => a.restrict_ψ f.unop.toOrderHom (x.1, x.2.1))
      (funext fun x => a.restrict_frame f.unop.toOrderHom (x.1, x.2.1))

variable {E}

/-- The pictures of framed maps at one value of the further parameters. -/
def evalPicture (e : E.Point) :
    mapSSet J.fatRegion (Cell.standard len).fatRegion E ⟶ intoSSet J len where
  app L := TypeCat.ofHom fun a => (exists_picture_eval e a).choose
  naturality L L' f := by
    ext a : 3
    let α := f.unop.toOrderHom
    obtain ⟨h₀, h₁, h₂, h₃⟩ := (exists_picture_eval e a).choose_spec
    obtain ⟨h₀', h₁', h₂', h₃'⟩ := (exists_picture_eval e (MapSimplex.restrict α a)).choose_spec
    exact IntoSimplex.ext' (h₀'.trans (congrArg (OrderHom.comp · α) h₀.symm))
      (h₁'.trans ((congrArg (overParam α ⁻¹' ·) h₁.symm).trans (IntoSimplex.restrict_U α _).symm))
      (h₂'.trans (funext fun x => (congrFun h₂.symm (overParam α x)).trans
        (IntoSimplex.restrict_ψ α _ x).symm))
      (h₃'.trans (funext fun x => (congrFun h₃.symm (overParam α x)).trans
        (IntoSimplex.restrict_frame α _ x).symm))

/-- The framed maps of pictures lie over the same parameters. -/
theorem pictureMaps_proj : pictureMaps J len E ≫ mapProj _ _ _ = intoProj J len :=
  rfl

/-- The pictures of framed maps lie over the same parameters. -/
theorem evalPicture_proj (e : E.Point) : evalPicture J len e ≫ intoProj J len = mapProj _ _ _ := by
  ext L a : 5
  exact congrArg (paramSimplex J) (exists_picture_eval e a).choose_spec.1

/-- Pictures are recovered from their framed maps. -/
theorem pictureMaps_evalPicture (e : E.Point) :
    pictureMaps J len E ≫ evalPicture J len e = 𝟙 _ := by
  ext L a : 5
  obtain ⟨h₀, h₁, h₂, h₃⟩ := (exists_picture_eval e _).choose_spec
  exact IntoSimplex.ext' h₀ h₁ h₂ h₃

/-- The framed map of the picture at one value of the further parameters. -/
theorem evalPicture_pictureMaps (e : E.Point) :
    evalPicture J len e ≫ pictureMaps J len E =
      reparam (fun _ => e) (ParameterSpace.isSmooth_const e) := by
  ext L a : 5
  obtain ⟨h₀, h₁, h₂, h₃⟩ := (exists_picture_eval e _).choose_spec
  exact MapSimplex.ext h₀ (Set.ext fun x => Set.ext_iff.1 h₁ (x.1, x.2.1))
    (funext fun x => congrFun h₂ (x.1, x.2.1)) (funext fun x => congrFun h₃ (x.1, x.2.1))

/-- **Pictures are the framed maps of strand regions with further parameters**, up to homotopy over
the parameters. -/
theorem isFibreHomotopyEquivalence_pictureMaps (E : ParameterSpace) :
    IsFibreHomotopyEquivalence (intoProj J len)
      (mapProj J.fatRegion (Cell.standard len).fatRegion E) (pictureMaps J len E) := by
  let e := E.retract 0
  refine ⟨pictureMaps_proj J len, evalPicture J len e, evalPicture_proj J len e, ?_, ?_⟩
  · rw [pictureMaps_evalPicture]
    exact .refl _
  · rw [evalPicture_pictureMaps]
    exact .symm _ _ (.rel _ _ (isFibreHomotopy_reparam_const e))

end HigherFusion

end
