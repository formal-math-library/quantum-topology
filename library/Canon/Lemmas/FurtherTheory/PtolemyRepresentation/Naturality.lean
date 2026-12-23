/-
Homeomorphisms carry Ptolemy moves to Ptolemy moves.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Teichmuller.PtolemyComposite

/-!
# Homeomorphisms and Ptolemy moves

A homeomorphism of a surface carries numbers on a family of isotopy classes to numbers on the image
family.  It takes a Ptolemy move to a Ptolemy move and a composite of moves to a composite.

## Main definitions

* `FurtherTheory.PtolemyRepresentation.mapWeights m a`: the image of a weighted family of classes.

## Main results

* `FurtherTheory.PtolemyRepresentation.isPtolemyMove_mapWeights_iff`: a homeomorphism carries
  moves to moves.
* `FurtherTheory.PtolemyRepresentation.isPtolemyComposite_mapWeights_iff`: and composites to
  composites.
-/

open Set Teichmuller Teichmuller.IsotopyClass

noncomputable section

namespace FurtherTheory.PtolemyRepresentation

variable {S : Type*} [TopologicalSpace S]
  {a b : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}}

/-- A homeomorphism after its inverse fixes every class. -/
theorem map_map_symm (m : S ≃ₜ S) (c : IsotopyClass S) :
    IsotopyClass.map m (IsotopyClass.map m.symm c) = c := by
  obtain ⟨A, rfl⟩ := Quot.exists_rep c
  exact congrArg IsotopyClass.mk (m.toEquiv.image_symm_image A)

/-- The inverse of a homeomorphism after the homeomorphism fixes every class. -/
theorem map_symm_map (m : S ≃ₜ S) (c : IsotopyClass S) :
    IsotopyClass.map m.symm (IsotopyClass.map m c) = c :=
  map_map_symm m.symm c

/-- The identity fixes every class. -/
theorem map_refl (c : IsotopyClass S) : IsotopyClass.map (Homeomorph.refl S) c = c := by
  obtain ⟨A, rfl⟩ := Quot.exists_rep c
  exact congrArg IsotopyClass.mk (image_id A)

/-- A composite acts by one homeomorphism after the other. -/
theorem map_trans (m m' : S ≃ₜ S) (c : IsotopyClass S) :
    IsotopyClass.map (m.trans m') c = IsotopyClass.map m' (IsotopyClass.map m c) := by
  obtain ⟨A, rfl⟩ := Quot.exists_rep c
  exact congrArg IsotopyClass.mk (image_comp m' m A)

/-- The numbers of a weighted family read along a map of classes. -/
def pullWeights (φ : IsotopyClass S → IsotopyClass S)
    (a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) :
    Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x} :=
  ⟨φ ⁻¹' a.1, fun c => a.2 ⟨φ c, c.2⟩⟩

/-- The image under a homeomorphism of a weighted family of classes: the image of a class bears the
number of the class. -/
def mapWeights (m : S ≃ₜ S) (a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) :
    Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x} :=
  pullWeights (IsotopyClass.map m.symm) a

/-- The family beneath the image is the image of the family. -/
theorem mapWeights_fst (m : S ≃ₜ S) (a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) :
    (mapWeights m a).1 = IsotopyClass.map m '' a.1 :=
  (congrFun (image_eq_preimage_of_inverse (map_symm_map m) (map_map_symm m)) a.1).symm

/-- The image of a class lies in the image family exactly when the class lies in the family. -/
theorem map_mem_mapWeights_iff (m : S ≃ₜ S)
    (a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) (c : IsotopyClass S) :
    IsotopyClass.map m c ∈ (mapWeights m a).1 ↔ c ∈ a.1 :=
  iff_of_eq (congrArg (· ∈ a.1) (map_symm_map m c))

/-- The number on the image of a class. -/
theorem weightValue_mapWeights (m : S ≃ₜ S)
    (a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) (c : IsotopyClass S) :
    weightValue (mapWeights m a) (IsotopyClass.map m c) = weightValue a c := by
  have h := map_mem_mapWeights_iff m a c
  unfold weightValue
  by_cases hc : c ∈ a.1
  · rw [dif_pos hc, dif_pos (h.2 hc)]
    exact congrArg (fun d => (a.2 d : ℝ)) (Subtype.ext (map_symm_map m c))
  · rw [dif_neg hc, dif_neg (mt h.1 hc)]

/-- The identity carries a weighted family to itself. -/
theorem mapWeights_refl (a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) :
    mapWeights (Homeomorph.refl S) a = a :=
  congrArg (pullWeights · a) (funext map_refl)

/-- A composite carries a weighted family first by one homeomorphism, then by the other. -/
theorem mapWeights_trans (m m' : S ≃ₜ S)
    (a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) :
    mapWeights (m.trans m') a = mapWeights m' (mapWeights m a) :=
  congrArg (pullWeights · a) (funext (map_trans m'.symm m.symm))

/-- The inverse carries the image back. -/
theorem mapWeights_symm_mapWeights (m : S ≃ₜ S)
    (a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) :
    mapWeights m.symm (mapWeights m a) = a := by
  rw [← mapWeights_trans, Homeomorph.self_trans_symm, mapWeights_refl]

/-- The faces of the image of a triangulation are the images of the faces. -/
theorem congr_faceSet {F E : Type*} (T : Surface.IdealTriangulation S F E) (m : S ≃ₜ S) (f : F) :
    (T.congr m).faceSet f = m '' T.faceSet f :=
  range_comp m (T.faceMap f)

/-- A homeomorphism carries a diagonal exchange to a diagonal exchange. -/
theorem isDiagonalExchange_congr {F E : Type*} [DecidableEq F]
    {T T' : Surface.IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (m : S ≃ₜ S) :
    (T.congr m).IsDiagonalExchange (T'.congr m) f₁ k₁ f₂ k₂ := by
  obtain ⟨hne, hside, hflip, hedge, hsame, hnew⟩ := h
  refine ⟨hne, hside, hflip, fun e he => ?_, fun hf => ?_, fun hf => ?_⟩
  · rw [T.congr_edgeSet, T'.congr_edgeSet, hedge e he]
  · rw [T.congr_edgeSet, T'.congr_edgeSet, T.congr_side, hsame hf]
  · obtain ⟨hsub, h₁, h₂⟩ := hnew hf
    rw [congr_faceSet, congr_faceSet, T'.congr_edgeSet, ← image_union]
    exact ⟨image_mono hsub,
      fun ε hε => let ⟨x, hx, hm⟩ := h₁ ε hε; ⟨x, hx, mem_image_of_mem m hm⟩,
      fun ε hε => let ⟨x, hx, hm⟩ := h₂ ε hε; ⟨x, hx, mem_image_of_mem m hm⟩⟩

/-- The classes of the edges of the image of a triangulation. -/
theorem mk_congr_edgeSet {F E : Type*} (T : Surface.IdealTriangulation S F E) (m : S ≃ₜ S)
    (e : E) : IsotopyClass.mk ((T.congr m).edgeSet e) =
      IsotopyClass.map m (IsotopyClass.mk (T.edgeSet e)) :=
  congrArg IsotopyClass.mk (T.congr_edgeSet m e)

/-- **Homeomorphisms carry Ptolemy moves to Ptolemy moves.** -/
theorem isPtolemyMove_mapWeights (h : IsPtolemyMove a b) (m : S ≃ₜ S) :
    IsPtolemyMove (mapWeights m a) (mapWeights m b) := by
  classical
  obtain ⟨F, E, T, T', f₁, f₂, k₁, k₂, x, y, hne, hex, ha, hb, hx, hy, hother, hnew⟩ := h
  refine ⟨F, E, T.congr m, T'.congr m, f₁, f₂, k₁, k₂, x, y, hne,
    isDiagonalExchange_congr hex m, ?_, ?_, fun e => ?_, fun e => ?_, hother, hnew⟩
  · rw [mapWeights_fst, ha, ← range_comp]
    exact congrArg range (funext fun e => (mk_congr_edgeSet T m e).symm)
  · rw [mapWeights_fst, hb, ← range_comp]
    exact congrArg range (funext fun e => (mk_congr_edgeSet T' m e).symm)
  · rw [mk_congr_edgeSet, weightValue_mapWeights, hx]
  · rw [mk_congr_edgeSet, weightValue_mapWeights, hy]

/-- Two weighted families differ by a Ptolemy move exactly when their images do. -/
theorem isPtolemyMove_mapWeights_iff (m : S ≃ₜ S) :
    IsPtolemyMove (mapWeights m a) (mapWeights m b) ↔ IsPtolemyMove a b := by
  refine ⟨fun h => ?_, fun h => isPtolemyMove_mapWeights h m⟩
  have := isPtolemyMove_mapWeights h m.symm
  rwa [mapWeights_symm_mapWeights, mapWeights_symm_mapWeights] at this

/-- **Homeomorphisms carry composites to composites.** -/
theorem isPtolemyComposite_mapWeights (h : IsPtolemyComposite a b) (m : S ≃ₜ S) :
    IsPtolemyComposite (mapWeights m a) (mapWeights m b) :=
  Relation.ReflTransGen.lift (mapWeights m) (fun _ _ h => isPtolemyMove_mapWeights h m) _ _ h

/-- One weighted family is a composite of another exactly when this holds for their images. -/
theorem isPtolemyComposite_mapWeights_iff (m : S ≃ₜ S) :
    IsPtolemyComposite (mapWeights m a) (mapWeights m b) ↔ IsPtolemyComposite a b := by
  refine ⟨fun h => ?_, fun h => isPtolemyComposite_mapWeights h m⟩
  have := isPtolemyComposite_mapWeights h m.symm
  rwa [mapWeights_symm_mapWeights, mapWeights_symm_mapWeights] at this

end FurtherTheory.PtolemyRepresentation

end
