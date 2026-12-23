import Canon.LanglandsStatement.RankOne.Transform
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.LanglandsTheory.RankOne.MarkedSource
import Canon.Lemmas.LanglandsStatement.RankOne.ImageExists

/-!
# The image of a sheaf is determined by the class of the sheaf

Objects over the empty family of the sheaves tensored over `QCoh(pt)` are isomorphic when their
sheaves are, so `IsImageOf F` relates isomorphic sheaves to isomorphic sheaves only: the image
does not depend on the lift that it is computed with.

## Main results

* `LanglandsTheory.RankOne.nonempty_iso_of_sheaf_iso`: the lift is unique up to isomorphism;
* `LanglandsTheory.RankOne.nonempty_iso_image_of_iso`: isomorphic sheaves have isomorphic images;
* `LanglandsTheory.RankOne.nonempty_iso_image`: the image is unique up to isomorphism;
* `LanglandsTheory.RankOne.isImageOf_comp`: images of images are images under the composite.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory.RankOne

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y W V : Prestack k}

/-- The marked source of an object over the empty family, as an object over the corolla. -/
theorem source_mem_deltaUnderlying
    (b : (tensoredUnderlying (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y) :
        SSet.{u + 1}) _⦋0⦌) :
    (leftModuleOfFunctor.source (associativeMonoidal (qcohProj Y))
        (monoidalPullback (toPoint Y))).app _ b.1 ∈
      (deltaUnderlying 1 (associativeMonoidal (qcohProj Y))).obj (op ⦋0⦌) := by
  have := quasicategory_dgAlgebra k
  have hf := (isMonoidalFunctor_monoidalPullback (isCoCartesianFamily_moduleFamilyProj k)
    (toPoint Y)).1
  have hbase : leftModuleOfFunctor.source (associativeMonoidal (qcohProj Y))
      (monoidalPullback (toPoint Y)) ≫ associativeMonoidal (qcohProj Y) =
        (tensoredQCohAlgebra Y ≫ associativeMonoidal (pointMonoidal k)) ≫ NDelta.addMarked := by
    rw [leftModuleOfFunctor.source, Category.assoc, selfTensored.source_comp,
      selfTensored.toBase, Category.assoc, ← reassoc_of% Limits.pullback.condition,
      reassoc_of% hf]
    rfl
  refine (vertex_mem_fibre_iff _ _ _).2 ?_
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) b.1) hbase).trans ?_
  exact (congrArg (fun z => NDelta.addMarked.{u + 1}.app _ z)
    ((vertex_mem_fibre_iff _ _ _).1 b.2)).trans (nerveMap_app_mk₀ _ _)

/-- Maps of simplicial sets carry isomorphic vertices to isomorphic vertices. -/
theorem nonempty_hoObj_iso_map {C D : SSet.{u}} (g : C ⟶ D) {x y : C _⦋0⦌} {x' y' : D _⦋0⦌}
    (hx : g.app _ x = x') (hy : g.app _ y = y') (i : hoObj x ≅ hoObj y) :
    Nonempty (hoObj x' ≅ hoObj y') := by
  subst hx hy
  exact ⟨(hoFunctor.map g).toFunctor.mapIso i⟩

/-- **The lift of a sheaf is unique up to isomorphism**: objects over the empty family with
isomorphic sheaves are isomorphic. -/
theorem nonempty_iso_of_sheaf_iso
    {b b' : (tensoredUnderlying (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y) :
        SSet.{u + 1}) _⦋0⦌}
    {s s' : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hb : (tensoredQCoh.sheaf Y).app _ b.1 = s.1)
    (hb' : (tensoredQCoh.sheaf Y).app _ b'.1 = s'.1) (i : hoObj s ≅ hoObj s') :
    Nonempty (hoObj b ≅ hoObj b') := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := isSymmetricMonoidal_qcohProj hq Y
  have := isSymmetricMonoidal_qcohProj hq (point k)
  have hp := InfinityCat.isDeltaMonoidal_associativeMonoidal (qcohProj (point k))
  have hY := InfinityCat.isDeltaMonoidal_associativeMonoidal (qcohProj Y)
  have hf := isMonoidalFunctor_monoidalPullback hq (toPoint Y)
  let q := associativeMonoidal (qcohProj Y)
  have := hY.isCoCartesianFibration.1
  have := quasicategory_fibre q (NDelta.corolla.{u + 1} 1)
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := by
    have := (isSymmetricMonoidal_qcohProj hq Y).isCoCartesianFibration.1
    exact quasicategory_fibre (qcohProj Y) _
  let A : (deltaUnderlying 1 q : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1}) :=
    associativeUnderlying (qcohProj Y)
  have : IsIso A := isIso_associativeUnderlying (qcohProj Y)
  let v : (deltaUnderlying 1 q : SSet.{u + 1}) _⦋0⦌ := ⟨_, source_mem_deltaUnderlying b⟩
  let v' : (deltaUnderlying 1 q : SSet.{u + 1}) _⦋0⦌ := ⟨_, source_mem_deltaUnderlying b'⟩
  have hinv : ∀ x, (inv A).app (op ⦋0⦌) (A.app _ x) = x := fun x =>
    congrArg (fun φ : (deltaUnderlying 1 q : SSet.{u + 1}) ⟶ _ => φ.app (op ⦋0⦌) x)
      (IsIso.hom_inv_id A)
  have hv : (inv A).app (op ⦋0⦌) s = v := by
    rw [← show A.app (op ⦋0⦌) v = s from Subtype.ext hb]
    exact hinv v
  have hv' : (inv A).app (op ⦋0⦌) s' = v' := by
    rw [← show A.app (op ⦋0⦌) v' = s' from Subtype.ext hb']
    exact hinv v'
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  have hei : InfinityCat.IsInvertibleEdge e :=
    (isInvertibleEdge_iff_isIso_class e).2 (by rw [he]; exact i.isIso_hom)
  let e₁ : Edge v v' := Edge.mk ((inv A).app _ e.edge)
    ((δ_naturality_apply (inv A) 1 e.edge).symm.trans ((congrArg _ e.src_eq).trans hv))
    ((δ_naturality_apply (inv A) 0 e.edge).symm.trans ((congrArg _ e.tgt_eq).trans hv'))
  have he₁ : InfinityCat.IsInvertibleEdge e₁ :=
    isInvertibleEdge_of_edge_eq (f := e.map (inv A)) rfl (hei.map (inv A))
  let e₂ := e₁.map (deltaUnderlying 1 q).ι
  have hq₂ : q.app _ e₂.edge = (NDelta.{u + 1} 1).σ 0 (NDelta.corolla 1) :=
    congrArg (fun φ => φ.app (op ⦋1⦌) e₁.edge) (fibre_ι_comp q _)
  exact nonempty_iso_of_source_edge hp hY hf e₂ hq₂
    (Straightening.isCoCartesianEdge_of_vertical_invertible hY.isCoCartesianFibration e₂
      (he₁.map _) hq₂)

/-- The map on objects over the empty family of a map over the point, followed by the sheaf. -/
def imageMap {F : tensoredQCoh Y ⟶ tensoredQCoh W}
    (hF : F ≫ tensoredQCohAlgebra W = tensoredQCohAlgebra Y) :
    (tensoredUnderlying (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y) :
        SSet.{u + 1}) ⟶
      (QCoh W : SSet.{u + 1}) :=
  fibreMap F (show F ≫ tensoredQCohAlgebra W ≫ associativeMonoidal (pointMonoidal k) =
      tensoredQCohAlgebra Y ≫ associativeMonoidal (pointMonoidal k) from by rw
          [← Category.assoc, hF]) _ ≫
    Subcomplex.lift ((tensoredUnderlying (associativeMonoidal (pointMonoidal k))
        (tensoredQCohAlgebra W)).ι ≫
      tensoredQCoh.sheaf W) (range_sheaf_le W)

/-- **Isomorphic sheaves have isomorphic images.** -/
theorem nonempty_iso_image_of_iso {F : tensoredQCoh Y ⟶ tensoredQCoh W}
    {s s' : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {d d' : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (i : hoObj s ≅ hoObj s') (h : IsImageOf F s d) (h' : IsImageOf F s' d') :
    Nonempty (hoObj d ≅ hoObj d') := by
  obtain ⟨hF, b, s₁, d₁, hb, hd, ⟨a⟩, ⟨c⟩⟩ := h
  obtain ⟨-, b', s₁', d₁', hb', hd', ⟨a'⟩, ⟨c'⟩⟩ := h'
  obtain ⟨j⟩ := nonempty_iso_of_sheaf_iso hb hb' (a ≪≫ i ≪≫ a'.symm)
  obtain ⟨l⟩ := nonempty_hoObj_iso_map (imageMap hF.1) (Subtype.ext hd) (Subtype.ext hd') j
  exact ⟨c.symm ≪≫ l ≪≫ c'⟩

/-- **The image is unique up to isomorphism.** -/
theorem nonempty_iso_image {F : tensoredQCoh Y ⟶ tensoredQCoh W}
    {s : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {d d' : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (h : IsImageOf F s d) (h' : IsImageOf F s d') : Nonempty (hoObj d ≅ hoObj d') :=
  nonempty_iso_image_of_iso (Iso.refl _) h h'

/-- **Composites**: an image of an image is an image under the composite. -/
theorem isImageOf_comp {F : tensoredQCoh Y ⟶ tensoredQCoh W} {G : tensoredQCoh W ⟶ tensoredQCoh V}
    {s : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {d : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    {e : (QCoh V : SSet.{u + 1}) _⦋0⦌} (h : IsImageOf F s d) (h' : IsImageOf G d e) :
    IsImageOf (F ≫ G) s e := by
  obtain ⟨hF, b, s₁, d₁, hb, hd, a, ⟨c⟩⟩ := h
  obtain ⟨hG, b', d₂, e₂, hb', he, ⟨a'⟩, ⟨c'⟩⟩ := h'
  obtain ⟨j⟩ := nonempty_iso_of_sheaf_iso (b := hF.underlying.app _ b) (s := d₁) hd hb'
    (c ≪≫ a'.symm)
  obtain ⟨l⟩ := nonempty_hoObj_iso_map (imageMap hG.1) rfl (Subtype.ext he) j
  exact ⟨⟨by rw [Category.assoc, hG.1, hF.1], fun x hx => hG.2 _ (hF.2 x hx)⟩, b, s₁, _, hb, rfl, a,
    ⟨l ≪≫ c'⟩⟩

end LanglandsTheory.RankOne

end
