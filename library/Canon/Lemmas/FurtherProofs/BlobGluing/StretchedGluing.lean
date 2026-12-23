/-
Gluing maps to the union of two manifolds with a cylinder between them.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.StretchedConditions
import Canon.Lemmas.FurtherProofs.BlobGluing.StrictLaws

/-!
# Gluing maps to `M ∪ Y × [0, 1] ∪ M'`

For every height `t` the manifolds `M` with the collar `Y × [0, t]` and `M'` with the collar
`Y × [t, 1]` have a gluing map to `M ∪ Y × [0, 1] ∪ M'`.  A cylinder between two heights can be
glued to either side first.

## Main results

* `PLBlob.LocalRelations.exists_isGluingMap_stretch`: existence.
* `PLBlob.LocalRelations.exists_gluingMaps_stretch`: compatible gluing maps for all heights.
-/

open Set PLTopology CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SystemOfFields OneBall BlobCategory

variable {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)} (U : LocalRelations S K)
  {M M' W : Manifold (n + 1)} {Y : Manifold n} (G : GluedAlong M M' Y W) (r : S.Field G.left.rest)
  (r' : S.Field G.right.rest) {d : S.Field Y.bdry}
  (x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d})

/-- The parts below and above the height `t` have a gluing map. -/
theorem exists_isGluingMap_stretch {t : ℝ} (h : 0 < t) (h' : t < 1) :
    ∃ m : (rightComplex U d G.left r x).obj (.mk h) ⊗ (leftComplex U d G.right r' x).obj (.mk h') ⟶
      U.blobComplex (G.stretchConditions r r' d),
      U.IsGluingMap (G.leftIncl rfl h'.le) (G.rightIncl h.le rfl) m := by
  obtain ⟨e, e', he, he', H⟩ := G.exists_isCover_stretch h h'
  refine U.exists_isGluingMap H (fun u v hu hv => ⟨x.1, ?_, ?_⟩) fun w u v hwu hwv hu hv =>
    G.bd_mem_stretchConditions h h' (by omega) hwu hwv hu hv
  · exact he ▸ hu.2.1.restricts
  · exact he' ▸ hv.2.1.restricts

variable {U G r r' x y}

/-- A cylinder between two heights can be glued to either side first. -/
theorem stretch_assoc {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1)
    {f : (rightComplex U d G.left r x).obj (.mk hs) ⊗ (U.cylinderComplex d x y).obj (.mk hst) ⟶
      (rightComplex U d G.left r y).obj (.mk (hs.trans hst))}
    {g : (U.cylinderComplex d x y).obj (.mk hst) ⊗ (leftComplex U d G.right r' y).obj (.mk ht) ⟶
      (leftComplex U d G.right r' x).obj (.mk (hst.trans ht))}
    {m : (rightComplex U d G.left r y).obj (.mk (hs.trans hst)) ⊗
      (leftComplex U d G.right r' y).obj (.mk ht) ⟶ U.blobComplex (G.stretchConditions r r' d)}
    {m' : (rightComplex U d G.left r x).obj (.mk hs) ⊗
      (leftComplex U d G.right r' x).obj (.mk (hst.trans ht)) ⟶
        U.blobComplex (G.stretchConditions r r' d)}
    (hf : U.IsGluingMap (G.left.collarIncl (hm' := .inl rfl) (subset_left hs hst))
      (G.left.collarCylinder _ (.inl rfl) ∘ Y.cylinderIncl (subset_right hs hst)) f)
    (hg : U.IsGluingMap (G.right.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (subset_left hst ht))
      (G.right.collarIncl (hm' := .inr rfl) (subset_right hst ht)) g)
    (hm : U.IsGluingMap (G.leftIncl rfl ht.le) (G.rightIncl (hs.trans hst).le rfl) m)
    (hm' : U.IsGluingMap (G.leftIncl rfl (hst.trans ht).le) (G.rightIncl hs.le rfl) m') :
    f ▷ _ ≫ m = (α_ _ _ _).hom ≫ _ ◁ g ≫ m' :=
  hf.assoc hm hg hm' rfl (congrArg (· ∘ Y.cylinderIncl (subset_left hst ht))
    (G.rightIncl_comp_collarCylinder hs.le rfl).symm) rfl

/-- **Gluing maps for all heights**, compatible with the actions on the modules. -/
theorem exists_gluingMaps_stretch {A : U.BlobCategory d} (R : A.RightModule G.left r)
    (L : A.LeftModule G.right r') :
    ∃ m : ∀ u : Ioo (0 : ℝ) 1 × {x : S.Field Y // S.Restricts Y.bdryIncl x d},
      (rightComplex U d G.left r u.2).obj (.mk u.1.2.1) ⊗
        (leftComplex U d G.right r' u.2).obj (.mk u.1.2.2) ⟶
          U.blobComplex (G.stretchConditions r r' d),
      (∀ u, U.IsGluingMap (G.leftIncl (J := .mk u.1.2.1) rfl u.1.2.2.le)
        (G.rightIncl (J := .mk u.1.2.2) u.1.2.1.le rfl) (m u)) ∧
        ∀ (u v : Ioo (0 : ℝ) 1 × {x : S.Field Y // S.Restricts Y.bdryIncl x d}) (h : u.1.1 < v.1.1),
          R.act u.2 v.2 u.1.2.1 h ▷ _ ≫ m v =
            (α_ _ _ _).hom ≫ _ ◁ L.act u.2 v.2 h v.1.2.2 ≫ m u := by
  choose m hm using fun u : Ioo (0 : ℝ) 1 × {x : S.Field Y // S.Restricts Y.bdryIncl x d} =>
    U.exists_isGluingMap_stretch G r r' u.2 u.1.2.1 u.1.2.2
  exact ⟨m, hm, fun u v h => stretch_assoc u.1.2.1 h v.1.2.2 (R.isGluingMap_act _ _ _ _)
    (L.isGluingMap_act _ _ _ _) (hm v) (hm u)⟩

end PLBlob.LocalRelations
