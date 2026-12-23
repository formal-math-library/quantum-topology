/-
Images of Calabi–Yau objects under composites of symmetric monoidal homomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.CategoryTheory.Bicategory.MapMate
import Canon.Lemmas.FurtherTheory.SerreComposite.Square

/-!
# Images of Calabi–Yau objects under a composite

For symmetric monoidal homomorphisms `Z` and `Z'` the comparison of Serre automorphisms of the
composite `Z.comp Z'` is the image under `Z'` of that of `Z`, followed by that of `Z'`.  So an image
under `Z'` of an image of a Calabi–Yau object under `Z` is an image of it under the composite.

## Main results

* `serreSquarePasting_comp`: the comparison of Serre automorphisms of a composite.
* `isCalabiYauImage_comp`: images of Calabi–Yau objects compose.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheory.SerreComposite

section Plain

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {B'' : Type u₃} [Bicategory.{w₃, v₃} B'']

/-- The adjunction carried by a composite of homomorphisms is carried by the two in turn. -/
theorem mapAdjunction_comp (F : B ⥤ᵖ B') (K : B' ⥤ᵖ B'') {a b : B} {l : a ⟶ b} {r : b ⟶ a}
    (adj : l ⊣ r) : (F.comp K).mapAdjunction adj = K.mapAdjunction (F.mapAdjunction adj) := by
  ext
  · change (((K.mapId _).inv ≫ K.map₂ (F.mapId a).inv) ≫ K.map₂ (F.map₂ adj.unit) ≫
      (K.map₂ (F.mapComp l r).hom ≫ (K.mapComp _ _).hom)) = (K.mapId _).inv ≫
        K.map₂ ((F.mapId a).inv ≫ F.map₂ adj.unit ≫ (F.mapComp l r).hom) ≫ (K.mapComp _ _).hom
    simp
  · change (((K.mapComp _ _).inv ≫ K.map₂ (F.mapComp r l).inv) ≫ K.map₂ (F.map₂ adj.counit) ≫
      (K.map₂ (F.mapId b).hom ≫ (K.mapId _).hom)) = (K.mapComp _ _).inv ≫
        K.map₂ ((F.mapComp r l).inv ≫ F.map₂ adj.counit ≫ (F.mapId b).hom) ≫ (K.mapId _).hom
    simp

/-- If the comparisons of two pairs of adjoint 1-cells are mates, so are their pastings. -/
theorem mateEquiv_pasteNat (K : B' ⥤ᵖ B'') {a b : B''} {c d e f : B'} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
    {l₂ : c ⟶ d} {r₂ : d ⟶ c} {l₃ : e ⟶ f} {r₃ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (adj₃ : l₃ ⊣ r₃) {g₁ : a ⟶ K.obj c} {h₁ : b ⟶ K.obj d} {g₂ : c ⟶ e} {h₂ : d ⟶ f}
    {n : l₁ ≫ h₁ ≅ g₁ ≫ K.map l₂} {m : l₂ ≫ h₂ ≅ g₂ ≫ l₃} {n' : r₁ ≫ g₁ ≅ h₁ ≫ K.map r₂}
    {m' : r₂ ≫ g₂ ≅ h₂ ≫ r₃} (hn : mateEquiv adj₁ (K.mapAdjunction adj₂) n.inv = n'.hom)
    (hm : mateEquiv adj₂ adj₃ m.inv = m'.hom) :
    mateEquiv adj₁ (K.mapAdjunction adj₃) (pasteNat n (K.mapSquare m)).inv =
      (pasteNat n' (K.mapSquare m')).hom := by
  have hK : mateEquiv (K.mapAdjunction adj₂) (K.mapAdjunction adj₃) (K.mapSquare m).inv =
      (K.mapSquare m').hom := by
    have h := K.mateEquiv_symm_map adj₂ adj₃ m'.hom
    rw [← hm, Equiv.symm_apply_apply, Equiv.symm_apply_eq] at h
    simpa [Pseudofunctor.mapSquare, hm] using h.symm
  have h := mateEquiv_vcomp adj₁ (K.mapAdjunction adj₂) (K.mapAdjunction adj₃) n.inv
    (K.mapSquare m).inv
  rw [hn, hK] at h
  simpa [leftAdjointSquare.vcomp, rightAdjointSquare.vcomp, pasteNat] using h

/-- A trivialisation carried by two homomorphisms in turn is carried by their composite. -/
theorem map₂Iso_triv_comp (F : B ⥤ᵖ B') (K : B' ⥤ᵖ B'') {a : B} {f : a ⟶ a}
    {g : F.obj a ⟶ F.obj a} {h : K.obj (F.obj a) ⟶ K.obj (F.obj a)} (s : F.map f ≅ g)
    (t : K.map g ≅ h) (r : f ≅ 𝟙 a) :
    t.symm ≪≫ K.map₂Iso (s.symm ≪≫ F.map₂Iso r ≪≫ F.mapId a) ≪≫ K.mapId (F.obj a) =
      (K.map₂Iso s ≪≫ t).symm ≪≫ (F.comp K).map₂Iso r ≪≫ (F.comp K).mapId a := by
  ext
  change t.inv ≫ K.map₂ (s.inv ≫ F.map₂ r.hom ≫ (F.mapId a).hom) ≫ (K.mapId _).hom =
    (t.inv ≫ K.map₂ s.inv) ≫ K.map₂ (F.map₂ r.hom) ≫ K.map₂ (F.mapId a).hom ≫ (K.mapId _).hom
  simp

end Plain

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}
  {M'' : SymMonBicat.{w₃, v₃, u₃}}

/-- The comparison of Serre automorphisms of a composite of symmetric monoidal homomorphisms, at
comparisons pasted from those of the two, is the image under the second of the comparison of the
first, followed by the comparison of the second. -/
theorem serreSquarePasting_comp (Z : SymmetricMonoidalHomomorphism M M')
    (Z' : SymmetricMonoidalHomomorphism M' M'') {X Y : M}
    {ev : M.monoidal.tensorObj X Y ⟶ M.monoidal.tensorUnit.unit}
    {evR : M.monoidal.tensorUnit.unit ⟶ M.monoidal.tensorObj X Y}
    {ev' : M'.monoidal.tensorObj (Z.obj X) (Z.obj Y) ⟶ M'.monoidal.tensorUnit.unit}
    {evR' : M'.monoidal.tensorUnit.unit ⟶ M'.monoidal.tensorObj (Z.obj X) (Z.obj Y)}
    {ev'' : M''.monoidal.tensorObj (Z'.obj (Z.obj X)) (Z'.obj (Z.obj Y)) ⟶
      M''.monoidal.tensorUnit.unit}
    {evR'' : M''.monoidal.tensorUnit.unit ⟶
      M''.monoidal.tensorObj (Z'.obj (Z.obj X)) (Z'.obj (Z.obj Y))}
    (εev : ev' ≫ Z.ι.hom ≅ Z.χApp X Y ≫ Z.map ev)
    (εR : evR' ≫ Z.χApp X Y ≅ Z.ι.hom ≫ Z.map evR)
    (εev' : ev'' ≫ Z'.ι.hom ≅ Z'.χApp (Z.obj X) (Z.obj Y) ≫ Z'.map ev')
    (εR' : evR'' ≫ Z'.χApp (Z.obj X) (Z.obj Y) ≅ Z'.ι.hom ≫ Z'.map evR') :
    TensorComparison.serreSquarePasting (Z.comp Z').χ.hom (Z.comp Z').ι.hom (Z.comp Z').ω
        (Z.comp Z').δ (Z.comp Z').u ev evR ev'' evR'' (pasteNat εev' (Z'.mapSquare εev))
        (pasteNat εR' (Z'.mapSquare εR)) =
      Z'.map₂Iso (TensorComparison.serreSquarePasting Z.χ.hom Z.ι.hom Z.ω Z.δ Z.u ev evR ev' evR'
          εev εR) ≪≫
        TensorComparison.serreSquarePasting Z'.χ.hom Z'.ι.hom Z'.ω Z'.δ Z'.u ev' evR' ev'' evR''
          εev' εR' :=
  serreSquarePasting_compBraidedData Z.toBraidedMonoidalHomomorphismData
    Z'.toBraidedMonoidalHomomorphismData εev εR εev' εR'

/-- An image under `Z'` of an image of a Calabi–Yau object under `Z` is an image of the object under
the composite. -/
theorem isCalabiYauImage_comp {Z : SymmetricMonoidalHomomorphism M M'}
    {Z' : SymmetricMonoidalHomomorphism M' M''} {X : M.CalabiYauObject} {X' : M'.CalabiYauObject}
    {X'' : M''.CalabiYauObject} (h : Z.IsCalabiYauImage X X') (h' : Z'.IsCalabiYauImage X' X'') :
    (Z.comp Z').IsCalabiYauImage X X'' := by
  obtain ⟨ev', coev', cl', cr', evR', adj', hfd', εev, εR, hm, rfl⟩ := h
  obtain ⟨ev'', coev'', cl'', cr'', evR'', adj'', hfd'', εev', εR', hm', rfl⟩ := h'
  refine ⟨ev'', coev'', cl'', cr'', evR'', adj'', hfd'', pasteNat εev' (Z'.mapSquare εev),
    pasteNat εR' (Z'.mapSquare εR), ?_, ?_⟩
  · exact (congrArg (fun A => mateEquiv adj'' A _) (mapAdjunction_comp _ _ _)).trans
      (mateEquiv_pasteNat Z'.toPseudofunctor adj'' adj' _ hm' hm)
  · refine congrArg (fun t => (⟨⟨⟨_, _, ev'', coev'', cl'', cr''⟩, evR'', adj''⟩, hfd'', t⟩ :
      M''.CalabiYauObject)) ?_
    exact (map₂Iso_triv_comp Z.toPseudofunctor Z'.toPseudofunctor _ _ X.triv).trans
      (congrArg (fun t => t.symm ≪≫ (Z.comp Z').map₂Iso X.triv ≪≫ (Z.comp Z').mapId _)
        (serreSquarePasting_comp Z Z' εev εR εev' εR').symm)

end FurtherTheory.SerreComposite
