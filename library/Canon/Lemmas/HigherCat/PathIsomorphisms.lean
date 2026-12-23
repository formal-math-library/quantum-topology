import Canon.Lemmas.BraidedDualizability.FramedMonodromy.LoopEquivalence
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.ArrowPaths
import Canon.Lemmas.HigherCat.TwoFold.Lines

/-!
# Isomorphisms in a complete Segal space as ends of paths

In a complete Segal space an arrow whose class is an isomorphism lies in the path component of an
identity arrow.  So every isomorphism of the homotopy category is the start of an isomorphism of
paths whose end is an identity, while the paths have the same homotopy category.

## Main results

* `HigherCat.isEquivalence_hoCatMap_pathUple_ev`: the homotopy category of the paths.
* `HigherCat.exists_iso_pathUple`: isomorphisms as starts of isomorphisms of paths.
-/

open CategoryTheory Simplicial Opposite
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherCat

open NUpleSimplicialSpace

universe u

variable {T : NUpleSimplicialSpace.{u} 1}

/-- The identity arrow, with the paths at its ends forgotten, is the degenerate arrow. -/
theorem objMap_homSpaceArrow_idHom_eq_σ (w : T.Obj) :
    objMap (homSpaceArrow T w w) (T.idHom w) = (T.zeroSlice.σ 0).app (op ⦋0⦌) (T.objZero w) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans
    ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (SSet.yonedaEquiv_const _))))

/-- In a complete Segal space an arrow whose class is an isomorphism lies in the component of an
identity arrow. -/
theorem exists_π₀_mk_idHom_eq (hT : IsCompleteSegalSpace T.zeroSlice) {x y : T.Obj}
    (u : (T.homSpace x y).Obj) [IsIso (hoCat.homMk u)] :
    ∃ w : T.Obj, SSet.π₀.mk (objMap (homSpaceArrow T x y) u) =
      SSet.π₀.mk (objMap (homSpaceArrow T w w) (T.idHom w)) := by
  obtain ⟨p, q, hp₀, hp₁, hq₀, hq₁, hu⟩ :=
    FurtherTheory.FusionLoops.HigherFusion.exists_pathPoint_of_arrow u
  have hiso := (CobordismLow.DualLink.isIso_hoArrow_iff hT.1 (hoCat.homMk u)).2 inferInstance
  rw [CobordismLow.DualLink.hoArrow_homMk] at hiso
  obtain ⟨⟨_, _, _, _, _, v, _, h, h₁, rfl, h₃⟩, _, _, _, _, v', _, _, h', rfl, h₂, h₄⟩ := hiso
  cases h₁
  cases h₃
  cases h₂
  cases h₄
  have hu' := congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm_apply_eq.1 hu)
  obtain ⟨z, hz⟩ := exists_π₀_mk_σ_eq hT
    ((isInvertible_iff_pathPoint T.zeroSlice hT.1.1 _ p q hp₀ hp₁ hq₀ hq₁).2
      ⟨⟨v, hu' ▸ h⟩, v', hu' ▸ h'⟩)
  obtain ⟨w, rfl⟩ := (CobordismLow.DualLink.bijective_objZero T).2 z
  exact ⟨w, hz.symm.trans (congrArg SSet.π₀.mk (objMap_homSpaceArrow_idHom_eq_σ w).symm)⟩

/-- The image of the class of an arrow, the images of the ends being given. -/
theorem hoCat.map_map_homMk_of_eq {Y : NUpleSimplicialSpace.{u} 1} (f : T ⟶ Y) {x y : T.Obj}
    {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y') (k : (T.homSpace x y).Obj) :
    (hoCat.map f).map (hoCat.homMk k) = eqToHom (congrArg hoCat.mk hx) ≫
      hoCat.homMk (objMap (homSpaceMapOfEq f hx hy) k) ≫ eqToHom (congrArg hoCat.mk hy.symm) := by
  subst hx hy
  rw [hoCat.map_map_homMk]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-! ### Paths -/

variable (kT : ∀ M, SSet.KanComplex (T.obj M))

include kT

/-- The evaluation of paths at an end is a levelwise weak equivalence. -/
theorem isWeakEquivalence_pathUple_ev (i : Fin 2) (M : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((pathUple.ev T i).app M) :=
  have := kT M
  isWeakEquivalence_pathSpace_ev (T.obj M) i

/-- The paths in a Segal space form a Segal space. -/
theorem isSegalSpace_pathUple (hT : IsSegalSpace T.zeroSlice) :
    IsSegalSpace (pathUple T).zeroSlice :=
  (isSegalSpace_iff_of_isWeakEquivalence
      (Functor.whiskerRight (curryMap (pathUple.ev T 0)) ((evaluation _ _).obj (op (zeroIndex 0))))
      (fun _ => isWeakEquivalence_pathUple_ev kT 0 _)
      (fun _ => kanComplex_pathUple kT _) fun _ => kT _).2 hT

/-- The evaluation of paths at an end is an equivalence of homotopy categories. -/
theorem isEquivalence_hoCatMap_pathUple_ev (hT : IsSegalSpace T.zeroSlice) (i : Fin 2) :
    (hoCat.map (pathUple.ev T i)).IsEquivalence :=
  BraidedDualizability.FFT.isEquivalence_hoCatMap _ (isWeakEquivalence_pathUple_ev kT i)
    (kanComplex_pathUple kT) kT (isSegalSpace_pathUple kT hT)

/-- In a complete Segal space every isomorphism of the homotopy category is the start of an
isomorphism of paths that ends at an identity. -/
theorem exists_iso_pathUple (hT : IsCompleteSegalSpace T.zeroSlice) {a b : hoCat T} (i : a ≅ b) :
    ∃ (γ δ : hoCat (pathUple T)) (k : γ ≅ δ)
      (h₀ : (hoCat.map (pathUple.ev T 0)).obj γ = a)
      (h₁ : (hoCat.map (pathUple.ev T 0)).obj δ = b)
      (e : (hoCat.map (pathUple.ev T 1)).obj γ = (hoCat.map (pathUple.ev T 1)).obj δ),
      (hoCat.map (pathUple.ev T 0)).mapIso k = eqToIso h₀ ≪≫ i ≪≫ eqToIso h₁.symm ∧
        (hoCat.map (pathUple.ev T 1)).map k.hom = eqToHom e := by
  have := isEquivalence_hoCatMap_pathUple_ev kT hT.1 0
  obtain ⟨u, hu⟩ := hoCat.exists_homMk_eq hT.1 (x := a.as) (y := b.as) i.hom
  have : IsIso (hoCat.homMk u) := hu ▸ i.isIso_hom
  obtain ⟨w, hw⟩ := exists_π₀_mk_idHom_eq hT u
  obtain ⟨γ, δ, h₀, g₀, h₁, g₁, k, hk₀, hk₁⟩ :=
    FurtherTheory.FusionLoops.HigherFusion.exists_pathUple_arrow kT u _ hw
  have e₀ := hoCat.map_map_homMk_of_eq _ h₀ g₀ k
  rw [hk₀, hu] at e₀
  have : IsIso ((hoCat.map (pathUple.ev T 0)).map (hoCat.homMk k)) := by
    rw [e₀]
    exact (eqToIso (congrArg hoCat.mk h₀) ≪≫ i ≪≫ eqToIso (congrArg hoCat.mk g₀.symm)).isIso_hom
  have := isIso_of_reflects_iso (hoCat.homMk k) (hoCat.map (pathUple.ev T 0))
  refine ⟨_, _, asIso (hoCat.homMk k), congrArg hoCat.mk h₀, congrArg hoCat.mk g₀,
    congrArg hoCat.mk (h₁.trans g₁.symm), Iso.ext e₀, ?_⟩
  refine (hoCat.map_map_homMk_of_eq _ h₁ g₁ k).trans ?_
  rw [hk₁, hoCat.homMk_idHom, Category.id_comp, eqToHom_trans]
  rfl

end HigherCat
