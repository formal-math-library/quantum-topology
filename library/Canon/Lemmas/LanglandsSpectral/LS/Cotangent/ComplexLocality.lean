import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.AssociatedLocality
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ComponentsFunctor
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FormalComplexes
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SquareComponents

/-!
# Left fibrations that are local over complexes

A left fibration over the category of complexes of modules is local over complexes when it
inverts quasi-isomorphisms, is local along exact squares and is weakly contractible over zero.
Quasi-isomorphisms then preserve weak contractibility of fibres and the components over a
splitting are pairs.

## Main definitions

* `LanglandsSpectral.chainsDiagram`: the map of nerves of a small diagram of complexes.
* `LanglandsSpectral.IsLocalOverComplexes`: the conditions.

## Main results

* `LanglandsSpectral.IsLocalOverComplexes.isWeakEquivalence_overFibreMap_iff`.
* `LanglandsSpectral.IsLocalOverComplexes.bijective_map_splitSquare`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.mapOver DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- The map of nerves of a small diagram of complexes. -/
abbrev chainsDiagram {J : Type} [SmallCategory J] (S : J ⥤ ChainComplex (ModuleCat.{u} K) ℤ) :
    nerve (AsSmall.{u + 1} J) ⟶ (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1}) :=
  nerveMap (AsSmall.down ⋙ S ⋙ AsSmall.up) ≫ nerveOfAsSmall _

/-- A left fibration over complexes that inverts quasi-isomorphisms, is local along exact squares
and is weakly contractible over zero. -/
structure IsLocalOverComplexes
    (F : Over (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1})) : Prop where
  /-- It is a left fibration. -/
  leftFibration : leftFibrations F.hom
  /-- It inverts quasi-isomorphisms. -/
  inverts : ∀ {E E' : ChainComplex (ModuleCat.{u} K) ℤ} (f : E ⟶ E'), QuasiIso f →
    IsLocalAlong (Over.homMk (SSet.const (stdSimplex.obj₀Equiv.symm 1)) rfl :
      Over.mk (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) ⟶
        Over.mk (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)) F
  /-- It is local along exact squares. -/
  square : ∀ {S : WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} K) ℤ},
    IsExactComplexSquare S →
    IsLocalAlong (Over.homMk cospanShape rfl :
      Over.mk (cospanShape ≫ chainsDiagram S) ⟶ Over.mk (chainsDiagram S)) F
  /-- It is weakly contractible over zero. -/
  zero : ∀ {Z : ChainComplex (ModuleCat.{u} K) ℤ}, IsZero Z →
    HigherCat.IsWeakEquivalence (toUnit (objectFibre F Z))

variable {F G : Over (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1})}

/-- At the ends of a quasi-isomorphism the value at the end is a weak equivalence. -/
theorem IsLocalOverComplexes.isWeakEquivalence_evalTo_target (hF : IsLocalOverComplexes F)
    {E E' : ChainComplex (ModuleCat.{u} K) ℤ} (f : E ⟶ E') (hf : QuasiIso f) :
    HigherCat.IsWeakEquivalence (evalTo F.hom
      (p := SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
      (yonedaEquiv_symm_edge_app (nerve.edgeMk f)).2) := by
  have := fun {A : SSet.{u + 1}}
    (g : A ⟶ (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1})) =>
      hF.leftFibration.kanComplex_mapOver g
  have h := hF.inverts f hf
  rw [isLocalAlong_iff_isEquivalence_precomp, SSet.isEquivalence_iff_isWeakEquivalence] at h
  have hpre : ∀ (q : Δ[0] ⟶ _)
      (hq : SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫
        SSet.yonedaEquiv.symm (nerve.edgeMk f).edge = q),
      HigherCat.IsWeakEquivalence (mapOver.precomp _ hq F.hom) := fun q hq => by
    subst hq
    exact h
  exact (hpre _ (const_comp_eq (yonedaEquiv_symm_edge_app (nerve.edgeMk f)).2)).comp
    (HigherCat.isWeakEquivalence_of_isIso _)

/-- **Weak equivalences of fibres are invariant under quasi-isomorphisms.** -/
theorem IsLocalOverComplexes.isWeakEquivalence_overFibreMap_iff (hF : IsLocalOverComplexes F)
    (hG : IsLocalOverComplexes G) (φ : F ⟶ G) {E E' : ChainComplex (ModuleCat.{u} K) ℤ}
    (f : E ⟶ E') (hf : QuasiIso f) :
    HigherCat.IsWeakEquivalence (overFibreMap φ (objectVertex E)) ↔
      HigherCat.IsWeakEquivalence (overFibreMap φ (objectVertex E')) := by
  let p := SSet.yonedaEquiv.symm (nerve.edgeMk f).edge
  have h₀ := (yonedaEquiv_symm_edge_app (nerve.edgeMk f)).1
  have h₁ := (yonedaEquiv_symm_edge_app (nerve.edgeMk f)).2
  have e : ∀ {i : Fin 2} {c : ChainComplex (ModuleCat.{u} K) ℤ}
      (hc : p.app _ (stdSimplex.obj₀Equiv.symm i) = objectVertex c),
      HigherCat.IsWeakEquivalence (evalTo F.hom hc) →
      HigherCat.IsWeakEquivalence (evalTo G.hom hc) →
      (HigherCat.IsWeakEquivalence (postcomp p φ.left (Over.w φ)) ↔
        HigherCat.IsWeakEquivalence (overFibreMap φ (objectVertex c))) := by
    intro i c hc hFc hGc
    have hn := postcomp_evalTo F.hom (p := p) φ.left (Over.w φ) hc
    exact ⟨fun h => hFc.of_comp_left ((congrArg HigherCat.IsWeakEquivalence hn).mp (h.comp hGc)),
      fun h => hGc.of_comp_right
        ((congrArg HigherCat.IsWeakEquivalence hn).mpr (hFc.comp h))⟩
  exact (e h₀ (isWeakEquivalence_evalTo hF.leftFibration h₀ (InfinityCat.leftAnodyne_vertexZero 1))
    (isWeakEquivalence_evalTo hG.leftFibration h₀
      (InfinityCat.leftAnodyne_vertexZero 1))).symm.trans
      (e h₁ (hF.isWeakEquivalence_evalTo_target f hf) (hG.isWeakEquivalence_evalTo_target f hf))

/-- The fibres at the ends of a quasi-isomorphism are weakly contractible together. -/
theorem IsLocalOverComplexes.isWeakEquivalence_toUnit_iff (hF : IsLocalOverComplexes F)
    {E E' : ChainComplex (ModuleCat.{u} K) ℤ} (f : E ⟶ E') (hf : QuasiIso f) :
    HigherCat.IsWeakEquivalence (toUnit (objectFibre F E)) ↔
      HigherCat.IsWeakEquivalence (toUnit (objectFibre F E')) :=
  (HigherCat.isWeakEquivalence_toUnit_iff (isWeakEquivalence_evalTo hF.leftFibration
    (yonedaEquiv_symm_edge_app (nerve.edgeMk f)).1
    (InfinityCat.leftAnodyne_vertexZero 1))).symm.trans
      (HigherCat.isWeakEquivalence_toUnit_iff (hF.isWeakEquivalence_evalTo_target f hf))

/-- The inclusion of a cospan in the squares over it is injective. -/
theorem mono_cospanShape : Mono cospanShape.{u} :=
  have : (AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up :
      AsSmall.{u + 1} WalkingCospan ⥤ AsSmall.{u + 1} (WithInitial WalkingCospan)).Faithful :=
    ⟨fun _ => ULift.ext _ _ (Subsingleton.elim _ _)⟩
  mono_nerveMap_of_injective _ fun a b hab => by
    exact ULift.ext a b (by injection (congrArg ULift.down hab) with h')

/-- A complex of zero modules is zero. -/
theorem isZero_zeroDiffComplex {V : ℤ → ModuleCat.{u} K} (h : ∀ n, Subsingleton (V n)) :
    IsZero (zeroDiffComplex V) :=
  (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => (h n).elim _ _))

/-- The vertices of a diagram of complexes are its objects. -/
theorem chainsDiagram_app_mk₀ {J : Type} [SmallCategory J]
    (S : J ⥤ ChainComplex (ModuleCat.{u} K) ℤ) (j : J) :
    (chainsDiagram S).app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj j)) =
      objectVertex (S.obj j) :=
  ComposableArrows.ext₀ rfl

/-- The edges of a diagram of complexes are its maps. -/
theorem chainsDiagram_app_edgeMk {J : Type} [SmallCategory J]
    (S : J ⥤ ChainComplex (ModuleCat.{u} K) ℤ) {i j : J} (f : i ⟶ j) :
    (chainsDiagram S).app (op ⦋1⦌)
      (nerve.edgeMk ((AsSmall.up : J ⥤ AsSmall.{u + 1} J).map f)).edge =
      (nerve.edgeMk (S.map f)).edge :=
  ComposableArrows.ext₁ rfl rfl (by simp [nerveOfAsSmall]; rfl)

/-- **The components over a splitting are the pairs of components.** -/
theorem IsLocalOverComplexes.bijective_map_splitSquare (hF : IsLocalOverComplexes F)
    {U A B : ℤ → ModuleCat.{u} K} (l : ∀ n, U n ⟶ A n) (r : ∀ n, U n ⟶ B n)
    (h : ∀ n, Function.Bijective fun z => ((l n).hom z, (r n).hom z)) :
    Function.Bijective fun c : (componentsFunctor hF.leftFibration).obj (zeroDiffComplex U) =>
      ((componentsFunctor hF.leftFibration).map (formalMap l) c,
        (componentsFunctor hF.leftFibration).map (formalMap r) c) := by
  have hD := hF.leftFibration
  let S := splitSquare l r
  have sq := fun xl xr => exists_squarePoint_of_edges hD
    (hF.square (isExactComplexSquare_splitSquare l r h))
    (chainsDiagram_app_mk₀ S _) (chainsDiagram_app_mk₀ S _) (chainsDiagram_app_mk₀ S _)
    (chainsDiagram_app_mk₀ S _) _ (chainsDiagram_app_edgeMk S _) _
    (chainsDiagram_app_edgeMk S _)
    (hF.zero (isZero_zeroDiffComplex fun _ => inferInstanceAs (Subsingleton PUnit.{u + 1}))) xl xr
  refine ⟨fun z z' hz => ?_, fun ⟨x, y⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := π₀.mk_surjective z
    obtain ⟨x', rfl⟩ := π₀.mk_surjective z'
    obtain ⟨xl, hxl⟩ := Transports.exists_right hD
      (arrowClass (S.map (WithInitial.homTo WalkingCospan.left))) x
    obtain ⟨xr, hxr⟩ := Transports.exists_right hD
      (arrowClass (S.map (WithInitial.homTo WalkingCospan.right))) x
    have hl : Transports (arrowClass (S.map (WithInitial.homTo WalkingCospan.left))) x' xl :=
      exists_transports_of_map_eq hD _
        ((congrArg Prod.fst hz).symm.trans (componentsFunctor_map_mk hD _ hxl))
    have hr : Transports (arrowClass (S.map (WithInitial.homTo WalkingCospan.right))) x' xr :=
      exists_transports_of_map_eq hD _
        ((congrArg Prod.snd hz).symm.trans (componentsFunctor_map_mk hD _ hxr))
    obtain ⟨w, -, huniq⟩ := sq xl xr
    exact (huniq x hxl hxr).trans (huniq x' hl hr).symm
  · obtain ⟨xl, rfl⟩ := π₀.mk_surjective x
    obtain ⟨xr, rfl⟩ := π₀.mk_surjective y
    obtain ⟨w, ⟨hl, hr⟩, -⟩ := sq xl xr
    exact ⟨π₀.mk w, Prod.ext
      (componentsFunctor_map_mk hD (S.map (WithInitial.homTo WalkingCospan.left)) hl)
      (componentsFunctor_map_mk hD (S.map (WithInitial.homTo WalkingCospan.right)) hr)⟩

end LanglandsSpectral

end
