import Canon.ClassicalLanglands.BundleSectionsPullback
import Canon.Lemmas.LanglandsSpectral.LS.ConstantScalarsSections
import Canon.Lemmas.LanglandsSpectral.LS.NilpotentSectionAtPoint
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.ChartHypercohomology
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.PairingNatural

/-!
# Horizontal sections under changes of field

The inverse image of a horizontal section along a morphism of local systems is horizontal, since
the morphism commutes with the transports.  A horizontal coadjoint section over a field is
nilpotent as soon as its inverse image over an extension is.

## Main results

* `LanglandsSpectral.pullbackSection_mem_horizontalSections`;
* `LanglandsSpectral.isNilpotentSection_of_pullback`.
-/

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace AlgebraicGeometry.Scheme.diagonalNeighbourhood
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

section Square

variable {Bs : Scheme.{u}} {G : Over Bs} [GrpObj G] {Y Y' N N' : Over Bs} {P : SchemeTorsor G Y}
  {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y}

/-- The inverse of an identification followed by a projection, as a map over the base. -/
theorem ofIso_compOver_ofPullback_hom {p q : N ⟶ Y} (e : P.pullback p ≅ P.pullback q)
    (w : 𝟙 N ≫ p = p) :
    ((MapOver.ofIso e.symm).compOver (MapOver.ofPullback P p) w).hom =
      e.inv.hom ≫ P.pullbackFst p :=
  rfl

/-- Maps that commute with two identifications commute with their inverses followed by the
projections. -/
theorem inv_pullbackFst_comp_of_commutes (m : MapOver f Q P) {p₂' p₁' : N' ⟶ Y'}
    {p₂ p₁ : N ⟶ Y} {g : N' ⟶ N} {w₂ : g ≫ p₂ = p₂' ≫ f} {w₁ : g ≫ p₁ = p₁' ≫ f}
    {e' : Q.pullback p₂' ≅ Q.pullback p₁'} {e : P.pullback p₂ ≅ P.pullback p₁}
    (hc : m.Commutes g w₂ w₁ e' e) (n : MapOver g (Q.pullback p₁') (P.pullback p₁))
    (hn : Q.pullbackFst p₁' ≫ m.hom = n.hom ≫ P.pullbackFst p₁) :
    (e'.inv.hom ≫ Q.pullbackFst p₂') ≫ m.hom = n.hom ≫ e.inv.hom ≫ P.pullbackFst p₂ := by
  have h₁ : n.hom = (m.pulledBack p₁' p₁ g w₁).hom := by
    refine (P.isPullback_pullbackFst p₁).hom_ext ?_ ?_
    · exact hn.symm.trans (MapOver.pulledBack_fst m _ _ _ _).symm
    · exact n.isPullback.w.trans (MapOver.pulledBack_proj m _ _ _ _).symm
  have h₂ : e'.inv.hom ≫ (m.pulledBack p₂' p₂ g w₂).hom =
      (m.pulledBack p₁' p₁ g w₁).hom ≫ e.inv.hom := by
    have h := congrArg (fun z => e'.inv.hom ≫ z ≫ e.inv.hom) hc
    simp only [Category.assoc] at h
    rw [← comp_hom, e.hom_inv_id, id_hom, Category.comp_id] at h
    refine h.symm.trans ?_
    rw [← Category.assoc, ← comp_hom, e'.inv_hom_id, id_hom, Category.id_comp]
  rw [h₁, ← reassoc_of% h₂, MapOver.pulledBack_fst, Category.assoc]

end Square

section Transport

variable {S S' : Over (Spec (CommRingCat.of k))} {q : S' ⟶ S}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S')}
  {c : P.ConnectionAlongFst} {c' : P'.ConnectionAlongFst} (m : MapOver (X ◁ q) P' P)
  (hc : m.Commutes (firstOver X ◁ q) (whisker_exchange (firstSnd X) q)
    (whisker_exchange (firstFst X) q) c'.iso c.iso)

include hc in
omit [SmoothOfRelativeDimension 1 X.hom] in
/-- A map that commutes with connections commutes with their transports. -/
theorem transport_comp_of_commutes :
    c'.transport.hom ≫ m.hom = (neighbourhoodMap q m).hom ≫ c.transport.hom := by
  have key := inv_pullbackFst_comp_of_commutes m hc (neighbourhoodMap q m)
    (neighbourhoodMap_ofPullback m)
  rw [transport_hom, transport_hom, ofIso_compOver_ofPullback_hom, ofIso_compOver_ofPullback_hom]
  exact key

include hc in
omit [SmoothOfRelativeDimension 1 X.hom] in
/-- **The inverse image of a section killed by the derivative is killed by it.** -/
theorem derivativeApp_pullSection_eq_zero {A A' : CommRingCat.{u}} {sA : S.left ⟶ Spec A}
    {sA' : S'.left ⟶ Spec A'} (V : FDComod.{u, u} k H) {U : (X ⊗ S).left.Opens}
    (s : Γ(P.associatedBundle V, U)) (hs : c.derivativeApp sA V U s = 0) :
    c'.derivativeApp sA' V _ (pullSection m V s) = 0 := by
  refine (c'.derivativeApp_eq_zero_iff sA' _).2 ?_
  have hU : (firstFst X ▷ S').left ⁻¹ᵁ (X ◁ q).left ⁻¹ᵁ U ≤
      (firstSnd X ▷ S').left ⁻¹ᵁ (X ◁ q).left ⁻¹ᵁ U :=
    preimage_firstSnd_whisker ((X ◁ q).left ⁻¹ᵁ U)
  have hn : (firstFst X ▷ S').left ⁻¹ᵁ (X ◁ q).left ⁻¹ᵁ U ≤
      (firstOver X ◁ q).left ⁻¹ᵁ (firstFst X ▷ S).left ⁻¹ᵁ U :=
    preimage_firstFst_le le_rfl
  have hsnd : (firstFst X ▷ S').left ⁻¹ᵁ (X ◁ q).left ⁻¹ᵁ U ≤
      (firstOver X ◁ q).left ⁻¹ᵁ (firstSnd X ▷ S).left ⁻¹ᵁ U :=
    hn.trans ((firstOver X ◁ q).left.preimage_mono (preimage_firstSnd_whisker U))
  have hfst := (c.derivativeApp_eq_zero_iff sA s).1 hs
  have h₁ := bundleComparison_square m c'.transport c.transport (neighbourhoodMap q m)
    (transport_comp_of_commutes m hc) V U hU hsnd s
  have h₂ := bundleComparison_square m (MapOver.ofPullback P' (firstFst X ▷ S'))
    (MapOver.ofPullback P (firstFst X ▷ S)) (neighbourhoodMap q m) (neighbourhoodMap_ofPullback m)
    V U le_rfl hn s
  have h₃ : ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map (homOfLE hn).op
        (pullSection (neighbourhoodMap q m) V (c.transportSection V s)) =
      ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map (homOfLE hsnd).op
        (pullSection (neighbourhoodMap q m) V (pullSection c.transport V s)) := by
    rw [transportSection, pullSection_map, ← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl
  refine h₁.trans (h₃.symm.trans ((congrArg (fun z =>
    ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map (homOfLE hn).op
      (pullSection (neighbourhoodMap q m) V z)) hfst).trans (h₂.symm.trans ?_)))
  exact ConcreteCategory.congr_hom
    (((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map_id (op _)) _

end Transport

variable {A B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- **The inverse image of a horizontal section is horizontal.** -/
theorem pullbackSection_mem_horizontalSections (m : A ⟶ B) (V : FDComod.{u, u} k H)
    (s : A.horizontalSections V) :
    LocalSystemPoint.pullbackSection m V s.1 ∈ B.horizontalSections V := by
  refine (SetLike.ext_iff.1 (B.connection.ker_derivative (𝟙 _) ⊤ (V := V)) _).1 ?_
  exact derivativeApp_pullSection_eq_zero (c := A.connection) (c' := B.connection)
    m.toBunHom.torsor m.comm (sA := 𝟙 _) (sA' := 𝟙 _) V (U := ⊤)
    (ofConstantScalars
      (f := (CartesianMonoidalCategory.snd X
        ((algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))).left ≫ 𝟙 _)
      (M := A.toBunPoint.torsor.associatedBundle V) (U := ⊤) s.1)
    ((SetLike.ext_iff.1 (A.connection.ker_derivative (𝟙 _) ⊤ (V := V)) _).2 s.2)

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]

/-- **A horizontal coadjoint section is nilpotent as soon as an inverse image over a field is.** -/
theorem isNilpotentSection_of_pullback {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom]
    {A B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (hA : IsField A.toBunPoint.algebra) (hB : IsField B.toBunPoint.algebra) (m : A ⟶ B)
    (s : A.horizontalSections (HopfAlgebra.coadjointComodule k H))
    (s' : B.horizontalSections (HopfAlgebra.coadjointComodule k H))
    (hs : LocalSystemPoint.pullbackSection m _ s.1 = s'.1) (h : B.IsNilpotentSection s') :
    A.IsNilpotentSection s := by
  refine isNilpotentCoadjoint_of_pullback _ _ _ A.toBunPoint.torsor.schemeAct_proj
    A.toBunPoint.torsor.isTorsorAction.existsUnique_toTotal _ _
    (totalPullback (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).hom
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)).hom
      A.toBunPoint.torsor.proj.left B.toBunPoint.torsor.proj.left
      (X ◁ (algSpec (CommRingCat.of k)).map m.toBunHom.map.op).left (Over.w _)
      m.toBunHom.torsor.hom.left (congrArg CommaMorphism.left m.toBunHom.torsor.isPullback.w) ⊤)
    (fun r hr => ?_) ?_
  · let f := (X ◁ (algSpec (CommRingCat.of k)).map m.toBunHom.map.op).left
    have h0 : (f.app ⊤).hom r = 0 := by
      refine SquareRoot.app_injective _ B.toBunPoint.torsor.proj.left B.toBunPoint.torsor.schemeAct
        B.toBunPoint.torsor.schemeAct_proj
        B.toBunPoint.torsor.isTorsorAction.existsUnique_toTotal _ ?_
      exact ((totalPullback_app _ _ A.toBunPoint.torsor.proj.left B.toBunPoint.torsor.proj.left f
        (Over.w _) m.toBunHom.torsor.hom.left
        (congrArg CommaMorphism.left m.toBunHom.torsor.isPullback.w) ⊤ r).symm.trans hr).trans
          (map_zero _).symm
    by_contra hr0
    obtain ⟨r', hr'⟩ := (isField_functions_curve X hA).mul_inv_cancel hr0
    have h1 := congrArg (f.app ⊤).hom hr'
    rw [map_one, map_mul, h0, zero_mul] at h1
    have : Nontrivial Γ((X ⊗ (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)).left,
        f ⁻¹ᵁ ⊤) := (isField_functions_curve X hB).nontrivial
    exact zero_ne_one' _ h1
  · have h' := (congrArg (fun t => HopfAlgebra.IsNilpotentCoadjoint
      (show ClassicalLanglands.equivariantSections _
      B.toBunPoint.torsor.proj.left B.toBunPoint.torsor.schemeAct
      B.toBunPoint.torsor.schemeAct_proj (HopfAlgebra.coadjointComodule k H) _ from t).1) hs).mpr h
    exact h'

end LanglandsSpectral

end
