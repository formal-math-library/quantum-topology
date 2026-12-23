import Canon.InfinityCat.ConeLeg
import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.ColimitTransformation
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Colimits as limits in the opposite

A colimit of a diagram `p : K ⟶ X` is a limit of `pᵒᵖ` in `Xᵒᵖ` whose projections are the
opposites of the structure maps (Lurie, *Higher topos theory*, Remark 1.2.13.7).  Limits pass
along maps that preserve them, in particular along equivalences, so a diagram has a colimit as
soon as its opposite, read in an equivalent quasicategory, has a limit.

## Main results

* `InfinityCat.exists_diagramLimit_op`: a colimit is a limit in the opposite.
* `InfinityCat.exists_diagramLimit_comp`: the image of a limit under a map that keeps it.
* `InfinityCat.nonempty_diagramColimit_of_diagramLimit_op`: colimits from limits in an
  equivalent opposite.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CategoryTheory.MonoidalClosed

namespace InfinityCat

variable {K X Y : SSet.{u}} {p : K ⟶ X}

/-- The leg of a cone is the value of its cylinder at the vertex times the interval. -/
theorem coneLeg_edge_eq_coneCylinder (c : ConeOver p) (k : K _⦋0⦌) :
    (coneLeg c k).edge =
      (coneCylinder c).app (op ⦋1⦌) (K.σ 0 k, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
  rw [coneLeg_edge]
  refine congrArg ((uncurry (uncurry (SSet.yonedaEquiv.symm c ≫ pullback.fst _ _))).app _)
    (Prod.ext rfl (Prod.ext rfl ?_))
  exact (CatTransfer.const_app_one (A := K) (stdSimplex.obj₀Equiv.symm 0) (K.σ 0 k)).symm

/-- The leg of a cocone is the value of its cylinder at the vertex times the interval. -/
theorem coconeLeg_edge_eq_coconeCylinder (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    (coconeLeg c k).edge =
      (coconeCylinder c).app (op ⦋1⦌) (K.σ 0 k, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :=
  (coconeLeg_edge_eq_component c k).trans (congrArg ((coconeCylinder c).app _)
    (Prod.ext (CatTransfer.const_app_one (A := (Δ[1] : SSet.{u})) k _) rfl))

/-- The apex of the cocone matching a cone is the opposite of the apex. -/
theorem coconeApex_coneOpIso (c : ConeOver p) :
    coconeApex ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)) =
      (opObjEquiv.symm (coneApex c) : X.op _⦋0⦌) :=
  congrArg (fun t => t.app (op ⦋0⦌) (opObjEquiv.symm c)) (coneOpIso_hom_snd K p)

/-- A colimit cylinder reversed twice is a colimit cylinder exactly when it was one. -/
theorem isColimitCocone_opCylinder_opCylinder_iff [Quasicategory X] (h : K ⊗ Δ[1] ⟶ X)
    (x : X _⦋0⦌) (hx : ι₁ ≫ h = const x) :
    IsColimitCocone (opCylinder K.op ≫ opFunctor.map (opCylinder K ≫ opFunctor.map h))
        (opObjEquiv.symm (opObjEquiv.symm x) : X.op.op _⦋0⦌) ↔ IsColimitCocone h x := by
  let φ := opFunctorCompOpFunctorIso.hom.app X
  have e : (opCylinder K.op ≫ opFunctor.map (opCylinder K ≫ opFunctor.map h)) ≫ φ =
      (opFunctorCompOpFunctorIso.app K).hom ▷ Δ[1] ≫ h := by
    ext d ⟨s, t⟩
    refine congrArg (h.app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
    exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))
  have hφ : trivialFibrations φ := MorphismProperty.rlp_of_isIso _ _
  have h₁ : ι₁ ≫ opCylinder K.op ≫ opFunctor.map (opCylinder K ≫ opFunctor.map h) =
      const (opObjEquiv.symm (opObjEquiv.symm x) : X.op.op _⦋0⦌) := by
    rw [reassoc_of% ι₁_opCylinder, ← Functor.map_comp, reassoc_of% ι₀_opCylinder,
      ← Functor.map_comp, hx, opFunctor_map_const, opFunctor_map_const]
  rw [← isColimitCocone_comp_iff_of_trivialFibration hφ h₁, e,
    show φ.app _ (opObjEquiv.symm (opObjEquiv.symm x)) = x from rfl]
  exact isColimitCocone_whiskerRight_iff (opFunctorCompOpFunctorIso.app K) h x hx

/-- **A colimit is a limit in the opposite**, the projections being the opposites of the
structure maps. -/
theorem exists_diagramLimit_op [Quasicategory X] (c : DiagramColimit p) :
    ∃ d : DiagramLimit (opFunctor.map p), d.apex = opObjEquiv.symm c.apex ∧
      ∀ k : K _⦋0⦌, (d.leg (opObjEquiv.symm k)).edge = (opEdge (c.leg k)).edge := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory X.op.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨d, hd, hx⟩ := exists_coneCylinder_eq (p := opFunctor.map p)
    (opCylinder K ≫ opFunctor.map (coconeCylinder c.1)) (opObjEquiv.symm c.apex)
    (by rw [reassoc_of% ι₀_opCylinder, ← Functor.map_comp, ι₁_coconeCylinder,
      opFunctor_map_const]; rfl)
    (by rw [reassoc_of% ι₁_opCylinder, ← Functor.map_comp, ι₀_coconeCylinder])
  refine ⟨⟨d, (isLimitCone_iff_isColimitCocone_coneOpIso K.op _ d).2
    (IsColimitCocone.sset ?_)⟩, hx, fun k => ?_⟩
  · rw [coconeApex_coneOpIso, coconeCylinder_coneOpIso, hd, hx]
    exact (isColimitCocone_opCylinder_opCylinder_iff _ _ (ι₁_coconeCylinder c.1)).2
      (isColimitCocone_of_sset c.2)
  · change (coneLeg d (opObjEquiv.symm k)).edge = opObjEquiv.symm (coconeLeg c.1 k).edge
    rw [coneLeg_edge_eq_coneCylinder, coconeLeg_edge_eq_coconeCylinder, hd]
    refine congrArg (fun z => opObjEquiv.symm ((coconeCylinder c.1).app _ z)) (Prod.ext ?_ ?_)
    · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => K.map φ.op k) (Subsingleton.elim _ _)
    · exact asOrderHom_injective fun i => Fin.rev_rev i

/-- A map that carries a limit cone to a limit gives a limit of the image diagram, with the
images of the apex and of the projections. -/
theorem exists_diagramLimit_comp (F : X ⟶ Y) (d : DiagramLimit p) (h : MapsToLimit F d.1) :
    ∃ d' : DiagramLimit (p ≫ F), d'.apex = F.app _ d.apex ∧
      ∀ k : K _⦋0⦌, (d'.leg k).edge = F.app _ (d.leg k).edge := by
  refine ⟨⟨(coneSpaceMap F p).app _ d.1,
    (mapsToLimit_iff_isLimitCone_coneSpaceMap F d.1).1 h⟩, coneApex_coneSpaceMap F p d.1,
    fun k => ?_⟩
  change (coneLeg ((coneSpaceMap F p).app _ d.1) k).edge = F.app _ (coneLeg d.1 k).edge
  rw [coneLeg_edge_eq_coneCylinder, coneLeg_edge_eq_coneCylinder, coneCylinder_coneSpaceMap]
  rfl

/-- An equivalence carries limits to limits. -/
theorem IsEquivalence.mapsToLimit {F : X ⟶ Y} (hF : IsEquivalence F) (d : DiagramLimit p) :
    MapsToLimit F d.1 := by
  let C : SSet.QCat.{u} := ⟨X, hF.1⟩
  let D : SSet.QCat.{u} := ⟨Y, hF.2.1⟩
  let Φ : C ⟶ D := ObjectProperty.homMk F
  obtain ⟨Ψ, -, hadj, -, -⟩ := exists_adjoints_of_isEquivalence (Φ := Φ) hF
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory Ψ Φ).2 hadj
  exact adj.isLimitOfDiagram_map d.2

/-- A limit cone, reversed and read on the original shape, is a colimit cylinder. -/
theorem exists_isColimitCocone_of_diagramLimit [Quasicategory Y] {q : K.op ⟶ Y}
    (d : DiagramLimit q) :
    ∃ h : K ⊗ Δ[1] ⟶ Y.op, ι₀ ≫ h = opFunctorCompOpFunctorIso.inv.app K ≫ opFunctor.map q ∧
      IsColimitCocone h (opObjEquiv.symm d.apex) := by
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  refine ⟨opFunctorCompOpFunctorIso.inv.app K ▷ Δ[1] ≫ opCylinder K.op ≫
    opFunctor.map (coneCylinder d.1), ?_, ?_⟩
  · rw [ι₀_comp_assoc, reassoc_of% ι₀_opCylinder, ← Functor.map_comp, ι₁_coneCylinder]
  · have h := isColimitCocone_of_sset
      ((isLimitCone_iff_isColimitCocone_coneOpIso K.op q d.1).1 d.2)
    rw [coconeApex_coneOpIso, coconeCylinder_coneOpIso] at h
    refine (isColimitCocone_whiskerRight_iff (opFunctorCompOpFunctorIso.app K).symm
      (opCylinder K.op ≫ opFunctor.map (coneCylinder d.1)) _ ?_).2 h
    rw [reassoc_of% ι₁_opCylinder, ← Functor.map_comp, ι₀_coneCylinder, opFunctor_map_const]
    rfl

/-- **Colimits from limits in an equivalent opposite.**  When `Φ` identifies `Xᵒᵖ` with `Y`, a
diagram in `X` has a colimit if its opposite, read in `Y`, has a limit. -/
theorem nonempty_diagramColimit_of_diagramLimit_op [Quasicategory X] {Φ : X.op ⟶ Y}
    (hΦ : IsEquivalence Φ) (d : DiagramLimit (opFunctor.map p ≫ Φ)) :
    Nonempty (DiagramColimit p) := by
  have : Quasicategory Y := hΦ.2.1
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  let E : X ⟶ Y.op := opFunctorCompOpFunctorIso.inv.app X ≫ opFunctor.map Φ
  have hE : IsEquivalence E := by
    have := hΦ.op.iso_comp_iso (opFunctorCompOpFunctorIso.app X).symm (Iso.refl _)
    simpa [E] using this
  obtain ⟨h, hp, hh⟩ := exists_isColimitCocone_of_diagramLimit d
  rw [Functor.map_comp, ← Category.assoc,
    show opFunctorCompOpFunctorIso.inv.app K ≫ opFunctor.map (opFunctor.map p) =
      p ≫ opFunctorCompOpFunctorIso.inv.app X from
        (opFunctorCompOpFunctorIso.inv.naturality p).symm, Category.assoc] at hp
  obtain ⟨-, hY, G, h₁, h₂⟩ := id hE
  have hG : IsEquivalence G := ⟨hY, hE.1, E, h₂.symm, h₁.symm⟩
  obtain ⟨hx, -⟩ := id hh
  have hhG := (hG.isColimitCocone_comp_iff hx).2 hh
  obtain ⟨W, hW₀, hW₁, hW⟩ := h₁.comp_left p
  rw [Category.comp_id] at hW₀
  obtain ⟨H, hH₀, -, -, hH⟩ := IsColimitCocone.exists_of_isInvertibleTransformation hW hhG
    (by rw [← Category.assoc, hp, hW₁, Category.assoc])
  obtain ⟨hx', -⟩ := id hH
  obtain ⟨c, hc, hca⟩ := exists_coconeCylinder_eq (p := p) _ _
    (by rw [ι₀_comp_assoc, hH₀, hW₀]) hx'
  exact ⟨⟨c, IsColimitCocone.sset (by rwa [hc, hca])⟩⟩

end InfinityCat
