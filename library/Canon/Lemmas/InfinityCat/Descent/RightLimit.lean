import Canon.InfinityCat.PreservedRealization
import Canon.Lemmas.InfinityCat.Limits.ConeSpace

/-!
# Preserved limits as final cones

A limit cone that a functor carries to a limit cone is a final cone whose image is final, and
final cones stay final under a reindexing of their diagram by an isomorphism.

## Main results

* `InfinityCat.coneCylinder_eq_comp`: the cylinder of the image of a cone.
* `InfinityCat.IsFinalCone.precomp_iso`: reindexing.
* `InfinityCat.exists_isFinalCone_of_hasPreservedTotalization`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {K L L' X Y : SSet.{u}}

/-- The legs of a cone determine its cylinder, functorially. -/
theorem coneCylinder_eq_comp {G : X ⟶ Y} {p : K ⟶ X} {c : (coneSpace p) _⦋0⦌}
    {c' : (coneSpace (p ≫ G)) _⦋0⦌}
    (h : coneLegs c' = ((ihom K).map ((ihom (Δ[1] : SSet.{u})).map G)).app _ (coneLegs c)) :
    coneCylinder c' = coneCylinder c ≫ G := by
  have e : SSet.yonedaEquiv.symm c' ≫ pullback.fst _ _ =
      (SSet.yonedaEquiv.symm c ≫ pullback.fst _ _) ≫
        (ihom K).map ((ihom (Δ[1] : SSet.{u})).map G) := by
    refine SSet.yonedaEquiv.injective ?_
    refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans (h.trans (congrArg _ ?_))
    exact ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))).symm
  rw [coneCylinder, coneCylinder, coneSpaceCylinder, coneSpaceCylinder]
  refine (congrArg (fun t => _ ≫ _ ≫ uncurry (uncurry t)) e).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ uncurry t) (uncurry_natural_right _ _)).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ t) (uncurry_natural_right _ _)).trans ?_
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- A final cone stays final when its diagram is reindexed by an isomorphism. -/
theorem IsFinalCone.precomp_iso {h : L ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (hh : IsFinalCone h x)
    (i : L' ≅ L) : IsFinalCone (i.hom ▷ Δ[1] ≫ h) x := by
  intro n G e h₀ h₁ hG he
  obtain ⟨F, w, hF, hw, hF₀, hF₁⟩ := hh n ((i.inv ▷ (∂Δ[n + 1] : SSet.{u})) ▷ Δ[1] ≫ G) e
    (by rw [ι₀_comp_assoc, h₀, whiskerRight_snd_assoc])
    (by rw [ι₁_comp_assoc, h₁, whiskerRight_fst_assoc, ι₁_comp_assoc, Iso.inv_hom_id_assoc])
    (by
      rw [← comp_whiskerRight_assoc, lift_whiskerRight, Category.id_comp,
        show lift i.inv (const (boundaryVertex n (Fin.last (n + 1)))) =
          i.inv ≫ lift (𝟙 L') (const (boundaryVertex n (Fin.last (n + 1)))) by
            rw [comp_lift, Category.comp_id, comp_const],
        comp_whiskerRight_assoc, hG, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
        Category.id_comp])
    he
  refine ⟨(i.hom ▷ Δ[n + 1]) ▷ Δ[1] ≫ F, w, ?_, hw, ?_, ?_⟩
  · rw [← comp_whiskerRight_assoc, whisker_exchange, comp_whiskerRight_assoc, hF,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      id_whiskerRight, Category.id_comp]
  · rw [ι₀_comp_assoc, hF₀, whiskerRight_snd_assoc]
  · rw [ι₁_comp_assoc, hF₁, whiskerRight_fst_assoc, ι₁_comp_assoc]

/-- **A preserved limit is a final cone with final image**, over any reindexing of the diagram. -/
theorem exists_isFinalCone_of_hasPreservedTotalization [Quasicategory X] [Quasicategory Y]
    {F : X ⟶ Y} (ρ : nerve (DeltaN.{u} 1) ≅ L) (V : L ⟶ X)
    (hV : HasPreservedTotalization F (ρ.hom ≫ V)) :
    ∃ (h : L ⊗ Δ[1] ⟶ X) (e : X _⦋0⦌), ι₀ ≫ h = SSet.const e ∧ ι₁ ≫ h = V ∧
      IsFinalCone h e ∧ IsFinalCone (h ≫ F) (F.app _ e) := by
  obtain ⟨c, hc, c', hc'a, hc'l, hc'⟩ := hV
  refine ⟨ρ.inv ▷ Δ[1] ≫ coneCylinder c, coneApex c, ?_, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, ι₀_coneCylinder, comp_const]
  · rw [ι₁_comp_assoc, ι₁_coneCylinder, Iso.inv_hom_id_assoc]
  · exact ((isLimitCone_iff_isFinalCone c).1 hc).precomp_iso ρ.symm
  · have h := ((isLimitCone_iff_isFinalCone c').1 hc').precomp_iso ρ.symm
    rw [hc'a, coneCylinder_eq_comp hc'l] at h
    rw [Category.assoc]
    exact h

end InfinityCat
