import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.SSet.CoconeSpaceNerve

/-!
# Functors from a preorder to a pointed infinity-category

In the nerve of a preorder every element is its own coproduct with itself.  A functor that
preserves colimits sends it to an object `x` that is its own coproduct with itself along
identities, so two parallel morphisms out of `x` agree in the homotopy category.  In the presence
of a zero object `x` is then a zero object: there are no other functors to a stable
infinity-category that preserve colimits.

## Main results

* `InfinityCat.isHomInitial_app_of_preservesSmallColimits_preorder`: the values of such a functor
  are initial.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {P : Type u} [Preorder P] {E : SSet.{u}}

private theorem homMk_eq_eqToHom {a x : E _⦋0⦌} (e : Edge a x) (ha : a = x)
    (he : e.edge = (Edge.id x).edge) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      eqToHom (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj E)) ha) := by
  subst ha
  rw [SSet.Edge.ext he, eqToHom_refl]
  exact Truncated.HomotopyCategory.homMk_id _

variable [Quasicategory E]

/-- A functor from a preorder that preserves colimits identifies all parallel morphisms out of
its values. -/
theorem hom_eq_of_preservesSmallColimits_preorder {F : nerve P ⟶ E}
    (hF : SSet.PreservesSmallColimits.{w} F) (v : (nerve P) _⦋0⦌)
    {y : ((truncation 2).obj E).HomotopyCategory}
    (g g' : Truncated.HomotopyCategory.mk (V := (truncation 2).obj E) (F.app _ v) ⟶ y) :
    g = g' := by
  classical
  let K := DiscreteDiagram.sset.{u} (ULift.{u} Bool)
  let h : K ⊗ Δ[1] ⟶ nerve P := SSet.const v
  obtain ⟨c, hc, hca⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h v rfl (comp_const _ _)
  have hlub : SSet.IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_isLUB, hca]
    have e : ∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k = v := fun k => by
      rw [comp_const, SSet.const_app_vertex]
    simp only [e]
    exact ⟨fun b ⟨k, hk⟩ => hk ▸ le_rfl, fun b hb => hb ⟨(⟨true⟩ : ULift.{u} Bool), rfl⟩⟩
  have hcol := (mapsToColimit_iff_isColimitCocone F c).1
    (hF K (fun _ => (inferInstance : Small.{w} (ULift.{u} Bool))) _ c hlub)
  rw [hc, hca] at hcol
  obtain ⟨L⟩ := DiscreteDiagram.nonempty_isColimit_cofan hcol
  have hsrc : ∀ s : K _⦋0⦌, (ι₀ ≫ h ≫ F).app _ s = F.app _ v := fun s => by
    simp only [h, comp_const, const_comp, SSet.const_app_vertex]
  have hleg : ∀ s : K _⦋0⦌,
      Truncated.HomotopyCategory.homMk (DiscreteDiagram.leg hcol s).toTruncated =
        eqToHom (congrArg Truncated.HomotopyCategory.mk (hsrc s)) := fun s => by
    refine homMk_eq_eqToHom _ (hsrc s) ?_
    change SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ h ≫ F) = E.σ 0 (F.app _ v)
    simp only [h, comp_const, const_comp]
    rw [← SSet.yonedaEquiv.apply_symm_apply (E.σ 0 (F.app _ v)),
      ← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const]
  let t : Cofan fun s : K _⦋0⦌ =>
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj E) ((ι₀ ≫ h ≫ F).app _ s) :=
    Cofan.mk y fun s => eqToHom (congrArg Truncated.HomotopyCategory.mk (hsrc s)) ≫
      if s = ⟨true⟩ then g else g'
  have key : ∀ s : K _⦋0⦌, L.desc t = if s = ⟨true⟩ then g else g' := fun s =>
    (cancel_epi (eqToHom (congrArg Truncated.HomotopyCategory.mk (hsrc s)))).1
      ((congrArg (· ≫ L.desc t) (hleg s)).symm.trans (L.fac t ⟨s⟩))
  exact (if_pos rfl).symm.trans ((key ⟨true⟩).symm.trans
    ((key ⟨false⟩).trans (if_neg fun e => Bool.false_ne_true (congrArg ULift.down e))))

/-- A functor from a preorder to a quasicategory with a zero object that preserves colimits
takes initial values. -/
theorem isHomInitial_app_of_preservesSmallColimits_preorder {z : E _⦋0⦌}
    (hz : IsZeroVertex E z) {F : nerve P ⟶ E}
    (hF : SSet.PreservesSmallColimits.{w} F) (v : (nerve P) _⦋0⦌) :
    IsHomInitial E (F.app _ v) := by
  obtain ⟨d⟩ := ((isStronglyFinal_iff_isHomTerminal z).2 hz.2).nonempty_edge (F.app _ v)
  have hi := isStronglyInitial_of_isHomInitial hz.1
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one z (F.app _ v)
  obtain ⟨e⟩ := (boundary_one_extension_iff σ).1 (hi 0 σ h₀)
  rw [h₀, h₁] at e
  let d' := Truncated.HomotopyCategory.homMk d.toTruncated
  let e' := Truncated.HomotopyCategory.homMk e.toTruncated
  obtain ⟨σ₂, hσ₂, hσ₂'⟩ := exists_boundary_two e d (Edge.id z)
  obtain ⟨τ⟩ := hσ₂'.1 (hi 1 σ₂ hσ₂)
  have he : IsIso e' := ⟨d', (Truncated.HomotopyCategory.homMk_comp_homMk τ.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _),
    hom_eq_of_preservesSmallColimits_preorder hF v _ _⟩
  obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk e he
  exact (hi.of_invStruct I).isHomInitial

end InfinityCat
