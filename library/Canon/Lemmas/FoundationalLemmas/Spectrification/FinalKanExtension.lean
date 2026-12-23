import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.LocalizationBelowAdjunction
import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.Filtered.CommaQuasicategory
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Diagrams that are final over their restrictions are right Kan extensions

If a vertex `z` is final over a map `p` of quasi-categories, then the pair of `z` and the identity
of `p z` is terminal in the comma of `p` over `p z`: the arrows of a boundary there extend backwards
from the constant family at `p z`, as the one at the last vertex is an identity, and the sources of
the extension are then lifted along `p`. For restriction of diagrams along `F` this says that a
diagram final over restriction is, with the identity as counit, the right Kan extension of its
restriction.

## Main results

* `FoundationalLemmas.Spectrification.exists_terminal_comma_of_isFinalOver`: the terminal vertex.
* `FoundationalLemmas.Spectrification.isRightKanExtension_of_isFinalOver`: the right Kan extension.
-/

universe u

open CategoryTheory hiding yonedaEquiv yonedaEquiv_comp
open SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat FoundationalLemmas.SpectrificationBelow
open MonoidalClosed (curry uncurry pre)

noncomputable section

namespace FoundationalLemmas.Spectrification

open SSet

/-- **A vertex final over `p`, with the identity of its image, is terminal in the comma over that
image.** -/
theorem exists_terminal_comma_of_isFinalOver {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (p : X ⟶ Y) (z : X _⦋0⦌) (hz : IsFinalOver p z) :
    ∃ v : (comma p (const (p.app _ z) : (Δ[0] : SSet.{u}) ⟶ Y)) _⦋0⦌,
      uncurry (yonedaEquiv.symm v ≫ comma.toArrow _ _) = const (p.app _ z) ∧
      yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ fst _ _ = yonedaEquiv.symm z ∧
      IsHomTerminal _ v := by
  let q : (Δ[0] : SSet.{u}) ⟶ Y := const (p.app _ z)
  obtain ⟨k, hk, hk'⟩ := exists_map_to_comma p q
    (const (p.app _ z) : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ Y) (const z)
    (by rw [comp_const, const_comp]) (by simp only [q, comp_const])
  have hku : uncurry (k ≫ comma.toArrow p q) = const (p.app _ z) :=
    (congrArg uncurry hk).trans (MonoidalClosed.uncurry_curry _)
  refine ⟨yonedaEquiv k, ?_, ?_, ?_⟩
  · rw [Equiv.symm_apply_apply]
    exact hku
  · rw [Equiv.symm_apply_apply, hk', yonedaEquiv_symm_zero]
  have := quasicategory_comma_const p (p.app _ z)
  rw [← isStronglyFinal_iff_isHomTerminal]
  intro n σ hσ
  let last : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last _)
  have hlast : const last ≫ σ = k := by
    rw [const_comp, hσ]
    exact (yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
  let f : (∂Δ[n + 1] : SSet.{u}) ⟶ X := σ ≫ comma.toProd p q ≫ fst _ _
  let a : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ Y := uncurry (σ ≫ comma.toArrow p q)
  obtain ⟨ha₀, ha₁⟩ := FoundationalLemmas.SpectrificationBelow.comma_ends p q σ
  let R : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Y := lift (snd _ _) (fst _ _) ≫ a
  have hR₁ : ι₁ ≫ R = ∂Δ[n + 1].ι ≫ const (p.app _ z) := by
    rw [← Category.assoc ι₁, comp_lift, ι₁_snd, ι₁_fst, comp_const]
    exact ha₁.trans (comp_const _ _)
  have hR : lift (const last) (𝟙 Δ[1]) ≫ R = const (p.app _ z) := by
    have e : Δ[1] ◁ (const last : (Δ[0] : SSet.{u}) ⟶ _) ≫ a = const (p.app _ z) :=
      (MonoidalClosed.uncurry_natural_left _ _).symm.trans ((congrArg uncurry
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ comma.toArrow p q) hlast))).trans hku)
    have e' := congrArg (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ ·) e
    simp only [comp_const, lift_whiskerLeft_assoc] at e'
    rwa [← Category.assoc, comp_lift, lift_snd, lift_fst]
  obtain ⟨H, hH, hH₁⟩ := exists_cylinder_extension (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
    (fun x => by simp [boundary_obj_eq_univ]) R (const (p.app _ z)) hR₁ fun m b _ hb => by
      obtain ⟨i, hi⟩ := not_not.1 hb (Fin.last _)
      have hb' : (⟨(Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b, by
            simp [boundary_obj_eq_univ]⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = last :=
        Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => le_antisymm (Fin.le_last _)
          (hi.ge.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last i))))
      refine ⟨(Edge.InvStruct.invStructId (p.app _ z)).ofEq ?_⟩
      rw [Edge.id_edge, Edge.mk'_edge, hb', hR]
      exact (yonedaEquiv_const_one _).symm
  have hR₀ : ι₀ ≫ R = f ≫ p := by
    rw [← Category.assoc ι₀, comp_lift, ι₀_snd, ι₀_fst]
    simpa only [f, Category.assoc] using ha₀
  have hf : f.app _ last = z := by
    have e : (const last : (Δ[0] : SSet.{u}) ⟶ _) ≫ f = const z :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ comma.toProd p q ≫ fst _ _) hlast).trans hk')
    rw [const_comp] at e
    exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv e).trans
      (yonedaEquiv_const z))
  obtain ⟨l, hl, hlp⟩ := hz n f (ι₀ ≫ H) (by rw [← ι₀_comp_assoc, hH, hR₀]) hf
  obtain ⟨k', hk₁, hk₂⟩ := exists_map_to_comma p q
    (lift (snd _ _) (fst _ _) ≫ H) l
    (by rw [← Category.assoc (lift _ _), comp_lift, lift_snd, lift_fst, hlp]; rfl)
    (by
      rw [← Category.assoc (lift _ _), comp_lift, lift_snd, lift_fst]
      exact hH₁.trans (comp_const _ _).symm)
  refine ⟨k', pullback.hom_ext (MonoidalClosed.uncurry_injective ?_)
    (CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩
  · change uncurry ((∂Δ[n + 1].ι ≫ k') ≫ comma.toArrow p q) = a
    rw [uncurry_comp_toArrow]
    refine (congrArg (_ ≫ ·) ((congrArg uncurry hk₁).trans
      (MonoidalClosed.uncurry_curry _))).trans ?_
    rw [← Category.assoc, comp_lift, whiskerLeft_snd, whiskerLeft_fst]
    have e : lift (snd Δ[1] (∂Δ[n + 1] : SSet.{u})) (fst _ _) ≫ R = a := by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst, lift_fst_snd, Category.id_comp]
    rw [← e, ← hH]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ H) (lift_whiskerRight _ _ _).symm
  · change (∂Δ[n + 1].ι ≫ k') ≫ comma.toProd p q ≫ fst _ _ = f
    rw [Category.assoc, hk₂, hl]

/-- **A diagram final over restriction along `F` is, with the identity as counit, a right Kan
extension of its restriction.** -/
theorem isRightKanExtension_of_isFinalOver {D K E : SSet.{u}} [Quasicategory D] [Quasicategory K]
    [Quasicategory E] (F : D ⟶ K) (Ψ : K ⟶ E)
    (h : IsFinalOver ((pre F).app E) (diagramVertex Ψ)) :
    IsRightKanExtension F (F ≫ Ψ) Ψ (snd _ _ ≫ F ≫ Ψ) := by
  refine ⟨‹_›, ‹_›, ‹_›, ?_⟩
  have hΦ : ((pre F).app E).app _ (diagramVertex Ψ) = diagramVertex (F ≫ Ψ) :=
    pre_app_diagramVertex _ _
  have hq : (curry (fst D Δ[0] ≫ F ≫ Ψ) : (Δ[0] : SSet.{u}) ⟶ (ihom D).obj E) =
      const (((pre F).app E).app _ (diagramVertex Ψ)) := by
    rw [hΦ, ← yonedaEquiv_symm_zero]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  obtain ⟨v, hA, hP, hv⟩ := exists_terminal_comma_of_isFinalOver _ _ h
  rw [IsUniversalCounit, eHomWhiskerRight_eq_pre]
  have gen : ∀ q : (Δ[0] : SSet.{u}) ⟶ (ihom D).obj E,
      q = const (((pre F).app E).app _ (diagramVertex Ψ)) →
      ∃ v : (comma ((pre F).app E) q) _⦋0⦌,
        yonedaEquiv.symm v ≫ comma.toArrow _ _ =
            curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ snd _ _ ≫ F ≫ Ψ)) ∧
          yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ fst _ _ = curry (fst K Δ[0] ≫ Ψ) ∧
          ∀ w, trivialFibrations (toUnit (homSpace _ w v)) := by
    rintro q rfl
    refine ⟨v, MonoidalClosed.uncurry_injective ?_, hP.trans ?_, hv⟩
    · refine hA.trans ((MonoidalClosed.uncurry_curry _).trans ?_).symm
      refine (congrArg curry ?_).trans ((MonoidalClosed.curry_natural_left (snd Δ[1] Δ[0])
        (fst D Δ[0] ≫ F ≫ Ψ)).trans ((congrArg (snd _ _ ≫ ·) hq).trans (comp_const _ _)))
      exact (lift_snd_assoc _ _ _).trans (whiskerLeft_fst_assoc _ _ _).symm
    · exact Equiv.symm_apply_apply SSet.yonedaEquiv _
  exact gen _ hq

end FoundationalLemmas.Spectrification
