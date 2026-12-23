import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.Equivariance
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.SiteSections

/-!
# Twists of equivariant sheaves by characters

The twist of an equivariant sheaf on a space of flags by a character of the torus is the same sheaf
with the action multiplied by the character. This shifts the degrees of the sections over the charts
by the character.

## Main definitions and results

* `Supplements.HilbertKTheory.IsTwist`: twists.
* `Supplements.HilbertKTheory.IsTwist.nonempty_iso`: their sections.
* `Supplements.HilbertKTheory.exists_isTwist`: they exist.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules ComplementaryLemmas MatrixFactorization

namespace Supplements.HilbertKTheory

open Functions Site

attribute [local instance] semilatticeSupChartSet

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {s : Finset ℕ} {w : ℤ × ℤ} {E F : EquivariantQcSheaf torus (flagOver s)}

/-- `F` is the **twist** of `E` by the character `q ^ a * t ^ b` for `w = (a, b)`: the sheaves are
isomorphic, and the actions differ by the character. As an equivariant structure is at a point of
the torus the action of the inverse, the structures differ by the inverse character. -/
def IsTwist (w : ℤ × ℤ) (E F : EquivariantQcSheaf torus (flagOver s)) : Prop :=
  ∃ i : F.sheaf ≅ E.sheaf,
    F.equivariance.iso.hom ≫ (Scheme.Modules.pullback (snd torus (flagOver s)).left).map i.hom =
      (Scheme.Modules.pullback (γ[torus, flagOver s] : torus ⊗ flagOver s ⟶ _).left).map i.hom ≫
        E.equivariance.iso.hom ≫
          globalSMul _ ((fst torus (flagOver s)).left.appTop (characterFunction (-w)))

theorem isTwist_iff : IsTwist w E F ↔ ∃ i : F.sheaf ≅ E.sheaf, ∀ M τ m,
    chartRep M E.equivariance τ (chartMap i.hom M m) =
      character τ w • chartMap i.hom M (chartRep M F.equivariance τ m) := by
  refine exists_congr fun i => comp_map_eq_iff_chartRep.trans (forall₃_congr fun M τ m => ?_)
  have h : character τ (-w) = (character τ w)⁻¹ := eq_inv_of_mul_eq_one_left <| by
    rw [← character_add, neg_add_cancel, character_zero]
  rw [weightHom_apply, h, ← Units.smul_def, eq_inv_smul_iff]
  exact eq_comm

/-- Isomorphic sheaves have isomorphic sections over the charts. -/
theorem chartMap_bijective (i : F.sheaf ≅ E.sheaf) (M : ChartSet s) :
    Function.Bijective (chartMap i.hom M) :=
  Function.bijective_iff_has_inverse.2 ⟨chartMap i.inv M,
    fun m => congr(($(i.hom_inv_id)).app (openChart M) m),
    fun m => congr(($(i.inv_hom_id)).app (openChart M) m)⟩

theorem chartMap_mem_degreePart_iff {i : F.sheaf ≅ E.sheaf} (hi : ∀ M τ m,
    chartRep M E.equivariance τ (chartMap i.hom M m) =
      character τ w • chartMap i.hom M (chartRep M F.equivariance τ m)) {M : ChartSet s}
    {v : ℤ × ℤ} {m : ChartSections F.sheaf M} :
    chartMap i.hom M m ∈ degreePart E.equivariance M (v + w) ↔
      m ∈ degreePart F.equivariance M v := by
  refine forall_congr' fun τ => ?_
  rw [hi, weightHom_apply, weightHom_apply, ← (chartMap_bijective i M).1.eq_iff, add_comm v,
    character_add, Units.val_mul, mul_smul, ← Units.smul_def, smul_left_cancel_iff]
  exact iff_of_eq (congrArg (_ = ·) (((chartMap i.hom M).restrictScalars ℂ).map_smul _ m).symm)

/-- The sections of a twist. -/
theorem IsTwist.nonempty_iso (h : IsTwist w E F) :
    Nonempty (siteSections F ≅ shift w ⋙ siteSections E) := by
  obtain ⟨i, hi⟩ := isTwist_iff.1 h
  let ψ : siteSections F ⟶ shift w ⋙ siteSections E :=
    { app A := ModuleCat.ofHom (((chartMap i.hom A.1).restrictScalars ℂ).restrict fun _ =>
        (chartMap_mem_degreePart_iff hi).2)
      naturality A B f := ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext <|
        ((chartMap i.hom B.1).map_smul (Hom.fn f) _).trans
          (congrArg (Hom.fn f • ·) (chartMap_restrict i.hom (Hom.le f) m.1))) }
  have (A : Site s) : IsIso (ψ.app A) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun l m h => ?_, fun m => ?_⟩
    · exact Subtype.ext ((chartMap_bijective i A.1).1 (congrArg Subtype.val h))
    · obtain ⟨l, hl⟩ := (chartMap_bijective i A.1).2 m.1
      exact ⟨⟨l, (chartMap_mem_degreePart_iff hi).1 (hl ▸ m.2)⟩, Subtype.ext hl⟩
  have := NatIso.isIso_of_isIso_app ψ
  exact ⟨asIso ψ⟩

/-- **Twists exist.** -/
theorem exists_isTwist (w : ℤ × ℤ) (E : EquivariantQcSheaf torus (flagOver s)) :
    ∃ F, IsTwist w E F := by
  obtain ⟨φ, hφ⟩ := exists_equivariance (E := E.sheaf) (hE := E.quasicoherent)
    (ρ := fun M =>
      { toFun τ := weightHom (-w) τ • chartRep M E.equivariance τ
        map_one' := by rw [map_one, map_one, one_smul]
        map_mul' σ τ := by rw [map_mul, map_mul, smul_mul_smul_comm] })
    (fun M m => smul_mem_regularMaps (weightHom_mem (-w)) (chartRep_mem_regularMaps M _ m))
    (fun M τ f m => by
      refine (congrArg (weightHom (-w) τ • ·) (chartRep_smul M _ τ f m)).trans ?_
      exact smul_comm _ _ _) (fun {M N} h τ m => by
      refine (ChartSections.restrict_complex_smul h _ _).trans ?_
      exact congrArg (weightHom (-w) τ • ·) (restrict_chartRep _ h τ m))
  exact ⟨⟨E.sheaf, E.quasicoherent, φ⟩, Iso.refl _, comp_map_eq_iff_chartRep.2 fun M τ m =>
    LinearMap.congr_fun (DFunLike.congr_fun (hφ M) τ) m⟩

/-- An isomorphic equivariant sheaf is a twist by the trivial character. -/
theorem isTwist_zero_of_iso (i : F ≅ E) : IsTwist 0 E F :=
  isTwist_iff.2 ⟨⟨i.hom.hom, i.inv.hom, congrArg EquivariantQcSheaf.Hom.hom i.hom_inv_id,
    congrArg EquivariantQcSheaf.Hom.hom i.inv_hom_id⟩, fun M τ m => by
      rw [character_zero, one_smul]
      exact (comm_iff_chartRep.1 i.hom.comm M τ m).symm⟩

end Supplements.HilbertKTheory

end
