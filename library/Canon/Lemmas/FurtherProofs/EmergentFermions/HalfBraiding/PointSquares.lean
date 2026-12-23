/-
The squares over a passage of the unit with which a generating point commutes.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.ComponentExtension
import Canon.Lemmas.HigherFusion.FusionTwo.DualityZero
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PointCommutation
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitConstraint

/-!
# Squares from a generating point

Let `c` be a retract of the unit object `I` with generating point `g : I ⟶ c`, and let `t` be a
1-morphism from `c ⊗ I` to `I ⊗ c` that agrees with the unit constraints. A half-braiding of `I` has
squares at the endomorphisms of `I`. If the monad of `g` centralizes a class `N` of endomorphisms of
`I`, then there are squares over `t` at the members of `N` with which `g` commutes, and they are
natural and multiplicative.

## Main results

* `FurtherProofs.EmergentFermions.exists_classTrans_of_point`: the squares exist.
-/

universe w v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory HigherFusion TensorCat FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- A square over the component of a transformation at `R` gives one over its component at a retract
of `R`. -/
theorem exists_square_of_point {M : Type u₁} [Bicategory.{w, v₁} M] {D : Type u₂}
    [Bicategory.{w, v₂} D] {F F' : M ⥤ᵖ D} {R X : M} {Θ : F ⟶ F'} {A : F ⟶ F} {B : F' ⟶ F'}
    (r : PointRetraction R X) {t₀ : F.obj R ⟶ F'.obj R} {t : F.obj X ⟶ F'.obj X}
    (e₀ : Θ.app R ≅ t₀) (e : Θ.app X ≅ t) (n : A.app R ≫ t₀ ≅ t₀ ≫ B.app R)
    (h : SquareComm
      (pasteNat (A.naturality (r.point ≫ r.back))
        (conjSquare (Θ.naturality (r.point ≫ r.back)) e₀ e₀))
      (pasteNat (conjSquare (Θ.naturality (r.point ≫ r.back)) e₀ e₀)
        (B.naturality (r.point ≫ r.back))) n.hom n.hom) :
    ∃ σ : A.app X ≫ t ≅ t ≫ B.app X, SquareComm
      (pasteNat (A.naturality r.point) (conjSquare (Θ.naturality r.point) e₀ e))
      (pasteNat (conjSquare (Θ.naturality r.point) e₀ e) (B.naturality r.point)) n.hom σ.hom := by
  have hΘ := conjSquare_squareComm (Θ.naturality (r.point ≫ r.back)) e₀ e₀
  have hΘ' := conjSquare_squareComm (Θ.naturality r.point) e₀ e
  obtain ⟨σ, hσ⟩ := Pseudofunctor.StrongTrans.exists_appIso_of_point (θ := A ≫ Θ) (θ' := Θ ≫ B) r
    (whiskerLeftIso _ e₀ ≪≫ n ≪≫ whiskerRightIso e₀.symm _)
    (((hΘ.whiskerLeft _).comp (h.comp ((hΘ.inv e₀ e₀).whiskerRight _))))
  have hn : n.hom = A.app R ◁ e₀.inv ≫ (whiskerLeftIso (A.app R) e₀ ≪≫ n ≪≫
      whiskerRightIso e₀.symm (B.app R)).hom ≫ e₀.hom ▷ B.app R := by simp
  refine ⟨whiskerLeftIso _ e.symm ≪≫ σ ≪≫ whiskerRightIso e _, ?_⟩
  rw [hn]
  exact ((hΘ'.inv e₀ e).whiskerLeft _).comp (SquareComm.comp hσ (hΘ'.whiskerRight _))

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {c : M}
  {t : MC.tensorObj c MC.tensorUnit.unit ⟶ MC.tensorObj MC.tensorUnit.unit c}

/-- A 1-morphism that agrees with the unit constraints is the passage through them. -/
def passUnitIso (ε : t ≫ MC.tensorUnit.lApp c ≅ MC.tensorUnit.rApp c) : (passUnit MC).app c ≅ t :=
  whiskerRightIso ε.symm (MC.lInv c) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso t (lHomInvId MC c).symm ≪≫ ρ_ t

/-- **Squares from a generating point.** If the monad of a generating point `g` centralizes `N`,
there are squares over `t` at the members of `N` with which `g` commutes. -/
theorem exists_classTrans_of_point
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
    {N : ObjectProperty (EndMonoidal MC.tensorUnit.unit)}
    (h : TwoHalfBraiding MC MC.tensorUnit.unit) (r : PointRetraction MC.tensorUnit.unit c)
    (ε : t ≫ MC.tensorUnit.lApp c ≅ MC.tensorUnit.rApp c)
    (hr : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      centralizer N (r.point ≫ r.back)) :
    ∃ (σ : ClassTrans N (tensorLeftBy MC.toTensorAssociator c)
        (tensorRightBy MC.toTensorAssociator c) t)
      (γ : MC.tensorHom r.point (𝟙 MC.tensorUnit.unit) ≫ t ≅
        h.app MC.tensorUnit.unit ≫ MC.tensorHom (𝟙 MC.tensorUnit.unit) r.point),
      ∀ (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (hp : N p),
        MC.tensorHom (𝟙 _) p ◁ γ.hom ≫
            (pasteNat (h.squares p) (MC.tensorInterchange p r.point)).hom =
          (pasteNat (MC.tensorInterchange r.point p).symm (σ.square p hp)).hom ≫
            γ.hom ▷ MC.tensorHom p (𝟙 c) := by
  obtain ⟨ε₀⟩ := nonempty_app_lApp_iso h
  let e₀ := passUnitIso ε₀
  let e := passUnitIso ε
  let γ := conjSquare ((passUnit MC).naturality r.point) e₀ e
  have hN := (commutesWith_unit_iff θ h (r.point ≫ r.back)).2 hr
  have hx (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (hp : N p) :
      ∃ x : MC.tensorHom (𝟙 c) p ≫ t ≅ t ≫ MC.tensorHom p (𝟙 c),
        SquareComm (pasteNat (MC.tensorInterchange r.point p).symm x)
          (pasteNat (h.squares p) (MC.tensorInterchange p r.point)) γ.hom γ.hom := by
    have h₁ := hN.natural ⟨ε₀⟩ (conjSquare ((passUnit MC).naturality (r.point ≫ r.back)) e₀ e₀) p hp
    have h₂ := (SquareComm.transpose _ _ _ _ _ _ h₁).inv (h.squares p).symm (h.squares p).symm
    obtain ⟨x, hx⟩ := exists_square_of_point (A := tensorEndRight p) (B := tensorEndLeft p) r e₀ e
      (h.squares p) (by rw [tensorEndRight_naturality, tensorEndLeft_naturality]; exact h₂)
    rw [tensorEndRight_naturality, tensorEndLeft_naturality] at hx
    exact ⟨x, (SquareComm.transpose _ _ _ _ _ _ hx).inv γ.symm γ.symm⟩
  choose x hx using hx
  have hx' (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (hp : N p) :
      SquareComm (pasteNat ((tensorEndLeft (MC := MC) r.point).naturality p) (x p hp))
        ((h.braid ≫ tensorEndRight (MC := MC) r.point).naturality p) γ.hom γ.hom := by
    have := hx p hp
    rw [← tensorEndLeft_naturality, ← tensorEndRight_naturality] at this
    exact this
  refine ⟨⟨x, fun {p q} hp hq η => ?_, fun {p q} hp hq hpq => ?_⟩, γ, hx⟩
  · exact factor_naturality (φ := tensorEndLeft (MC := MC) r.point)
      (ψ := h.braid ≫ tensorEndRight (MC := MC) r.point) (fun h => PointTrans.hom_ext_point
        (F := tensorRightBy MC.toTensorAssociator MC.tensorUnit.unit) r h) (hx' p hp) (hx' q hq) η
  · exact factor_comp (φ := tensorEndLeft (MC := MC) r.point)
      (ψ := h.braid ≫ tensorEndRight (MC := MC) r.point) (fun h => PointTrans.hom_ext_point
        (F := tensorRightBy MC.toTensorAssociator MC.tensorUnit.unit) r h) (hx' p hp) (hx' q hq)
          (hx' _ hpq)

end FurtherProofs.EmergentFermions

end
