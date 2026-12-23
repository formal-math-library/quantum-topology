import Canon.ClassicalLanglands.TorsorConnection
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Points of the first neighbourhood of the diagonal

Two points of a separated scheme with values in an affine scheme that agree modulo an ideal of
square zero form a point of the first neighbourhood of the diagonal, and only one.

## Main results

* `AlgebraicGeometry.Scheme.diagonalNeighbourhood.firstOver_hom_ext`: uniqueness.
* `AlgebraicGeometry.Scheme.diagonalNeighbourhood.exists_firstOver_point`: existence.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.diagonalNeighbourhood

/-- A map to `X ×[S] X` that carries a closed subscheme with ideal of square zero into the
diagonal factors through the first neighbourhood. -/
theorem exists_comp_ι_of_sq_eq_bot {X S T₀ T : Scheme.{u}} {f : X ⟶ S} [IsSeparated f]
    {red : T₀ ⟶ T} {g : T ⟶ pullback f f} [IsAffineHom g] {a : T₀ ⟶ X}
    (hred : red.ker ^ 2 = ⊥) (h : red ≫ g = a ≫ pullback.diagonal f) :
    ∃ l, l ≫ ι f 1 = g := by
  rw [exists_comp_ι_eq_iff]
  have hle : (pullback.diagonal f).ker ≤ red.ker.map g := by
    rw [IdealSheafData.map_ker, h]
    exact Hom.le_ker_comp _ _
  intro U
  rw [IdealSheafData.ideal_pow, Pi.pow_apply, show 1 + 1 = 2 from rfl]
  refine (Ideal.pow_right_mono (hle U) 2).trans ?_
  rw [IdealSheafData.ideal_map_of_isAffineHom, Hom.ker_apply g]
  refine (Ideal.le_comap_pow _ 2).trans ?_
  rw [← Pi.pow_apply red.ker.ideal, ← IdealSheafData.ideal_pow, hred, IdealSheafData.ideal_bot,
    Pi.bot_apply, ← RingHom.ker_eq_comap_bot]

variable {B : Scheme.{u}} {X T : Over B} [IsSeparated X.hom]

/-- A point of the first neighbourhood is determined by the two points of `X` that it gives. -/
theorem firstOver_hom_ext {c c' : T ⟶ firstOver X}
    (h₁ : c ≫ firstFst X = c' ≫ firstFst X) (h₂ : c ≫ firstSnd X = c' ≫ firstSnd X) : c = c' := by
  refine Over.OverMorphism.ext ((cancel_mono (ι X.hom 1)).1 (pullback.hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans
      ((congrArg CommaMorphism.left h₁).trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans
      ((congrArg CommaMorphism.left h₂).trans (Category.assoc _ _ _).symm)

/-- Two points with values in an affine scheme over an affine base that agree modulo an ideal of
square zero form a point of the first neighbourhood. -/
theorem exists_firstOver_point [IsAffine B] [IsAffine T.left] {T₀ : Over B} (red : T₀ ⟶ T)
    (hred : red.left.ker ^ 2 = ⊥) {a b : T ⟶ X} (h : red ≫ a = red ≫ b) :
    ∃ c : T ⟶ firstOver X, c ≫ firstFst X = a ∧ c ≫ firstSnd X = b := by
  let g : T.left ⟶ pullback X.hom X.hom :=
    pullback.lift a.left b.left (by rw [Over.w a, Over.w b])
  have : IsAffineHom (g ≫ pullback.fst X.hom X.hom ≫ X.hom) := isAffineHom_of_isAffine _
  have : IsAffineHom g := IsAffineHom.of_comp g (pullback.fst X.hom X.hom ≫ X.hom)
  have hfst : g ≫ pullback.fst X.hom X.hom = a.left := pullback.lift_fst _ _ _
  have hsnd : g ≫ pullback.snd X.hom X.hom = b.left := pullback.lift_snd _ _ _
  obtain ⟨l, hl⟩ := exists_comp_ι_of_sq_eq_bot (f := X.hom) (g := g) (a := red.left ≫ a.left)
    hred (pullback.hom_ext (by simp [Category.assoc, hfst])
      (by simpa [Category.assoc, hsnd] using congrArg CommaMorphism.left h.symm))
  refine ⟨Over.homMk l ?_, Over.OverMorphism.ext ?_, Over.OverMorphism.ext ?_⟩
  · change l ≫ fst X.hom 1 ≫ X.hom = T.hom
    rw [fst, Category.assoc, reassoc_of% hl, reassoc_of% hfst, Over.w a]
  · change l ≫ fst X.hom 1 = a.left
    rw [fst, reassoc_of% hl, hfst]
  · change l ≫ snd X.hom 1 = b.left
    rw [snd, reassoc_of% hl, hsnd]

/-- The closed subscheme of an ideal of square zero in an affine scheme has ideal of square
zero. -/
theorem ker_SpecMap_sq_eq_bot {R R₀ : CommRingCat.{u}} (φ : R ⟶ R₀)
    (h : RingHom.ker φ.hom ^ 2 = ⊥) : (Spec.map φ).ker ^ 2 = ⊥ := by
  refine le_bot_iff.1 (IdealSheafData.le_of_isAffine ?_)
  rw [IdealSheafData.ideal_pow, Pi.pow_apply, IdealSheafData.ideal_bot, Pi.bot_apply,
    Hom.ker_apply]
  let e := (ΓSpecIso R).commRingCatIsoToRingEquiv
  have hker : RingHom.ker ((Spec.map φ).app ⊤).hom ≤ (RingHom.ker φ.hom).comap e := by
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have := congrArg (fun ψ => ψ.hom x) (ΓSpecIso_naturality φ)
    exact this.symm.trans ((congrArg (ΓSpecIso R₀).hom.hom hx).trans (map_zero _))
  refine (Ideal.pow_right_mono hker 2).trans ((Ideal.le_comap_pow _ 2).trans ?_)
  rw [h, ← RingHom.ker_eq_comap_bot]
  exact le_of_eq (RingHom.ker_coe_equiv e)

end AlgebraicGeometry.Scheme.diagonalNeighbourhood
