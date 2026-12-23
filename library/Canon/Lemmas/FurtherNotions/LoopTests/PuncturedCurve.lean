import Canon.ClassicalLanglands.FormalDiscAtPoint
import Canon.Lemmas.ClassicalLanglands.Curve.Square.Diagonal
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.CurveComplement

/-!
# The punctured curve

The complement of `x × S` in `X × S` is the complement of the graph of the constant point `x`. For a
smooth projective curve `X` and an affine scheme `S` it is affine.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

noncomputable section

namespace FurtherNotions.LoopTests

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Graph

variable (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (S : Over (Spec (CommRingCat.of k)))

/-- The graph of the constant point `x` over `S`. -/
def constantGraph : S ⟶ X ⊗ S :=
  lift ((Over.homMk S.hom : S ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≫ x) (𝟙 S)

/-- The graph of the constant point `x` is the fibre of `X × S` at `x`. -/
theorem isPullback_constantGraph :
    IsPullback (constantGraph x S) (Over.homMk S.hom) (fst X S) x := by
  have hp {W : Over (Spec (CommRingCat.of k))}
      (v w : W ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))) : v = w :=
    Over.OverMorphism.ext ((Category.comp_id _).symm.trans
      ((Over.w v).trans ((Over.w w).symm.trans (Category.comp_id _))))
  refine ⟨⟨lift_fst _ _⟩, ⟨Limits.PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd X S)
    (fun s => ?_) (fun s => hp _ _) fun s m h _ => ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [constantGraph, Category.assoc, Category.assoc, lift_fst, s.condition, ← Category.assoc,
        ← Category.assoc]
      exact congrArg (· ≫ x) (hp _ _)
    · rw [constantGraph, Category.assoc, Category.assoc, lift_snd, Category.comp_id]
  · rw [← h, Category.assoc, constantGraph, lift_snd, Category.comp_id]

/-- **The complement of a point of the curve** is the complement of the graph of the constant
point. -/
theorem coe_punctureAt [IsSeparated X.hom] :
    (punctureAt x S : Set (X ⊗ S).left) = (Set.range (constantGraph x S).left)ᶜ := by
  have hx : ∀ q, x.left q = ratPointImage x := fun q =>
    congrArg x.left (@Subsingleton.elim (PrimeSpectrum k) _ q _)
  have h := isPullback_constantGraph x S
  refine congrArg (·ᶜ) (Set.ext fun z => ⟨fun hz => ?_, ?_⟩)
  · obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback (h.map (Over.forget _)) z _ hz
    exact ⟨q, hq⟩
  · rintro ⟨q, rfl⟩
    exact (congrArg (fun f : S ⟶ X => f.left q) h.w).trans (hx _)

end Graph

/-- **The complement of a point of a smooth projective curve is affine**, also over an affine
scheme of parameters. -/
theorem isAffineOpen_punctureAt [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (S : Over (Spec (CommRingCat.of k)))
    [IsAffine S.left] : IsAffineOpen (punctureAt x S) := by
  have := (inferInstance : IsSmoothProjectiveCurve X.hom).connectedSpace
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  obtain ⟨U, hU, -, hx⟩ := LanglandsSpectral.RankOne.exists_isAffineOpen_compl_singleton X.hom
    ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
  have : IsAffineHom (fst X S).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback X.hom S.hom).flip (isAffineHom_of_isAffine S.hom)
  have h := hU.preimage (fst X S).left
  rwa [show U = ⟨{ratPointImage x}ᶜ, (isClosed_singleton_ratPointImage x).isOpen_compl⟩ from
    TopologicalSpace.Opens.ext hx] at h

end FurtherNotions.LoopTests

end
