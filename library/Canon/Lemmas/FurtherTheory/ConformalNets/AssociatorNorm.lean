/-
The whisker associators are isometric.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeUnique

/-!
# The whisker associators are isometric

The associator of horizontal fusions of three sectors is a unitary, and the whisker associators are
such associators.

## Main results

* `FieldTheoryResults.ConformalNets.IsTripleAssociator.norm_apply`: associators of fusions.
* `FurtherTheory.ConformalNets.IsRightWhiskerAssociatorMap.norm_apply`,
  `FurtherTheory.ConformalNets.IsLeftWhiskerAssociatorMap.norm_apply`,
  `FurtherTheory.ConformalNets.IsMiddleWhiskerAssociatorMap.norm_apply`: whisker associators.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets

noncomputable section

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace FieldTheoryResults.ConformalNets

variable {A B C N : FiniteNet} {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C} {D₃ E₃ : Defect C N}
  {D₁₂ E₁₂ : Defect A C} {D₂₃ E₂₃ : Defect B N} {P P₂ Q Q₂ : Defect A N}
  {φ : BicolouredNet.Fusion D₁.net D₂.net D₁₂.net}
  {φ₂ : BicolouredNet.Fusion E₁.net E₂.net E₁₂.net}
  {ψ : BicolouredNet.Fusion D₂.net D₃.net D₂₃.net}
  {ψ₂ : BicolouredNet.Fusion E₂.net E₃.net E₂₃.net}
  {a : BicolouredNet.Fusion D₁₂.net D₃.net P.net}
  {a₂ : BicolouredNet.Fusion E₁₂.net E₃.net P₂.net}
  {b : BicolouredNet.Fusion D₁.net D₂₃.net Q.net}
  {b₂ : BicolouredNet.Fusion E₁.net E₂₃.net Q₂.net}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {T : StandardForm (C.net.alg gluingInterval).alg}
  {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L : DefectSector D₃ E₃}
  {M₁ : DefectSector D₁₂ E₁₂} {M₂ : DefectSector D₂₃ E₂₃} {X : DefectSector P P₂}
  {Y : DefectSector Q Q₂}
  {c₁ : HorizontalFusion S φ φ₂ H.sector K.sector M₁.sector}
  {c₃ : HorizontalFusion T a a₂ M₁.sector L.sector X.sector}
  {c₂ : HorizontalFusion T ψ ψ₂ K.sector L.sector M₂.sector}
  {c₄ : HorizontalFusion S b b₂ H.sector M₂.sector Y.sector}

/-- **The associator of horizontal fusions is isometric.** -/
theorem IsTripleAssociator.norm_apply {W : X.sector.space →L[ℂ] Y.sector.space}
    (h : IsTripleAssociator c₁ c₃ c₂ c₄ W) {α : DefectIso P.net Q.net}
    (hα : BicolouredNet.IsAssociator φ a ψ b α) {α₂ : DefectIso P₂.net Q₂.net}
    (hα₂ : BicolouredNet.IsAssociator φ₂ a₂ ψ₂ b₂ α₂) (v : X.sector.space) : ‖W v‖ = ‖v‖ := by
  obtain ⟨V, -, -, hV⟩ := exists_horizontalAssociator B.isConformal C.isConformal hα hα₂
    (H := H.sector) (K := K.sector) (L := L.sector) ⟨S, c₁.product⟩ ⟨T, c₂.product⟩ c₃.product
    c₄.product (U₁ := c₁.iso) c₁.isHorizontalFusionUnitary.halves (U₂ := c₂.iso)
    c₂.isHorizontalFusionUnitary.halves (U₃ := c₃.iso) c₃.isHorizontalFusionUnitary.halves
    (U₄ := c₄.iso) c₄.isHorizontalFusionUnitary.halves
  obtain rfl : W = (V.toContinuousLinearEquiv : X.sector.space →L[ℂ] Y.sector.space) :=
    h.unique fun ξ η θ ζ hθ => hV ξ η θ ζ hθ
  exact V.norm_map v

end FieldTheoryResults.ConformalNets

namespace FurtherTheory.ConformalNets

variable {O : FieldTheoryResults.ConformalNets.Operations} {Ω : VacuumFusion O} {A B C N : FiniteNet}

/-- **The associator of two right whiskers is isometric.** -/
theorem IsRightWhiskerAssociatorMap.norm_apply {D D' : Defect A B} {H : DefectSector D D'}
    {E : Defect B C} {G : Defect C N} {f} (hf : IsRightWhiskerAssociatorMap O Ω H E G f)
    (v : (O.whiskerRight (O.whiskerRight H E) G).sector.space) :
    ‖SectorHom.toCLM f v‖ = ‖v‖ := by
  obtain ⟨c, hr, -⟩ := Ω.exists_presentation E G
  exact (hf.isTripleAssociator hr).2.norm_apply
    (O.exists_compAssociator D E G).choose_spec (O.exists_compAssociator D' E G).choose_spec v

/-- **The associator of two left whiskers is isometric.** -/
theorem IsLeftWhiskerAssociatorMap.norm_apply {D : Defect A B} {E : Defect B C}
    {G G' : Defect C N} {K : DefectSector G G'} {f} (hf : IsLeftWhiskerAssociatorMap O Ω D E K f)
    (v : (O.whiskerLeft (O.comp D E) K).sector.space) : ‖SectorHom.toCLM f v‖ = ‖v‖ := by
  obtain ⟨c, hr, -⟩ := Ω.exists_presentation D E
  exact (hf.isTripleAssociator hr).2.norm_apply
    (O.exists_compAssociator D E G).choose_spec (O.exists_compAssociator D E G').choose_spec v

/-- **The associator of a left and a right whisker is isometric.** -/
theorem IsMiddleWhiskerAssociatorMap.norm_apply {D : Defect A B} {E E' : Defect B C}
    {K : DefectSector E E'} {G : Defect C N} {f} (hf : IsMiddleWhiskerAssociatorMap O D K G f)
    (v : (O.whiskerRight (O.whiskerLeft D K) G).sector.space) : ‖SectorHom.toCLM f v‖ = ‖v‖ := by
  obtain rfl := hf.unique (isMiddleWhiskerAssociatorMap_whiskerAssociator D K G)
  exact (O.exists_whiskerAssociator D K G).choose_spec.2.2.norm_apply
    (O.exists_compAssociator D E G).choose_spec (O.exists_compAssociator D E' G).choose_spec v

end FurtherTheory.ConformalNets

end
