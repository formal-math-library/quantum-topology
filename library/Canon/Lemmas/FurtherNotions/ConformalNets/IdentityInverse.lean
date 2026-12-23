/-
Identity sectors are inverted by their reflections.
-/
import Canon.Lemmas.ConformalNet.Dual.IdentitySectorInvertible
import Canon.Lemmas.FieldTheoryResults.ConformalNets.DualityWitnesses
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalExistence

/-!
# Identity sectors are inverted by their reflections

A defect between conformal nets has a vacuum sector, and so it has identity sectors on either side.
Each of them is inverted under vertical fusion by its reflection, the sector turned upside down.

## Main results

* `FurtherNotions.ConformalNets.exists_isVacuum`: vacuum sectors exist.
* `FurtherNotions.ConformalNets.exists_isLeftIdentity`,
  `FurtherNotions.ConformalNets.exists_isRightIdentity`: identity sectors exist.
* `FurtherNotions.ConformalNets.turned_isInverse_of_isLeftIdentity`,
  `FurtherNotions.ConformalNets.turned_isInverse_of_isRightIdentity`: their inverses.
-/

open VonNeumannAlgebra ConformalNet BiInterval

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A B : Net} {D F : BicolouredNet A B}

/-- A defect between conformal nets has a vacuum sector. -/
theorem exists_isVacuum (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect) :
    ∃ V : Sector D D, V.IsVacuum := by
  obtain ⟨S, -⟩ := hD.vacuumSectorLo standard (m := -1 / 2)
    (by norm_num [standard]) (by norm_num) rfl
  obtain ⟨V, u, hu⟩ := FieldTheoryResults.ConformalNets.exists_vacuumSector hA hB hD S
  obtain ⟨U, hU⟩ := FieldTheoryResults.ConformalNets.exists_unitary_of_iso u hu
  refine ⟨V, S, U, fun x ξ => ?_, fun y ξ => ?_⟩
  · rw [hU, hU]
    exact DFunLike.congr_fun (u.hom.comp_left x) ξ
  · rw [hU, hU]
    exact DFunLike.congr_fun (u.hom.comp_right y) ξ

/-- Every defect between conformal nets has a left identity sector. -/
theorem exists_isLeftIdentity (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect) :
    ∃ (F : BicolouredNet A B) (φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F)
      (L : Sector F D), L.IsLeftIdentity φ := by
  obtain ⟨V, hV⟩ := exists_isVacuum hA hB hD
  obtain ⟨Φ, hΦ⟩ := Sector.exists_isLeftCollapse
  exact ⟨_, _, _, BicolouredNet.isLeftIdentity_collapsed hA hD ⟨V, hV⟩ hV hΦ⟩

/-- Every defect between conformal nets has a right identity sector. -/
theorem exists_isRightIdentity (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect) :
    ∃ (F : BicolouredNet A B) (φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F)
      (L : Sector F D), L.IsRightIdentity φ := by
  obtain ⟨V, hV⟩ := exists_isVacuum hA hB hD
  obtain ⟨Φ, hΦ⟩ := Sector.exists_isRightCollapse
  exact ⟨_, _, _, BicolouredNet.isRightIdentity_collapsed hB hD ⟨V, hV⟩ hV hΦ⟩

/-- A sector that is a standard space twisted by isomorphisms above and below is inverted by its
reflection, when both defects have vacuum sectors. -/
theorem turned_isInverse_of_isTwistedStandard {E : BicolouredNet A B} {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {N : VonNeumannAlgebra K}
    {L : Sector D E} {S : StandardForm N} {α : NormalStarAlgHom (D.alg standard).alg N}
    {β : NormalStarAlgHom (E.alg standard).alg N} (hα : Function.Bijective α.toStarAlgHom)
    (hβ : Function.Bijective β.toStarAlgHom) (hL : L.toBimodule.IsTwistedStandard S α β)
    {V : Sector D D} (hV : V.IsVacuum) {W : Sector E E} (hW : W.IsVacuum)
    {j : L.space ≃ₗᵢ⋆[ℂ] L.space} (hj : ∀ v, j (j v) = v) :
    Sector.IsVerticalFusion L (L.turned hj) V ∧ Sector.IsVerticalFusion (L.turned hj) L W := by
  have hconj (X : Bimodule (D.alg standard).alg (E.alg standard).alg)
      (k : X.space ≃ₗᵢ⋆[ℂ] X.space) (hk : ∀ v, k (k v) = v) (hX : X.IsTwistedStandard S α β) :
      (X.conjugate k hk).IsTwistedStandard S β α := by
    refine hX.conjugate (X' := X.conjugate k hk) k (fun y v => ?_) (fun x v => ?_)
    · show (X.conjugate k hk).left y (k v) = _
      rw [X.conjugate_left_apply, hk] <;> rfl
    · show ((X.conjugate k hk).right x).unop (k v) = _
      rw [X.conjugate_right_apply, hk] <;> rfl
  have hK : (L.turned hj).toBimodule.IsTwistedStandard S β α := by
    rw [Sector.turned_toBimodule]
    exact hconj L.toBimodule j hj hL
  obtain ⟨S₁, R₁, h₁⟩ := hL.exists_fusion hβ hK
  obtain ⟨S₂, R₂, h₂⟩ := hK.exists_fusion hα hL
  obtain ⟨T₁, hT₁⟩ := hV
  obtain ⟨T₂, hT₂⟩ := hW
  exact ⟨⟨S₁, R₁, h₁.isUnitarilyEquivalent_standard hα T₁ hT₁⟩,
    S₂, R₂, h₂.isUnitarilyEquivalent_standard hβ T₂ hT₂⟩

/-- **A left identity sector is inverted by its reflection.** -/
theorem turned_isInverse_of_isLeftIdentity (hA : A.IsConformal) (hD : D.IsDefect)
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F} {L : Sector F D}
    (h : L.IsLeftIdentity φ) {j : L.space ≃ₗᵢ⋆[ℂ] L.space} (hj : ∀ v, j (j v) = v) :
    ∃ (V : Sector F F) (W : Sector D D), V.IsVacuum ∧ W.IsVacuum ∧
      Sector.IsVerticalFusion L (L.turned hj) V ∧ Sector.IsVerticalFusion (L.turned hj) L W := by
  obtain ⟨W, hW⟩ : ∃ W : Sector D D, W.IsVacuum := by
    obtain ⟨-, -, H, -, -, -, hH, -⟩ := h
    exact ⟨H, hH⟩
  obtain ⟨⟨ρ, hρ, hL⟩, V, hV⟩ := h.exists_twisted hA hD hW.choose
  exact ⟨V, W, hV, hW,
    turned_isInverse_of_isTwistedStandard hρ Function.bijective_id hL hV hW hj⟩

/-- **A right identity sector is inverted by its reflection.** -/
theorem turned_isInverse_of_isRightIdentity (hB : B.IsConformal) (hD : D.IsDefect)
    {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F} {L : Sector F D}
    (h : L.IsRightIdentity φ) {j : L.space ≃ₗᵢ⋆[ℂ] L.space} (hj : ∀ v, j (j v) = v) :
    ∃ (V : Sector F F) (W : Sector D D), V.IsVacuum ∧ W.IsVacuum ∧
      Sector.IsVerticalFusion L (L.turned hj) V ∧ Sector.IsVerticalFusion (L.turned hj) L W := by
  obtain ⟨W, hW⟩ : ∃ W : Sector D D, W.IsVacuum := by
    obtain ⟨-, -, H, -, -, -, hH, -⟩ := h
    exact ⟨H, hH⟩
  obtain ⟨⟨ρ, hρ, hL⟩, V, hV⟩ := h.exists_twisted hB hD hW.choose
  exact ⟨V, W, hV, hW,
    turned_isInverse_of_isTwistedStandard hρ Function.bijective_id hL hV hW hj⟩

end FurtherNotions.ConformalNets
