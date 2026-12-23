import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Ranked
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.SameQuotients

/-!
# Extension to a larger disc at the stages of one rank
-/

noncomputable section

universe u

open scoped TensorProduct ExteriorAlgebra

namespace LanglandsStatement.RelativeDet

open LanglandsStatement.RankedDet (IsStage Stage Relates wedgeRight)

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {N₀ N₁ P₀ P₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] {J J' : Ideal A} {Γ : Submodule A (N₀ × N₁)} {JB JB' : Ideal B}
  {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁}
  (hJ : ∃ a, J ^ a ≤ J') (hJB : ∃ a, JB ^ a ≤ JB') (h₀ : ∀ p ∈ ΓB, p.1 = 0 → p = 0)
  (h₁ : ∀ p ∈ ΓB, p.2 = 0 → p = 0)

include h₀ in
/-- A pair that restricts to a common lattice lies in the one it comes from. -/
theorem CommonLattice.IsImage.mem {K : CommonLattice R JB ΓB} {L : CommonLattice R J Γ}
    (h : K.IsImage π₀ π₁ L) {p : P₀ × P₁} (hp : p ∈ ΓB) (hpL : (π₀ p.1, π₁ p.2) ∈ L.pairs) :
    p ∈ K.pairs := by
  obtain ⟨g, hg⟩ := bijective_of_isExtendedQuotient h.2.1
  have e : g (K.left.mkQ p.1) = 0 :=
    (hg p.1).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, hpL, rfl⟩)
  obtain ⟨p', hp', e'⟩ := (Submodule.Quotient.mk_eq_zero _).1 (g.map_eq_zero_iff.1 e)
  exact sub_eq_zero.1 (h₀ _ (sub_mem (K.2.1 hp') hp) (sub_eq_zero.2 e')) ▸ hp'

theorem map_symm_map {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.map e.symm.toLinearMap (ExteriorAlgebra.map e.toLinearMap x) = x := by
  rw [map_map, LinearEquiv.symm_comp, ExteriorAlgebra.map_id, AlgHom.id_apply]

/-- What is carried on the smaller disc is carried on the larger one. -/
theorem CarriesImages.carries {K : CommonLattice R JB ΓB} {L : CommonLattice R J Γ}
    (h : K.IsImage π₀ π₁ L) {η : Family R JB ΓB} {ω : Family R J Γ}
    (H : CarriesImages π₀ π₁ η K ω L) {x : ExteriorAlgebra R P₀} {y : ExteriorAlgebra R P₁}
    (hxy : Carries ω L (ExteriorAlgebra.map π₀ x) (ExteriorAlgebra.map π₁ y)) :
      Carries η K x y := by
  obtain ⟨g₀, hg₀⟩ := bijective_of_isExtendedQuotient h.2.1
  obtain ⟨g₁, hg₁⟩ := bijective_of_isExtendedQuotient h.2.2
  have e₀ x : ExteriorAlgebra.map g₀.toLinearMap (classOf K.left x) =
      classOf L.left (exteriorMap π₀ x) := by
    rw [classOf, classOf, map_map, exteriorMap_eq_map, map_map]
    exact congrArg (fun f => ExteriorAlgebra.map f x) (LinearMap.ext hg₀)
  have e₁ y : ExteriorAlgebra.map g₁.toLinearMap (classOf K.right y) =
      classOf L.right (exteriorMap π₁ y) := by
    rw [classOf, classOf, map_map, exteriorMap_eq_map, map_map]
    exact congrArg (fun f => ExteriorAlgebra.map f y) (LinearMap.ext hg₁)
  rw [← exteriorMap_eq_map, ← exteriorMap_eq_map] at hxy
  obtain ⟨hx, hxy⟩ := hxy
  have hx' : classOf K.left x ∈ determinant R (P₀ ⧸ K.left) := by
    have := map_mem g₀.symm (e₀ x ▸ hx)
    rwa [map_symm_map] at this
  obtain ⟨z, hz⟩ := surjective_classOf K.right (η K ⟨_, hx'⟩).1
  obtain ⟨_, hz'⟩ := H x z ⟨hx', hz.symm⟩
  have e : ExteriorAlgebra.map g₁.toLinearMap (classOf K.right z) =
      ExteriorAlgebra.map g₁.toLinearMap (classOf K.right y) := by
    rw [e₁, e₁, ← hz', hxy]
  refine ⟨hx', hz.symm.trans ?_⟩
  have := congrArg (ExteriorAlgebra.map g₁.symm.toLinearMap) e
  rwa [map_symm_map, map_symm_map] at this

include h₀ h₁ in
/-- **Extension to a larger disc at the stages of one rank.** -/
theorem isExtensionOf_ranked {e : relativeDetLine R J Γ ≃ₗ[R] relativeDetLine R JB ΓB}
    (he : IsExtensionOf π₀ π₁ e) (ω : relativeDetLine R J Γ) :
    LanglandsStatement.RankedDet.IsExtensionOf π₀ π₁ (ranked hJB (e ω).1) (ranked hJ ω.1) := by
  intro s m K hK hKs w hw x y hxy
  obtain ⟨K', hK', H⟩ := he.exists_isImage (ofStage hJ s)
  rw [relates_ranked_iff] at hxy ⊢
  have hr p : Module.rankAtStalk (R := R) (P₀ ⧸ K'.left) p = s.1.2 := by
    obtain ⟨g, -⟩ := bijective_of_isExtendedQuotient hK'.2.1
    rw [← s.2.2.1.2.2 p]
    exact congrFun (Module.rankAtStalk_eq_of_equiv g) p
  have h := CarriesImages.carries hK' (H ω) (x := x) (y := y) (by
    rw [← coe_map, ← coe_map]
    exact hxy)
  exact h.mul_ιMulti h₀ h₁ (e ω).2 (L' := ofStage hJB ⟨(K, s.1.2 + m), hK⟩)
    (fun p hp => hK'.mem h₀ (hK.1 hp) (hKs p hp)) hr hK.2.1.2.2
    fun i => hK'.mem h₀ (hw i).1 (hw i).2

end LanglandsStatement.RelativeDet
