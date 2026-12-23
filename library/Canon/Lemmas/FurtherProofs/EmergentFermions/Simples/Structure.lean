import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.Lemmas.HigherFusion.FusionTwo.RegularSplitting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.Fermion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.Lines

/-!
# The simple objects of a fusion 2-category with point particles `sVec`

In a fusion 2-category with point particles `sVec` the classes of simple objects form a finite group
with a central element `c` of order two. The component of a simple object `X` consists of `X` and
`c X`, and there is one simple 1-morphism from `X` to `c X`.

## Main results

* `FurtherProofs.EmergentFermions.exists_group_of_lines`
-/

universe w₀ w v u

open CategoryTheory Bicategory TensorCat HigherFusion HigherFusion.Reduction

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- A category monoidally equivalent to the representations of a finite group has a braiding with
which it is Tannakian. -/
theorem exists_isTannakian {k : Type w₀} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {G : Type w₀} [Group G] [Finite G] (e : C ≌ FDRep k G)
    [e.functor.Monoidal] [e.functor.Linear k] : ∃ _ : BraidedCategory C, IsTannakian k C := by
  let _ := BraidedCategory.ofFullyFaithful e.functor
  exact ⟨inferInstance, G, inferInstance, inferInstance, e, braidedOfFullyFaithful e.functor,
    inferInstance⟩

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}
  {k : Type w₀} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] (hC : IsFusionTwoCategory k M) [IsAlgClosed k]
  [CharZero k] (θ : M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit)
  (hA : letI := UnitBraiding.endSwapBraided M.tensorUnit θ
    IsCompletelyAnisotropic k (EndMonoidal M.tensorUnit.unit))

omit [IsAlgClosed k] [CharZero k] in
variable (k) in
include k in
/-- Equivalent objects have nonzero 1-morphisms between them together. -/
theorem exists_not_isZero_of_equivalent {X X' Y Y' : B} (hX : Equivalent B X X')
    (hY : Equivalent B Y Y') :
    (∃ f : X ⟶ Y, ¬Limits.IsZero f) → ∃ f : X' ⟶ Y', ¬Limits.IsZero f := by
  rintro ⟨f, hf⟩
  obtain ⟨e, e', ⟨η⟩, -⟩ := hX
  obtain ⟨u, u', ⟨ε⟩, -⟩ := hY
  refine ⟨e' ≫ f ≫ u, fun h => hf ?_⟩
  exact (isZero_comp_left k (isZero_comp_right k e h) u').of_iso ((ρ_ f).symm ≪≫
    whiskerLeftIso f ε ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ((λ_ _).symm ≪≫
      whiskerRightIso η _ ≪≫ α_ _ _ _) u')

include hC hA

/-- With completely anisotropic line operators the tensor product of two simple objects is
simple. -/
theorem simple_tensorObj_of_anisotropic (X Y : B) [Simple (𝟙 X)] [Simple (𝟙 Y)] :
    Simple (𝟙 (M.tensorObj X Y)) := by
  obtain ⟨Z, -, h, h'⟩ := exists_inverse_of_completelyAnisotropic hC θ hA Y
  have := isEquivalence_tensorRightBy M (equivalent_symm h') (equivalent_symm h) X X
  have : Simple (M.tensorHom (𝟙 X) (𝟙 Y)) :=
    simple_obj ((tensorRightBy M.toTensorAssociator Y).mapFunctor X X) (𝟙 X)
  exact Simple.of_iso (M.tensorIdIso X Y).symm

/-- A 1-morphism that is not zero stays so when it is tensored with a simple object on the right. -/
theorem not_isZero_tensorHom_id {X Y : B} {f : X ⟶ Y} (hf : ¬Limits.IsZero f) (Z : B)
    [Simple (𝟙 Z)] : ¬Limits.IsZero (M.tensorHom f (𝟙 Z)) := by
  obtain ⟨W, -, h, h'⟩ := exists_inverse_of_completelyAnisotropic hC θ hA Z
  have := isEquivalence_tensorRightBy M (equivalent_symm h') (equivalent_symm h) X Y
  let E := ((tensorRightBy M.toTensorAssociator Z).mapFunctor X Y).asEquivalence
  exact fun h0 => hf ((E.inverse.map_isZero h0).of_iso (E.unitIso.app f))

/-- A 1-morphism that is not zero stays so when it is tensored with a simple object on the left. -/
theorem not_isZero_id_tensorHom {X Y : B} {f : X ⟶ Y} (hf : ¬Limits.IsZero f) (Z : B)
    [Simple (𝟙 Z)] : ¬Limits.IsZero (M.tensorHom (𝟙 Z) f) := by
  obtain ⟨W, -, h, h'⟩ := exists_inverse_of_completelyAnisotropic hC θ hA Z
  have := isEquivalence_tensorLeftBy M (equivalent_symm h') (equivalent_symm h) X Y
  let E := ((tensorLeftBy M.toTensorAssociator Z).mapFunctor X Y).asEquivalence
  exact fun h0 => hf ((E.inverse.map_isZero h0).of_iso (E.unitIso.app f))

/-- **The simple objects of a fusion 2-category with two lines.** If the endomorphisms of the unit
are completely anisotropic and, with another braiding, Tannakian, and every simple object has two
lines, then the classes of simple objects form a finite group `K` with a central element `c` of
order two, such that there are nonzero 1-morphisms from the object of `g` exactly to those of `g`
and `c * g`; some simple 1-morphism to the latter absorbs the lines. -/
theorem exists_group_of_lines (L : LineFamily B)
    (hT : ∃ _ : BraidedCategory (EndMonoidal M.tensorUnit.unit),
      IsTannakian k (EndMonoidal M.tensorUnit.unit)) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (X : K → B) (c : K),
      (∀ g, Simple (𝟙 (X g))) ∧ (∀ g h, Equivalent B (X g) (X h) → g = h) ∧
      (∀ Y, Simple (𝟙 Y) → ∃ g, Equivalent B Y (X g)) ∧
      (∀ g h, Equivalent B (M.tensorObj (X g) (X h)) (X (g * h))) ∧
      Equivalent B M.tensorUnit.unit (X 1) ∧ c ≠ 1 ∧ c * c = 1 ∧ (∀ g, g * c = c * g) ∧
      (∀ g h, (∃ f : X g ⟶ X h, ¬Limits.IsZero f) ↔ h = g ∨ h = c * g) ∧
      ∀ g, ∃ σ : X g ⟶ X (c * g), Simple σ ∧ L.Absorbs σ := by
  have hB := hC.isFiniteSemisimpleTwoCategory
  have := hC.simple_unit
  obtain ⟨G, _, _, X, h1, h2, h3, h4, h5⟩ := exists_group_of_inverses M
    hB.finite_equivalenceClasses hC.simple_unit
    (fun X Y _ _ => simple_tensorObj_of_anisotropic hC θ hA X Y) fun X _ =>
      (exists_inverse_of_completelyAnisotropic hC θ hA X).imp fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨_, hT⟩ := hT
  obtain ⟨b, l, hl, hl'⟩ := exists_splitting_of_isTannakian hB hT
  obtain ⟨c₀, hc₀, σ₀, hσ₀, hσ₀'⟩ := L.exists_absorbs hB hl hl'
  obtain ⟨c, hc⟩ := h3 c₀ hc₀
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact L.not_equivalent_of_absorbs hB hσ₀' (equivalent_trans h5 (equivalent_symm hc))
  have hl (g : G) : ∃ f : X g ⟶ X (c * g), ¬Limits.IsZero f := by
    have := h1 g
    refine exists_not_isZero_of_equivalent k (equivalent_symm ⟨M.lInv (X g), M.tensorUnit.lApp _,
      ⟨(M.lInvHomId _).symm⟩, ⟨(lHomInvId M _).symm⟩⟩) (equivalent_trans (equivalent_tensor M hc
        (equivalent_refl (X g))) (h4 c g)) ⟨M.tensorHom σ₀ (𝟙 (X g)), ?_⟩
    exact not_isZero_tensorHom_id hC θ hA (Simple.not_isZero σ₀) _
  have hr (g : G) : ∃ f : X g ⟶ X (g * c), ¬Limits.IsZero f := by
    have := h1 g
    refine exists_not_isZero_of_equivalent k (equivalent_symm ⟨M.rInv (X g), M.tensorUnit.rApp _,
      ⟨(M.rInvHomId _).symm⟩, ⟨M.rHomInvId _⟩⟩) (equivalent_trans (equivalent_tensor M
        (equivalent_refl (X g)) hc) (h4 g c)) ⟨M.tensorHom (𝟙 (X g)) σ₀, ?_⟩
    exact not_isZero_id_tensorHom hC θ hA (Simple.not_isZero σ₀) _
  have hσ (g : G) : ∃ σ : X g ⟶ X (c * g), Simple σ ∧ L.Absorbs σ := by
    have := h1 g
    have := h1 (c * g)
    have := (hB.isFiniteSemisimple (X g) (X (c * g))).1
    obtain ⟨f, hf⟩ := hl g
    obtain ⟨σ, hσ, -⟩ := exists_simple_retract hf
    exact ⟨σ, hσ, (L.isEquivalence_or_absorbs hB σ).resolve_left fun h =>
      hc1 (mul_eq_right.1 (h2 _ _ ⟨σ, h⟩).symm)⟩
  have key (g h : G) (hf : ∃ f : X g ⟶ X h, ¬Limits.IsZero f) : h = g ∨ h = c * g := by
    have := h1 g
    have := h1 h
    have := h1 (c * g)
    obtain ⟨σ, _, hσ⟩ := hσ g
    obtain ⟨f, hf⟩ := hf
    exact (L.equivalent_or_equivalent hB hσ hf).imp (fun h => (h2 _ _ h).symm)
      fun h => (h2 _ _ h).symm
  have hcc : c * c = 1 := by
    have := h1 (c * 1)
    obtain ⟨σ, _, -⟩ := hσ 1
    obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hB.hasAdjoints σ
    have h := key _ _ ⟨r, not_isZero_of_adjoint hB adj (Simple.not_isZero σ)⟩
    rw [mul_one] at h
    exact (h.resolve_left fun h => hc1 h.symm).symm
  have hcen (g : G) : g * c = c * g :=
    (key _ _ (hr g)).resolve_left fun h => hc1 (mul_eq_left.1 h)
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  refine ⟨Shrink.{0} G, inferInstance, inferInstance, fun g => X (e g), e.symm c, fun g => h1 _,
    fun g h hgh => e.injective (h2 _ _ hgh), fun Y hY => ?_, fun g h => ?_, ?_, ?_, ?_, fun g => ?_,
    fun g h => ?_, fun g => ?_⟩
  · obtain ⟨g, hg⟩ := h3 Y hY
    refine ⟨e.symm g, ?_⟩
    rwa [← e.apply_symm_apply g] at hg
  · beta_reduce
    rw [map_mul]
    exact h4 _ _
  · beta_reduce
    rwa [map_one]
  · exact fun h => hc1 (by rw [← e.apply_symm_apply c, h, map_one])
  · rw [← map_mul, hcc, map_one]
  · exact e.injective (by rw [map_mul, map_mul, e.apply_symm_apply, hcen])
  · refine ⟨fun hf => (key _ _ hf).imp (fun h => e.injective h) fun h => e.injective ?_, ?_⟩
    · rw [map_mul, e.apply_symm_apply, h]
    · have := h1 (e g)
      rintro (rfl | rfl)
      · exact ⟨𝟙 _, Simple.not_isZero _⟩
      · beta_reduce
        rw [map_mul, e.apply_symm_apply]
        exact hl _
  · beta_reduce
    rw [map_mul, e.apply_symm_apply]
    exact hσ _

end FurtherProofs.EmergentFermions

end
