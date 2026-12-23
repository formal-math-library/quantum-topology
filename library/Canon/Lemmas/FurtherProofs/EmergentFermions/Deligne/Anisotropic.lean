/-
The super fibre functor of a completely anisotropic symmetric fusion category.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.SuperVector
import Canon.Lemmas.TensorCat.GlobalDimOne
import Canon.Lemmas.TensorCat.RelativeCenter
import Canon.Lemmas.TensorCat.SymmetricAnisotropic
import Canon.Lemmas.TensorCat.WittGroup.FermionEmbedding

/-!
# Completely anisotropic symmetric fusion categories have a super fibre functor

* `FurtherProofs.EmergentFermions.forall_iso_unit_or_isBraidedEquivalent`: a symmetric fusion
  category in which every connected étale algebra is the unit object has no simple object but the
  unit, or is the category of super vector spaces.
* `FurtherProofs.EmergentFermions.exists_isSuperFibre_of_anisotropic`: a symmetric fusion
  category in which every connected étale algebra is the unit object has a super fibre functor
  whose parity is `-1` on the simple objects other than the unit.
-/

open CategoryTheory MonoidalCategory TensorCat Limits

universe v u

namespace FurtherProofs.EmergentFermions

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] {S : Type u} [Category.{v} S]
  [Preadditive S] [Linear k S] [MonoidalCategory S] [BraidedCategory S] [IsFusion k S]

omit [IsAlgClosed k] in
/-- Finite dimensional vector spaces have a super fibre functor with trivial parity. -/
theorem isSuperFibre_fgModuleCat :
    IsSuperFibre k (ModuleCat.isFG k).ι (𝟙 (𝟭 (FGModuleCat.{v} k))) where
  additive := inferInstance
  linear := inferInstance
  faithful := inferInstance
  finite X := X.property
  isMonoidal := inferInstance
  comp_self := Category.comp_id _
  braided X Y := by
    have h : signTwist k ((𝟙 (𝟭 (FGModuleCat.{v} k)) : 𝟭 _ ⟶ 𝟭 _).app X)
        ((𝟙 (𝟭 (FGModuleCat.{v} k)) : 𝟭 _ ⟶ 𝟭 _).app Y) = 𝟙 (X ⊗ Y) := signTwist_id_left (𝟙 Y)
    rw [h, Category.id_comp]
    exact Functor.LaxBraided.braided X Y

/-- **A completely anisotropic symmetric fusion category is that of vector spaces or of super vector
spaces.** -/
theorem forall_iso_unit_or_isBraidedEquivalent (hsym : ∀ X Y : S, Centralize X Y)
    (hA : ∀ (B : S) [MonObj B], IsCondensable k B → Nonempty (B ≅ 𝟙_ S)) :
    (∀ X : S, Simple X → Nonempty (X ≅ 𝟙_ S)) ∨ IsBraidedEquivalent k (SuperVec k).1 S := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  by_cases h1 : ∀ X : S, Simple X → Nonempty (X ≅ 𝟙_ S)
  · exact Or.inl h1
  obtain ⟨ψ, hψ, hψ1⟩ : ∃ ψ : S, Simple ψ ∧ ¬ Nonempty (ψ ≅ 𝟙_ S) := by
    by_contra h
    exact h1 fun X hX => by_contra fun h' => h ⟨X, hX, h'⟩
  have hinv : IsInvertible ψ := isInvertible_of_symmetric_of_anisotropic k hsym hA ψ
  have hβ : (β_ ψ ψ).hom = (-1 : k) • 𝟙 (ψ ⊗ ψ) := by
    have := hinv.simple_tensor_left k ψ
    obtain ⟨c, hc⟩ :=
      IsLocallyFinite.exists_eq_smul_id_of_simple k (ψ ⊗ ψ) inferInstance (β_ ψ ψ).hom
    have hcc : c * c = 1 := by
      have h : (c * c - 1) • 𝟙 (ψ ⊗ ψ) = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        refine Eq.trans ?_ (hsym ψ ψ)
        rw [hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right (id_nonzero _))
    obtain rfl | rfl := mul_self_eq_one_iff.1 hcc
    · exact absurd (nonempty_iso_unit_of_braiding_eq_id k hsym hA hinv
        (by rw [hc, one_smul])) hψ1
    · exact hc
  have hψψ : Nonempty (ψ ⊗ ψ ≅ 𝟙_ S) := by
    refine nonempty_iso_unit_of_braiding_eq_id k hsym hA (hinv.tensor hinv) ?_
    rw [braiding_tensor_self_of_smul hβ hβ (m := 1) (by rw [one_smul]; exact hsym ψ ψ)]
    simp
  obtain ⟨s, _, hsa, hsl, hsf, hsf', hs⟩ := exists_superVec_embedding k hψ
    (not_nonempty_iff.1 hψ1) hψψ hβ fun Y hY _ => by
      by_cases hY1 : Nonempty (Y ≅ 𝟙_ S)
      · exact Or.inl hY1
      · exact Or.inr (nonempty_iso_of_symmetric_of_anisotropic k hsym hA Y ψ hY1 hψ1)
  have : s.EssSurj := ⟨fun X => hs X fun Y _ => hsym X Y⟩
  have hse : s.IsEquivalence := { }
  exact Or.inr ⟨s, inferInstance, IsTensorFunctor.of_isEquivalence s, hse⟩

/-- **Completely anisotropic symmetric fusion categories have a super fibre functor.** -/
theorem exists_isSuperFibre_of_anisotropic (hsym : ∀ X Y : S, Centralize X Y)
    (hA : ∀ (B : S) [MonObj B], IsCondensable k B → Nonempty (B ≅ 𝟙_ S)) :
    ∃ (V : S ⥤ ModuleCat.{v} k) (_ : V.Monoidal) (π : 𝟭 S ⟶ 𝟭 S), IsSuperFibre k V π ∧
      ∀ X : S, Simple X → ¬ Nonempty (X ≅ 𝟙_ S) → π.app X = -𝟙 X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  obtain h1 | h1 := forall_iso_unit_or_isBraidedEquivalent k hsym hA
  · have : HasFiniteBiproducts S := IsLocallyFinite.hasFiniteBiproducts k S
    have hunit : Function.Bijective fun a : k => a • 𝟙 (𝟙_ S) := by
      have e : (fun a : k => a • 𝟙 (𝟙_ S)) = algebraMap k (End (𝟙_ S)) := by
        funext a
        rw [Algebra.algebraMap_eq_smul_one]
        rfl
      rw [e]
      exact IsFusion.unit_end
    obtain ⟨F, _, hF, hFe⟩ := isBraidedEquivalent_fgModuleCat_of_unit hunit
      (exists_sum_comp_eq_id_of_forall_iso_unit k h1)
    have := hF.additive
    have := hF.linear
    obtain ⟨θ, -, hθ⟩ := (isSuperFibre_fgModuleCat k).comp F fun X => ⟨𝟙 X, F.map_id X⟩
    exact ⟨F ⋙ (ModuleCat.isFG k).ι, inferInstance, θ, hθ, fun X hX h => absurd (h1 X hX) h⟩
  · obtain ⟨F, _, hF, hFe⟩ := h1.symm
    have := hF.additive
    have := hF.linear
    obtain ⟨V, _, π, hV, hπ⟩ := exists_superVec_fibre k
    obtain ⟨θ, hθ, hVθ⟩ := hV.comp F fun X => F.map_surjective _
    refine ⟨F ⋙ V, inferInstance, θ, hVθ, fun X hX hX1 => F.map_injective ((hθ X).trans ?_)⟩
    obtain ⟨J, _, p₀, i₀, p₁, i₁, hd⟩ := (SuperVec.pointData k).decomp (F.obj X)
    have := IsLocallyFinite.hasKernels k S
    have : Simple (𝟙_ S) := IsFusion.simple_unit k S
    -- the maps to the unit object are zero, and the parity of the odd line is `-1`
    have h0 (j : J) : p₀ j = 0 := by
      by_contra h
      have h2 : F.preimage (p₀ j ≫ Functor.LaxMonoidal.ε F) ≠ 0 := fun h' => h (by
        rw [← cancel_mono (Functor.LaxMonoidal.ε F), ← F.map_preimage (p₀ j ≫ _), h', F.map_zero,
          zero_comp])
      have := isIso_of_hom_simple h2
      exact hX1 ⟨asIso (F.preimage (p₀ j ≫ Functor.LaxMonoidal.ε F))⟩
    have h1 (j : J) : i₁ j ≫ π.app (F.obj X) = -i₁ j := (π.naturality (i₁ j)).trans
      ((congrArg (· ≫ i₁ j) hπ).trans ((Preadditive.neg_comp _ _).trans
        (congrArg Neg.neg (Category.id_comp _))))
    have h2 : 𝟙 (F.obj X) ≫ π.app (F.obj X) = -𝟙 (F.obj X) := by
      rw [hd, Preadditive.sum_comp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h0, zero_comp, zero_add, Category.assoc, h1, Preadditive.comp_neg]
    exact (Category.id_comp _).symm.trans
      (h2.trans ((congrArg Neg.neg (F.map_id X).symm).trans F.map_neg.symm))

end FurtherProofs.EmergentFermions
