import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ComparisonCochain
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Relabel

/-!
# Comparisons of tensor products from cochains

A homomorphism of groups that keeps the central involution gives a functor between the deloopings of
a fermion. Let `charge` assign a bit to two elements of the first group. The involution may change
it only in the second variable, there by a function `twist` of the first one. Then the functor has a
comparison of the tensor products whose components are the lines of the charge. The 1-morphisms of
the first variable cross them by the braiding, and those of the second one absorb fermions with the
twist.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDelooping.comparison`: the comparison.
-/

universe w' w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K} {K' : Type w'} [Group K']
  {c' : CentralInvolution K'}

namespace FermionDelooping

open StepDelooping

variable (P : LineCrossing F) (φ : K →* K') (hφ : φ c.elt = c'.elt) (r : ComparisonCochain c)
  {k k' k'' l l' l'' : FermionDelooping F c}

theorem carries_comparison (f : Hom k k') (g : Hom l l') (hz : ¬ IsZero (f.obj ⊗ g.obj)) :
    F.Carries (r.twist k.elt) g.obj (r.charge k'.elt l'.elt) (r.charge k.elt l.elt) := by
  obtain hf | ⟨e, -, hf⟩ := f.isStep
  · exact absurd (isZero_tensor_left hf _) hz
  obtain hg | ⟨e', h, hg⟩ := g.isStep
  · exact .inl hg
  · exact .inr ⟨e', h, by rw [hf, hg, r.charge_shift]⟩

theorem twist_comparison (f : Hom k k') (g : Hom l l') (hz : ¬ IsZero (f.obj ⊗ g.obj)) :
    r.twist k'.elt = r.twist k.elt := by
  obtain hf | ⟨e, -, hf⟩ := f.isStep
  · exact absurd (isZero_tensor_left hf _) hz
  · rw [hf, r.twist_shift]

open Classical in
/-- The naturality of the comparison: the first variable crosses its components by the braiding,
the second one with the twist. -/
noncomputable def comparisonSquare (f : Hom k k') (g : Hom l l') :
    (f.obj ⊗ g.obj) ⊗ F.line (r.charge k'.elt l'.elt) ≅
      F.line (r.charge k.elt l.elt) ⊗ (f.obj ⊗ g.obj) :=
  if hz : IsZero (f.obj ⊗ g.obj) then (isZero_tensor_left hz _).iso (isZero_tensor_right _ hz)
  else crossTensor (β_ f.obj _) (P.cross (r.twist k.elt) g.obj (carries_comparison r f g hz))

theorem comparisonSquare_natural {f f' : Hom k k'} {g g' : Hom l l'} (η : f.obj ⟶ f'.obj)
    (θ : g.obj ⟶ g'.obj) :
    Slides (η ⊗ₘ θ) (η ⊗ₘ θ) (comparisonSquare P r f g) (comparisonSquare P r f' g') := by
  by_cases hz : IsZero (f.obj ⊗ g.obj)
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  by_cases hz' : IsZero (f'.obj ⊗ g'.obj)
  · exact (isZero_tensor_right _ hz').eq_of_tgt _ _
  rw [comparisonSquare, comparisonSquare, dif_neg hz, dif_neg hz']
  exact Slides.tensor (BraidedCategory.braiding_naturality_left η _) (P.cross_natural θ _ _)

theorem comparisonSquare_comp (f : Hom k k') (f' : Hom k' k'') (g : Hom l l') (g' : Hom l' l'') :
    Slides (tensorμ f.obj f'.obj g.obj g'.obj) (tensorμ f.obj f'.obj g.obj g'.obj)
      (comparisonSquare P r ⟨f.obj ⊗ f'.obj, (F.steps c).comp f.isStep f'.isStep⟩
        ⟨g.obj ⊗ g'.obj, (F.steps c).comp g.isStep g'.isStep⟩)
      (crossTensor (comparisonSquare P r f g) (comparisonSquare P r f' g')) := by
  by_cases hz : IsZero ((f.obj ⊗ f'.obj) ⊗ (g.obj ⊗ g'.obj))
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  have e := interchange f.obj f'.obj g.obj g'.obj
  have hf : ¬ IsZero (f.obj ⊗ g.obj) := fun hf => hz ((isZero_tensor_left hf _).of_iso e)
  have hf' : ¬ IsZero (f'.obj ⊗ g'.obj) := fun hf' => hz ((isZero_tensor_right _ hf').of_iso e)
  have hb := twist_comparison r f g hf
  have hc := carries_comparison r f' g' hf'
  rw [comparisonSquare, comparisonSquare, comparisonSquare, dif_neg hz, dif_neg hf, dif_neg hf',
    braiding_tensor_left, P.cross_tensor (carries_comparison r f g hf) (hb ▸ hc),
    P.cross_congr hb hc (hb ▸ hc)]
  exact Slides.tensorμ _

theorem comparisonSquare_id (k l : FermionDelooping F c) :
    Slides (λ_ (𝟙_ M)).hom (λ_ (𝟙_ M)).hom
      (comparisonSquare P r ⟨𝟙_ M, (F.steps c).unit k.elt⟩ ⟨𝟙_ M, (F.steps c).unit l.elt⟩)
      (λ_ _ ≪≫ (ρ_ _).symm) := by
  by_cases hz : IsZero (𝟙_ M ⊗ 𝟙_ M)
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  rw [comparisonSquare, dif_neg hz, P.cross_unit]
  unfold Slides
  simp only [Iso.trans_hom, crossTensor_hom, braiding_tensorUnit_left, Iso.symm_hom]
  monoidal

/-- **The comparison of the tensor products.** -/
noncomputable def comparisonTrans : ((relabel F φ hφ).prod (relabel F φ hφ)).comp
    (tensor (F.steps c')) ⟶ (tensor (F.steps c)).comp (relabel F φ hφ) where
  app k := (⟨F.line (r.charge k.1.elt k.2.elt), isStep_line (φ.map_mul _ _) _⟩ : Hom _ _)
  naturality f := homIso (comparisonSquare P r f.1 f.2)
  naturality_naturality η := comparisonSquare_natural P r η.1 η.2
  naturality_id k := by
    refine Eq.trans (congrArg (fun z => (comparisonSquare P r ⟨𝟙_ M, (F.steps c).unit k.1.elt⟩
      ⟨𝟙_ M, (F.steps c).unit k.2.elt⟩).hom ≫ _ ◁ z) (Category.comp_id (obj := M) _))
      ((comparisonSquare_id P r k.1 k.2).symm.trans (congrArg (· ▷ _ ≫ _) ?_))
    change _ = (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (λ_ (𝟙_ M)).hom
    simp
  naturality_comp {k k' k''} f g := by
    have h := comparisonSquare_comp P r f.1 g.1 f.2 g.2
    unfold Slides at h
    rw [crossTensor_hom] at h
    refine Eq.trans ?_ (h.symm.trans (congrArg (· ▷ F.line _ ≫ _) (Eq.symm ?_)))
    · exact congrArg (fun z => (comparisonSquare P r ⟨_, _⟩ ⟨_, _⟩).hom ≫ _ ◁ z)
        (Category.comp_id (obj := M) _)
    · change (𝟙 (Hom.obj f.1 ⊗ Hom.obj g.1) ⊗ₘ 𝟙 (Hom.obj f.2 ⊗ Hom.obj g.2)) ≫ tensorμ _ _ _ _ = _
      rw [id_tensorHom_id, Category.id_comp]

theorem isPseudonaturalEquivalence_comparisonTrans :
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence (comparisonTrans P φ hφ r) := by
  intro k
  let e := r.charge k.1.elt k.2.elt
  let i : F.line e ⊗ F.line e ≅ 𝟙_ M := F.mul (CharTwo.add_self_eq_zero e) ≪≫ F.unit.symm
  exact ⟨.mkOfAdjointifyCounit (g := (⟨F.line e, isStep_line (φ.map_mul _ _).symm e⟩ : Hom _ _))
    (homIso i.symm) (homIso i), rfl⟩

/-- The comparison as an equivalence. -/
noncomputable def comparison : Bicategory.Equivalence
    (((relabel F φ hφ).prod (relabel F φ hφ)).comp (tensor (F.steps c')))
      ((tensor (F.steps c)).comp (relabel F φ hφ)) :=
  StatementNotions.equivalenceOfTrans (comparisonTrans P φ hφ r)
    (isPseudonaturalEquivalence_comparisonTrans P φ hφ r)

end FermionDelooping

end FurtherProofs.EmergentFermions
