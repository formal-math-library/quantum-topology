/-
The identities and the evaluations of the category of Moore and Tachikawa.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Relation
import Canon.FurtherTheorems.MooreTachikawa.Monoidal

/-!
# The identities and the evaluations of the category of Moore and Tachikawa

## Main results

* `FurtherTheorems.MooreTachikawa.HS.homMk_eq_id`: the identity of a group is its cotangent bundle and
  nothing else.
* `FurtherTheorems.MooreTachikawa.HS.homMk_eq_id_unit`: the identity of the trivial group is the point.
* `FurtherTheorems.MooreTachikawa.HS.homMk_toSource_eq_evaluation`: the evaluation is the identity with
  both groups at the source.
-/

noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra
open HamiltonianWitness (trivialGroup cotangentTrivialGroup)

namespace FurtherTheorems.MooreTachikawa

namespace Correspondence

variable {G H : ComplexAlgebraicGroup} {X Y : Correspondence G H}

/-- An isomorphism of correspondences is one whose graph the actions respect. -/
theorem isIsomorphism_iff_relates {e : X.carrier ≃ₐ[ℂ] Y.carrier} : X.IsIsomorphism Y e ↔
    (∀ a b, e (X.poisson.bracket a b) = Y.poisson.bracket (e a) (e b)) ∧
      (Relates (e · = ·) X.source Y.source ∧ Relates (e · = ·) X.target Y.target) ∧
        ∀ t a, e (X.scaling.act t a) = Y.scaling.act t (e a) :=
  ⟨fun h ↦ ⟨h.bracket, ⟨⟨fun g x _ hxy ↦ hxy ▸ h.source_act g x, h.source_comoment⟩,
    ⟨fun g x _ hxy ↦ hxy ▸ h.target_act g x, h.target_comoment⟩⟩, h.scaling_act⟩,
    fun h ↦ ⟨h.1, fun g _ ↦ h.2.1.1.act g rfl, fun g _ ↦ h.2.1.2.act g rfl, h.2.1.1.comoment,
      h.2.1.2.comoment, h.2.2⟩⟩

/-- Correspondences with both groups at the source are isomorphic exactly when they were. -/
theorem toSource_isomorphic_toSource : X.toSource.Isomorphic Y.toSource ↔ X.Isomorphic Y := by
  have key (e : X.carrier ≃ₐ[ℂ] Y.carrier) :
      Relates (e · = ·) (prodAction X.source X.target X.commutingActions)
        (prodAction Y.source Y.target Y.commutingActions) ↔
      Relates (e · = ·) X.source Y.source ∧ Relates (e · = ·) X.target Y.target := by
    rw [relates_prod_iff (isAdditive_algEquiv e), pullAction_inl_prodAction,
      pullAction_inl_prodAction, pullAction_inr_prodAction, pullAction_inr_prodAction]
  refine exists_congr fun e ↦ isIsomorphism_iff_relates.trans
    (Iff.trans (and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_)
      (isIsomorphism_iff_relates (X := X) (Y := Y) (e := e)).symm)
  exact (and_iff_left ⟨fun g x y h ↦ ((congrArg e (trivialAction_act _ g x)).trans h).trans
    (trivialAction_act _ g y).symm, fun ξ ↦ map_zero _⟩).trans (key e)

/-- A correspondence isomorphic to the cotangent bundle is the cotangent bundle. -/
theorem IsCotangent.of_isomorphic {C C' : Correspondence G G} (h : C.IsCotangent)
    (h' : C.Isomorphic C') : C'.IsCotangent := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  have hf' : ∀ x, (e.trans f).symm (f x) = e.symm x := fun x ↦ by simp
  refine ⟨e.trans f, ?_⟩
  constructor <;> intros <;> simp only [AlgEquiv.trans_apply, ← hf.bracket, ← hf.source_act,
    ← hf.target_act, ← hf.source_comoment, ← hf.target_comoment, ← hf.scaling_act, hf',
    he.bracket_base, he.bracket_fibre_base, he.bracket_fibre, he.source_base, he.source_fibre,
    he.target_base, he.target_fibre, he.source_comoment, he.target_comoment, he.scaling_base,
    he.scaling_fibre, map_zero, map_neg, map_smul]

end Correspondence

namespace HS

/-- The identities are the cotangent bundles. -/
theorem homMk_eq_id {G : HS} {C : Correspondence G.group G.group} :
    homMk C = 𝟙 G ↔ C.IsCotangent :=
  homMk_eq.trans ⟨fun h ↦ (isCotangent_cotangent G.group).of_isomorphic h.symm,
    fun h ↦ h.isomorphic (isCotangent_cotangent G.group)⟩

/-- The evaluation is the identity with both groups at the source. -/
theorem homMk_toSource_eq_evaluation {G : HS} {C : Correspondence G.group G.group} :
    homMk C.toSource = evaluation G ↔ homMk C = 𝟙 G :=
  homMk_eq.trans (Correspondence.toSource_isomorphic_toSource.trans homMk_eq.symm)

/-- An isomorphism of groups on both factors of a product. -/
theorem exists_prodMap {G H : ComplexAlgebraicGroup} (e : G.functions ≃ₐc[ℂ] H.functions) :
    ∃ θ : (prodGroup G G).functions ≃ₐc[ℂ] (prodGroup H H).functions,
      θ.toBialgHom = prodMap e.toBialgHom e.toBialgHom ∧
        θ.symm.toBialgHom = prodMap e.symm.toBialgHom e.symm.toBialgHom := by
  refine ⟨.ofBialgHom (prodMap e.toBialgHom e.toBialgHom)
    (prodMap e.symm.toBialgHom e.symm.toBialgHom)
    (prodGroup_ext (BialgHom.ext fun f ↦ ?_) (BialgHom.ext fun f ↦ ?_))
    (prodGroup_ext (BialgHom.ext fun f ↦ ?_) (BialgHom.ext fun f ↦ ?_)), rfl, rfl⟩ <;> simp

/-- Isomorphic groups have the same evaluation. -/
theorem tensorHom_comp_evaluation {G H : HS} (e : G.group.functions ≃ₐc[ℂ] H.group.functions) :
    ((ofIso e).hom ⊗ₘ (ofIso e).hom) ≫ evaluation H = evaluation G := by
  let C := ((cotangent H.group).pullSource e.symm.toBialgHom).pullTarget e.symm.toBialgHom
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ : (G ⊗ G).group.functions ≃ₐc[ℂ] (H ⊗ H).group.functions,
      θ.toBialgHom = prodMap e.toBialgHom e.toBialgHom ∧
        θ.symm.toBialgHom = prodMap e.symm.toBialgHom e.symm.toBialgHom := exists_prodMap e
  have h₁ : homMk C = 𝟙 G := by
    refine (homMk_ofHom _ _).symm.trans
      ((congrArg (· ≫ (ofIso e).inv) (ofHom_homMk e _).symm).trans ?_)
    exact (congrArg (· ≫ (ofIso e).inv) (Category.comp_id _)).trans (ofIso e).hom_inv_id
  have h₂ : ((ofIso e).hom ⊗ₘ (ofIso e).hom) ≫ evaluation H = homMk C.toSource := by
    refine (congrArg (· ≫ evaluation H) ((ofHom_tensorHom _ _).trans
      (congrArg ofHom hθ.symm))).trans ((ofHom_homMk θ _).trans (homMk_eq.2 ?_))
    rw [hθ']
    refine Correspondence.isomorphic_iff.2 (((Correspondence.toSource_toMoment _).trans
      (Correspondence.pullSource_toMoment _ _)).isomorphic
        (((Correspondence.pullSource_toMoment _ _).trans
          (Correspondence.pullTarget_toMoment _ _)).trans (Correspondence.toSource_toMoment _))
            (fun s ↦ ?_) fun r ↦ ?_)
    · exact Prod.ext (congrArg WithConv.toConv (AlgHom.ext fun f ↦
        congrArg s.1.ofConv (prodMap_fst _ _ f))) (congrArg WithConv.toConv (AlgHom.ext fun f ↦
          congrArg s.1.ofConv (prodMap_snd _ _ f)))
    · exact Prod.ext (PointDerivation.ext fun f ↦
        congrArg (PointDerivation.toForm ℂ _ r.1) (prodMap_fst _ _ f)) (PointDerivation.ext fun f ↦
          congrArg (PointDerivation.toForm ℂ _ r.1) (prodMap_snd _ _ f))
  exact h₂.trans (homMk_toSource_eq_evaluation.2 h₁)

/-- The identity of the trivial group is the point. -/
theorem homMk_eq_id_unit {T : Correspondence trivialGroup trivialGroup} :
    homMk T = 𝟙 (𝟙_ HS) ↔ Function.Bijective (algebraMap ℂ T.carrier) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, -⟩ := homMk_eq_id.1 h
    let e' := cotangentTrivialGroup.symm.trans e
    exact (funext fun r ↦ (AlgHomClass.commutes e' r).symm : ⇑(algebraMap ℂ T.carrier) = e') ▸
      e'.bijective
  · have h₁ : (homMk T : 𝟙_ HS ⟶ 𝟙_ HS) ▷ 𝟙_ HS ≫ (λ_ (𝟙_ HS)).hom = (λ_ (𝟙_ HS)).hom ≫ 𝟙 _ := by
      rw [← tensorHom_id]
      exact (homMk_ofHom _ _).trans ((homMk_eq.2 (Correspondence.trivial_prod
        (AlgEquiv.ofBijective (Algebra.ofId ℂ T.carrier) h).symm _)).trans (ofHom_homMk _ _).symm)
    rw [unitors_equal, MonoidalCategory.rightUnitor_naturality] at h₁
    exact (cancel_epi _).1 h₁

end HS

end FurtherTheorems.MooreTachikawa
