import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PerfectEquivalences
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineTimes
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FullyFaithfulLocal

/-!
# Full faithfulness of pullback from a prestack to its product with a contractible one

Let `Γ` be a prestack over a field of characteristic zero such that pullback of sheaves from the
point is fully faithful, for instance the de Rham prestack of the Ran space.  Over every affine
point of a prestack `W` the projection `W × Γ ⟶ W` is the projection from an affine prestack
times `Γ`, so pullback along it is fully faithful: contractibility holds over any base.

## Main results

* `isPerfectArtinStack_pathReplacement_spec`
* `LanglandsSpectral.full_and_faithful_sheafPullback_prodFst`
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- The path replacement of an affine point is a perfect Artin stack. -/
theorem isPerfectArtinStack_pathReplacement_spec {A : (animatedAlgebras k) _⦋0⦌}
    {V : Prestack k} (t : Spec A ⟶ V) : IsPerfectArtinStack (pathReplacement t) := by
  have := animatedAlgebras.quasicategory k
  let s : pathReplacement t ⟶ Spec A := fibreProduct.snd (𝟙 V) t
  have hs : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points s) :=
    InfinityCat.pathFibreProduct.trivialFibrations_snd_id t.hom V.property
  have : Quasicategory (pathReplacement t).points :=
    quasicategory_of_leftFibrations (pathReplacement t).property
  have : Quasicategory (Spec A).points := quasicategory_of_leftFibrations (Spec A).property
  refine isPerfectArtinStack_of_equivalence (pathReplacement.incl t)
    ((isEquivalence_of_trivialFibration (Hom.points s)
      fun _ => hs _ (MorphismProperty.monomorphisms.infer_property _)).of_comp_right ?_)
    (isPerfectArtinStack_spec A)
  exact (congrArg InfinityCat.IsEquivalence (congrArg (fun m : Spec A ⟶ Spec A => Hom.points m)
    (pathReplacement.incl_snd t))).mpr (isEquivalence_of_isIso (𝟙 (Spec A).points))

omit [CharZero k] in
/-- Over a point `t` of `W` the projection of a product with `Γ` is the projection of the product
of the path replacement with `Γ`. -/
theorem exists_iso_toPathReplacement {W Γ U : Prestack k} (t : U ⟶ W) :
    ∃ c : fibreProduct (prod.fst W Γ) t ⟶ prod (pathReplacement t) Γ, IsIso c ∧
      c ≫ prod.fst (pathReplacement t) Γ = fibreProduct.toPathReplacement (prod.fst W Γ) t := by
  let τ := fibreProduct.toPathReplacement (prod.fst W Γ) t
  let c := prod.lift τ (fibreProduct.fst (prod.fst W Γ) t ≫ prod.snd W Γ)
  refine ⟨c, ?_, Prestack.prod.lift_fst _ _⟩
  have h₁ := isPullback_points_toPathReplacement (g := prod.fst W Γ) (f := t)
  have h₂ : IsPullback (Hom.points (prod.fst W Γ)) (Hom.points (prod.snd W Γ)) W.proj Γ.proj :=
    IsPullback.of_hasPullback W.proj Γ.proj
  have h₃ := h₁.flip.paste_horiz h₂.flip
  rw [Hom.points_proj] at h₃
  have h₄ : IsPullback (Hom.points (prod.snd (pathReplacement t) Γ))
      (Hom.points (prod.fst (pathReplacement t) Γ)) Γ.proj (pathReplacement t).proj :=
    (IsPullback.of_hasPullback (pathReplacement t).proj Γ.proj).flip
  have hc : Hom.points c = (h₃.isoIsPullback _ _ h₄).hom := by
    refine h₄.hom_ext ?_ ?_
    · rw [IsPullback.isoIsPullback_hom_fst]
      exact (congrArg (fun m : fibreProduct (prod.fst W Γ) t ⟶ Γ => Hom.points m)
        (Prestack.prod.lift_snd τ _) :)
    · rw [IsPullback.isoIsPullback_hom_snd]
      exact (congrArg (fun m : fibreProduct (prod.fst W Γ) t ⟶ pathReplacement t => Hom.points m)
        (Prestack.prod.lift_fst τ _) :)
  have : IsIso ((Over.forget _).map c.hom) := (congrArg IsIso hc).mpr (Iso.isIso_hom _)
  have : IsIso c.hom := isIso_of_reflects_iso c.hom (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map c) := this
  exact isIso_of_fully_faithful (ObjectProperty.ι _) c

/-- **Contractibility over any base**: if pullback of sheaves from the point to `Γ` is fully
faithful, then so is pullback along `W × Γ ⟶ W` for every prestack `W`. -/
theorem full_and_faithful_sheafPullback_prodFst (W Γ : Prestack k)
    [(sheafPullback (toPoint Γ)).Full] [(sheafPullback (toPoint Γ)).Faithful] :
    (sheafPullback (prod.fst W Γ)).Full ∧ (sheafPullback (prod.fst W Γ)).Faithful := by
  refine full_and_faithful_sheafPullback_of_forall_spec _ fun A t => ?_
  obtain ⟨c, _, hc⟩ := exists_iso_toPathReplacement (Γ := Γ) t
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_prodFst_pathReplacement t
    (isPerfectArtinStack_pathReplacement_spec t) (Γ := Γ)
  have : (sheafPullback c).IsEquivalence :=
    have : IsIso (underlyingPullback c) := ⟨underlyingPullback (inv c),
      by rw [← underlyingPullback_comp, IsIso.inv_hom_id, underlyingPullback_id],
      by rw [← underlyingPullback_comp, IsIso.hom_inv_id, underlyingPullback_id]⟩
    have : Quasicategory (QCoh (prod (pathReplacement t) Γ) : SSet.{u + 1}) :=
      (isStableCategory_qcoh _).quasicategory
    InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_of_isIso (underlyingPullback c))
  rw [← hc, sheafPullback_comp]
  exact ⟨inferInstance, inferInstance⟩

end LanglandsSpectral

end
