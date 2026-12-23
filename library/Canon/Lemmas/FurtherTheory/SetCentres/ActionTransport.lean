import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.InitialExtension

/-!
# Actions are transported along equivalences of algebras

Restriction of maps over a base along a monomorphism lifts natural equivalences (Lurie, *Higher
topos theory*, 2.4.6.5, over a base).  So an action on an algebra gives a naturally equivalent
action on every algebra that is naturally equivalent to it.

## Main results

* `FurtherTheory.SetCentres.exists_extension_of_areNaturallyEquivalentOver`
* `FurtherTheory.SetCentres.exists_action_of_equivalence`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat ChainFactorization MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace FurtherTheory.SetCentres

/-- A map that is naturally equivalent over the base to the restriction of `a` along a
monomorphism extends along it to a map that is naturally equivalent over the base to `a`. -/
theorem exists_extension_of_areNaturallyEquivalentOver {P Q V S : SSet.{u}} {q : V ⟶ S}
    [Quasicategory S] (i : P ⟶ Q) [Mono i] (a : Q ⟶ V) {b : P ⟶ V}
    (h : AreNaturallyEquivalentOver q (i ≫ a) b) :
    ∃ a' : Q ⟶ V, i ≫ a' = b ∧ AreNaturallyEquivalentOver q a a' := by
  have := h.innerFibration
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨H, h₀, h₁, hHq, hH⟩ := h.exists_invertibleTransformation
  let R := Subcomplex.range i
  let e := inv (Subcomplex.toRange i)
  have he : e ≫ i = R.ι := by simp [e, R]
  obtain ⟨G, hG, hG₀, hGq, hGc⟩ := exists_coCartesian_homotopy_extension (p := q) R
    (e ▷ Δ[1] ≫ H) a (fst Q Δ[1] ≫ a ≫ q) (by rw [ι₀_comp_assoc, h₀, ← he, Category.assoc])
    (by rw [Category.assoc, hHq, whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← he,
      Category.assoc, Category.assoc])
    (by rw [SSet.ι₀_fst_assoc])
    (fun k => by
      rw [lift_whiskerRight_assoc, SSet.const_comp]
      obtain ⟨I⟩ := (hH (e.app _ k)).nonempty_invStruct
      exact isCoCartesianEdge_of_isInvertibleEdge inferInstance (Edge.mk' _) ⟨I.ofEq rfl⟩)
    fun k _ => ⟨V.σ 0 (a.app _ k), δ_comp_σ_succ_apply (0 : Fin 1) _, by
      rw [σ_naturality_apply, component_fst_comp]
      rfl, isCoCartesianEdge_σ inferInstance _⟩
  refine ⟨ι₁ ≫ G, ?_, areNaturallyEquivalentOver_of_transformation G hG₀ rfl hGq fun k => ?_⟩
  · rw [← Subcomplex.toRange_ι i, Category.assoc, ← ι₁_comp_assoc, hG, ι₁_comp_assoc, h₁,
      IsIso.hom_inv_id_assoc]
  · obtain ⟨J⟩ := (hGc k).invStruct_of_degenerate (s := (a ≫ q).app _ k) (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hGq, component_fst_comp])
    exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩

/-- An action on an algebra gives a naturally equivalent action on every algebra that is naturally
equivalent to it. -/
theorem exists_action_of_equivalence {E V : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u})
    [IsSymmetricMonoidal q] {B B' : (FunTensor p q : SSet.{u}) _⦋0⦌}
    (F : (algebraActions p q B : SSet.{u}) _⦋0⦌)
    (h : AreNaturallyEquivalentOver q ((homVertexEquiv E V).symm B.1)
      ((homVertexEquiv E V).symm B'.1)) :
    ∃ F' : (algebraActions p q B' : SSet.{u}) _⦋0⦌,
      AreNaturallyEquivalentOver q ((homVertexEquiv _ V).symm F.1)
        ((homVertexEquiv _ V).symm F'.1) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have : Mono (moduleInclusion.{u} E) :=
    (SplitMono.mk (snd _ _) (lift_snd _ _) : SplitMono (moduleInclusion E)).mono
  have hF : moduleInclusion E ≫ (homVertexEquiv _ V).symm F.1 = (homVertexEquiv E V).symm B.1 := by
    rw [← homVertexEquiv_symm_pre_app, (vertex_mem_fibre_iff _ _ _).1 F.2.2]
  obtain ⟨a, ha, hFa⟩ := exists_extension_of_areNaturallyEquivalentOver (moduleInclusion E)
    ((homVertexEquiv _ V).symm F.1) (b := (homVertexEquiv E V).symm B'.1) (by rwa [hF])
  have hFq : (homVertexEquiv _ V).symm F.1 ≫ q = smashProj moduleEnvelope p := by
    rw [← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 F.2.1.1,
      Equiv.symm_apply_apply]
  refine ⟨⟨homVertexEquiv _ V a, ⟨(vertex_mem_fibre_iff _ _ _).2 ?_,
    (vertex_mem_fullSubcomplex_iff _).2 fun e e' he he' => ?_⟩,
      (vertex_mem_fibre_iff _ _ _).2 ?_⟩, by rwa [Equiv.symm_apply_apply]⟩
  · apply (homVertexEquiv _ NFin.{u}).symm.injective
    rw [homVertexEquiv_symm_map_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      CatTransfer.comp_eq_of_areNaturallyEquivalentOver hFa, hFq]
  · rw [Equiv.symm_apply_apply]
    exact (hFa.isCoCartesianEdge_app_iff hq (e, e')).1
      ((vertex_mem_fullSubcomplex_iff _).1 F.2.1.2 e e' he he')
  · apply (homVertexEquiv _ V).symm.injective
    rw [homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply, ha]

end FurtherTheory.SetCentres

end
