import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCover
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.LanglandsTheory.Family.LocallyCoCartesianOfFills

/-!
# Two locally coCartesian edges with one start over one edge

Of two edges over the same edge with the same start, one locally coCartesian and the other filling
the horns over its image, the second followed by an invertible edge in the fibre over the end is
the first.

## Main results

* `LanglandsTheory.exists_triangle_of_locallyCoCartesian`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat

noncomputable section

namespace LanglandsTheory

variable {X S : SSet.{u}} {q : X ⟶ S}

/-- An edge that fills the horns over its image is coCartesian in the pullback along any name of
its image. -/
theorem exists_edge_over_of_fills {e : X _⦋1⦌} (h : FillsHornsOverEdge q e) (a : S _⦋1⦌)
    (ha : q.app _ e = a) :
    ∃ E : (pullback q (SSet.yonedaEquiv.symm a)) _⦋1⦌,
      (pullback.fst q _).app _ E = e ∧
      (pullback.snd q _).app _ E = SSet.yonedaEquiv (𝟙 Δ[1]) ∧
      IsCoCartesianEdge (pullback.snd q (SSet.yonedaEquiv.symm a)) E := by
  subst ha
  refine ⟨edgeOverImage q e, ?_, ?_, isLocallyCoCartesianEdge_of_fillsHornsOverEdge h⟩
  · rw [edgeOverImage, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [edgeOverImage, ← SSet.yonedaEquiv_comp, pullback.lift_snd]

/-- **Two locally coCartesian edges with one start over one edge differ by an invertible edge of
the fibre over the end.** -/
theorem exists_triangle_of_locallyCoCartesian [InnerFibration q] {e e' : X _⦋1⦌}
    (he : IsLocallyCoCartesianEdge q e) (he' : FillsHornsOverEdge q e')
    (hq : q.app _ e' = q.app _ e) (hs : X.δ 1 e' = X.δ 1 e) :
    ∃ (t : X _⦋2⦌) (x y : (fibre q (S.δ 0 (q.app _ e)) : SSet.{u}) _⦋0⦌) (g : Edge x y),
      X.δ 2 t = e' ∧ X.δ 1 t = e ∧ q.app _ t = S.σ 1 (q.app _ e) ∧ g.edge.1 = X.δ 0 t ∧
      Nonempty g.InvStruct := by
  let a := SSet.yonedaEquiv.symm (q.app _ e)
  let pr := pullback.snd q a
  have : InnerFibration pr :=
    Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback q a) inferInstance
  let E₁ : (pullback q a) _⦋1⦌ := edgeOverImage q e
  have hfst₁ : (pullback.fst q a).app _ E₁ = e := by
    change (pullback.fst q a).app _ (SSet.yonedaEquiv (pullback.lift _ _ _)) = e
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hsnd₁ : pr.app _ E₁ = SSet.yonedaEquiv (𝟙 Δ[1]) := by
    change (pullback.snd q a).app _ (SSet.yonedaEquiv (pullback.lift _ _ _)) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  obtain ⟨E₂, hfst₂, hsnd₂, hE₂⟩ := exists_edge_over_of_fills he' _ hq
  have hstart : (pullback q a).δ 1 E₁ = (pullback q a).δ 1 E₂ := by
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
    · rw [δ_naturality_apply, δ_naturality_apply, hfst₁, hfst₂, hs]
    · change pr.app _ _ = pr.app _ _
      rw [δ_naturality_apply, δ_naturality_apply, hsnd₁, hsnd₂]
  let τ : (Δ[1] : SSet.{u}) _⦋2⦌ := (Δ[1] : SSet.{u}).σ 1 (SSet.yonedaEquiv (𝟙 Δ[1]))
  obtain ⟨T, hT₂, hT₁, hTb⟩ := hE₂.exists_two_simplex E₁ hstart τ
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) _).trans hsnd₂.symm)
    ((δ_comp_σ_self_apply (i := (1 : Fin 2)) _).trans hsnd₁.symm)
  -- the last edge is coCartesian over the interval
  have hT₀ : IsCoCartesianEdge pr ((pullback q a).δ 0 T) := by
    have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
    exact IsCoCartesianEdge.second_of_triangle ‹InnerFibration pr› T (hT₂.symm ▸ hE₂)
      (hT₁.symm ▸ he)
  -- in the fibre over the end
  let v : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have hpr₀ : pr.app _ ((pullback q a).δ 0 T) = (Δ[1] : SSet.{u}).σ 0 v := by
    rw [δ_naturality_apply, hTb]
    ext i
    fin_cases i <;> rfl
  have hmem : (pullback q a).δ 0 T ∈ (fibre pr v).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff v _).2 ⟨SimplexCategory.σ 0, hpr₀.symm⟩
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre
    (Edge.mk' (⟨_, hmem⟩ : (fibre pr v : SSet.{u}) _⦋1⦌)) hT₀
  have hv : a.app _ v = S.δ 0 (q.app _ e) := yonedaEquiv_symm_app_one _
  let F : (fibre pr v : SSet.{u}) ⟶ (fibre q (S.δ 0 (q.app _ e)) : SSet.{u}) :=
    Subcomplex.lift ((fibre pr v).ι ≫ pullback.fst q a) (range_le_fibre _ _ _ (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, fibre_ι_comp, SSet.const_comp,
        hv]))
  refine ⟨(pullback.fst q a).app _ T, _, _, (Edge.mk' _).map F, ?_, ?_, ?_, ?_, ⟨I.map F⟩⟩
  · rw [← hfst₂, ← hT₂]
    exact (δ_naturality_apply (pullback.fst q a) _ T).symm
  · rw [← hfst₁, ← hT₁]
    exact (δ_naturality_apply (pullback.fst q a) _ T).symm
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := q) (g := a))
      (op ⦋2⦌)) T).trans ?_
    refine ((congrArg (a.app _) hTb).trans ?_)
    refine (NatTrans.naturality_apply a (SimplexCategory.σ (1 : Fin 2)).op _).trans
      (congrArg (S.σ 1) ?_)
    exact SSet.yonedaEquiv_symm_app_id _
  · exact δ_naturality_apply (pullback.fst q a) 0 T

end LanglandsTheory

end
