import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.InfinityCat.BiCocontinuousTruthValues
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.LanglandsTheory.Family.LocallyCoCartesianOfFills

/-!
# Hecke maps and transports on constant families

Over one tuple of the operad the truth values form a family.  Its constant map at truth carries
values of operations to values and is no map of families, as it does not keep the empty colimit;
and the edge from falsity to truth is no transport along the identity.

## Main results

* `LanglandsTheory.HeckeMapExamples.preservesLocallyCoCartesianEdges_constTrue` and
  `LanglandsTheory.HeckeMapExamples.not_isHeckeMap_constTrue`: colimits are needed for a Hecke map.
* `LanglandsTheory.HeckeMapExamples.exists_edge_to_true` and
  `LanglandsTheory.HeckeMapExamples.not_isTransportAlong_true`: transports need values.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsTheory.HeckeMapExamples

/-- The truth values, in order, in a larger universe. -/
abbrev Truth : Type (u + 1) := ULift.{u + 1} Prop

/-- The vertex of a truth value. -/
abbrev truth (P : Prop) : (nerve Truth.{u}) _⦋0⦌ := nerveEquiv.symm (ULift.up P)

variable (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌)

/-- The truth values, all over the tuple `s`. -/
abbrev family : nerve Truth.{u} ⟶ nerve HeckeActionOperad.{u + 1} := SSet.const s

/-- Every edge of the family is over the identity of the tuple. -/
theorem family_app_edge (e : (nerve Truth.{u}) _⦋1⦌) :
    (family s).app _ e = (nerve HeckeActionOperad.{u + 1}).σ 0 s :=
  congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve HeckeActionOperad.{u + 1}).map φ.op s)
    (Subsingleton.elim _ _)

/-- The constant map at truth carries values of the operations to values. -/
theorem preservesLocallyCoCartesianEdges_constTrue :
    PreservesLocallyCoCartesianEdges (family s) (family s) (SSet.const (truth True)) := by
  intro e _
  rw [show (SSet.const (truth.{u} True) : nerve Truth.{u} ⟶ _).app _ e =
      (nerve Truth.{u}).σ 0 (truth True) from
    congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve Truth.{u}).map φ.op (truth True))
      (Subsingleton.elim _ _)]
  exact isLocallyCoCartesianEdge_of_fillsHornsOverEdge
    (isCoCartesianEdge_σ (innerFibration_of_quasicategory_nerve _) _).fillsHornsOverEdge

/-- The constant map at truth is no map of families: it does not keep the colimit of the empty
diagram. -/
theorem not_isHeckeMap_constTrue :
    ¬ IsHeckeMap (family s) (family s) (SSet.const (truth True)) := by
  rintro ⟨h, -, hcol⟩
  let i : nerve Truth.{u} ⟶ fibre (family s) s :=
    SSet.Subcomplex.lift (𝟙 _) (range_le_fibre _ _ _ (Category.id_comp _))
  have : IsIso (fibre (family s) s).ι := ⟨i,
    (cancel_mono (fibre (family s) s).ι).1 (by simp [i]), by simp [i]⟩
  have : IsIso i := by
    rw [show i = inv (fibre (family s) s).ι from IsIso.eq_inv_of_hom_inv_id (by
      exact (cancel_mono (fibre (family s) s).ι).1 (by simp [i]))]
    infer_instance
  have hΦ : SSet.PreservesSmallColimits.{u}
      (SSet.const (truth True) : nerve Truth.{u} ⟶ nerve Truth.{u}) := by
    have : SSet.PreservesSmallColimits.{u}
        (i ≫ fibreMap (SSet.const (truth True)) h s ≫ (fibre (family s) s).ι) :=
      fun K hK p c hc => (SSet.mapsToColimit_of_isIso i hc).comp fun c₁ hc₁ =>
        (hcol s K hK _ c₁ hc₁).comp fun _ hc₂ => SSet.mapsToColimit_of_isIso _ hc₂
    simpa [fibreMap, i] using this
  let p : DiscreteDiagram.sset PEmpty.{u + 2} ⟶ nerve Truth.{u} :=
    DiscreteDiagram.hom PEmpty.elim
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p (ULift.up False : Truth.{u})
    fun k => PEmpty.elim k
  have hl := (mapsToColimit_nerve_iff_isLUB _ p c).1
    (hΦ _ (fun _ => inferInstanceAs (Small.{u} PEmpty)) p c
      ((isColimitCocone_nerve_iff_isLUB p c).2 (by
        rw [hc]
        exact ⟨fun _ ⟨k, _⟩ => PEmpty.elim k, fun _ _ => False.elim⟩)))
  exact (((congrArg nerveEquiv
    (InfinityCat.const_app_zero (X := nerve Truth.{u}) (truth.{u} True) (coconeApex c))).trans
    (Equiv.apply_symm_apply _ (ULift.up True : Truth.{u}))).symm.trans_le
      (hl.2 (show (ULift.up False : Truth.{u}) ∈ upperBounds _ from
        fun _ ⟨k, _⟩ => PEmpty.elim k))) trivial

/-- The functor to the fibre with value truth. -/
def toTrue : (Δ[0] : SSet.{u + 1}) ⟶ fibre (family s) s :=
  SSet.const ⟨truth True, (vertex_mem_fibre_iff _ _ _).2 (InfinityCat.const_app_zero _ _)⟩

/-- The edge from falsity to truth lies over the identity and has the ends of a transport. -/
theorem exists_edge_to_true :
    ∃ h : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve Truth.{u},
      h ≫ family s = snd _ _ ≫ SSet.yonedaEquiv.symm
        ((nerve HeckeActionOperad.{u + 1}).σ 0 s) ∧
      SSet.ι₀ ≫ h = SSet.const (truth False) ∧
      SSet.ι₁ ≫ h = toTrue s ≫ (fibre (family s) s).ι := by
  let e : (nerve Truth.{u}) _⦋1⦌ := ComposableArrows.mk₁
    (homOfLE (False.elim : (ULift.up False : Truth.{u}) ≤ ULift.up True))
  refine ⟨snd _ _ ≫ SSet.yonedaEquiv.symm e, ?_, ?_, ?_⟩
  · rw [Category.assoc, SSet.yonedaEquiv_symm_comp, family_app_edge]
  · rw [ι₀_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const ((yonedaEquiv_symm_app_zero _).trans (ComposableArrows.ext₀ rfl))
  · rw [ι₁_snd_assoc, SSet.const_comp]
    refine (congrArg SSet.const ((yonedaEquiv_symm_app_one _).trans ?_)).trans
      (SSet.const_comp _ _).symm
    exact (ComposableArrows.ext₀ rfl : (nerve Truth.{u}).δ 0 e = truth True)

/-- Truth is no transport of falsity along the identity. -/
theorem not_isTransportAlong_true :
    ¬ IsTransportAlong (family s) (SSet.const (truth False) : (Δ[0] : SSet.{u + 1}) ⟶ _)
      ((nerve HeckeActionOperad.{u + 1}).σ 0 s) (toTrue s) := by
  rintro ⟨h, -, hc, h₀, h₁⟩
  let x : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let e := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)
  have e₀ : (nerve Truth.{u}).δ 1 e = truth False := by
    refine (δ_one_component h x).trans ?_
    rw [h₀, InfinityCat.const_app_zero]
  have e₁ : (nerve Truth.{u}).δ 0 e = truth True := by
    refine (δ_zero_component h x).trans ?_
    rw [h₁]
    exact (NatTrans.comp_app_apply _ _ _ _).trans
      (congrArg _ (InfinityCat.const_app_zero _ x))
  let a : Δ[1] ⟶ nerve HeckeActionOperad.{u + 1} := SSet.yonedaEquiv.symm ((family s).app _ e)
  let d : (pullback (family s) a) _⦋1⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm ((nerve Truth.{u}).σ 0 (truth False)))
      (𝟙 _) (by
        rw [Category.id_comp, SSet.yonedaEquiv_symm_comp, family_app_edge]
        exact congrArg _ (family_app_edge s e).symm))
  let ι : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have hsnd : ∀ (y : Δ[1] ⟶ pullback (family s) a), y ≫ pullback.snd _ _ = 𝟙 _ →
      (pullback.snd (family s) a).app _ (SSet.yonedaEquiv y) = ι := fun y hy => by
    rw [← SSet.yonedaEquiv_comp, hy]
  obtain ⟨σ, h₂σ, h₁σ, -⟩ := IsCoCartesianEdge.exists_two_simplex (hc x) d (by
      rw [edgeOverImage, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
      refine congrArg _ (pullback.hom_ext ?_ ?_)
      · simp only [Category.assoc, pullback.lift_fst]
        refine SSet.yonedaEquiv.injective ?_
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp]
        refine ((congrArg _ ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans
          (Equiv.apply_symm_apply _ _))).trans (δ_comp_σ_succ_apply 0 _)).trans ?_
        exact e₀.symm.trans (congrArg _ (Equiv.apply_symm_apply _ _).symm)
      · simp only [Category.assoc]
        exact congrArg _ ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))
    ((Δ[1] : SSet.{u + 1}).σ 1 ι)
    ((δ_comp_σ_succ_apply 1 ι).trans (hsnd _ (pullback.lift_snd _ _ _)).symm)
    ((δ_comp_σ_self_apply 1 ι).trans (hsnd _ (pullback.lift_snd _ _ _)).symm)
  let t := (pullback.fst (family s) a).app _ σ
  have t₂ : (nerve Truth.{u}).δ 2 t = e := by
    refine (δ_naturality_apply _ _ _).symm.trans ?_
    rw [h₂σ, edgeOverImage]
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [pullback.lift_fst]
    exact Equiv.apply_symm_apply _ _
  have t₁ : (nerve Truth.{u}).δ 1 t = (nerve Truth.{u}).σ 0 (truth False) := by
    refine (δ_naturality_apply _ _ _).symm.trans ?_
    rw [h₁σ]
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [pullback.lift_fst]
    exact Equiv.apply_symm_apply _ _
  have o₁ : t.obj 1 = ULift.up True :=
    (congrArg (fun c : ComposableArrows Truth.{u} 1 => c.obj 1) t₂).trans
      (congrArg (fun c : ComposableArrows Truth.{u} 0 => c.obj 0) e₁)
  have o₂ : t.obj 2 = ULift.up False :=
    congrArg (fun c : ComposableArrows Truth.{u} 1 => c.obj 1) t₁
  exact (o₂ ▸ o₁ ▸ leOfHom (t.map' 1 2) : (ULift.up True : Truth.{u}) ≤ ULift.up False) trivial

end LanglandsTheory.HeckeMapExamples
