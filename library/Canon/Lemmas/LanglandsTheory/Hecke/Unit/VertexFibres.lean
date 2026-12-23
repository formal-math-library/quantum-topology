import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges

/-!
# Equivalent sections over a tuple give equivalent objects over it

Two sections on the points over the parts of a tuple that are naturally equivalent over the base
are joined by an invertible edge of the fibre of the family on correspondences over the tuple.

## Main results

* `LanglandsTheory.areNaturallyEquivalent_fibre_of_sections`
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {σ₀ : ComposableArrows O 0}

/-- **Naturally equivalent sections over a tuple give naturally equivalent objects** of the fibre
of the family over it. -/
theorem areNaturallyEquivalent_fibre_of_sections [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) {s s' : partPoints ω (constantChain σ₀ 0) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s)
    (hs' : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s')
    (h : AreNaturallyEquivalentOver p s s') :
    AreNaturallyEquivalent (SSet.const (sectionSimplex hs) : Δ[0] ⟶ _)
      (SSet.const (sectionSimplex hs')) := by
  have := hp.1
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w} 0
  obtain ⟨H, hH, h₀, h₁⟩ :=
    (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hp).1 h
  have hlev : ∀ e : (partPoints ω (constantChain σ₀ 0)) _⦋1⦌,
      e ∈ levelEdges ω (constantChain σ₀ 0) := fun e => Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨z, hz⟩ := MarkedPair.exists_hom_sectionsAt (q := p)
    (g := fst (partPoints ω (constantChain σ₀ 0)) Δ[0] ≫ vertexBase ω β σ₀)
    (t := stdSimplex.obj₀Equiv.symm 0) H
    (by
      rw [hH.comp_eq, hs.1]
      exact congrArg (fst _ _ ≫ ·) ((lift_fst_assoc _ _ _).trans (Category.id_comp _)).symm)
    fun e y => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      fin_cases i
      · refine (congrArg (IsCoCartesianEdge p) ?_).mp (hs.2 e (hlev e))
        rw [← h₀]
        exact congrArg (fun y => H.app _ y) (Prod.ext rfl (by exact rfl))
      · refine (congrArg (IsCoCartesianEdge p) ?_).mp (hs'.2 e (hlev e))
        rw [← h₁]
        exact congrArg (fun y => H.app _ y) (Prod.ext rfl (by exact rfl))
  obtain ⟨I⟩ := MarkedPair.nonempty_invStruct_sectionsAt (q := p) hp.1 (SSet.yonedaEquiv z)
    fun k => by
      rw [Equiv.symm_apply_apply, hz]
      refine (congrArg (IsCoCartesianEdge p) ?_).mp (hH.component k)
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (fun y => H.app _ y)
        (Prod.ext (const_app_one (A := (Δ[1] : SSet.{w})) k _) rfl)
  let e := (Edge.mk' (SSet.yonedaEquiv z)).map (toFibre ω β p σ₀)
  have hend : ∀ (i : Fin 2) {t : partPoints ω (constantChain σ₀ 0) ⟶ E}
      (ht : IsCorrespondenceSection ω β p (constantChain σ₀ 0) t),
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = t →
        (toFibre ω β p σ₀).app _ (z.app _ (stdSimplex.obj₀Equiv.symm i)) =
          sectionSimplex ht := by
    intro i t ht hit
    refine Subtype.ext (CorrespondenceSimplex.mk_congr ?_ _ _)
    change toLevel ω σ₀ 0 ≫ _ ◁ SSet.yonedaEquiv.symm (z.app _ _) ≫
      vertexFamily ω β p σ₀ = t
    rw [← hit, ← SSet.yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← Category.assoc]
    erw [hz]
    refine congrArg (· ≫ H) ?_
    rw [lift_whiskerLeft]
    refine congrArg₂ lift ?_ ?_
    · rw [collapse, restrict_eq_partsMap]
      exact (congrArg (partsMap ω σ₀) (OrderHom.ext _ _ (funext fun t => Subtype.ext
        (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
          (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
          (Subsingleton.elim (α := Fin 1) _ _)))))).trans partsMap_id
    · rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hsrc := hend 0 hs h₀
  have htgt := hend 1 hs' h₁
  refine ⟨snd _ _ ≫ SSet.yonedaEquiv.symm e.edge, ?_, ?_, fun k => ?_⟩
  · rw [← Category.assoc, ι₀_snd, const_comp]
    refine congrArg SSet.const ?_
    rw [← stdSimplex_δ_one_id, δ_naturality_apply, yonedaEquiv_symm_app_id, ← hsrc,
      ← stdSimplex_δ_one_id]
    exact e.src_eq.trans (congrArg ((toFibre ω β p σ₀).app _) (δ_naturality_apply z 1 _).symm)
  · rw [← Category.assoc, ι₁_snd, const_comp]
    refine congrArg SSet.const ?_
    rw [← stdSimplex_δ_zero_id, δ_naturality_apply, yonedaEquiv_symm_app_id, ← htgt,
      ← stdSimplex_δ_zero_id]
    exact e.tgt_eq.trans (congrArg ((toFibre ω β p σ₀).app _) (δ_naturality_apply z 0 _).symm)
  · refine isInvertibleEdge_of_edge_eq (f := e) ?_
      ⟨(I.map (toFibre ω β p σ₀)).inv, (I.map (toFibre ω β p σ₀)).inv,
        ⟨(I.map (toFibre ω β p σ₀)).homInvId⟩,
        ⟨(I.map (toFibre ω β p σ₀)).invHomId⟩⟩
    simp

end LanglandsTheory

end
