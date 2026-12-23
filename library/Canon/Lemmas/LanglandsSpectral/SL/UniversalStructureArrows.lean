import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftSection
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Canon.Lemmas.LanglandsSpectral.SL.CompositesBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.PushforwardExistence

/-!
# The arrows to a section as their own structure map

For a coCartesian family `C` over a left fibration the arrows from its values to values of the
section, with the identity as structure map, have at each point an initial point with Cartesian
and initial composites as soon as the value has a universal arrow to the section that is
Cartesian: that arrow factors through the value at the end of the lift of its scalars.  With
algebras in modules these are the affine morphisms of connective algebras.

## Main results

* `LanglandsSpectral.StructureArrows.exists_point_of_isUniversalArrow`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral.StructureArrows

variable {E D K : SSet.{u}} {p : E ⟶ D} {s : D ⟶ E} {v : K ⟶ D} {C : K ⟶ E}

/-- The map from the comma of the identity structure map to the arrows under a point is
invertible. -/
theorem isIso_structureUnder_id (y : K _⦋0⦌) :
    IsIso (structureUnder (𝟙 (sectionArrows p C (v ≫ s))) (Category.id_comp _) y) := by
  have sq := (underObjects.isPullback_toArrowsUnder (sectionArrows.proj p C (v ≫ s)) y).flip
  have h : structureUnder (𝟙 (sectionArrows p C (v ≫ s))) (Category.id_comp _) y =
      sq.isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [structureUnder, pullback.lift_fst, Category.comp_id, IsPullback.isoPullback_hom_fst]
    · rw [structureUnder, pullback.lift_snd, IsPullback.isoPullback_hom_snd]
  rw [h]
  infer_instance

/-- **Universal Cartesian arrows give initial points with Cartesian and initial composites.** -/
theorem exists_point_of_isUniversalArrow [Quasicategory E] [Quasicategory D] [InnerFibration p]
    (hs : s ≫ p = 𝟙 D) (hC : C ≫ p = v) (hv : SSet.leftFibrations v)
    (hCc : ∀ e : K _⦋1⦌, IsCoCartesianEdge p (C.app _ e)) (y : K _⦋0⦌) {d₀ : D _⦋0⦌}
    (η : Edge (C.app _ y) (s.app _ d₀)) (hηu : IsUniversalArrow s η)
    (hηc : SSet.IsCartesianEdge p η.edge) :
    ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects (sectionArrows.proj p C (v ≫ s)) y,
      IsStronglyInitial (SSet.yonedaEquiv u) ∧
        HasCartesianComposites
          (u ≫ structureUnder (𝟙 (sectionArrows p C (v ≫ s))) (Category.id_comp _) y) ∧
        HasInitialComposites
          (u ≫ structureUnder (𝟙 (sectionArrows p C (v ≫ s))) (Category.id_comp _) y) := by
  have hps : ∀ d, p.app _ (s.app (op ⦋0⦌) d) = d := fun d => by
    rw [← NatTrans.comp_app_apply, hs, NatTrans.id_app, ConcreteCategory.id_apply]
  have hCy : ∀ k, p.app _ (C.app (op ⦋0⦌) k) = v.app _ k := fun k => by
    rw [← NatTrans.comp_app_apply, hC]
  let f := p.app _ η.edge
  have hf₁ : D.δ 1 f = v.app _ y := by
    rw [← δ_naturality_apply, η.src_eq, hCy]
  have hf₀ : D.δ 0 f = d₀ := by
    rw [← δ_naturality_apply, η.tgt_eq, hps]
  obtain ⟨σ, hσy, hσf⟩ := exists_edge_from hv y f hf₁
  let y' := K.δ 0 σ
  have hvy' : v.app _ y' = d₀ := by rw [δ_naturality_apply, hσf, hf₀]
  have hCσ : p.app _ (C.app _ σ) = f := by rw [← NatTrans.comp_app_apply, hC, hσf]
  obtain ⟨S, hS₂, hS₁, hSp⟩ := (hCc σ).exists_two_simplex η.edge
    (η.src_eq.trans (by rw [← δ_naturality_apply, hσy]))
    (D.σ 1 f) ((δ_comp_σ_succ_apply 1 _).trans hCσ.symm) (δ_comp_σ_self_apply 1 _)
  have hm₁ : E.δ 1 (E.δ 0 S) = C.app _ y' :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) S).symm.trans
      ((congrArg (E.δ 0) hS₂).trans (δ_naturality_apply C 0 σ).symm)
  have hm₀ : E.δ 0 (E.δ 0 S) = s.app _ d₀ :=
    (δ_comp_δ_self_apply (i := (0 : Fin 2)) S).trans ((congrArg (E.δ 0) hS₁).trans η.tgt_eq)
  have hmp : p.app _ (E.δ 0 S) = D.σ 0 d₀ := by
    rw [δ_naturality_apply, hSp]
    exact (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans (congrArg _ hf₀)
  let M : (Δ[1] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm (E.δ 0 S)
  obtain ⟨m, hm, hma⟩ := sectionArrows.exists_lift (q := p) (a := C) (b := v ≫ s)
    (SSet.const y' : (Δ[0] : SSet.{u}) ⟶ K) (fst _ _ ≫ M)
    (by
      simp only [endIncl, lift_fst_assoc, const_comp, M, SSet.yonedaEquiv_symm_app_vertex_zero,
        hm₁])
    (by
      simp only [endIncl, lift_fst_assoc, const_comp, M, SSet.yonedaEquiv_symm_app_vertex_one,
        hm₀, NatTrans.comp_app_apply, hvy'])
    (by
      rw [Category.assoc, hC, const_comp, comp_const, hvy']
      rw [SSet.yonedaEquiv_symm_comp, hmp]
      exact (congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv.injective
        ((Equiv.apply_symm_apply _ _).trans (InfinityCat.const_app_one d₀
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm))).trans
          (comp_const _ _))
  let H : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ K := snd _ _ ≫ SSet.yonedaEquiv.symm σ
  let σe : Edge y y' := Edge.mk σ hσy rfl
  let u : (Δ[0] : SSet.{u}) ⟶ underObjects (sectionArrows.proj p C (v ≫ s)) y :=
    underObjects.mk m H (ι₀_snd_edge σe _)
      ((ι₁_snd_edge σe _).trans hm.symm)
  let c := u ≫ structureUnder (𝟙 (sectionArrows p C (v ≫ s))) (Category.id_comp _) y
  have hc₂ : underObjects.homotopy (c ≫ pullback.snd _ _) = H := by
    exact (first_structureUnder u).trans (underObjects.homotopy_mk _ _ _ _)
  have hc₁ : c ≫ pullback.fst _ _ = m := by
    simp only [c, structureUnder, Category.assoc, pullback.lift_fst, Category.comp_id]
    exact underObjects.mk_base _ _ _ _
  let π : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ E := snd _ _ ≫ SSet.yonedaEquiv.symm S
  let L : (Δ[2] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[2] := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have hsnd : ∀ (i : Fin 3), (Δ[0] : SSet.{u}) ◁ stdSimplex.δ i ≫ π =
      snd _ _ ≫ SSet.yonedaEquiv.symm (E.δ i S) := fun i => by
    simp only [π, whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
  have hπ : IsComposite c π := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hsnd, hS₂, first, hc₂, Category.assoc, SSet.yonedaEquiv_symm_comp]
    · rw [hsnd, second, hc₁, hma, braiding_hom_fst_assoc]
    · rw [hc₂]
      simp only [π, H, Category.assoc, SSet.yonedaEquiv_symm_comp, hσf, hSp,
        whiskerLeft_snd_assoc]
      exact congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective
        (by rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]))
  have hcart : HasCartesianComposites c := hasCartesianComposites_of_isComposite hπ (by
    simp only [π, lift_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, hS₁]
    exact hηc)
  have hinit : HasInitialComposites c := by
    refine hasInitialComposites_of_isUniversalArrow fun π' hπ' d e he => ?_
    let T := SSet.yonedaEquiv (L ≫ π')
    have hT : ∀ i, E.δ i T = SSet.yonedaEquiv
        (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (Δ[0] : SSet.{u}) ◁ stdSimplex.δ i ≫ π') :=
      fun i => by rw [← stdSimplex.yonedaEquiv_δ_comp, lift_δ_comp]
    have hT₂ : E.δ 2 T = C.app _ σ := by
      rw [hT, hπ'.d₂, ← hπ.d₂, hsnd, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply, hS₂]
    have hT₀ : E.δ 0 T = E.δ 0 S := by
      rw [hT, hπ'.d₀, ← hπ.d₀, hsnd, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    have hT₁ : E.δ 1 T = e.edge := by
      rw [hT, ← he, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    have hd : s.app _ d = s.app _ d₀ := by
      rw [← e.tgt_eq, ← hT₁]
      exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) T).symm.trans ((congrArg _ hT₀).trans hm₀)
    obtain rfl : d = d₀ := by rw [← hps d, hd, hps]
    let a : Edge (C.app _ y) (C.app _ y') := σe.map C
    let b : Edge (C.app _ y') (s.app _ d) := Edge.mk (E.δ 0 S) hm₁ hm₀
    have key := (TwoCells.nonempty_compStruct_iff a b η).1 ⟨Edge.CompStruct.mk S hS₂ rfl hS₁⟩
    have key' := (TwoCells.nonempty_compStruct_iff a b e).1 ⟨Edge.CompStruct.mk T hT₂ hT₀ hT₁⟩
    have : IsIso (HomotopyCategory.homMk (Edge.id d).toTruncated) := by
      rw [show HomotopyCategory.homMk (Edge.id d).toTruncated = 𝟙 _ from
        HomotopyCategory.homMk_id _]
      infer_instance
    refine hηu.of_homMk_eq (Edge.id d) ?_
    rw [Edge.map_id]
    exact ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans
      (key.symm.trans key')
  refine ⟨u, ?_, hcart, hinit⟩
  have := isIso_structureUnder_id (p := p) (s := s) (v := v) (C := C) y
  refine (isStronglyInitial_app_iff_of_isIso
    (structureUnder (𝟙 (sectionArrows p C (v ≫ s))) (Category.id_comp _) y) _).1 ?_
  rw [← SSet.yonedaEquiv_comp]
  exact isStronglyInitial hs hC hv hCc _ (by rwa [Equiv.symm_apply_apply])

end LanglandsSpectral.StructureArrows

end
