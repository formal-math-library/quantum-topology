import Canon.Lemmas.InfinityCat.BilinearDomain.Basic
import Canon.Lemmas.InfinityCat.BilinearDomain.CoCartesian
import Canon.Lemmas.InfinityCat.BilinearDomain.EdgesIntoZero
import Canon.Lemmas.InfinityCat.FreeModuleArrowsRestriction
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain
import Canon.Lemmas.InfinityCat.PrRLimits.IsofibrationOp

/-!
# Witnesses of free arrows, paired with an object of a module

In the pairs of an object of a symmetric monoidal infinity-category as a module over itself and
an object of a module, an edge that is invertible over the algebra, with a coCartesian edge that
completes it over the last vertex and a coCartesian composite over the first, lifts to one with
the same properties and the given first variable, if the second variable is carried along by
coCartesian edges.

## Main results

* `InfinityCat.selfDomain.exists_witness`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

open HomotopyAction

/-- The arrow below a composite with an edge over an identity. -/
theorem app_edge_eq_of_degenerate {D : Type u} [Category.{0} D] {X : SSet.{u}} [Quasicategory X]
    (p : X ⟶ nerve D) {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {c : Edge x z}
    (hc : HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk c.toTruncated) :
    (p.app _ g.edge = (nerve D).σ 0 (p.app _ y) → p.app _ c.edge = p.app _ f.edge) ∧
      (p.app _ f.edge = (nerve D).σ 0 (p.app _ y) → p.app _ c.edge = p.app _ g.edge) := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff f g c).2 hc
  refine ⟨fun hg => ?_, fun hf => ?_⟩
  · have e : p.app _ t.simplex = (nerve D).σ 1 (p.app _ f.edge) := nerve_ext_two
      (by
        rw [← δ_naturality_apply, t.d₂]
        exact (δ_comp_σ_succ_apply (S := nerve D) 1 _).symm)
      (by
        rw [← δ_naturality_apply, t.d₀, hg]
        refine Eq.symm
          ((δ_comp_σ_of_le_apply (S := nerve D) (i := 0) (j := 0) (by decide) _).trans ?_)
        rw [← δ_naturality_apply, f.tgt_eq])
    rw [← t.d₁, δ_naturality_apply, e]
    exact δ_comp_σ_self_apply (S := nerve D) 1 _
  · have e : p.app _ t.simplex = (nerve D).σ 0 (p.app _ g.edge) := nerve_ext_two
      (by
        rw [← δ_naturality_apply, t.d₂, hf]
        refine Eq.symm
          ((δ_comp_σ_of_gt_apply (S := nerve D) (i := 1) (j := 0) (by decide) _).trans ?_)
        rw [← δ_naturality_apply, g.src_eq])
      (by
        rw [← δ_naturality_apply, t.d₀]
        exact (δ_comp_σ_self_apply (S := nerve D) 0 _).symm)
    rw [← t.d₁, δ_naturality_apply, e]
    exact δ_comp_σ_succ_apply (S := nerve D) 0 _

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

namespace selfDomain

/-- **Lifting witnesses to pairs.**  A witness of a free arrow in the first variable lifts to one
in the pairs, if the second variable is carried along by coCartesian edges. -/
theorem exists_witness [Quasicategory M] [Quasicategory (selfModule q)]
    [Quasicategory (selfDomain q s r)] (h : IsCommutativeModule q s r)
    {z₁ z₀ z : (selfDomain q s r) _⦋0⦌} (zl zf : Edge z₁ z₀) (e : Edge z z₀)
    (hz₀ : (toBase q s r).app _ z₀ = NMarked.pt 0)
    (hes : (toBase q s r).app _ e.edge = (NMarked (Fin 2)).σ 0 ((toBase q s r).app _ z₀))
    (hsnd : IsInvertibleEdge (e.map (sndVar q s r)))
    (hf : IsCoCartesianEdge s (zf.map (sndVar q s r)).edge)
    (hl : IsCoCartesianEdge s (zl.map (sndVar q s r)).edge)
    {W₁ : (selfModule q) _⦋0⦌} (ε₁ : Edge W₁ ((fstVar q s r).app _ z₁))
    (π₁ : Edge W₁ ((fstVar q s r).app _ z)) (α₁ : Edge W₁ ((fstVar q s r).app _ z₀))
    (hεs : (selfModule.toBase q).app _ ε₁.edge =
      (NMarked Unit).σ 0 ((selfModule.toBase q).app _ ((fstVar q s r).app _ z₁)))
    (hε : IsInvertibleEdge (ε₁.map (selfModule.toAlgebra q)))
    (hπ : IsCoCartesianEdge (selfModule.toBase q) π₁.edge)
    (hα : IsCoCartesianEdge (selfModule.toBase q) α₁.edge)
    (hlast : HomotopyCategory.homMk ε₁.toTruncated ≫
        HomotopyCategory.homMk (zl.map (fstVar q s r)).toTruncated =
      HomotopyCategory.homMk π₁.toTruncated ≫
        HomotopyCategory.homMk (e.map (fstVar q s r)).toTruncated)
    (hfirst : HomotopyCategory.homMk ε₁.toTruncated ≫
        HomotopyCategory.homMk (zf.map (fstVar q s r)).toTruncated =
      HomotopyCategory.homMk α₁.toTruncated) :
    ∃ (W : (selfDomain q s r) _⦋0⦌) (ε : Edge W z₁) (π : Edge W z) (α : Edge W z₀),
      (toBase q s r).app _ ε.edge = (NMarked (Fin 2)).σ 0 ((toBase q s r).app _ z₁) ∧
      IsInvertibleEdge (ε.map (toAlgebra q s r)) ∧
      IsCoCartesianEdge (toBase q s r) π.edge ∧
      (toBase q s r).app _ π.edge = (toBase q s r).app _ zl.edge ∧
      IsCoCartesianEdge (toBase q s r) α.edge ∧
      HomotopyCategory.homMk ε.toTruncated ≫ HomotopyCategory.homMk zl.toTruncated =
        HomotopyCategory.homMk π.toTruncated ≫ HomotopyCategory.homMk e.toTruncated ∧
      HomotopyCategory.homMk ε.toTruncated ≫ HomotopyCategory.homMk zf.toTruncated =
        HomotopyCategory.homMk α.toTruncated := by
  have hi := h.isIsofibration
  have hs := h.isCoCartesianFibration.1
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hfst : fstVar q s r ≫ selfModule.toBase q =
      toBase q s r ≫ NMarked.relabel NMarked.keepFst := bilinearDomain.fstVar_comp _ _ s r
  have hsndb : sndVar q s r ≫ s = toBase q s r ≫ NMarked.relabel NMarked.keepSnd :=
    bilinearDomain.sndVar_comp _ _ s r
  have halg : sndVar q s r ≫ r = fstVar q s r ≫ selfModule.toAlgebra q :=
    bilinearDomain.sndVar_comp_algebra _ _ s r
  have hfst' : ∀ {n : ℕ} (w : (selfDomain q s r) _⦋n⦌), (selfModule.toBase q).app _
      ((fstVar q s r).app _ w) = (NMarked.relabel NMarked.keepFst).app _ ((toBase q s r).app _ w) :=
    fun w => congrArg (fun k : selfDomain q s r ⟶ NMarked.{u} Unit => k.app _ w) hfst
  have hsnd' : ∀ {n : ℕ} (w : (selfDomain q s r) _⦋n⦌), s.app _ ((sndVar q s r).app _ w) =
      (NMarked.relabel NMarked.keepSnd).app _ ((toBase q s r).app _ w) :=
    fun w => congrArg (fun k : selfDomain q s r ⟶ NMarked.{u} Unit => k.app _ w) hsndb
  have halg' : ∀ {n : ℕ} (w : (selfDomain q s r) _⦋n⦌), r.app _ ((sndVar q s r).app _ w) =
      (selfModule.toAlgebra q).app _ ((fstVar q s r).app _ w) :=
    fun w => congrArg (fun k : selfDomain q s r ⟶ V => k.app _ w) halg
  -- the second variable of the source
  let m₁ := (sndVar q s r).app _ z₁
  have hb₁ : q.app _ ((selfModule.toAlgebra q).app _ ε₁.edge) =
      NMarked.collapse.app _ ((NMarked Unit).σ 0 (s.app _ m₁)) := by
    rw [show q.app _ ((selfModule.toAlgebra q).app _ ε₁.edge) =
      NMarked.collapse.app _ ((selfModule.toBase q).app _ ε₁.edge) from
        congrArg (fun k : selfModule q ⟶ NFin.{u} => k.app _ ε₁.edge)
          (selfModule.toAlgebra_comp q),
      hεs, σ_naturality_apply, σ_naturality_apply]
    refine congrArg ((NFin.{u}).σ 0) ?_
    refine ((congrArg (fun k : selfModule q ⟶ NFin.{u} => k.app _ ((fstVar q s r).app _ z₁))
      (selfModule.toAlgebra_comp q)).symm.trans ?_).trans
      (congrArg (fun k : M ⟶ NFin.{u} => k.app _ m₁) h.comp_eq)
    exact congrArg (q.app _) (halg' z₁).symm
  let t : (pullback q (NMarked.collapse.{u} (ι := Unit))) _⦋1⦌ :=
    SSet.yonedaEquiv (pullback.lift
      (SSet.yonedaEquiv.symm ((selfModule.toAlgebra q).app _ ε₁.edge))
      (SSet.yonedaEquiv.symm ((NMarked Unit).σ 0 (s.app _ m₁)))
      (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hb₁]))
  have ht₁ : (pullback.fst q NMarked.collapse).app _ t =
      (selfModule.toAlgebra q).app _ ε₁.edge := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have ht₂ : (pullback.snd q NMarked.collapse).app _ t = (NMarked Unit).σ 0 (s.app _ m₁) := by
    rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have htgt : (pullback q (NMarked.collapse.{u} (ι := Unit))).δ 0 t =
      h.toAlgebraOver.app _ m₁ := by
    refine pullback_simplex_ext ?_ ?_
    · rw [δ_naturality_apply, ht₁]
      refine ((δ_naturality_apply (selfModule.toAlgebra q) _ _).symm.trans
        ((congrArg _ ε₁.tgt_eq).trans (halg' z₁).symm)).trans ?_
      exact (congrArg (fun k : M ⟶ V => k.app _ m₁)
        (pullback.lift_fst _ _ _ : h.toAlgebraOver ≫ pullback.fst _ _ = r)).symm
    · rw [δ_naturality_apply, ht₂]
      refine (δ_comp_σ_self_apply (0 : Fin 1) _).trans ?_
      exact (congrArg (fun k : M ⟶ NMarked.{u} Unit => k.app _ m₁) h.toAlgebraOver_snd).symm
  have : InnerFibration h.toAlgebraOver := hi.2.2.1
  have hpc : IsCoCartesianFibration (pullback.snd q (NMarked.collapse.{u} (ι := Unit))) :=
    hq.of_isPullback (IsPullback.of_hasPullback _ _)
  have htinv : Nonempty (Edge.mk (X := pullback q (NMarked.collapse.{u} (ι := Unit))) t rfl
      htgt).InvStruct := by
    have hc : IsCoCartesianEdge (pullback.snd q (NMarked.collapse.{u} (ι := Unit))) t := by
      refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
      rw [ht₁]
      exact isCoCartesianEdge_of_isInvertibleEdge hq.1 (ε₁.map (selfModule.toAlgebra q))
        ⟨(IsInvertibleEdge.nonempty_invStruct hε).some.ofEq rfl⟩
    have := hpc.1
    obtain ⟨I⟩ := hc.invStruct_of_degenerate ht₂
    exact ⟨I.ofEq rfl⟩
  obtain ⟨mW, εM, ⟨IM⟩, hεM⟩ := hi.exists_lift_to m₁ _ htinv
  have hεMr : r.app _ εM.edge = (selfModule.toAlgebra q).app _ ε₁.edge :=
    (congrArg (fun k : M ⟶ V => k.app _ εM.edge)
      (pullback.lift_fst _ _ _ : h.toAlgebraOver ≫ pullback.fst _ _ = r)).symm.trans
      ((congrArg ((pullback.fst q NMarked.collapse).app _) hεM).trans ht₁)
  have hεMs : s.app _ εM.edge = (NMarked Unit).σ 0 (s.app _ m₁) :=
    (congrArg (fun k : M ⟶ NMarked.{u} Unit => k.app _ εM.edge) h.toAlgebraOver_snd).symm.trans
      ((congrArg ((pullback.snd q NMarked.collapse).app _) hεM).trans ht₂)
  have hεMi : IsInvertibleEdge εM := ⟨IM.inv, IM.inv, ⟨IM.homInvId⟩, ⟨IM.invHomId⟩⟩
  -- the source
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := bilinearDomain.exists_app ε₁.edge εM.edge
    ((NMarked (Fin 2)).σ 0 ((toBase q s r).app _ z₁))
    (by rw [hεs, σ_naturality_apply, hfst'])
    (by rw [hεMs, σ_naturality_apply, hsnd'])
    hεMr.symm
  have hwt : (selfDomain q s r).δ 0 w = z₁ := bilinearDomain.app_ext
    (by rw [δ_naturality_apply, hw₁, ε₁.tgt_eq])
    (by rw [δ_naturality_apply, hw₂, εM.tgt_eq])
    (by rw [δ_naturality_apply, hw₃]; exact δ_comp_σ_self_apply (0 : Fin 1) _)
  let ε := Edge.mk (X := selfDomain q s r) w rfl hwt
  let W := (selfDomain q s r).δ 1 w
  have hW₁ : (fstVar q s r).app _ W = W₁ := by
    rw [δ_naturality_apply, hw₁, ε₁.src_eq]
  have hW₂ : (sndVar q s r).app _ W = mW := by
    rw [δ_naturality_apply, hw₂, εM.src_eq]
  subst hW₁ hW₂
  have hε₁ : ε.map (fstVar q s r) = ε₁ := Edge.ext hw₁
  have hεM' : ε.map (sndVar q s r) = εM := Edge.ext hw₂
  have hzb : (toBase q s r).app _ z = (toBase q s r).app _ z₀ := by
    rw [← e.src_eq, δ_naturality_apply, hes]
    exact δ_comp_σ_succ_apply (0 : Fin 1) _
  have hz : (toBase q s r).app _ z = NMarked.pt 0 := hzb.trans hz₀
  let cz : Edge ((toBase q s r).app _ W) ((toBase q s r).app _ z) :=
    Edge.mk ((toBase q s r).app _ zl.edge)
      (by rw [← δ_naturality_apply, zl.src_eq, δ_naturality_apply (toBase q s r) 1 w, hw₃]
          exact (δ_comp_σ_succ_apply (0 : Fin 1) _).symm)
      (by rw [← δ_naturality_apply, zl.tgt_eq, hzb])
  let F₁ := toBaseHo (fstVar q s r)
  let F₂ := toBaseHo (sndVar q s r)
  -- the edge over the last vertex
  have := (isInvertibleEdge_iff_isIso_class _).1 hsnd
  obtain ⟨μ, hμ⟩ := TwoCells.exists_homMk_eq ((HomotopyCategory.homMk εM.toTruncated ≫
    HomotopyCategory.homMk (zl.map (sndVar q s r)).toTruncated) ≫
      inv (HomotopyCategory.homMk (e.map (sndVar q s r)).toTruncated))
  obtain ⟨β, hβ⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk εM.toTruncated ≫
    HomotopyCategory.homMk (zl.map (sndVar q s r)).toTruncated)
  have hμe : HomotopyCategory.homMk μ.toTruncated ≫
      HomotopyCategory.homMk (e.map (sndVar q s r)).toTruncated =
        HomotopyCategory.homMk β.toTruncated := by
    rw [hμ, hβ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hμs : s.app _ μ.edge = s.app _ (zl.map (sndVar q s r)).edge := by
    refine ((app_edge_eq_of_degenerate s hμe).1 ?_).symm.trans
      ((app_edge_eq_of_degenerate s hβ.symm).2 hεMs)
    exact (hsnd' e.edge).trans (((congrArg _ hes).trans (σ_naturality_apply _ _ _)).trans
      (congrArg _ ((congrArg _ hzb).symm.trans (hsnd' z).symm)))
  have hπ₁s : (selfModule.toBase q).app _ π₁.edge =
      (selfModule.toBase q).app _ (zl.map (fstVar q s r)).edge := by
    obtain ⟨β₁, hβ₁⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk ε₁.toTruncated ≫
      HomotopyCategory.homMk (zl.map (fstVar q s r)).toTruncated)
    refine ((app_edge_eq_of_degenerate _ (hlast.symm.trans hβ₁.symm)).1 ?_).symm.trans
      ((app_edge_eq_of_degenerate _ hβ₁.symm).2 hεs)
    exact (hfst' e.edge).trans (((congrArg _ hes).trans (σ_naturality_apply _ _ _)).trans
      (congrArg _ ((congrArg _ hzb).symm.trans (hfst' z).symm)))
  obtain ⟨π, hπb, hπf', hπm⟩ := exists_edge_of_variables h hz cz π₁ μ
    (hπ₁s.trans (hfst' zl.edge)) (hμs.trans (hsnd' zl.edge))
  have hπf : (fstVar q s r).app _ π.edge = π₁.edge := congrArg Edge.edge hπf'
  obtain ⟨α, hαf⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk ε.toTruncated ≫
    HomotopyCategory.homMk zf.toTruncated)
  have hεMc : IsCoCartesianEdge s εM.edge :=
    isCoCartesianEdge_of_isInvertibleEdge hs εM ⟨IM.ofEq rfl⟩
  have hcomp : ∀ {a b c : M _⦋0⦌} (f : Edge a b) (g : Edge b c) (k : Edge a c),
      IsCoCartesianEdge s f.edge → IsCoCartesianEdge s g.edge →
        HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
          HomotopyCategory.homMk k.toTruncated → IsCoCartesianEdge s k.edge :=
    fun _ _ _ h₁ h₂ hk => IsCoCartesianEdge.comp_of_homMk_eq hs hk h₁ h₂
  refine ⟨W, ε, π, α, hw₃, ?_, ?_, hπb, ?_, ?_, hαf.symm⟩
  · exact isInvertibleEdge_of_edge_eq (f := ε₁.map (selfModule.toAlgebra q))
      (congrArg ((selfModule.toAlgebra q).app _) hw₁).symm hε
  · refine selfDomain.isCoCartesianEdge h (hπf.symm ▸ hπ) ?_
    refine IsCoCartesianEdge.of_homMk_eq (e' := π.map (sndVar q s r)) hs hπm.symm ?_
    have hβc := hcomp _ _ β hεMc hl hβ.symm
    obtain ⟨J⟩ := IsInvertibleEdge.nonempty_invStruct hsnd
    refine hcomp β J.inv μ hβc (isCoCartesianEdge_of_isInvertibleEdge hs J.inv
      ⟨({ inv := e.map (sndVar q s r), homInvId := J.invHomId, invHomId := J.homInvId } :
        J.inv.InvStruct).ofEq rfl⟩) ?_
    rw [← hμe, Category.assoc, HomotopyCategory.homMk_comp_homMk J.homInvId.toTruncated]
    exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
  · refine selfDomain.isCoCartesianEdge h ?_ ?_
    · refine @IsCoCartesianEdge.of_homMk_eq _ _ _ ‹Quasicategory (selfModule q)›
        (selfModule.toBase q) ?_ _ _ α₁ (α.map (fstVar q s r)) ?_ hα
      · exact (TransformationArrows.isCoCartesianFibration_toBase hq).1
      rw [← hfirst, ← hε₁]
      exact (F₁.map_comp _ _).symm.trans (congrArg F₁.map hαf.symm)
    · refine hcomp εM (zf.map (sndVar q s r)) (α.map (sndVar q s r)) hεMc hf ?_
      rw [← hεM']
      exact (F₂.map_comp _ _).symm.trans (congrArg F₂.map hαf.symm)
  · obtain ⟨c₁, hc₁⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk ε.toTruncated ≫
      HomotopyCategory.homMk zl.toTruncated)
    obtain ⟨c₂, hc₂⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk π.toTruncated ≫
      HomotopyCategory.homMk e.toTruncated)
    rw [← hc₁, ← hc₂]
    refine homMk_eq_of_variables h hz₀ c₁ c₂ ?_ ?_ ?_
    · refine ((app_edge_eq_of_degenerate (toBase q s r) hc₁.symm).2 hw₃).trans (hπb.symm.trans
        ((app_edge_eq_of_degenerate (toBase q s r) hc₂.symm).1 ?_).symm)
      exact hes.trans (congrArg _ hzb.symm)
    · refine (congrArg F₁.map hc₁).trans ((F₁.map_comp _ _).trans ?_)
      refine Eq.trans ?_ ((congrArg F₁.map hc₂).trans (F₁.map_comp _ _)).symm
      refine (congrArg (· ≫ _)
        (congrArg (fun k => HomotopyCategory.homMk (Edge.toTruncated k)) hε₁)).trans
        (hlast.trans (congrArg (· ≫ _) ?_))
      exact congrArg (fun k => HomotopyCategory.homMk (Edge.toTruncated k))
        (Edge.ext hπf.symm : π₁ = π.map (fstVar q s r))
    · refine (congrArg F₂.map hc₁).trans ((F₂.map_comp _ _).trans ?_)
      refine Eq.trans ?_ ((congrArg F₂.map hc₂).trans (F₂.map_comp _ _)).symm
      refine (congrArg (· ≫ _)
        (congrArg (fun k => HomotopyCategory.homMk (Edge.toTruncated k)) hεM')).trans
        (hβ.symm.trans (hμe.symm.trans (congrArg (· ≫ _) hπm.symm)))

end selfDomain

end InfinityCat
