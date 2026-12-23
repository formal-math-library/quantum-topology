/-
The diagram of framed tangles on the operators of cells.
-/
import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.HigherFusion.Ribbon.FramedSpace
import Canon.Lemmas.HigherFusion.Ribbon.SectionFamilies

/-!
# Families of framed tangles on the operators of cells

An operator of cells takes a framed tangle in the boxes of its target to the part in the boxes of
its source, with the same rotations and paths.  So the families of framed tangles over the
parameters form a diagram on the operators, and forgetting rotations and paths maps it to the
diagram of tangles.

## Main definitions

* `HigherFusion.framedTangleDiagram`: the diagram.
* `HigherFusion.framedTangleForget`: forgetting rotations and paths.
-/

open CategoryTheory Simplicial Opposite HigherBord Set

noncomputable section

namespace HigherFusion

variable {J K N : Cell} {p q n : ℕ}

/-- A member of a family of sections lies over its parameters. -/
theorem SectionFamily.param_eq (σ : SectionFamily (framedTangleProj J) n) (p : ℕ)
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) (η : Fin (p + 1) →o Fin (n + 1)) :
    (σ.1 p θ η).param = θ :=
  congrArg SimplexCategory.Hom.toOrderHom
    (SSet.stdSimplex.objEquiv.symm.injective (σ.2.1 p θ η))

/-- An operator moves no point of space. -/
theorem CellOperator.imagePoint_tube (e : CellOperator J K)
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) {x : Total 0 3 p}
    (hx : TubeMap.over θ x ∈ e.tube.U) : TubeMap.imagePoint e.tube θ x = x :=
  Prod.ext (Subsingleton.elim _ _) (Prod.ext (Set.indicator_of_mem hx _) rfl)

/-- The derivative of an operator is the identity. -/
theorem CellOperator.pullback_normal_tube (e : CellOperator J K)
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) (σ : OrientedTangSimplex K.len p)
    (hσ : σ.I = fun i => (K.I i).spatial (e.tube.param.comp θ)) {x : Total 0 3 p}
    (hx : x ∈ e.tube.preimage θ σ.M) :
    (OrientedTangSimplex.pullback e.tube θ σ hσ).normal x = σ.normal x := by
  have h1 : spaceJacobian e.tube.ψ (TubeMap.over θ x) = 1 :=
    TubeMap.spaceJacobian_indicator_fst e.tube.isOpen hx.1
  rw [OrientedTangSimplex.pullback_normal _ _ _ _ hx, e.imagePoint_tube θ hx.1, h1,
    Matrix.toLin'_one]
  exact ContinuousLinearMap.comp_id _

/-- The part of a tangle in the boxes of the source of an operator. -/
def TangleSimplex.pull (e : CellOperator J K) (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (σ : TangleSimplex K p) (hσ : σ.param = e.tube.param.comp θ) : TangleSimplex J p where
  param := θ
  tangle := OrientedTangSimplex.pullback e.tube θ σ.tangle
    (σ.tangle_I.trans (congrArg (fun α : Fin (p + 1) →o Fin (K.dim + 1) =>
      fun i => (K.I i).spatial α) hσ))
  tangle_I := rfl

/-- The part in the smaller boxes lies on the tangle. -/
theorem TangleSimplex.points_pull_subset (e : CellOperator J K)
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) (σ : TangleSimplex K p)
    (hσ : σ.param = e.tube.param.comp θ) : (σ.pull e θ hσ).points ⊆ σ.points := fun x hx => by
  have h2 := hx.2
  rwa [e.imagePoint_tube θ hx.1] at h2

/-- The parts in smaller boxes restrict. -/
theorem TangleSimplex.restrict_pull (α : Fin (q + 1) →o Fin (p + 1)) (e : CellOperator J K)
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) (σ : TangleSimplex K p)
    (hσ : σ.param = e.tube.param.comp θ) :
    (σ.pull e θ hσ).restrict α = (σ.restrict α).pull e (θ.comp α)
      ((congrArg (fun β => OrderHom.comp β α) hσ).trans rfl) := by
  refine TangleSimplex.ext' rfl ?_
  refine OrientedTangSimplex.spatial_pullback e.tube θ α σ.tangle
    (σ.tangle_I.trans (by rw [hσ])) ?_
  exact (σ.restrict α).tangle_I.trans
    (by rw [show (σ.restrict α).param = σ.param.comp α from rfl, hσ]; rfl)

/-- The part of a framed tangle in the boxes of the source of an operator. -/
def FramedTangleSimplex.pull (e : CellOperator J K) (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (σ : FramedTangleSimplex K p) (hσ : σ.param = e.tube.param.comp θ) :
    FramedTangleSimplex J p where
  toTangleSimplex := σ.toTangleSimplex.pull e θ hσ
  rot := σ.rot
  frame := (σ.toTangleSimplex.pull e θ hσ).points.indicator σ.frame
  isFrame := by
    have hmem := σ.toTangleSimplex.points_pull_subset e θ hσ
    have he : ∀ x ∈ (σ.toTangleSimplex.pull e θ hσ).points,
        (σ.toTangleSimplex.pull e θ hσ).points.indicator σ.frame x = σ.frame x :=
      fun x hx => indicator_of_mem hx _
    refine ⟨fun x hx t => congrFun (indicator_of_notMem hx _) t,
      (σ.isFrame.continuousOn.mono (prod_mono_left hmem)).congr
        fun z hz => congrFun (he _ hz.1) _,
      fun x hx t => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;> rw [he x hx]
    · exact σ.isFrame.det_pos x (hmem hx) t
    · exact σ.isFrame.frame_one x (hmem hx)
    · exact (σ.isFrame.rows x (hmem hx)).trans (e.pullback_normal_tube θ σ.tangle
        (σ.tangle_I.trans (by rw [hσ])) hx).symm

/-- The part in a smaller box depends only on the framed tangle. -/
theorem FramedTangleSimplex.pull_congr (e : CellOperator J K)
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) {σ τ : FramedTangleSimplex K p} (h : σ = τ)
    (hσ : σ.param = e.tube.param.comp θ) :
    σ.pull e θ hσ = τ.pull e θ (h ▸ hσ) := by
  subst h
  rfl

/-- The parts of framed tangles in smaller boxes restrict. -/
theorem FramedTangleSimplex.restrict_pull (α : Fin (q + 1) →o Fin (p + 1)) (e : CellOperator J K)
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) (σ : FramedTangleSimplex K p)
    (hσ : σ.param = e.tube.param.comp θ) :
    (σ.pull e θ hσ).restrict α = (σ.restrict α).pull e (θ.comp α)
      ((congrArg (fun β => OrderHom.comp β α) hσ).trans rfl) := by
  have h := TangleSimplex.restrict_pull α e θ σ.toTangleSimplex hσ
  refine FramedTangleSimplex.ext' h rfl (funext fun x => ?_)
  have hset : overParam α x ∈ (σ.toTangleSimplex.pull e θ hσ).points ↔
      x ∈ ((σ.restrict α).toTangleSimplex.pull e (θ.comp α)
        ((congrArg (fun β => OrderHom.comp β α) hσ).trans rfl)).points :=
    Set.ext_iff.1 (congrArg TangleSimplex.points h) x
  change (σ.toTangleSimplex.pull e θ hσ).points.indicator σ.frame (overParam α x) =
    Set.indicator _ (σ.restrict α).frame x
  by_cases hx : overParam α x ∈ (σ.toTangleSimplex.pull e θ hσ).points
  · exact (indicator_of_mem hx _).trans (indicator_of_mem (hset.1 hx) (σ.restrict α).frame).symm
  · exact (indicator_of_notMem hx _).trans
      (indicator_of_notMem (fun h => hx (hset.2 h)) (σ.restrict α).frame).symm

/-- Families of framed tangles pulled back along an operator. -/
def framedFamilyPull (e : CellOperator J K) (σ : SectionFamily (framedTangleProj K) n) :
    SectionFamily (framedTangleProj J) n :=
  ⟨fun p θ η => (σ.1 p (e.tube.param.comp θ) η).pull e θ (σ.param_eq p _ η),
    fun _ _ _ => rfl, fun p q α θ η => by
      refine (FramedTangleSimplex.restrict_pull α e θ _ _).trans ?_
      exact FramedTangleSimplex.pull_congr e _ (σ.2.2 p q α _ η) _⟩

/-- The families of framed tangles over the parameters, on the operators of cells. -/
def framedTangleDiagram : BoxCellᵒᵖ ⥤ SSet.{0} where
  obj J := sectionFamilies (framedTangleProj J.unop.cell)
  map f :=
    { app := fun _ => TypeCat.ofHom (framedFamilyPull f.unop)
      naturality := fun _ _ _ => rfl }
  map_id J := by
    ext L σ : 4
    refine SectionFamily.ext' fun p θ η => ?_
    change SectionFamily (framedTangleProj J.unop.cell) L.unop.len at σ
    let e : CellOperator J.unop.cell J.unop.cell := 𝟙 J.unop
    let s := σ.1 p θ η
    have hs : s.param = θ := σ.param_eq p θ η
    have hI : s.tangle.I = fun i => (J.unop.cell.I i).spatial θ := hs ▸ s.tangle_I
    have htube : e.tube = TubeMap.id J.unop.cell :=
      (BoxCell.toPicture ⋙ Picture.forget).map_id J.unop
    have htangle : s.toTangleSimplex.pull e θ hs = s.toTangleSimplex := by
      refine TangleSimplex.ext' hs.symm
        (Eq.trans ?_ (OrientedTangSimplex.pullback_id θ s.tangle hI))
      simp only [TangleSimplex.pull, htube]
    refine FramedTangleSimplex.ext' htangle rfl (funext fun x => ?_)
    change (s.toTangleSimplex.pull e θ hs).points.indicator s.frame x = s.frame x
    rw [htangle]
    by_cases hx : x ∈ s.toTangleSimplex.points
    · exact indicator_of_mem hx _
    · exact (indicator_of_notMem hx _).trans (funext fun t => (s.isFrame.eq_zero x hx t).symm)
  map_comp {J K N} f g := by
    ext L σ : 4
    refine SectionFamily.ext' fun p θ η => ?_
    change SectionFamily (framedTangleProj J.unop.cell) L.unop.len at σ
    let e : CellOperator N.unop.cell K.unop.cell := g.unop
    let e' : CellOperator K.unop.cell J.unop.cell := f.unop
    let c : CellOperator N.unop.cell J.unop.cell := g.unop ≫ f.unop
    have htube : c.tube = e.tube.comp e'.tube := CellOperator.tube_comp g.unop f.unop
    let s := σ.1 p (c.tube.param.comp θ) η
    have hc : s.param = c.tube.param.comp θ := σ.param_eq p _ η
    have hI : s.tangle.I = fun i =>
        (J.unop.cell.I i).spatial ((e.tube.comp e'.tube).param.comp θ) :=
      s.tangle_I.trans (by rw [hc]; rfl)
    have hI' : s.tangle.I = fun i =>
        (J.unop.cell.I i).spatial (e'.tube.param.comp (e.tube.param.comp θ)) := hI
    have htangle : s.toTangleSimplex.pull c θ hc =
        (s.toTangleSimplex.pull e' (e.tube.param.comp θ) hc).pull e θ rfl := by
      refine TangleSimplex.ext' rfl
        (Eq.trans ?_ (OrientedTangSimplex.pullback_comp e.tube e'.tube θ s.tangle hI hI'))
      simp only [TangleSimplex.pull, htube]
    refine FramedTangleSimplex.ext' htangle rfl (funext fun x => ?_)
    change (s.toTangleSimplex.pull c θ hc).points.indicator s.frame x =
      ((s.toTangleSimplex.pull e' (e.tube.param.comp θ) hc).pull e θ rfl).points.indicator
        ((s.toTangleSimplex.pull e' (e.tube.param.comp θ) hc).points.indicator s.frame) x
    rw [htangle]
    by_cases hx : x ∈ ((s.toTangleSimplex.pull e' (e.tube.param.comp θ) hc).pull e θ rfl).points
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        indicator_of_mem (TangleSimplex.points_pull_subset e θ _ _ hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- Forgetting rotations and paths. -/
def framedTangleForget :
    framedTangleDiagram ⟶ (BoxCell.toPicture ⋙ Picture.forget).op ⋙ OrientedTang.onCells where
  app J :=
    { app := fun _ => TypeCat.ofHom fun (σ : SectionFamily (framedTangleProj J.unop.cell) _) =>
        ⟨fun p θ η => (σ.1 p θ η).tangle,
          fun p θ η => (σ.1 p θ η).tangle_I.trans (congrArg
            (fun (α : Fin (p + 1) →o Fin (J.unop.cell.dim + 1)) i => (J.unop.cell.I i).spatial α)
            (σ.param_eq p θ η)),
          fun p q α θ η => congrArg (fun s : FramedTangleSimplex J.unop.cell q => s.tangle)
            (σ.2.2 p q α θ η)⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

end HigherFusion

end
