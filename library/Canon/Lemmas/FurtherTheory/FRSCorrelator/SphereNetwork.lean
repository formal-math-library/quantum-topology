/-
Networks of the round sphere are drawn in the shell.
-/
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.FurtherTheory.FRSCorrelator.ClosedFigure
import Canon.Lemmas.FurtherTheory.FRSCorrelator.PlanarChart
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereShell
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereTrace

/-!
# Cobordisms of the bare sphere

A network of the construction on the round sphere without insertions misses a point, so it is drawn
in a plane, and the drawing in the shell over the sphere is a cobordism of the construction.

## Main definitions

* `FurtherTheory.FRSCorrelator.readFigure`: the figure which a map reads from one of a bordism.
* `FurtherTheory.FRSCorrelator.shellGraph`: the drawing in the shell.

## Main results

* `FurtherTheory.FRSCorrelator.exists_planar`: the network in a plane.
* `FurtherTheory.FRSCorrelator.isFRSCobordism_shellGraph`: the cobordism.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Function DGGPR BordismB
open DefectTQFT.FRS DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A]

section Read

variable {X : WorldSheet k A} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]

/-- The figure in `X × ℝ` which a map reads from a figure of a bordism. -/
def readFigure (e : W → X.carrier × ℝ) (T : BordismFigure C W) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
    Set ((unitSquare → X.carrier × ℝ) × Arrow C) :=
  ((fun z => ⟨e z.1, mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.2.1, z.2.2.2⟩) '' T.1,
    (fun w => (e ∘ w.1, w.2)) '' T.2)

omit [RightRigidCategory C] in
/-- The image of a figure in a chart is read as its image under the composite. -/
theorem readFigure_image {e : W → X.carrier × ℝ}
    (he : MDifferentiable (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e) {χ : ℝ × ℝ × ℝ → W}
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) {f : ℝ × ℝ × ℝ → X.carrier × ℝ}
    (hf : ∀ p ∈ U, e (χ p) = f p) (F : Figure C)
    (h₁ : ∀ z ∈ F.1, z.1 ∈ U) (h₂ : ∀ w ∈ F.2, ∀ q, w.1 q ∈ U) :
    readFigure e (Figure.image (𝓡∂ (2 + 1)) χ F) =
      Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f F := by
  refine Prod.ext ?_ (Set.ext fun w => ⟨?_, ?_⟩)
  · show _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    have hev : e ∘ χ =ᶠ[𝓝 z.1] f :=
      eventually_of_mem (hU.mem_nhds (h₁ z hz)) fun q hq => hf q hq
    have hd : ∀ v, (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (χ z.1)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ z.1 v) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f z.1 v := fun v => by
      rw [← hev.mfderiv_eq, mfderiv_comp z.1 (he _)
        ((hχ.contMDiffAt (hU.mem_nhds (h₁ z hz))).mdifferentiableAt (by simp))]
      rfl
    exact point_ext (hf _ (h₁ z hz)) (hd _) (hd _)
  · rintro ⟨w', ⟨w₀, hw₀, hc, ρ, hρ, hρ'⟩, rfl⟩
    exact ⟨w₀, hw₀, hc, ρ, fun q => (congrArg e (hρ q)).trans (hf _ (h₂ w₀ hw₀ _)), hρ'⟩
  · rintro ⟨w₀, hw₀, hc, ρ, hρ, hρ'⟩
    exact ⟨(χ ∘ w₀.1 ∘ ρ, w.2), ⟨w₀, hw₀, hc, ρ, fun q => rfl, hρ'⟩,
      Prod.ext (funext fun q => (hf _ (h₂ w₀ hw₀ _)).trans (hρ q).symm) rfl⟩

end Read

variable {N : Network (BareSphere.sheet k A)}

/-- **Every network of the bare sphere is planar.** -/
theorem exists_planar {D : Double (BareSphere.sheet k A)} (hN : N.IsFRS D) :
    ∃ Γ : ColumnChart (BareSphere.sheet k A),
      IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0 ∧ IsUprightIn Γ N ∧
        N.trace ⊆ Γ '' openSquare := by
  obtain ⟨p, hp⟩ := exists_notMem_trace hN
  obtain ⟨Γ₀, hdom, hr⟩ := exists_planeChart (k := k) (A := A) p
  obtain ⟨Γ, -, h⟩ := exists_stripChart Γ₀ hdom N (fun x hx => by
    rw [hr]
    rintro rfl
    exact hp hx) (fun r s hs => slice_of_isFRS hN r hs) (exists_mem_legs hN)
  exact ⟨Γ, h⟩

/-- A chart of the sphere in the shell. -/
def shellChart (Γ : ColumnChart (BareSphere.sheet k A)) (p : ℝ × ℝ × ℝ) : shell.carrier :=
  shellCoord.symm (projIcc 0 1 zero_le_one p.1, toSheet.symm (Γ p.2))

/-- Its domain. -/
def shellDomain (Γ : ColumnChart (BareSphere.sheet k A)) : Set (ℝ × ℝ × ℝ) :=
  Ioo 0 1 ×ˢ Γ.dom

variable {Γ : ColumnChart (BareSphere.sheet k A)}

omit [RightRigidCategory C] in
theorem isOpen_shellDomain : IsOpen (shellDomain Γ) :=
  isOpen_Ioo.prod Γ.isOpen_dom

omit [RightRigidCategory C] in
theorem readShell_shellChart {p : ℝ × ℝ × ℝ} (hp : p ∈ shellDomain Γ) :
    readShell (shellChart Γ p) = spaceMap Γ 1 p := by
  unfold readShell shellChart
  rw [shellCoord.apply_symm_apply]
  refine Prod.ext (toSheet.apply_symm_apply _) ?_
  show 2 * ((projIcc (0 : ℝ) 1 zero_le_one p.1 : Icc (0 : ℝ) 1) : ℝ) - 1 = 1 * (2 * p.1 - 1)
  rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hp.1), one_mul]

omit [RightRigidCategory C] in
theorem contMDiffOn_shellChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (shellChart Γ) (shellDomain Γ) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) ∞
      (fun p : ℝ × ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one p.1) (shellDomain Γ) :=
    contMDiffOn_projIcc.comp contDiff_fst.contMDiff.contMDiffOn fun p hp =>
      Ioo_subset_Icc_self hp.1
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ × ℝ => Γ p.2) (shellDomain Γ) :=
    Γ.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  exact shellCoord.symm.contMDiff.comp_contMDiffOn
    (h1.prodMk (toSheet.symm.contMDiff.comp_contMDiffOn h2))

omit [RightRigidCategory C] in
theorem injOn_shellChart : InjOn (shellChart Γ) (shellDomain Γ) := fun p hp q hq e => by
  have h := (readShell_shellChart hp).symm.trans ((congrArg readShell e).trans
    (readShell_shellChart hq))
  have h2 : 1 * (2 * p.1 - 1) = 1 * (2 * q.1 - 1) := congrArg Prod.snd h
  exact Prod.ext (by linarith) (Γ.injOn hp.2 hq.2 (congrArg Prod.fst h))

omit [RightRigidCategory C] in
theorem preservesAt_shellChart {p : ℝ × ℝ × ℝ} (hp : p ∈ shellDomain Γ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      shell.orientation (shellChart Γ) p := by
  have hs := (contMDiffOn_shellChart (Γ := Γ)).contMDiffAt (isOpen_shellDomain.mem_nhds hp)
  refine Manifold.Orientation.PreservesAt.of_comp_left (preserves_readShell _) ?_
    (contMDiff_readShell.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  exact (preservesAt_spaceMap one_pos hp.2).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_shellDomain.mem_nhds hp) fun q hq =>
      (readShell_shellChart hq).symm)

/-- The drawing lies in the open cube. -/
theorem support_closedPiece {X : WorldSheet k A} {Γ : ColumnChart X} {N : Network X}
    (h : IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0) (hup : IsUprightIn Γ N)
    (hT : N.trace ⊆ Γ '' openSquare) {p : ℝ × ℝ × ℝ} (hp : p ∈ (closedPiece h hup).support) :
    p.1 = 1 / 2 ∧ p.2 ∈ openSquare := by
  have h2 : p.2 ∈ DefectTQFT.FrobeniusNetwork.planarTrace (closedPiece h hup) := by
    rcases hp with hp | hp
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
      exact Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  replace h2 := (planarTrace_pieceDiagram h hup _ _).subset h2
  obtain ⟨q, hq, he⟩ := hT h2.1
  refine ⟨?_, ?_⟩
  · rcases hp with hp | hp
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
      rfl
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      rfl
  · rwa [← Γ.injOn (Γ.rect_subset (openSquare_subset_columnRect hq))
      (Γ.rect_subset (unitSquare_subset_columnRect h2.2)) he]

/-- **The drawing of a network in the shell.** -/
def shellGraph (h : IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0)
    (hup : IsUprightIn Γ N) (hT : N.trace ⊆ Γ '' openSquare) :
    CobordismGraph (S := DecoratedSurface.empty) (S' := (BareSphere.double k A).surface) shell where
  bottom := _
  top := _
  diagram := closedPiece h hup
  nhd := shellDomain Γ
  chart _ := shellChart Γ
  isOpen_nhd := isOpen_shellDomain
  support_subset_nhd p hp := ⟨hp.2.1.1, Γ.rect_subset (openSquare_subset_columnRect
    (support_closedPiece h hup hT hp.1).2)⟩
  contMDiffOn_chart _ := contMDiffOn_shellChart
  injOn_chart _ := injOn_shellChart
  preservesAt_chart _ _ hp := preservesAt_shellChart hp
  bottom_end := by
    rintro _ ⟨i, rfl⟩
    exact i.elim0
  marks_bottom p hp := hp.elim
  top_end := by
    rintro _ ⟨i, rfl⟩
    exact i.elim0
  marks_top := by
    rintro _ (⟨p, hp, -⟩ | ⟨p, hp, -⟩) <;> exact hp.elim

/-- **The figure of the network is read from its drawing in the shell.** -/
theorem readFigure_shellGraph (h : IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0)
    (hup : IsUprightIn Γ N) (hT : N.trace ⊆ Γ '' openSquare) :
    readFigure readShell (shellGraph h hup hT).figure =
      (N.strandFigure (BareSphere.double k A).height, N.couponFigure) := by
  have hm : ∀ {p : ℝ × ℝ × ℝ}, p ∈ (closedPiece h hup).support → p ∈ openCube ∧ p ∈ shellDomain Γ :=
    fun {p} hp => by
      obtain ⟨h1, h2⟩ := support_closedPiece h hup hT hp
      have h0 : p.1 ∈ Ioo (0 : ℝ) 1 := by rw [h1]; norm_num
      exact ⟨⟨⟨h0, h2.1⟩, h2.2⟩, h0, Γ.rect_subset (openSquare_subset_columnRect h2)⟩
  have h1 : ∀ z ∈ (closedPiece h hup).figure.1, z.1 ∈ (closedPiece h hup).support := by
    rintro _ ⟨r, s, hs, a, -, b, -, c, rfl⟩
    exact Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)
  have h2 : ∀ w ∈ (closedPiece h hup).figure.2, ∀ q, w.1 q ∈ (closedPiece h hup).support := by
    rintro _ ⟨c, rfl⟩ q
    exact Or.inr (mem_iUnion.2 ⟨c, q, q.2, rfl⟩)
  have hne : (shellDomain Γ).Nonempty := ⟨(1 / 2, 1 / 2, 1 / 2), by norm_num,
    Γ.rect_subset (openSquare_subset_columnRect (by constructor <;> norm_num))⟩
  have hfig : (shellGraph h hup hT).figure =
      Figure.image (𝓡∂ (2 + 1)) (shellChart Γ) (closedPiece h hup).figure := by
    refine (iSup_pos hne).trans (congrArg _ (Prod.ext ?_ rfl))
    exact sep_eq_self_iff_mem_true.2 fun z hz => (hm (h1 z hz)).1
  have e1 := readFigure_image (X := BareSphere.sheet k A) (e := readShell) (f := spaceMap Γ 1)
    (contMDiff_readShell.mdifferentiable (by simp)) isOpen_shellDomain contMDiffOn_shellChart
    (fun p hp => readShell_shellChart hp) _ (fun z hz => (hm (h1 z hz)).2)
    fun w hw q => (hm (h2 w hw q)).2
  refine (congrArg (readFigure (X := BareSphere.sheet k A) readShell) hfig).trans (e1.trans ?_)
  exact Prod.ext (strandFigure_eq h hup one_pos hT fun q _ => one_pos).symm
    (couponFigure_eq h hup 1 hT).symm

/-- **Every network of the bare sphere is the graph of a cobordism of the construction.** -/
theorem isFRSCobordism_shellGraph (hN : N.IsFRS (BareSphere.double k A))
    (h : IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0)
    (hup : IsUprightIn Γ N) (hT : N.trace ⊆ Γ '' openSquare) :
    IsFRSCobordism (BareSphere.double k A) ⟨shell, shellGraph h hup hT, 0⟩ :=
  ⟨rfl, readShell, N, isConnectingManifold_shell, hN,
    congrArg Prod.fst (readFigure_shellGraph h hup hT),
    congrArg Prod.snd (readFigure_shellGraph h hup hT)⟩

end FurtherTheory.FRSCorrelator

end
