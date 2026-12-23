/-
The vectors of the cobordisms of the bare sphere.
-/
import Canon.Lemmas.FurtherTheory.FRSCorrelator.IslandVector
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SameNetwork
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereLine
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereValue
import Canon.Lemmas.FurtherTheory.GraphFunctorRestriction

/-!
# The correlator of the bare sphere

A network of the construction on the round sphere without insertions is a closed diagram in a ball
of the shell, whose value is the unit followed by the counit.  The shell closes to `S² × S¹`, whose
number is `1`.  So in every Reshetikhin–Turaev theory all cobordisms of the construction have one
vector, the vector of the shell without graph times the number of the algebra.

## Main definitions

* `FurtherTheory.FRSCorrelator.islandChart`: a ball of the shell.
* `FurtherTheory.FRSCorrelator.plainShell`: the shell without graph.

## Main results

* `FurtherTheory.FRSCorrelator.fillingVector_of_isFRSCobordism`: the vector.
* `FurtherTheory.FRSCorrelator.fillingVector_plainShell_ne_zero`: it is not zero.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set Function DGGPR BordismB TensorCat
open DefectTQFT DefectTQFT.FRS FurtherTheory.GraphTheory RibbonGraphB
open CGP.Keychain FurtherTheory.GraphTheory.MarkedSphere
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

section Chart

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {Γ : ColumnChart (BareSphere.sheet k A)}
  {N : Network (BareSphere.sheet k A)}

/-- A chart of the middle half of the shell. -/
def islandChart (Γ : ColumnChart (BareSphere.sheet k A)) (p : ℝ × ℝ × ℝ) : shell.carrier :=
  shellChart Γ (1 / 4 + p.1 / 2, p.2)

/-- Its domain. -/
def islandDomain (Γ : ColumnChart (BareSphere.sheet k A)) : Set (ℝ × ℝ × ℝ) :=
  Ioo (-1 / 2) (3 / 2) ×ˢ Γ.dom

omit [RightRigidCategory C] in
theorem isOpen_islandDomain : IsOpen (islandDomain Γ) :=
  isOpen_Ioo.prod Γ.isOpen_dom

omit [RightRigidCategory C] in
theorem mem_shellDomain_of_mem_islandDomain {p : ℝ × ℝ × ℝ} (hp : p ∈ islandDomain Γ) :
    (1 / 4 + p.1 / 2, p.2) ∈ shellDomain Γ :=
  ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩

omit [RightRigidCategory C] in
theorem readShell_islandChart {p : ℝ × ℝ × ℝ} (hp : p ∈ islandDomain Γ) :
    readShell (islandChart Γ p) = spaceMap Γ (1 / 2) p :=
  (readShell_shellChart (mem_shellDomain_of_mem_islandDomain hp)).trans
    (Prod.ext rfl (show 1 * (2 * (1 / 4 + p.1 / 2) - 1) = 1 / 2 * (2 * p.1 - 1) by ring))

omit [RightRigidCategory C] in
theorem contMDiffOn_islandChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (islandChart Γ) (islandDomain Γ) :=
  contMDiffOn_shellChart.comp (t := shellDomain Γ)
    (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (1 / 4 + p.1 / 2, p.2)).contMDiff.contMDiffOn
    fun _ hp => mem_shellDomain_of_mem_islandDomain hp

omit [RightRigidCategory C] in
theorem injOn_islandChart : InjOn (islandChart Γ) (islandDomain Γ) := fun p hp q hq e => by
  have h := injOn_shellChart (mem_shellDomain_of_mem_islandDomain hp)
    (mem_shellDomain_of_mem_islandDomain hq) e
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (by linarith) h2

omit [RightRigidCategory C] in
theorem preservesAt_islandChart {p : ℝ × ℝ × ℝ} (hp : p ∈ islandDomain Γ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      shell.orientation (islandChart Γ) p := by
  have hs := (contMDiffOn_islandChart (Γ := Γ)).contMDiffAt (isOpen_islandDomain.mem_nhds hp)
  refine Manifold.Orientation.PreservesAt.of_comp_left (preserves_readShell _) ?_
    (contMDiff_readShell.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  exact (preservesAt_spaceMap one_half_pos hp.2).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_islandDomain.mem_nhds hp) fun q hq =>
      (readShell_islandChart hq).symm)

omit [RightRigidCategory C] in
theorem cube_subset_islandDomain :
    Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ islandDomain Γ := fun p hp =>
  ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    Γ.rect_subset (unitSquare_subset_columnRect hp.2)⟩

omit [RightRigidCategory C] in
/-- The chart misses the ends of the shell. -/
theorem islandChart_ne_outEnd {p : ℝ × ℝ × ℝ} (hp : p ∈ islandDomain Γ) (y) :
    islandChart Γ p ≠ shell.outEnd y := fun e => by
  have h := (readShell_islandChart hp).symm.trans ((congrArg readShell e).trans
    (readShell_outEnd y))
  have h2 : 1 / 2 * (2 * p.1 - 1) = (RoundSheets.incl y).2 := congrArg Prod.snd h
  obtain ⟨h3, h4⟩ := hp.1
  rcases y with y | y
  · have : (RoundSheets.incl (Sum.inl y)).2 = 1 := rfl
    linarith
  · have : (RoundSheets.incl (Sum.inr y)).2 = -1 := rfl
    linarith

/-- The drawing of a network in the shell is drawn by the chart of its middle half. -/
theorem figure_shellGraph (h : IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0)
    (hup : IsUprightIn Γ N) (hT : N.trace ⊆ Γ '' openSquare) :
    (shellGraph h hup hT).figure =
      Figure.image (𝓡∂ (2 + 1)) (islandChart Γ) (closedPiece h hup).figure := by
  have hm : ∀ p ∈ (closedPiece h hup).support, p ∈ islandDomain Γ := fun p hp => by
    obtain ⟨h1, h2⟩ := support_closedPiece h hup hT hp
    exact ⟨by rw [h1]; norm_num, Γ.rect_subset (openSquare_subset_columnRect h2)⟩
  refine readFigure_injective (X := BareSphere.sheet k A) injective_readShell
    (injective_mfderiv_of_isConnectingManifold (isConnectingManifold_shell (k := k) (A := A)))
    ((readFigure_shellGraph h hup hT).trans (Eq.trans ?_ (readFigure_image
      (X := BareSphere.sheet k A) (e := readShell) (f := spaceMap Γ (1 / 2))
      (contMDiff_readShell.mdifferentiable (by simp)) isOpen_islandDomain contMDiffOn_islandChart
      (fun p hp => readShell_islandChart hp) _ ?_ ?_).symm))
  · exact Prod.ext (strandFigure_eq h hup one_half_pos hT fun q _ => one_pos)
      (couponFigure_eq h hup (1 / 2) hT)
  · rintro _ ⟨r, s, hs, a, -, b, -, c, rfl⟩
    exact hm _ (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩))
  · rintro _ ⟨c, rfl⟩ q
    exact hm _ (Or.inr (mem_iUnion.2 ⟨c, q, q.2, rfl⟩))

end Chart

section Closing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A filling without graph which closes up does so with its outgoing end read through an
isomorphism. -/
theorem exists_isGluing_plain {R S T : DecoratedSurface C} (hT : T.marks = ∅)
    {M : DecoratedCobordism DecoratedSurface.empty R}
    {N : DecoratedCobordism S DecoratedSurface.empty}
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {c : SurfaceIso R S} (h : M.IsGluing (N.relabelIn c) X) (hM : M.graph.figure = (∅, ∅))
    (hN : N.graph.figure = (∅, ∅)) (g : SurfaceIso T R) :
    ∃ N' : DecoratedCobordism T DecoratedSurface.empty, N'.graph.figure = (∅, ∅) ∧
      (DecoratedCobordism.plain rfl hT (M.relabelOut g.symm).toBordismB M.weight).IsGluing
        N' X := by
  refine ⟨(N.relabelIn c).relabelIn g, hN, ?_⟩
  obtain ⟨j₁, j₂, hj, hs, h1, h2, hw⟩ := h.relabel_middle g
  have hM' : (M.relabelOut g.symm).graph.figure = (∅, ∅) := hM
  have e : (M.relabelOut g.symm).graph.support = ∅ := by
    rw [support_eq_empty_iff rfl hT, hM']
    simp
  have e1 := CobordismGraph.support_withoutRibbons rfl hT (M.relabelOut g.symm).toBordismB
  have e2 := CobordismGraph.figure_withoutRibbons rfl hT (M.relabelOut g.symm).toBordismB
  rw [e, ← e1] at hs
  rw [hM', ← e2] at h1 h2
  exact ⟨j₁, j₂, hj, hs, h1, h2, hw⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A sphere beside a surface without marked points has none. -/
theorem marks_unmarked_sum {T : DecoratedSurface C} (hT : T.marks = ∅) :
    ((BareSphere.unmarked : DecoratedSurface C).sum T).marks = ∅ :=
  union_empty_iff.2 ⟨image_eq_empty.2 rfl, image_eq_empty.2 hT⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Two spheres without marked points, the lower one reflected, as decorated surfaces. -/
def flipIso : SurfaceIso ((BareSphere.unmarked : DecoratedSurface C).sum BareSphere.unmarked)
    (BareSphere.unmarked.sum (opposite BareSphere.unmarked)) where
  toDiffeomorph := flipLower
  preserves := preserves_flipLower
  image_marks := by
    rw [marks_unmarked_sum rfl, marks_unmarked_sum (image_empty _), image_empty]
  comap_lagrangian := by
    have h : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
        (RoundSphere.S2 ⊕ RoundSphere.S2) ℝ 1) := inferInstance
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)

variable {n : ℕ} (T : MarkTubes (BareSphere.unmarked : DecoratedSurface C) n)

theorem figure_inCob : (Bent.inCob T 0).graph.figure = (∅, ∅) :=
  (Bent.figure_inGraph T).trans (GraphRestriction.verticalFigure_eq_empty rfl _)

theorem figure_outCob : (Bent.outCob T 0).graph.figure = (∅, ∅) :=
  (Bent.figure_outGraph T).trans (GraphRestriction.verticalFigure_eq_empty rfl _)

/-- The bent cylinders over the sphere glue to `S² × S¹`. -/
theorem isGluing_plainProduct : (Bent.inCob T 0).IsGluing ((Bent.outCob T 0).relabelIn
    (SurfaceIso.sumComm BareSphere.unmarked (opposite BareSphere.unmarked))) plainProduct := by
  have hc : circlesFigure (C := C) ∅ univ = ∅ :=
    eq_empty_of_forall_notMem (by rintro _ ⟨_, h, -⟩; exact h)
  exact isGluing_circles T 0 0 ((CobordismGraph.figure_withoutRibbons rfl rfl _).trans
    (congrArg (·, ∅) hc.symm))

/-- The shell without graph. -/
def plainShell : DecoratedCobordism DecoratedSurface.empty
    ((BareSphere.unmarked : DecoratedSurface C).sum BareSphere.unmarked) :=
  DecoratedCobordism.plain rfl (marks_unmarked_sum rfl) shell 0

end Closing

section Vector

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {d : k}

/-- The number of `S² × S¹` without graph. -/
theorem closedValue_plainProduct (Z : RTTheory k θ d) :
    closedValue Z.map Z.unit plainProduct = 1 := by
  have h := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k))
    (map_plainProduct Z)
  rw [finrank_obj_unmarked Z, Nat.cast_one, one_smul] at h
  exact h

/-- The space of two spheres without marked points is a line. -/
theorem finrank_obj_double (Z : RTTheory k θ d) : Module.finrank k
    (Z.obj ((BareSphere.unmarked : DecoratedSurface C).sum BareSphere.unmarked)) = 1 := by
  refine (Z.μ _ _).toLinearEquiv.finrank_eq.symm.trans
    ((Module.finrank_tensorProduct (R := k) (S := k)).trans ?_)
  rw [finrank_obj_unmarked Z]

variable [MonoidalPreadditive C] [MonoidalLinear k C] {A : C} [FrobeniusObj A]
  {N : Network (BareSphere.sheet k A)} {Γ : ColumnChart (BareSphere.sheet k A)}

/-- The vector of a network drawn in the shell. -/
theorem fillingVector_shellGraph (Z : RTTheory k θ d) (hθ : IsRibbon θ)
    (hs : IsSymmetricAlgebra A θ ε[A]) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {a : k}
    (ha : η[A] ≫ ε[A] = a • 𝟙 (𝟙_ C)) (hN : N.IsFRS (BareSphere.double k A))
    (h : IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0) (hup : IsUprightIn Γ N)
    (hT : N.trace ⊆ Γ '' openSquare) :
    fillingVector Z.map Z.unit (⟨shell, shellGraph h hup hT, 0⟩ :
      DecoratedCobordism DecoratedSurface.empty (BareSphere.double k A).surface) =
      a • fillingVector Z.map Z.unit plainShell := by
  obtain ⟨Λ, G, hfig, hG, he⟩ := exists_closedDiagram hθ hs hμΔ ha hN h hup hT
  have : ConnectedSpace (plainProduct (C := C)).toBordismB.carrier :=
    inferInstanceAs (ConnectedSpace Space)
  obtain ⟨n, ⟨T⟩⟩ := exists_markTubes (BareSphere.unmarked : DecoratedSurface C)
  obtain ⟨N', hN', hg⟩ := exists_isGluing_plain (marks_unmarked_sum rfl) (isGluing_plainProduct T)
    (figure_inCob T) (figure_outCob T) flipIso
  exact fillingVector_chart Z (marks_unmarked_sum rfl) (finrank_obj_double Z) hg
    (CobordismGraph.figure_withoutRibbons rfl (marks_unmarked_sum rfl) _) hN' (by
      rw [closedValue_plainProduct]; exact one_ne_zero) isOpen_islandDomain cube_subset_islandDomain
    contMDiffOn_islandChart injOn_islandChart (fun p hp => preservesAt_islandChart hp)
    (fun p hp => islandChart_ne_outEnd hp) ((figure_shellGraph h hup hT).trans
      (congrArg _ hfig.symm)) hG he

omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The twist of a theory is ribbon. -/
theorem isRibbon_of_theory (Z : RTTheory k θ d) : IsRibbon θ := by
  obtain ⟨_, _, ⟨_, hz⟩, _⟩ := Z.isGraphTQFT.2.2 plainProduct
    (inferInstanceAs (ConnectedSpace Space))
  exact hz.1.1.1.2

/-- **The vector of the sphere** does not depend on the network: it is the vector of the shell
without graph times the number of the algebra. -/
theorem fillingVector_of_isFRSCobordism (Z : RTTheory k θ d)
    (hs : IsSymmetricAlgebra A θ ε[A]) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {a : k}
    (ha : η[A] ≫ ε[A] = a • 𝟙 (𝟙_ C))
    {M : DecoratedCobordism DecoratedSurface.empty (BareSphere.double k A).surface}
    (hM : IsFRSCobordism (BareSphere.double k A) M) :
    fillingVector Z.map Z.unit M = a • fillingVector Z.map Z.unit plainShell := by
  obtain ⟨hw, e, N, he, hN, h1, h2⟩ := hM
  obtain ⟨Γ, h, hup, hT⟩ := exists_planar hN
  refine Eq.trans ?_ (fillingVector_shellGraph Z (isRibbon_of_theory Z) hs hμΔ ha hN h hup hT)
  have hi := isDiffeomorphic_of_readFigure (D := BareSphere.double k A)
    (M' := ⟨shell, shellGraph h hup hT, 0⟩)
    (marks_unmarked_sum rfl) he isConnectingManifold_shell
    ((Prod.ext h1 h2).trans (readFigure_shellGraph h hup hT).symm) hw
  rw [fillingVector, fillingVector, show Z.map M = _ from Z.isGraphTQFT.1.map_congr _ _ hi]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The vector of the shell without graph is not zero. -/
theorem fillingVector_plainShell_ne_zero (Z : RTTheory k θ d) :
    fillingVector Z.map Z.unit plainShell ≠ 0 := fun h => by
  obtain ⟨n, ⟨T⟩⟩ := exists_markTubes (BareSphere.unmarked : DecoratedSurface C)
  obtain ⟨N', hN', hg⟩ := exists_isGluing_plain (marks_unmarked_sum rfl) (isGluing_plainProduct T)
    (figure_inCob T) (figure_outCob T) flipIso
  have h1 := (closedValue_of_isGluing Z hg).symm.trans (closedValue_plainProduct Z)
  have h2 : fillingVector Z.map Z.unit (DecoratedCobordism.plain rfl (marks_unmarked_sum rfl)
      ((Bent.inCob T 0).relabelOut flipIso.symm).toBordismB (Bent.inCob T 0).weight) = 0 := h
  rw [h2, map_zero, map_zero] at h1
  exact zero_ne_one h1

end Vector

end FurtherTheory.FRSCorrelator

end
