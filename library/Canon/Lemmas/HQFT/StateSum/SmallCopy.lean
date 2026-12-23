/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Lemmas.Manifold.HomeomorphPullbackMFDeriv
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# Copies of X-manifolds and X-cobordisms along homeomorphisms

A homeomorphism onto a manifold carries its charts, its orientation, its base points and its map
to `X` back to the source, which may live in any other universe.
-/

open HQFT HQFT.StateSum Set
open scoped Manifold ContDiff Topology

universe u v v'

noncomputable section

namespace Supplements

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- An orientation by signs carried back along a homeomorphism that carries charts to charts. -/
def signsAlong (e : N ≃ₜ M)
    (hchart : ∀ y, chartAt H y = e.toOpenPartialHomeomorph.trans (chartAt H (e y)))
    (o : ManifoldOrientation I M) : ManifoldOrientation I N where
  sign y := o.sign (e y)
  eventually_coherent y := by
    filter_upwards [e.continuous.continuousAt.eventually (o.eventually_coherent (e y))] with z hz
    have h : extChartAt I (e z) ∘ (extChartAt I (e y)).symm =
        extChartAt I z ∘ (extChartAt I y).symm := funext fun q => by
      simp only [Function.comp_apply, Manifold.extChartAt_apply_of_chartAt_eq e hchart,
        Manifold.extChartAt_symm_apply_of_chartAt_eq e hchart, e.apply_symm_apply]
    rwa [tangentCoordChange_def, h, ← Manifold.extChartAt_apply_of_chartAt_eq e hchart,
      ← tangentCoordChange_def] at hz

end Orientation

variable {X : Type v'} [TopologicalSpace X] {x : X} {n : ℕ}

/-- A pointed closed manifold carried back along a homeomorphism. -/
def pointedCopy (M : PointedClosedManifold.{u} n) {Z : Type v} [TopologicalSpace Z]
    (e : Z ≃ₜ M.M) : PointedClosedManifold.{v} n :=
  letI := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin n))
  haveI := e.isManifold_pullback (𝓡 n) ∞
  { M := Z
    t2Space := e.symm.t2Space
    compactSpace := e.symm.compactSpace
    orientation := signsAlong e (fun _ => rfl) M.orientation
    basepoints := e ⁻¹' M.basepoints
    existsUnique_basepoint := fun z => by
      have h : ∀ p, p ∈ connectedComponent z ↔ e p ∈ connectedComponent (e z) := fun p =>
        ⟨fun hp => e.continuous.mapsTo_connectedComponent z hp, fun hp => by
          simpa using e.symm.continuous.mapsTo_connectedComponent (e z) hp⟩
      obtain ⟨p, ⟨hp, hpz⟩, hu⟩ := M.existsUnique_basepoint (e z)
      refine ⟨e.symm p, ⟨by simpa using hp, (h _).2 (by simpa using hpz)⟩, fun q hq => ?_⟩
      rw [← hu (e q) ⟨hq.1, (h q).1 hq.2⟩, e.symm_apply_apply] }

/-- The derivative of an inclusion between copies is that of the inclusion. -/
theorem mfderiv_copy {E F H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} {M N Z Y : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    [TopologicalSpace Z] [TopologicalSpace Y] (e : Z ≃ₜ M) (d : Y ≃ₜ N) {f : M → N}
    (hf : MDifferentiable I J f) (z : Z) :
    letI := e.chartedSpacePullback (H := H)
    letI := d.chartedSpacePullback (H := G)
    (mfderiv I J (d.symm ∘ f ∘ e) z : E →L[ℝ] F) = (mfderiv I J f (e z) : E →L[ℝ] F) := by
  let _ := e.chartedSpacePullback (H := H)
  let _ := d.chartedSpacePullback (H := G)
  have h : d ∘ d.symm ∘ f ∘ e = f ∘ e := funext fun y => d.apply_symm_apply _
  have h' : (f ∘ e) ∘ e.symm = f := funext fun y => congrArg f (e.apply_symm_apply _)
  refine (d.mfderiv_pullback J I _ z).trans ?_
  rw [h]
  refine (e.mfderiv_comp_pullback I J _ z (h'.symm ▸ hf (e z))).trans ?_
  rw [h']

/-- The range of an inclusion between copies. -/
theorem range_copy {M N Z Y : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace Z] [TopologicalSpace Y] (e : Z ≃ₜ M) (d : Y ≃ₜ N) (f : M → N) :
    range (d.symm ∘ f ∘ e) = d ⁻¹' range f := by
  rw [range_comp, e.surjective.range_comp]
  exact d.toEquiv.image_symm_eq_preimage _

/-- A cobordism carried back along homeomorphisms onto it and its two bases. -/
def cobordismCopy (W : Cobordism.{u} n) {Z Z₀ Z₁ : Type v} [TopologicalSpace Z]
    [TopologicalSpace Z₀] [TopologicalSpace Z₁] (e : Z ≃ₜ W.W) (e₀ : Z₀ ≃ₜ W.base₀.M)
    (e₁ : Z₁ ≃ₜ W.base₁.M) : Cobordism.{v} n :=
  letI := e.chartedSpacePullback (H := EuclideanHalfSpace (n + 1))
  haveI := e.isManifold_pullback (𝓡∂ (n + 1)) ∞
  { W := Z
    t2Space := e.symm.t2Space
    compactSpace := e.symm.compactSpace
    orientation := signsAlong e (fun _ => rfl) W.orientation
    base₀ := pointedCopy W.base₀ e₀
    base₁ := pointedCopy W.base₁ e₁
    incl₀ := e.symm ∘ W.incl₀ ∘ e₀
    incl₁ := e.symm ∘ W.incl₁ ∘ e₁
    isClosedEmbedding₀ :=
      e.symm.isClosedEmbedding.comp (W.isClosedEmbedding₀.comp e₀.isClosedEmbedding)
    isClosedEmbedding₁ :=
      e.symm.isClosedEmbedding.comp (W.isClosedEmbedding₁.comp e₁.isClosedEmbedding)
    contMDiff₀ := (e.contMDiff_pullback_symm (𝓡∂ (n + 1)) ∞).comp
      (W.contMDiff₀.comp (e₀.contMDiff_pullback (𝓡 n) ∞))
    contMDiff₁ := (e.contMDiff_pullback_symm (𝓡∂ (n + 1)) ∞).comp
      (W.contMDiff₁.comp (e₁.contMDiff_pullback (𝓡 n) ∞))
    disjoint_range := (range_copy e₀ e W.incl₀).symm ▸ (range_copy e₁ e W.incl₁).symm ▸
      W.disjoint_range.preimage e
    range_union := by
      rw [Manifold.boundary_eq_of_chartAt_eq e fun _ => rfl, ← W.range_union, preimage_union]
      exact congrArg₂ (· ∪ ·) (range_copy e₀ e W.incl₀) (range_copy e₁ e W.incl₁)
    orientation₀ := fun m => by
      refine lt_of_eq_of_lt ?_ (W.orientation₀ (e₀ m))
      exact congrArg₂ (fun (a : ℤˣ) A => ((a : ℤ) : ℝ) * boundaryOrientationDet A)
        (congrArg (fun y => W.orientation.sign y * W.base₀.orientation.sign (e₀ m))
          (e.apply_symm_apply _))
        (mfderiv_copy e₀ e (W.contMDiff₀.mdifferentiable (by simp)) m)
    orientation₁ := fun m => by
      refine lt_of_lt_of_eq (W.orientation₁ (e₁ m)) ?_
      exact congrArg₂ (fun (a : ℤˣ) A => ((a : ℤ) : ℝ) * boundaryOrientationDet A)
        (congrArg (fun y => W.orientation.sign y * W.base₁.orientation.sign (e₁ m))
          (e.apply_symm_apply _).symm)
        (mfderiv_copy e₁ e (W.contMDiff₁.mdifferentiable (by simp)) m).symm }

/-- An X-cobordism carried back along homeomorphisms onto it and its two bases. -/
def xCobordismCopy (W : XCobordism.{u} X x n) {Z Z₀ Z₁ : Type v} [TopologicalSpace Z]
    [TopologicalSpace Z₀] [TopologicalSpace Z₁] (e : Z ≃ₜ W.W) (e₀ : Z₀ ≃ₜ W.base₀.M)
    (e₁ : Z₁ ≃ₜ W.base₁.M) : XCobordism.{v} X x n where
  toCobordism := cobordismCopy W.toCobordism e e₀ e₁
  charMap := W.charMap.comp (e : C(Z, W.W))
  charMap_basepoint₀ p hp :=
    (congrArg W.charMap (e.apply_symm_apply _)).trans (W.charMap_basepoint₀ (e₀ p) hp)
  charMap_basepoint₁ p hp :=
    (congrArg W.charMap (e.apply_symm_apply _)).trans (W.charMap_basepoint₁ (e₁ p) hp)

section Mark

variable {M : XManifold.{u} X x 2} {N : XManifold.{v} X x 2} (e : N.M ≃ₜ M.M)
  (hchart : ∀ z, chartAt (EuclideanSpace ℝ (Fin 2)) z =
    e.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin 2)) (e z)))
  (hchar : ∀ z, N.charMap z = M.charMap (e z)) (m : Mark x M)

/-- A mark carried back along a homeomorphism. -/
def markCopy : Mark x N where
  T := { m.T with toHomeomorph := m.T.toHomeomorph.trans e.symm }
  isOfClass := m.isOfClass.transfer e hchart
  path v := (m.path v).cast ((hchar _).trans (congrArg M.charMap (e.apply_symm_apply _))) rfl

/-- A copy of a mark has its degrees. -/
theorem markCopy_deg {G : Type*} [Group G] (φ : FundamentalGroup.Concat X x ≃* G) :
    (markCopy e hchart hchar m).deg φ = m.deg φ := by
  funext a b
  by_cases h : {a, b} ∈ m.T.complex.faces
  · refine edgeDegree_map φ (T := m.T) (T' := (markCopy e hchart hchar m).T) (ι := id)
      (f := (e.symm : C(M.M, N.M))) Function.injective_id ?_ ?_ N.charMap M.charMap
      (fun w => ((hchar _).trans (congrArg M.charMap (e.apply_symm_apply w))).symm) m.path
      (markCopy e hchart hchar m).path
      (fun w => ⟨((hchar _).trans (congrArg M.charMap (e.apply_symm_apply _))).symm,
        Path.Homotopic.refl _⟩) h
    · exact fun s hs => (Finset.image_id (s := s)).symm ▸ hs
    · exact fun y y' hy => congrArg e.symm (congrArg m.T.toHomeomorph (Subtype.ext (funext hy)))
  · exact (edgeDegree_of_notMem φ (markCopy e hchart hchar m).T _ _ h).trans
      (edgeDegree_of_notMem φ m.T M.charMap m.path h).symm

end Mark

section Filling

variable {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  {Z Z₀ Z₁ : Type v} [TopologicalSpace Z] [TopologicalSpace Z₀] [TopologicalSpace Z₁]
  (e : Z ≃ₜ W.W) (e₀ : Z₀ ≃ₜ W.base₀.M) (e₁ : Z₁ ≃ₜ W.base₁.M)

variable (m₀) in
/-- The copy of a mark of the incoming base. -/
def inMarkCopy : Mark x (xCobordismCopy W e e₀ e₁).xBase₀ :=
  markCopy (M := W.xBase₀) (N := (xCobordismCopy W e e₀ e₁).xBase₀) e₀ (fun _ => rfl)
    (fun _ => congrArg W.charMap (e.apply_symm_apply _)) m₀

variable (m₁) in
/-- The copy of a mark of the outgoing base. -/
def outMarkCopy : Mark x (xCobordismCopy W e e₀ e₁).xBase₁ :=
  markCopy (M := W.xBase₁) (N := (xCobordismCopy W e e₀ e₁).xBase₁) e₁ (fun _ => rfl)
    (fun _ => congrArg W.charMap (e.apply_symm_apply _)) m₁

/-- A filling carried back along homeomorphisms. -/
def fillingCopy (F : Filling W m₀ m₁) :
    Filling (xCobordismCopy W e e₀ e₁) (inMarkCopy m₀ e e₀ e₁) (outMarkCopy m₁ e e₀ e₁) where
  T := { F.T with toHomeomorph := F.T.toHomeomorph.trans e.symm }
  isOfClass :=
    letI := e.chartedSpacePullback (H := EuclideanHalfSpace (2 + 1))
    haveI := e.isManifold_pullback (𝓡∂ (2 + 1)) ∞
    F.isOfClass.transfer e fun _ => rfl
  sign := F.sign
  isFundamentalCycle :=
    letI := e.chartedSpacePullback (H := EuclideanHalfSpace (2 + 1))
    haveI := e.isManifold_pullback (𝓡∂ (2 + 1)) ∞
    (TriangulationB.signedChain_isFundamentalCycle_transfer_iff
      (o₀ := (signsAlong e (fun _ => rfl) W.orientation).toOrientation) e
      (fun _ => rfl) (fun _ => rfl) F.sign).1 F.isFundamentalCycle
  ι₀ := F.ι₀
  ι₁ := F.ι₁
  injective₀ := F.injective₀
  injective₁ := F.injective₁
  lt₀ := F.lt₀
  lt₁ := F.lt₁
  mem₀ := F.mem₀
  mem₁ := F.mem₁
  apply₀ y y' h := congrArg e.symm ((F.apply₀ y y' h).trans
    (congrArg W.incl₀ (e₀.apply_symm_apply _).symm))
  apply₁ y y' h := congrArg e.symm ((F.apply₁ y y' h).trans
    (congrArg W.incl₁ (e₁.apply_symm_apply _).symm))
  path v := (F.path v).cast (congrArg W.charMap (e.apply_symm_apply _)) rfl
  path₀ v := by
    obtain ⟨h, hp⟩ := F.path₀ v
    have h₁ : W.charMap (e (e.symm (W.incl₀ (e₀ (e₀.symm (m₀.T.vertex v)))))) =
        W.xBase₀.charMap (m₀.T.vertex v) :=
      congrArg W.charMap ((e.apply_symm_apply _).trans (congrArg W.incl₀ (e₀.apply_symm_apply _)))
    exact ⟨(h₁.trans h).trans (congrArg W.charMap (e.apply_symm_apply _)).symm,
      hp.pathCast h₁ rfl⟩
  path₁ v := by
    obtain ⟨h, hp⟩ := F.path₁ v
    have h₁ : W.charMap (e (e.symm (W.incl₁ (e₁ (e₁.symm (m₁.T.vertex v)))))) =
        W.xBase₁.charMap (m₁.T.vertex v) :=
      congrArg W.charMap ((e.apply_symm_apply _).trans (congrArg W.incl₁ (e₁.apply_symm_apply _)))
    exact ⟨(h₁.trans h).trans (congrArg W.charMap (e.apply_symm_apply _)).symm,
      hp.pathCast h₁ rfl⟩

/-- A copy of a filling has its degrees. -/
theorem fillingCopy_deg {G : Type*} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
    (F : Filling W m₀ m₁) : (fillingCopy e e₀ e₁ F).deg φ = F.deg φ := by
  funext a b
  by_cases h : {a, b} ∈ F.T.complex.faces
  · refine edgeDegree_map φ (T := F.T) (T' := (fillingCopy e e₀ e₁ F).T) (ι := id)
      (f := (e.symm : C(W.W, Z))) Function.injective_id ?_ ?_
      (xCobordismCopy W e e₀ e₁).charMap W.charMap
      (fun w => (congrArg W.charMap (e.apply_symm_apply w)).symm) F.path
      (fillingCopy e e₀ e₁ F).path
      (fun w => ⟨(congrArg W.charMap (e.apply_symm_apply _)).symm,
        Path.Homotopic.refl _⟩) h
    · exact fun s hs => (Finset.image_id (s := s)).symm ▸ hs
    · exact fun y y' hy => congrArg e.symm (congrArg F.T.toHomeomorph (Subtype.ext (funext hy)))
  · exact (edgeDegree_of_notMem φ (fillingCopy e e₀ e₁ F).T _ _ h).trans
      (edgeDegree_of_notMem φ F.T W.charMap F.path h).symm

section Value

open CategoryTheory MonoidalCategory TensorCat

universe w w' v₁ u₁

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)

/-- A copy of a filling has its value. -/
theorem fillingCopy_value (F : Filling W m₀ m₁) :
    (fillingCopy e e₀ e₁ F).value φ R ≍ F.value φ R := by
  have h := fillingCopy_deg e e₀ e₁ φ F
  have h₀ : (inMarkCopy m₀ e e₀ e₁).deg φ = m₀.deg φ := markCopy_deg _ _ _ _ φ
  have h₁ : (outMarkCopy m₁ e e₀ e₁).deg φ = m₁.deg φ := markCopy_deg _ _ _ _ φ
  unfold Filling.value Filling.edgeWeight Filling.triangleWeight Mark.Col Mark.EdgeColouring
    Mark.label
  generalize (inMarkCopy m₀ e e₀ e₁).deg φ = d₀ at *
  generalize (outMarkCopy m₁ e e₀ e₁).deg φ = d₁ at *
  generalize (fillingCopy e e₀ e₁ F).deg φ = d at *
  subst h₀ h₁ h
  rfl

end Value

end Filling

end Supplements

end
