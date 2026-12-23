/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Kernel.Graph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FullMatrix
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Empty
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Regroup
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Union

/-!
# The graph HQFT of the state sum of coloured cobordisms

The frames of a coloured surface, with the matrices of cylinders as changes, form a vector space.
The matrices of coloured cobordisms are linear maps between these spaces.

## Main definitions

* `FurtherTheory.GraphHQFT.stripKernel`: the spaces and matrices of the state sum.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum Matrix
open FurtherTheorems.GraphHQFT (FramedSpace)
open scoped Kronecker

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {hS : IsGCentreConstruction γ S} {R : Reps k γ}
  [Nonempty R.Label] (hR : IsStandard hS R)

/-- The space of a coloured surface. -/
def framedSpace (M : ColouredSurface S T.fundamentalGroupEquiv) : FramedSpace k where
  Frame := Frame M
  nonempty := inferInstance
  State a := a.State R
  fintype _ := inferInstance
  change a b := M.chosenCylinder.fullMat hS R a b
  change_mul a b c := M.chosenCylinder.fullMat_mul_cylinder hR a b c

/-- The linear map of a coloured cobordism. -/
def framedHom {M N : ColouredSurface S T.fundamentalGroupEquiv} (P : ColouredCobordism M N) :
    (framedSpace hR M).Hom (framedSpace hR N) where
  mat a b := P.fullMat hS R a b
  mat_change a a' b := P.fullMat_mul_cylinder hR a a' b
  change_mat a b b' := P.cylinder_mul_fullMat hR a b b'

section Union

variable {M N L : ColouredSurface S T.fundamentalGroupEquiv} (D : M.DisjointUnion N L)

/-- A frame of a disjoint union that is made of two given ones. -/
def Frame.union (a : Frame M) (b : Frame N) : Frame L :=
  (Frame.exists_union D a b).choose

theorem Frame.isPart_union (a : Frame M) (b : Frame N) : a.IsPart D.i (a.union D b) :=
  (Frame.exists_union D a b).choose_spec.1

theorem Frame.isPart_union' (a : Frame M) (b : Frame N) : b.IsPart D.j (a.union D b) :=
  (Frame.exists_union D a b).choose_spec.2.1

variable (R) in
/-- Its states are the pairs of states. -/
def Frame.unionState (a : Frame M) (b : Frame N) : (a.union D b).State R ≃ a.State R × b.State R :=
  ((Frame.exists_union D a b).choose_spec.2.2 R).choose

theorem Frame.isPair_union (a : Frame M) (b : Frame N) (r : (a.union D b).State R) :
    IsPair D (Frame.unionState R D a b r).1 (Frame.unionState R D a b r).2 r :=
  ((Frame.exists_union D a b).choose_spec.2.2 R).choose_spec r

theorem Frame.isPair_symm_union (a : Frame M) (b : Frame N) (s : a.State R) (t : b.State R) :
    IsPair D s t ((Frame.unionState R D a b).symm (s, t)) := by
  simpa using Frame.isPair_union D a b ((Frame.unionState R D a b).symm (s, t))

variable {D}

include hR

omit hR in
theorem isTied_chosenCylinder (M : ColouredSurface S T.fundamentalGroupEquiv) :
    M.chosenCylinder.graph.IsTied := fun c =>
  absurd c.2 (by simp [M.nonempty_chosenCylinder.some.coupons_eq])

/-- The changes of frames of an empty surface. -/
theorem chosenCylinder_fullMat_of_isEmpty (hM : IsEmpty M.M) (a b : Frame M) (i j) :
    M.chosenCylinder.fullMat hS R a b i j = 1 := by
  have : IsEmpty M.chosenCylinder.space.W :=
    M.nonempty_chosenCylinder.some.toDiffeomorph.symm.toEquiv.isEmpty
  rw [ColouredCobordism.fullMat_eq_mat hR (isTied_chosenCylinder M)]
  exact ColouredCobordism.mat_of_isEmpty hS _ this _ _

/-- The change of frames that are made of frames of two parts. -/
theorem chosenCylinder_fullMat_eq {a a' : Frame M} {b b' : Frame N} {f f' : Frame L}
    (ha : a.IsPart D.i f) (hb : b.IsPart D.j f) (ha' : a'.IsPart D.i f') (hb' : b'.IsPart D.j f')
    {s : a.State R} {t : b.State R} {r : f.State R} (hr : Frame.IsPair D s t r)
    {s' : a'.State R} {t' : b'.State R} {r' : f'.State R} (hr' : Frame.IsPair D s' t' r') :
    L.chosenCylinder.fullMat hS R f f' r' r =
      M.chosenCylinder.fullMat hS R a a' s' s * N.chosenCylinder.fullMat hS R b b' t' t := by
  rw [ColouredCobordism.fullMat_eq_mat hR (isTied_chosenCylinder L),
    ColouredCobordism.fullMat_eq_mat hR (isTied_chosenCylinder M),
    ColouredCobordism.fullMat_eq_mat hR (isTied_chosenCylinder N)]
  exact ColouredCobordism.Cylinder.mat_union hR D M.nonempty_chosenCylinder.some
    N.nonempty_chosenCylinder.some L.nonempty_chosenCylinder.some ha hb ha' hb' hr hr'

end Union

/-- **The state sum of coloured cobordisms.** -/
def stripKernel : Kernel S T.fundamentalGroupEquiv where
  framed := framedSpace hR
  hom P := framedHom hR P
  hom_iso {M N _ _} f h :=
    ⟨(nonempty_frame M).some, (nonempty_frame N).some,
      ColouredCobordism.fullMat_eq_of_sameMorphism hR (.isomorphism f h) _ _⟩
  hom_stabilise {M N _ _} J h s t hst :=
    ⟨(nonempty_frame M).some, (nonempty_frame N).some,
      ColouredCobordism.fullMat_eq_of_sameMorphism hR (.stabilisation J h s t hst) _ _⟩
  hom_conjugate {M N _} κ D s t hD hD' hst :=
    ⟨(nonempty_frame M).some, (nonempty_frame N).some,
      ColouredCobordism.fullMat_eq_of_sameMorphism hR (.conjugation κ D s t hD hD' hst) _ _⟩
  hom_cylinder {M _} h :=
    ⟨(nonempty_frame M).some, (nonempty_frame M).some, ColouredCobordism.fullMat_cylinder hR h _ _⟩
  hom_composite {L M N _ _ _} D :=
    ⟨(nonempty_frame L).some, (nonempty_frame M).some, (nonempty_frame N).some,
      D.fullMat_eq hR _ _ _⟩
  product {M N L} D :=
    { frame := fun a b => a.union D b
      state := fun a b => Frame.unionState R D a b
      change_frame := fun a b a' b' => Matrix.ext fun ⟨s', t'⟩ ⟨s, t⟩ =>
        chosenCylinder_fullMat_eq hR (a.isPart_union D b) (a.isPart_union' D b)
          (a'.isPart_union D b') (a'.isPart_union' D b') (a.isPair_symm_union D b s t)
          (a'.isPair_symm_union D b' s' t') }
  hom_union {L L' _ M M' _ D₀ D₁ P P' Q} D := by
    let a := (nonempty_frame L).some
    let b := (nonempty_frame L').some
    let a' := (nonempty_frame M).some
    let b' := (nonempty_frame M').some
    refine ⟨a, b, a', b', Matrix.ext fun ⟨s', t'⟩ ⟨s, t⟩ => ?_⟩
    obtain ⟨E⟩ := D.nonempty_tied
    have h := E.mat_eq hR P.isTied_tied P'.isTied_tied (a.isPart_union D₀ b) (a.isPart_union' D₀ b)
      (a'.isPart_union D₁ b') (a'.isPart_union' D₁ b') (a.isPair_symm_union D₀ b s t)
      (a'.isPair_symm_union D₁ b' s' t')
    refine (congrArg₂ (· * ·) ((Weight.scalar S _).total_union D) h).trans ?_
    exact mul_mul_mul_comm _ _ _ _
  product_symm {M N L} D := by
    let a := (nonempty_frame M).some
    let b := (nonempty_frame N).some
    refine ⟨a, b, Matrix.ext fun r' r => ?_⟩
    have h := (b.isPair_union D.symm a r').symm
    refine (chosenCylinder_fullMat_eq (D := D) hR (a.isPart_union D b) (a.isPart_union' D b)
      (b.isPart_union' D.symm a) (b.isPart_union D.symm a) (a.isPair_union D b r) h).trans ?_
    exact (chosenCylinder_fullMat_eq hR (a.isPart_union D b) (a.isPart_union' D b)
      (a.isPart_union D b) (a.isPart_union' D b) (a.isPair_union D b r)
      (a.isPair_symm_union D b _ _)).symm
  product_assoc {L M N LM MN LMN} D₁ D₂ E₁ E₂ hL hM hN h₁ h₂ h₃ := by
    let a := (nonempty_frame L).some
    let b := (nonempty_frame M).some
    let c := (nonempty_frame N).some
    refine ⟨a, b, c, Matrix.ext fun r' r => ?_⟩
    have hf := Frame.IsPart.assoc h₁ h₂ h₃ (a.isPart_union D₁ b) (a.isPart_union' D₁ b)
      (b.isPart_union E₁ c) (b.isPart_union' E₁ c) (a.isPart_union E₂ (b.union E₁ c))
      (a.isPart_union' E₂ (b.union E₁ c))
    have hr := Frame.IsPair.assoc h₁ h₂ h₃ (a.isPair_symm_union D₁ b _ _)
      (b.isPair_union E₁ c _) (a.isPair_union E₂ (b.union E₁ c) r')
    refine (chosenCylinder_fullMat_eq hR ((a.union D₁ b).isPart_union D₂ c)
      ((a.union D₁ b).isPart_union' D₂ c) hf.1 hf.2 ((a.union D₁ b).isPair_union D₂ c r)
      hr).trans ?_
    exact (chosenCylinder_fullMat_eq hR ((a.union D₁ b).isPart_union D₂ c)
      ((a.union D₁ b).isPart_union' D₂ c) ((a.union D₁ b).isPart_union D₂ c)
      ((a.union D₁ b).isPart_union' D₂ c) ((a.union D₁ b).isPair_union D₂ c r)
      ((a.union D₁ b).isPair_symm_union D₂ c _ _)).symm
  isUnit hM :=
    { unique := fun a => Frame.nonempty_unique a
      change_eq := fun a b i j => chosenCylinder_fullMat_of_isEmpty hR hM a b i j }
  product_unit {M N} D hM hN h := by
    let a := (nonempty_frame M).some
    let b := (nonempty_frame N).some
    obtain ⟨ha, hb, hp⟩ := Frame.isPart_of_isEmpty D hM hN h a b
    refine ⟨a, b, Matrix.ext fun r' r => ?_⟩
    refine (chosenCylinder_fullMat_eq hR ha hb (a.isPart_union D b) (a.isPart_union' D b)
      (hp r (Frame.unionState R D a b r').2) (a.isPair_union D b r')).trans ?_
    rw [chosenCylinder_fullMat_of_isEmpty hR hN, mul_one]
    rfl

end FurtherTheory.GraphHQFT

end
