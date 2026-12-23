/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.State
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Change

/-!
# Frames with other names

Two frames of a surface with the same triangles, paths and splittings under other names have the
same states, and the matrices of a graph have the same entries.

## Main definitions

* `FurtherTheorems.GraphHQFT.Frame.IsRenamed`: one frame is the other one with other names.
* `FurtherTheorems.GraphHQFT.Frame.Renaming`: other names of triangles and summands.

## Main results

* `FurtherTheorems.GraphHQFT.Region.sum_withTriangles`: other names of the triangles of a region.
* `FurtherTheorems.GraphHQFT.CutBordism.matOf_rename`: the matrix in a frame with other names.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction
open DefectTQFT.TetraSystem (edgeCurve)
open FieldTheoryResults.RimSystem (pathsDegree)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}

namespace Region

variable {P : Region X x} {φ : FundamentalGroup.Concat X x ≃* G} [Nonempty R.Label]

/-- **The names of the triangles do not matter** for the state sum. -/
theorem sum_withTriangles (hP : P.IsRegular) {I : Type}
    {f : I → C(stdSimplex ℝ (Fin 3), P.around.W)} (hf : range f = range P.face)
    (hP' : (P.withTriangles f).IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : P.IsWeight R Ψ) :
    (P.withTriangles f).sum φ R Ψ = P.sum φ R Ψ := by
  have hd : ∀ {a b a' b' : ↥P.graphᶜ} (p : Path a b) (p' : Path a' b'),
      (∀ s, (p' s : P.around.W) = p s) → (pathsDegree φ P.map P.path).deg p' =
        (1 : G)⁻¹ * (pathsDegree φ P.map P.path).deg p * 1 := by
    intro a b a' b' p p' h
    obtain rfl : a' = a := Subtype.ext (by simpa using h 0)
    obtain rfl : b' = b := Subtype.ext (by simpa using h 1)
    obtain rfl : p' = p := Path.ext (funext fun s => Subtype.ext (h s))
    simp
  let F : P.Part (P.withTriangles f) φ :=
    { map := id
      continuousOn := continuousOn_id
      injOn := injOn_id _
      mapsTo := mapsTo_id _
      isLocalCycleAt := fun _ _ _ h => h
      notMem_graph := fun _ _ h => h
      gauge := fun _ => 1
      gauge_vertex := fun _ _ => rfl
      deg_eq := fun p p' _ => hd p p' }
  exact Part.IsWhole.sum_eq (f := F) ⟨(image_id _).ge,
    fun i => (hf.ge (mem_range_self i)).imp fun _ h q => congrArg (· q) h,
    fun i => (hf.le (mem_range_self i)).imp fun _ h q => congrArg (· q) h.symm⟩ hP hP' hγ hc hΨ

end Region

section Colouring

variable {Y I J : Type} [TopologicalSpace Y] {tri : I → C(stdSimplex ℝ (Fin 3), Y)}
  {d : I → Fin 3 → G} {tri' : J → C(stdSimplex ℝ (Fin 3), Y)} {d' : J → Fin 3 → G}

/-- The colourings of triangles with other names. -/
def Colouring.rename (e : J ≃ I) (ht : ∀ j, tri' j = tri (e j)) (hd : ∀ j m, d' j m = d (e j) m) :
    Colouring tri' d' R ≃ Colouring tri d R where
  toFun c :=
    { label := fun i => c.label (e.symm i)
      state := fun i => c.state (e.symm i)
      label_mem := fun i m => by simpa [hd] using c.label_mem (e.symm i) m
      label_eq := fun i m j n h => c.label_eq _ _ _ _ (by simpa [ht] using h)
      state_lt := fun i => c.state_lt _ }
  invFun c :=
    { label := fun j => c.label (e j)
      state := fun j => c.state (e j)
      label_mem := fun j m => (hd j m).symm ▸ c.label_mem (e j) m
      label_eq := fun i m j n h => c.label_eq _ _ _ _ (by simpa [ht] using h)
      state_lt := fun i => c.state_lt _ }
  left_inv c := by simp
  right_inv c := by simp

end Colouring

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

section Frame

variable {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M : LabelledSurface S φ}

/-- **The frame `f'` is the frame `f` with other names** `σ` of its states: the paths are homotopic,
and the states tell the same. -/
structure Frame.IsRenamed (f f' : Frame M R) (σ : f'.State → f.State) : Prop where
  path : ∀ q, (f'.path q).Homotopic (f.path q)
  graph_eq : ∀ j, f'.graph j id = f.graph (σ j) id

/-- Other names of the triangles of a frame and of the summands of its splittings. -/
structure Frame.Renaming (f f' : Frame M R) where
  /-- The triangles. -/
  tri : f'.Tri ≃ f.Tri
  tri_eq : ∀ t, f'.tri t = f.tri (tri t)
  path : ∀ q, (f'.path q).Homotopic (f.path q)
  /-- The summands of the colours of the marked points. -/
  index : ∀ a, (f'.split a).ι ≃ (f.split a).ι
  slit_eq : ∀ a l, splitMap (f'.split a) l = splitMap (f.split a) (index a l)

namespace Frame.Renaming

variable {f f' : Frame M R} (r : f.Renaming f')

theorem degree_eq (t : f'.Tri) (m : Fin 3) : f'.degree t m = f.degree (r.tri t) m := by
  have key : ∀ {o o' : C(stdSimplex ℝ (Fin 3), M.Off)} (_ : o = o'),
      (pathsDegree φ M.charMap.1 f'.path).deg
          ((edgeCurve (m.succAbove 1) (m.succAbove 0)).map o.continuous) =
        (pathsDegree φ M.charMap.1 f.path).deg
          ((edgeCurve (m.succAbove 1) (m.succAbove 0)).map o'.continuous) := by
    rintro o _ rfl
    exact holonomy_congr φ _ (r.path _) (r.path _) (.refl _)
  exact key (ContinuousMap.ext fun q => Subtype.ext (congrArg (· q) (r.tri_eq t)))

/-- The states. -/
def state : f'.State ≃ f.State :=
  (Colouring.rename r.tri r.tri_eq r.degree_eq).prodCongr (Equiv.piCongrRight r.index)

theorem isRenamed : f.IsRenamed f' r.state where
  path := r.path
  graph_eq j := by
    refine Prod.ext (Eq.trans (congrArg range (funext fun t => ?_)) (r.tri.surjective.range_comp _))
      (congrArg range (funext fun a => congrArg (fun m => (_, (⟨_, m⟩ : Σ A, SlitMap R A)))
        (r.slit_eq a (j.2 a))))
    have ht : (r.state j).1.label (r.tri t) = j.1.label t :=
      congrArg j.1.label (r.tri.symm_apply_apply t)
    have ht' : (r.state j).1.state (r.tri t) = j.1.state t :=
      congrArg j.1.state (r.tri.symm_apply_apply t)
    exact congrArg₂ Prod.mk (by rw [r.tri_eq]) (congrArg₂ Prod.mk ht.symm ht'.symm)

end Frame.Renaming

end Frame

variable {hγ : γ.IsGFusion k} [IsIdempotentComplete C]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ} {B : CutBordism M N} {f : Frame M R}
  {g g' : Frame N R}

namespace CutBordism

/-- The choices for another frame with the same paths. -/
def Choice.withFrame (D : B.Choice f g) (h : ∀ q, (g'.path q).Homotopic (g.path q)) :
    B.Choice f g' where
  split := D.split
  path := D.path
  path_inl := D.path_inl
  path_inr m h' := (D.path_inr m h').trans ((h m).symm.pathCast _ _)
  path_corner := D.path_corner

/-- **The matrix in a frame with other names.** -/
theorem matOf_rename [Nonempty R.Label] (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (D : B.Choice f g) {σ : g'.State → g.State} (h : g.IsRenamed g' σ) :
    B.matOf (D.withFrame h.path) = (B.matOf D).submatrix σ id := by
  classical
  ext j' i
  set j := σ j'
  have hj : g'.graph j' id = g.graph j id := h.graph_eq j'
  have hs : B.slits i.2 j'.2 = B.slits i.2 j.2 := funext₂ fun s h => by
    refine congrArg (SlitMap.ofIso (B.colourIso s h)) ?_
    rcases B.mark (⟨s.1.1, h⟩, s.1.2) with a | a
    exacts [rfl, eq_of_heq (Sigma.mk.inj (Frame.slit_eq hj.ge rfl)).2]
  have H := Frame.isCopy hj
  let _ := Fintype.ofFinite f.Tri
  let A := B.region (Sum.elim (B.inTri f) (B.outTri g)) D.path
  let A' := B.region (Sum.elim (B.inTri f) (B.outTri g')) D.path
  have ht : ∀ {t t'}, (∀ q, g'.tri t' q = g.tri t q) → B.outTri g' t' = B.outTri g t := fun h =>
    ContinuousMap.ext fun q => congrArg (B.place ∘ .inr) (h q)
  have hz : ∀ χ s, (A'.frozen (.inr ∘ .inr) j'.1 χ s : k) = A.frozen (.inr ∘ .inr) j.1 χ s :=
    H.frozen_eq (P := A') (P₀ := A) (e := id) fun t t' h q => congrArg (· q) (ht h)
  change B.entry D.split (B.slits i.2 j'.2) (B.inTri f) (B.outTri g') D.path j'.1 i.1 =
    B.entry D.split (B.slits i.2 j.2) (B.inTri f) (B.outTri g) D.path j.1 i.1
  rw [hs]
  refine congrArg (i.1.norm * ·) (Eq.trans ?_ (Region.sum_withTriangles
    (B.isRegular_region f g D.path) ?_ (B.isRegular_region f g' D.path) hγ hc ?_))
  · exact congrArg (Region.sum _ φ R) (funext₂ fun χ s => congrArg (· * _ * _) (hz χ s))
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨c | t | t, rfl⟩
      exacts [⟨.inl c, rfl⟩, ⟨.inr (.inl t), rfl⟩,
        (H.2 t).elim fun t' h => ⟨.inr (.inr t'), (ht h.1).symm⟩]
    · rintro _ ⟨c | t | t, rfl⟩
      exacts [⟨.inl c, rfl⟩, ⟨.inr (.inl t), rfl⟩,
        (H.1 t).elim fun t' h => ⟨.inr (.inr t'), ht h.1⟩]
  · simpa only [mul_assoc] using Region.IsWeight.frozen_mul _ _ (Region.IsWeight.frozen_mul _ _
      (B.isWeight_weight _ _ _))

end CutBordism

end FurtherTheorems.GraphHQFT

end
