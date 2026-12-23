/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Erase.Bordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Composite
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Erased

/-!
# The matrix of a graph between surfaces without an inserted coupon

A coloured graph with cut arcs between surfaces refines an upright graph.  When an inserted coupon
is erased, its matrices stay.

## Main results

* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.matOf_erased`: the matrices without the coupon.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightBordism.Refinement

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] [Nonempty R.Label]
  {hγ : γ.IsGFusion k} [IsIdempotentComplete C] {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ} {B : CutBordism M N}
  {P : UprightBordism M N} (F : B.upright.Refinement P) {D : Fin B.graph.coupons} {e : Bool}
  (h : B.graph.IsErasable D e) (hD : D ∉ range F.refines.coupon) {f : Frame M R} {g : Frame N R}

omit [IsAdditiveSpherical k C] [Nonempty R.Label] in
/-- The surfaces are in the manifold as before. -/
theorem place_erased (m : M.M ⊕ N.M) : (F.erased h hD).bordism.place m = B.place m :=
  F.place_eq m

omit [Nonempty R.Label] in
/-- The slits at the cut strands are kept. -/
theorem slits_erased (κ : ∀ a, (f.split a).ι) (κ' : ∀ b, (g.split b).ι) (r : h.erase.Strand) (hr)
    (hr') : B.slits κ κ' (h.oldStrand r) hr ≍ (F.erased h hD).bordism.slits κ κ' r hr' := by
  have hi : B.mark (⟨(h.oldStrand r).1.1, hr⟩, (h.oldStrand r).1.2) = _ := rfl
  exact heq_of_eq ((B.slits_eq κ κ' hi).trans ((congrArg (SlitMap.ofIso · _)
    (F.isoAt_erased h hD hi (F.mark_erased h hD hi hr')).symm).trans
      ((F.erased h hD).bordism.slits_eq κ κ' (F.mark_erased h hD hi hr')).symm))

variable (f g) in
/-- The triangles of the surfaces in the manifold. -/
abbrev _root_.FurtherTheorems.GraphHQFT.CutBordism.endTri (B : CutBordism M N) (t : f.Tri ⊕ g.Tri) :
    C(stdSimplex ℝ (Fin 3), B.space.W) :=
  Sum.elim (B.inTri f) (B.outTri g) t

omit [Nonempty R.Label] in
variable (f g) in
theorem endTri_erased : (F.erased h hD).bordism.endTri f g = B.endTri f g :=
  funext fun t => ContinuousMap.ext fun q => by rcases t with t | t <;> exact F.place_erased h hD _

omit [IsAdditiveSpherical k C] [Nonempty R.Label] in
/-- The map off the graph is kept. -/
theorem map_offErase (q) : B.map q = (F.erased h hD).bordism.map (h.offErase q) :=
  F.agree ⟨q.1, fun hq => q.2 (B.graph.support_toUpright.subset hq)⟩
    ⟨F.toDiffeomorph.symm q.1, _⟩ (F.toDiffeomorph.apply_symm_apply q.1).symm

omit [Nonempty R.Label] in
theorem isRegular_erased (η : ∀ q, Path ((F.erased h hD).bordism.map q) x) :
    ((B.without h (F.erased h hD).bordism.colouring).region (B.endTri f g) η).IsRegular := by
  have key := (F.erased h hD).bordism.isRegular_region f g η
  rwa [← F.endTri_erased h hD f g]

omit [Nonempty R.Label] in
/-- The paths at the vertices of the triangles of the surfaces are kept. -/
theorem homotopic_path_erased {D₀ : B.Choice f g} {D₁ : (F.erased h hD).bordism.Choice f g} (t l)
    (q : ↥B.graph.supportᶜ) (hq : q.1 = B.endTri f g t (stdSimplex.vertex l)) :
    (D₁.path (h.offErase q)).Homotopic ((D₀.path q).cast (F.map_offErase h hD q).symm rfl) := by
  have aux : ∀ {y y' z : X} (h : y = y') (h' : y' = z) {p : Path y x} {p' : Path y' x}
      {r : Path z x}, p.Homotopic (r.cast (h.trans h') rfl) → p'.Homotopic (r.cast h' rfl) →
        p.Homotopic (p'.cast h rfl) := by
    rintro y _ _ rfl rfl p p' r h h'
    exact h.trans h'.symm
  rcases t with t | t
  · have hq' : B.place (.inl (f.off t (stdSimplex.vertex l)).1) = q := hq.symm
    exact aux _ (B.map_eq_inl hq') (D₁.homotopic_inl _ ((F.place_erased h hD _).trans hq'))
      (D₀.homotopic_inl _ hq')
  · have hq' : B.place (.inr (g.off t (stdSimplex.vertex l)).1) = q := hq.symm
    exact aux _ (B.map_eq_inr hq') (D₁.homotopic_inr _ ((F.place_erased h hD _).trans hq'))
      (D₀.homotopic_inr _ hq')

open scoped Classical in
omit [Nonempty R.Label] in
/-- The states of the frames are frozen on the same triangles. -/
theorem frozen_erased {Y J : Type} [TopologicalSpace Y] {t : J → C(stdSimplex ℝ (Fin 3), Y)}
    {d : J → Fin 3 → G} (a : J → f.Tri ⊕ g.Tri) (c : Colouring t d R) (η) (η') (χ) (s) :
    (((F.erased h hD).bordism.region ((F.erased h hD).bordism.endTri f g) η).frozen
        (.inr ∘ a) c χ s : k) = (B.region (B.endTri f g) η').frozen (.inr ∘ a) c χ s :=
  have key (i) (q) : (F.erased h hD).bordism.endTri f g (a i) q = B.endTri f g (a i) q :=
    congrArg (fun T : f.Tri ⊕ g.Tri → C(stdSimplex ℝ (Fin 3), B.space.W) => T (a i) q)
      (F.endTri_erased h hD f g)
  if_congr (and_congr (forall₂_congr fun i _ => Eq.congr_left (congrArg χ (key i _)))
    (forall_congr' fun i => Eq.congr_left (congrArg s (key i _)))) rfl rfl

/-- **The matrix without an inserted coupon**, if the strand between it and the coupon next to it is
seen from both in the same way. -/
theorem matOf_erased (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (he : cond e (B.colouring.inElem (B.graph.keep D h.slot.1) h.slot.2)
        (B.colouring.outElem (B.graph.keep D h.slot.1) h.slot.2) =
      cond e (B.colouring.outElem D ⟨0, B.graph.size_pos D⟩)
        (B.colouring.inElem D ⟨0, B.graph.size_pos D⟩))
    {D₀ : B.Choice f g} {D₁ : (F.erased h hD).bordism.Choice f g}
    (hs : ∀ r hr hr', D₀.split ⟨h.oldStrand r, hr⟩ ≍ D₁.split ⟨r, hr'⟩) :
    (F.erased h hD).bordism.matOf D₁ = B.matOf D₀ := by
  ext j i
  let _ := Fintype.ofFinite f.Tri
  refine congrArg (i.1.norm * ·) ?_
  refine Eq.trans ?_ (ColouredCutGraph.value_without (P := B.toColouredCutGraph) (h := h)
      (u := (F.erased h hD).bordism.colouring) (f := B.endTri f g)
      (η₀ := D₀.path) (η := D₁.path) (F.colouring_erased h hD) hdim he hs
      (F.slits_erased h hD i.2 j.2) (fun t q => by
        rcases t with t | t <;> exact B.range_place.le (mem_range_self _))
      (B.isRegular_region f g D₀.path) (F.isRegular_erased h hD D₁.path) (F.map_offErase h hD)
      D₀.path_corner D₁.path_corner (F.homotopic_path_erased h hD) fun χ χ' s s' hχ hs =>
        congrArg₂ (· * ·) (Region.frozen_eq _ _ _ (fun t => hχ (.inr t)) fun t => hs (.inr t))
          (Region.frozen_eq _ _ _ (fun t => hχ (.inl t)) fun t => hs (.inl t)))
  refine Eq.trans (congrArg ((F.erased h hD).bordism.value D₁.split _ _ D₁.path) (funext₂ fun χ s =>
    congrArg₂ (· * ·) (F.frozen_erased h hD .inr j.1 D₁.path D₀.path χ s)
      (F.frozen_erased h hD .inl i.1 D₁.path D₀.path χ s))) ?_
  exact congrArg (fun T => (F.erased h hD).bordism.value D₁.split _ T D₁.path _)
    (F.endTri_erased h hD f g)

end FurtherTheorems.GraphHQFT.UprightBordism.Refinement

end
