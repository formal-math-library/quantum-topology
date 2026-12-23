/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.GlueProducts
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutRegion

/-!
# The state sum of a composite

The weight of a composite is a sum of products of weights of both parts, for given labels on the
triangles between them.  Then its state sum is a sum over the colourings of these triangles.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.isSideDegree_target`: the degrees of the sides
  of the triangles of the outgoing end.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Choice.sum_eq`: the state sum.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
  RibbonGraphB
open DefectTQFT.TetraSystem (edgeCurve)
open FurtherTheorems.GraphHQFT (Region)
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open FieldTheoryResults.RimSystem (pathsDegree)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

/-- The degree of a way depends on its image and on the images of the paths at its ends only. -/
theorem pathsDegree_eq (φ : FundamentalGroup.Concat X x ≃* G) {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] {g : C(M, X)} {g' : C(N, X)} {η : ∀ q, Path (g q) x}
    {η' : ∀ q, Path (g' q) x} {a b : M} {a' b' : N} {p : Path a b} {p' : Path a' b'}
    (hp : ∀ s, g (p s) = g' (p' s)) (ha : ∀ s, η a s = η' a' s) (hb : ∀ s, η b s = η' b' s) :
    (pathsDegree φ g η).deg p = (pathsDegree φ g' η').deg p' := by
  refine congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext (funext fun s => ?_))
  simp only [Path.trans_apply, Path.symm_apply, Path.map_coe, comp_apply]
  split_ifs
  exacts [ha _, hp _, hb _]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}

namespace ColouredCobordism

/-- The degrees of the sides of the triangles of the outgoing end are those in the frame. -/
theorem Choice.isSideDegree_target {φ : FundamentalGroup.Concat X x ≃* G}
    {M N : ColouredSurface S φ} {P : ColouredCobordism M N} {a : Frame M} {b : Frame N}
    (d : P.Choice a b) (hd : d.region.IsProper) (t : b.Tri) (m : Fin 3) :
    d.region.IsSideDegree φ (.inr (.inr t)) m (b.degree t m) := by
  let e : Path _ _ := edgeCurve (m.succAbove 1) (m.succAbove 0)
  let F : C(stdSimplex ℝ (Fin 3), ↥P.graph.supportᶜ) :=
    ⟨fun q => P.target.offMarks (b.off t q), by fun_prop⟩
  have key := hd.isSideDegree_deg (φ := φ) (i := .inr (.inr t)) (m := m) (e.map F.continuous)
    fun _ => rfl
  convert key using 1
  exact pathsDegree_eq φ (fun s => (d.target.map_eq _ _ rfl).symm)
    (fun s => (d.target.path_eq _ _ rfl s).symm) fun s => (d.target.path_eq _ _ rfl s).symm

variable {T : PointedEilenbergMacLaneOne G X x}
  {L M N : ColouredSurface S T.fundamentalGroupEquiv} {P : ColouredCobordism L M}
  {P' : ColouredCobordism M N} {Q : ColouredCobordism L N} {D : P.Composite P' Q}
  {a : Frame L} {b : Frame M} {c : Frame N} {d : D.Choice a b c}

namespace Composite.Choice

variable (s : D.SheetShift d.left.strips d.right.strips d.whole.strips)
  (h₀ : d.left.rises = fun _ => true) (h₁ : d.right.rises = fun _ => true)
  (h : d.whole.rises = fun _ => true) (ha : P.source.Fits a) (hb : P.target.Fits b)
  (hb' : P'.source.Fits b) (hc : P'.target.Fits c) (hP : d.left.region.IsRegular)
  (hP' : d.right.region.IsRegular) (hQ : d.whole.region.IsRegular)
  (hA : ∀ h, ∀ p ∈ RibbonGraph.stripBox, RibbonGraph.block ((D.part₀.arc h.1, h.2), false)
      ((d.whole.strips.map (D.part₀.arc h.1, h.2) p).1, 0,
        (d.whole.strips.map (D.part₀.arc h.1, h.2) p).2) =
    D.j₀ (RibbonGraph.block (h, false)
      ((d.left.strips.map h p).1, 0, (d.left.strips.map h p).2)))
  (hA' : ∀ h, ∀ p ∈ RibbonGraph.stripBox, RibbonGraph.block ((D.part₁.arc h.1, h.2), false)
      ((d.whole.strips.map (D.part₁.arc h.1, h.2) p).1, 0,
        (d.whole.strips.map (D.part₁.arc h.1, h.2) p).2) =
    D.j₁ (RibbonGraph.block (h, false)
      ((d.right.strips.map h p).1, 0, (d.right.strips.map h p).2)))
  {R : Reps k γ} [Nonempty R.Label] (hγ : γ.IsGFusion k)
  (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
  {Ψ : (Q.space.W → R.Label) → (Q.space.W → ℕ) → k} (hΨ : d.region.IsWeight R Ψ)
  {ι : FurtherTheorems.GraphHQFT.Colouring b.tri b.degree R → Type*} [fι : ∀ e, Fintype (ι e)]
  {Φ₀ : ∀ e, ι e → (P.space.W → R.Label) → (P.space.W → ℕ) → k}
  {Φ₁ : ∀ e, ι e → (P'.space.W → R.Label) → (P'.space.W → ℕ) → k}
  (hΦ₀ : ∀ e n, d.left.region.IsWeight R (Φ₀ e n))
  (hΦ₁ : ∀ e n, d.right.region.IsWeight R (Φ₁ e n))
  (H : ∀ (e : FurtherTheorems.GraphHQFT.Colouring b.tri b.degree R) χ r,
    (∀ t m, χ (s.follow D.j₀ (P.target.toFun (b.tri t (sideMiddlePoint m)))) = e.label t m) →
      Ψ χ r = ∑ n, Φ₀ e n (χ ∘ s.follow D.j₀) (r ∘ s.follow D.j₀) *
        Φ₁ e n (χ ∘ s.follow D.j₁) (r ∘ s.follow D.j₁))

include h₀ h₁ h ha hb hb' hc hP hP' hQ hA hA' hγ hdim hΨ hΦ₀ hΦ₁ H in
/-- **The state sum of a composite**, if its weight is a sum of products of weights of both parts
for given labels on the triangles between them. -/
theorem sum_eq :
    letI := Fintype.ofFinite b.Tri
    d.region.sum T.fundamentalGroupEquiv R Ψ =
        ∑ e : FurtherTheorems.GraphHQFT.Colouring b.tri b.degree R, ∑ n, e.norm *
      (d.left.region.sum T.fundamentalGroupEquiv R (fun χ r =>
          d.left.region.frozen (.inr ∘ .inr) e χ r * Φ₀ e n χ r) *
        d.right.region.sum T.fundamentalGroupEquiv R fun χ r =>
          d.right.region.frozen (.inr ∘ .inl) e χ r * Φ₁ e n χ r) := by
  let g := gluing s h₀ h₁ h ha hb hP hP'
  let : Fintype g.Common := Fintype.ofFinite b.Tri
  have hE : d.region.IsRegular := isRegular_region hQ
  have hf := face_cases s h₀ h₁ h hP hP'
  have hN := exists_seam_eq₀ ha hb hP hP'
  have hN' := exists_seam_eq₁ hb' hc hP hP'
  have hn := seam_eq hP hP'
  have e₀ := (d.embedding₀ hP).isRegular_wide (s := s.toShift) (d.embedding₁ hP') hP hP' hE hn hN hf
  have e₁ := (d.embedding₁ hP').isRegular_wide (s := s.toShift) (d.embedding₀ hP) hP' hP hE
    (fun t q => (hn t q).symm) hN' fun i => (hf i).symm
  have hcar : (d.carried s).IsRegular := hE.withMap hE.graph_inter_subset hE.vertex_notMem
  have w₀ := fun e n => (d.embedding₀ hP).sum_wide (s := s.toShift) (φ := T.fundamentalGroupEquiv)
    (d.embedding₁ hP') hP hP' hE hn hN hf hγ hdim ((hΦ₀ e n).frozen_mul (Sum.inr ∘ Sum.inr) e)
  have w₁ := fun e n => (d.embedding₁ hP').sum_wide (s := s.toShift) (φ := T.fundamentalGroupEquiv)
    (d.embedding₀ hP) hP' hP hE (fun t q => (hn t q).symm) hN' (fun i => (hf i).symm) hγ hdim
      ((hΦ₁ e n).frozen_mul (Sum.inr ∘ Sum.inl) e)
  have key := Region.sum_carry (φ := T.fundamentalGroupEquiv) (s := s.toShift) (κ := d.path)
    d.map_whole hE hγ hdim D.thin_subset (vertex_mem h₀ h₁ h hP hP' hQ hA hA')
      (fun w w' e t => ?_) hΨ
  · refine key.symm.trans ((g.sum_products (tri := b.tri) (d := b.degree) (fι := fι) e₀ e₁ hΦ₀ hΦ₁
      H hcar hγ hdim (fun _ _ _ _ => P.target.injective.eq_iff.symm) (fun t m => ?_) hΨ).trans ?_)
    · exact Region.isSideDegree_widen hP subset_union_left e₀
        (d.left.isSideDegree_target hP.isProper t m)
    · refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun n _ => congrArg (e.norm * ·)
        (congrArg₂ (· * ·) ?_ ?_)
      · exact w₀ e n
      · exact w₁ e n
  · obtain rfl : w' = ⟨w, fun h => w.2 (D.thin_subset h)⟩ := Subtype.ext e
    rfl

end Composite.Choice

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
