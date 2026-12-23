/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.PageStrips
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Reverse
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Rename

/-!
# From the pages to the strips

The exterior of an upright graph in a closed manifold has triangles on the pages of its coupons and
triangles on the strips along its arcs.  The state sums with the two agree, if the representatives
of the one are the duals of those of the other.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.sum_strips_eq`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open FurtherTheorems.GraphHQFT (CutGraph Region backwards backwards_apply map_rev_map_rev
  map_rev_sideMiddlePoint map_rev_barycenter)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)

/-- The triangles of the pages are those of the strips. -/
def cellEquiv : h.cutGraph.Cell ≃ Γ.Flank × Bool :=
  .ofBijective h.stripCell h.bijective_stripCell

theorem support_cutGraph : h.cutGraph.support = Γ.support :=
  (CutGraph.support_ofUncut h.byInputs).trans h.support_byInputs

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- Paths to the base point off the graph are paths off the graph without cut arcs, and the exterior
with the ones is the exterior with the others. -/
theorem exists_path_eq {g : C(↥Γ.supportᶜ, X)} {g' : C(↥h.cutGraph.supportᶜ, X)}
    (hg : ∀ w hw hw', g' ⟨w, hw⟩ = g ⟨w, hw'⟩) (η : ∀ q, Path (g q) x) :
    ∃ η' : ∀ q, Path (g' q) x,
      (∀ w hw hw', η' ⟨w, hw⟩ = (η ⟨w, hw'⟩).cast (hg w hw hw') rfl) ∧
        ∀ p : (Set W.W → ∀ (S : Set W.W) (g : C(↥Sᶜ, X)), (∀ q, Path (g q) x) → Prop),
          p Γ.exterior Γ.support g η → p h.cutGraph.exterior h.cutGraph.support g' η' := by
  have key : ∀ A S, A = Γ.exterior → S = Γ.support → ∀ (g' : C(↥Sᶜ, X))
      (hg : ∀ w hw hw', g' ⟨w, hw⟩ = g ⟨w, hw'⟩), ∃ η' : ∀ q, Path (g' q) x,
        (∀ w hw hw', η' ⟨w, hw⟩ = (η ⟨w, hw'⟩).cast (hg w hw hw') rfl) ∧
          ∀ p : (Set W.W → ∀ (S : Set W.W) (g : C(↥Sᶜ, X)), (∀ q, Path (g q) x) → Prop),
            p Γ.exterior Γ.support g η → p A S g' η' := by
    rintro _ _ rfl rfl g' hg
    obtain rfl : g' = g := ContinuousMap.ext fun q => hg _ q.2 q.2
    exact ⟨η, fun _ _ _ => rfl, fun _ => id⟩
  exact key _ _ h.exterior_cutGraph h.support_cutGraph g' hg

variable {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R R' : Reps k γ} [Nonempty R.Label] [Nonempty R'.Label]

/-- **The state sums with the triangles of the strips and of the pages agree**, for representatives
that are dual to one another. -/
theorem sum_strips_eq (hW : (𝓡∂ (2 + 1)).boundary W.W = ∅) {g : C(↥Γ.supportᶜ, X)}
    {g' : C(↥h.cutGraph.supportᶜ, X)} (hg : ∀ w hw hw', g' ⟨w, hw⟩ = g ⟨w, hw'⟩)
    (η : ∀ q, Path (g q) x) {η' : ∀ q, Path (g' q) x}
    (hη : ∀ v (hv : h.stripCorner v ∈ Γ.supportᶜ),
      (η' ⟨h.cutGraph.corner v, h.cutGraph.corner_mem v⟩).Homotopic
        (((h.turnPath v).map g'.continuous).trans ((η ⟨h.stripCorner v, hv⟩).cast (hg _ _ _) rfl)))
    {T : Type} [IsEmpty T] {f : T → C(stdSimplex ℝ (Fin 3), W.W)}
    (hP : (h.pageRegion g' η' f).IsRegular) (D : R.Dual R') (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (Ψ : (Γ.Flank × Bool → Fin 3 → R'.Label) → (Γ.Flank × Bool → ℕ) → k) :
    (Γ.region g η fun a : Γ.Flank × Bool => sheetFace a.1 (rises a.1) a.2).sum φ R'
        (fun χ s => Ψ (fun a l => χ (sheetFace a.1 (rises a.1) a.2 (sideMiddlePoint l)))
          fun a => s (sheetFace a.1 (rises a.1) a.2 stdSimplex.barycenter)) =
      (h.pageRegion g' η' f).sum φ R fun χ s =>
        Ψ (fun a l => D.label.symm (χ (h.cutGraph.cellFace (h.cellEquiv.symm a)
          (sideMiddlePoint l.rev)))) fun a => s (h.cutGraph.cellFace (h.cellEquiv.symm a)
            stdSimplex.barycenter) := by
  obtain ⟨η₁, hη₁, hη₂⟩ := h.exists_path_eq hg η
  let tri (a : Γ.Flank × Bool) := sheetFace a.1 (rises a.1) a.2
  let F := Sum.elim h.stripFace f
  let Q : Region X x := Γ.region g η fun a => backwards (tri a)
  have hΓ : ∀ c, ∃ top, Γ.legs c top ≠ [] := fun c =>
    ⟨false, List.ne_nil_of_length_pos (h.cutGraph.size_pos c)⟩
  have hQ : Q.IsRegular := (isRegular_region rises hΓ g η hW).backwards
  obtain ⟨A⟩ := h.nonempty_rimIsotopy hW hP (η' := η₁) fun v => by
    have hv : h.stripCorner v ∈ Γ.supportᶜ := by
      rw [← h.support_cutGraph, ← h.turn_one]
      exact h.turn_notMem v 1
    rw [hη₁ _ _ hv]
    exact hη v hv
  have hs : ∀ a, F (.inl (h.cellEquiv.symm a)) = Q.face a := fun a =>
    congrArg (fun a => backwards (tri a)) (h.cellEquiv.apply_symm_apply a)
  have hm : ∀ a l, backwards (tri a) (sideMiddlePoint l.rev) = tri a (sideMiddlePoint l) :=
    fun a l => congrArg (tri a)
      ((map_rev_sideMiddlePoint _).trans (congrArg sideMiddlePoint l.rev_rev))
  have hb : ∀ a, backwards (tri a) stdSimplex.barycenter = tri a stdSimplex.barycenter :=
    fun a => congrArg (tri a) map_rev_barycenter
  have ht : tri = fun a => backwards (backwards (tri a)) := funext fun a =>
    ContinuousMap.ext fun q => (congrArg (tri a) (map_rev_map_rev q)).symm
  have hF : range F = range Q.face := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y | t, rfl⟩
      exacts [⟨h.stripCell y, rfl⟩, isEmptyElim t]
    · rintro _ ⟨a, rfl⟩
      exact ⟨.inl (h.cellEquiv.symm a), hs a⟩
  let Ψ₁ (χ : W.W → R.Label) (s : W.W → ℕ) : k :=
    Ψ (fun a l => D.label.symm (χ (tri a (sideMiddlePoint l))))
      fun a => s (tri a stdSimplex.barycenter)
  have hΨ₁ : Q.IsWeight R Ψ₁ := fun χ χ' s s' hχ hs => congrArg₂ Ψ
    (funext₂ fun a l => congrArg D.label.symm (hm a l ▸ hχ a l.rev)) (funext fun a => hb a ▸ hs a)
  obtain ⟨hr, e₁⟩ := hη₂ (fun A S g η => (⟨W, A, S, g, η, _, F⟩ : Region X x).IsRegular →
    (Q.withTriangles F).IsRegular ∧ (Q.withTriangles F).sum φ R Ψ₁ =
      (⟨W, A, S, g, η, _, F⟩ : Region X x).sum φ R Ψ₁) (fun h => ⟨h, rfl⟩) (A.isRegular hP)
  refine Eq.trans ?_ ((Region.sum_backwards D hQ hγ hc hΨ₁).trans
    ((Region.sum_withTriangles hQ hF hr hγ hc hΨ₁).symm.trans (e₁.trans
      (A.sum_eq (fun χ χ' s s' hχ hs' => ?_) hP hγ hc (fun χ χ' s s' hχ hs' => ?_)
        fun χ χ' s s' hχ' hs' => ?_))))
  · refine (congrArg (fun t => (Γ.region g η t).sum φ R' _) ht).trans
      (congrArg (Region.sum (Q.withTriangles fun a => backwards (Q.face a)) φ R')
        (funext₂ fun χ s => ?_))
    exact congrArg (Ψ · _) (funext₂ fun a l => (D.label.symm_apply_apply _).symm)
  · refine congrArg₂ Ψ (funext₂ fun a l => congrArg D.label.symm ?_) (funext fun a => ?_)
    · exact (hχ (.inl _) _).trans (congrArg χ' ((DFunLike.congr_fun (hs a) _).trans (hm a l)))
    · exact (hs' (.inl _)).trans (congrArg s' ((DFunLike.congr_fun (hs a) _).trans (hb a)))
  · exact congrArg₂ Ψ (funext₂ fun a l => congrArg D.label.symm (hχ (.inl _) _))
      (funext fun a => hs' (.inl _))
  · exact hΨ₁ (fun a m => hs a ▸ hχ' (.inl (h.cellEquiv.symm a)) m)
      fun a => hs a ▸ hs' (.inl (h.cellEquiv.symm a))

end FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

end
