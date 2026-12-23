/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Paths
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Move
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rises

/-!
# State sums of coloured cobordisms with any colours

The entries of the matrix of a coloured cobordism are state sums with the colours of its arcs and
coupons.  The sum with any other colours and paths to the base point depends neither on the
coordinates of the strips nor on their diagonals.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.dressSum`: the state sum for any colours.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.dressSum_rises`: the sum does not depend on the
  coordinates and diagonals of the strips.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.dressSum_congr`: the sum sees the paths up to
  homotopy.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open FurtherTheorems.GraphHQFT (Region SeesOnly)
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open scoped Manifold

universe w w' v' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Choice

open RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} (d : P.Choice a b) {R : Reps k γ}
  [Nonempty R.Label] (E : Dress (Grading.GCentre.forget γ) P.graph P.tip)
  (η : ∀ q, Path (d.map.1.1 q) x) (n : M.marks ⊕ N.marks → ℕ)
  (Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k)

/-- **The state sum** of a coloured cobordism with any colours `E`, paths `η` to the base point and
states `n` at the marked points. -/
def dressSum : k :=
  (d.region.withMap P.graph.support d.map.1.1 η).sum T.fundamentalGroupEquiv R fun χ s => Φ χ s *
    E.weight d.rises (Sum.elim (fun _ => false) fun _ => true) n R d.sheet χ s

variable {Φ} (hΦ : SeesOnly (P.frameTri a b) Φ)

omit [Nonempty R.Label] in
include hΦ in
theorem isWeight_dress : (d.region.withMap P.graph.support d.map.1.1 η).IsWeight R fun χ s =>
    Φ χ s * E.weight d.rises (Sum.elim (fun _ => false) fun _ => true) n R d.sheet χ s :=
  fun _ _ _ _ hχ hs => congrArg₂ (· * ·) (hΦ (fun t => hχ (.inr t)) fun t => hs (.inr t))
    (E.weight_congr _ _ _ R (fun c => hχ (.inl c)) fun c => hs (.inl c))

variable {hS : IsGCentreConstruction γ S} (hR : IsStandard hS R) (hP : P.graph.IsTied)
  (ha : P.source.Fits a) (hb : P.target.Fits b)

include hR hP ha hb hΦ

/-- The sum in the given coordinates of the strips. -/
theorem dressSum_straight : d.straight.dressSum E η n Φ = d.dressSum E η n Φ := by
  obtain ⟨h⟩ : Nonempty ((d.straight.region.withMap P.graph.support d.map.1.1 η).RimIsotopy
      d.region.face η) := by
    refine d.strips.nonempty_rimIsotopy_of_boundary (fun h hh => ?_) d.rises d.map.1.1 η
      (fun c => ⟨.inl c, rfl⟩) ?_
    · obtain ⟨m, rfl⟩ := P.exists_tip_eq hh
      exact d.strips_eq m
    · rintro (c | t | t)
      · exact .inl ⟨c, rfl, rfl⟩
      · exact .inr ⟨rfl, fun q => P.range_union.subset (.inl (mem_range_self _)), fun l h =>
          a.tri_mem t _ ((P.source.mem_marks _).1 h)⟩
      · exact .inr ⟨rfl, fun q => P.range_union.subset (.inr (mem_range_self _)), fun l h =>
          b.tri_mem t _ ((P.target.mem_marks _).1 h)⟩
  exact (h.sum_eq (fun χ χ' s s' hχ hs => congrArg₂ (· * ·) (hΦ (fun t => hχ (.inr t)) fun t =>
    hs (.inr t)) (E.weight_congr _ _ _ R (fun c => hχ (.inl c)) fun c => hs (.inl c)))
      (ColouredCobordism.isRegular_region hP ha hb ..) hR.isGFusion hR.categoryDim_ne_zero
        (d.straight.isWeight_dress E η n hΦ) (d.isWeight_dress E η n hΦ)).symm

/-- **The sum does not depend on the diagonals of the strips.** -/
theorem dressSum_rises (ρ : P.graph.Flank → Bool) :
    ({ d with rises := ρ } : P.Choice a b).dressSum E η n Φ = d.dressSum E η n Φ := by
  refine (dressSum_straight { d with rises := ρ } E η n hΦ hR hP ha hb).symm.trans
    (Eq.trans ?_ (d.dressSum_straight E η n hΦ hR hP ha hb))
  have := M.finite_marks.to_subtype
  have := N.finite_marks.to_subtype
  let _ : Fintype (M.marks ⊕ N.marks) := Fintype.ofFinite _
  let tri : (P.graph.Flank × Bool) ⊕ (a.Tri ⊕ b.Tri) → C(stdSimplex ℝ (Fin 3), P.space.W) :=
    Sum.elim (fun c => sheetFace c.1 true c.2) (P.frameTri a b)
  let K (χ : P.space.W → R.Label) (s : P.space.W → ℕ) (_ : Fin P.graph.arcs → ℕ)
      (n' : P.graph.Leg ⊕ (M.marks ⊕ N.marks) → ℕ) : k :=
    Φ χ s * E.endsWeight (Sum.elim (fun _ => false) fun _ => true) n
      (fun h o => R.obj (χ (RibbonGraph.sheet (endOf P.tip h, !o) StripEdge.coupon.mid))) n'
  have h : ∀ ρ, withDiagonals Sum.inl tri ρ =
      Sum.elim (fun c => sheetFace c.1 (ρ c.1) c.2) (P.frameTri a b) := fun ρ => by
    funext c
    cases c with
    | inl c => exact withDiagonals_apply ρ Sum.inl_injective c
    | inr t => exact withDiagonals_of_notMem ρ (by simp)
  have hreg : ∀ ρ, (P.graph.region d.map.1.1 η (withDiagonals Sum.inl tri ρ)).IsRegular :=
    fun ρ => by
      rw [h]
      exact ColouredCobordism.isRegular_region hP ha hb ρ _ _
  have hbd : ∀ t q, P.frameTri a b t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W := by
    rintro (t | t) q
    exacts [P.source.mem_boundary _, P.target.mem_boundary _]
  have key := sum_withDiagonals (c := Sum.inl) (tri := tri) d.rises (Grading.GCentre.forget γ)
    E.pass (φ := T.fundamentalGroupEquiv) (g := d.map.1.1) (η := η) (K := K)
    Sum.inl_injective hreg ?_ ⟨hR.B_eq, hR.B'_eq⟩ hR.isGFusion hR.categoryDim_ne_zero ?_ ?_ ρ
  · have hw : ∀ ρ χ s, stripSum (Grading.GCentre.forget γ) (endOf P.tip) E.pass ρ (K χ s)
        χ s = Φ χ s * E.weight ρ (Sum.elim (fun _ => false) fun _ => true) n R
          (fun c => sheetFace c.1 (ρ c.1) c.2) χ s :=
      fun ρ χ s => by
        rw [Dress.weight_eq_stripSum]
        exact (mul_stripSum ..).symm
    rw [h, h] at key
    exact (congrArg (Region.sum _ _ R) (funext₂ (hw ρ)).symm).trans
      (key.symm.trans (congrArg (Region.sum _ _ R) (funext₂ (hw d.rises))))
  · rintro (c | t) hc q a p hp e
    · exact (hc ⟨c, rfl⟩).elim
    · exact .inl ⟨true, ((sheet_mem_boundary_iff hp).1 (e ▸ hbd t q)).2⟩
  · exact P.bijective_endOf
  · exact fun χ χ' s s' h₁ h₂ h₃ => funext₂ fun _ n' => congrArg₂ (· * ·)
      (hΦ (fun t => h₂ (.inr t) (by simp)) fun t => h₃ (.inr t) (by simp))
      (congrArg (fun q => E.endsWeight _ _ q n') (funext₂ fun h o =>
        congrArg R.obj (h₁ _ _ (by simp))))

/-- **The sum sees the paths up to homotopy.** -/
theorem dressSum_congr {η' : ∀ q, Path (d.map.1.1 q) x} (h : ∀ q, (η q).Homotopic (η' q)) :
    d.dressSum E η' n Φ = d.dressSum E η n Φ := by
  rw [← d.dressSum_straight E η n hΦ hR hP ha hb, ← d.dressSum_straight E η' n hΦ hR hP ha hb]
  exact Region.sum_withPath (P := d.straight.region.withMap P.graph.support d.map.1.1 η)
    (ColouredCobordism.isRegular_region hP ha hb ..) hR.isGFusion hR.categoryDim_ne_zero
      (fun q _ _ _ => h q) (d.straight.isWeight_dress E η n hΦ)

end FurtherTheory.GraphHQFT.ColouredCobordism.Choice

end
