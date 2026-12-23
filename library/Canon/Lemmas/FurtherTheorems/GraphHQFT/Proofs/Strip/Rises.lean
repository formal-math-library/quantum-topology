/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Diagonals
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.RegularRegion

/-!
# The entries do not depend on the diagonals of the strips

The diagonals of the sheets of a coloured cobordism can be replaced one by one.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.entry_rises`: the entries do not depend on the
  diagonals.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open FurtherTheorems.GraphHQFT (Region)
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open scoped Manifold

universe w w' v' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

open RibbonGraph

namespace Dress

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal]
  {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {ι : Type} {tip : ι → Fin Γ.arcs × Bool}
  (d : Dress F Γ tip) (ρ : Γ.Flank → Bool) (out : ι → Bool) (b : ι → ℕ)

/-- The weights of the coupons and of the ends on the boundary, with the objects `q` beside the
ends of the arcs. -/
def endsWeight (q : Γ.Leg ⊕ ι → Bool → C) (n : Γ.Leg ⊕ ι → ℕ) : k :=
  (∏ c, couponWeight k F (d.hom c) (besideCoupon (fun l _ o _ => q (.inl l) o) c false)
      (besideCoupon (fun l _ o _ => q (.inl l) o) c true)
      (fun i => vec k _ _ (n (.inl ⟨c, false, i⟩)))
      fun i => asOutput F _ _ (vec k _ _ (n (.inl ⟨c, true, i⟩)))) *
    ∏ᶠ a, d.endWeight out a (q (.inr a) true) (q (.inr a) false) (b a) (n (.inr a))

variable {G : Type w'} [Group G] {γ : Grading G C} {R : Reps k γ}

/-- **The weight of a dressed graph** as a sum over the states of its arcs. -/
theorem weight_eq_stripSum [Fintype (Γ.Leg ⊕ ι)] (χ : W.W → R.Label) (s : W.W → ℕ) :
    d.weight ρ out b R (fun c => sheetFace c.1 (ρ c.1) c.2) χ s =
      stripSum F (endOf tip) d.pass ρ (fun _ => d.endsWeight out b fun h o =>
        R.obj (χ (sheet (endOf tip h, !o) StripEdge.coupon.mid))) χ s := by
  have h : (fun (h : Γ.Leg ⊕ ι) near o i => R.obj (χ (sheetFace (endOf tip h, !o)
      (ρ (endOf tip h, !o)) near (sideMiddlePoint i)))) =
        fun h => edgeObj (fun o => ρ (endOf tip h, !o)) (stripLabel χ (endOf tip h)) :=
    funext₂ fun h near => funext₂ fun o i =>
      congrArg (fun w => R.obj (χ w)) (sheetFace_sideMiddlePoint ..)
  have h' : (fun (h : Γ.Leg ⊕ ι) o =>
      edgeObj (fun o => ρ (endOf tip h, !o)) (stripLabel χ (endOf tip h)) true o 1) =
        fun h o => R.obj (χ (sheet (endOf tip h, !o) StripEdge.coupon.mid)) :=
    funext₂ fun h o => by
      have : StripEdge.opposite (ρ (endOf tip h, !o)) true 1 = .coupon := by
        cases ρ (endOf tip h, !o) <;> rfl
      rw [edgeObj, this]
      rfl
  refine (congrArg (fun ob => d.openWeight ρ out b ob _) h).trans ?_
  rw [stripSum, ← h', openWeight]
  refine finsum_congr fun m => finsum_congr fun n => ?_
  rw [finprod_eq_prod_of_fintype, mul_assoc]
  rfl

end Dress

/-- A factor in a sum over the states of arcs. -/
theorem mul_stripSum {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'}
    [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] (F : D ⥤ C)
    [F.Monoidal] {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {H : Type} [Fintype H]
    (tip : H → Fin Γ.arcs × Bool) {U : H → D} {V : Fin Γ.arcs → D}
    (κ : ∀ h (A : C), A ⊗ F.obj (signed ((tip h).2 != false) (V (tip h).1)) ⟶
      F.obj (signed ((tip h).2 != false) (U h)) ⊗ A)
    (ρ : Γ.Flank → Bool) {G : Type w'} [Group G] {γ : Grading G C} {R : Reps k γ}
    (K : (Fin Γ.arcs → ℕ) → (H → ℕ) → k) (χ : W.W → R.Label) (s : W.W → ℕ) (c : k) :
    c * stripSum F tip κ ρ K χ s = stripSum F tip κ ρ (fun m n => c * K m n) χ s := by
  simp only [stripSum, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun m => finsum_congr fun n => ?_
  simp only [smul_eq_mul]
  ring

namespace ColouredCobordism.Choice

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} (d : P.Choice a b)
  {hS : IsGCentreConstruction γ S} {R : Reps k γ} [Nonempty R.Label] (hR : IsStandard hS R)

include hR

/-- **The entries do not depend on the diagonals of the strips.** -/
theorem entry_rises (hP : P.graph.IsTied) (ha : P.source.Fits a) (hb : P.target.Fits b)
    (ρ : P.graph.Flank → Bool) :
    ({ d with rises := ρ } : P.Choice a b).entry hS R = d.entry hS R := by
  have hd : ∀ e : P.Choice a b, e.straight.region.IsRegular := fun e =>
    e.straight.isRegular_region hP ha hb
  rw [← entry_straight { d with rises := ρ } hR (hd _), ← entry_straight d hR (hd d)]
  ext j i
  have := M.finite_marks.to_subtype
  have := N.finite_marks.to_subtype
  let _ : Fintype (M.marks ⊕ N.marks) := Fintype.ofFinite _
  let tri : (P.graph.Flank × Bool) ⊕ (a.Tri ⊕ b.Tri) → C(stdSimplex ℝ (Fin 3), P.space.W) :=
    Sum.elim (fun c => sheetFace c.1 true c.2) (P.frameTri a b)
  let K (χ : P.space.W → R.Label) (s : P.space.W → ℕ) (_ : Fin P.graph.arcs → ℕ)
      (n : P.graph.Leg ⊕ (M.marks ⊕ N.marks) → ℕ) : k :=
    d.region.frozen (.inr ∘ .inr) j.1 χ s * d.region.frozen (.inr ∘ .inl) i.1 χ s *
      (d.dress hS).endsWeight (Sum.elim (fun _ => false) fun _ => true)
        (Sum.elim (fun m => i.2 m) fun n => j.2 n)
          (fun h o => R.obj (χ (RibbonGraph.sheet (endOf P.tip h, !o) StripEdge.coupon.mid))) n
  have h : ∀ ρ, withDiagonals Sum.inl tri ρ =
      Sum.elim (fun c => sheetFace c.1 (ρ c.1) c.2) (P.frameTri a b) := fun ρ => by
    funext c
    cases c with
    | inl c => exact withDiagonals_apply ρ Sum.inl_injective c
    | inr t => exact withDiagonals_of_notMem ρ (by simp)
  have hreg : ∀ ρ, (P.graph.region d.map.1.1 d.path (withDiagonals Sum.inl tri ρ)).IsRegular :=
    fun ρ => by
      rw [h]
      exact ColouredCobordism.isRegular_region hP ha hb ρ _ _
  have hbd : ∀ t q, P.frameTri a b t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W := by
    rintro (t | t) q
    exacts [P.source.mem_boundary _, P.target.mem_boundary _]
  have key := sum_withDiagonals (c := Sum.inl) (tri := tri) d.rises (Grading.GCentre.forget γ)
    (d.dress hS).pass (φ := T.fundamentalGroupEquiv) (g := d.map.1.1) (η := d.path) (K := K)
    Sum.inl_injective hreg ?_ ⟨hR.B_eq, hR.B'_eq⟩ hR.isGFusion hR.categoryDim_ne_zero ?_ ?_ ρ
  · have hw : ∀ ρ χ s, stripSum (Grading.GCentre.forget γ) (endOf P.tip) (d.dress hS).pass ρ (K χ s)
        χ s = d.region.frozen (.inr ∘ .inr) j.1 χ s * d.region.frozen (.inr ∘ .inl) i.1 χ s *
          (d.dress hS).weight ρ (Sum.elim (fun _ => false) fun _ => true)
            (Sum.elim (fun m => i.2 m) fun n => j.2 n) R (fun c => sheetFace c.1 (ρ c.1) c.2) χ s :=
      fun ρ χ s => by
        rw [Dress.weight_eq_stripSum]
        exact (mul_stripSum ..).symm
    rw [h, h] at key
    exact congrArg (_ * ·) ((congrArg (Region.sum _ _ R) (funext₂ (hw ρ)).symm).trans
      (key.symm.trans (congrArg (Region.sum _ _ R) (funext₂ (hw d.rises)))))
  · rintro (c | t) hc q a p hp e
    · exact (hc ⟨c, rfl⟩).elim
    · exact .inl ⟨true, ((sheet_mem_boundary_iff hp).1 (e ▸ hbd t q)).2⟩
  · refine ⟨Leg.injective_tip.sumElim P.injective_tip fun l m e => ?_, fun e => ?_⟩
    · obtain ⟨c, top, h⟩ := exists_leg_iff.1 ⟨l, e⟩
      exact P.tip_notMem m c top h
    · by_cases he : ∃ l : P.graph.Leg, l.tip = e
      · exact ⟨.inl he.choose, he.choose_spec⟩
      · exact (P.exists_tip_eq he).imp' .inr fun _ => id
  · exact fun χ χ' s s' h₁ h₂ h₃ => funext₂ fun _ n => congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (Region.frozen_congr _ (fun t => h₂ (.inr (.inr t)) (by simp)) fun t =>
        h₃ (.inr (.inr t)) (by simp))
      (Region.frozen_congr _ (fun t => h₂ (.inr (.inl t)) (by simp)) fun t =>
        h₃ (.inr (.inl t)) (by simp)))
      (congrArg (fun q => (d.dress hS).endsWeight _ _ q n) (funext₂ fun h o =>
        congrArg R.obj (h₁ _ _ (by simp))))

end ColouredCobordism.Choice

end FurtherTheory.GraphHQFT

end
