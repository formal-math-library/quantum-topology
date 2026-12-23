/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.GraphWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.RowWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SheetCells

/-!
# The weight of a coupon, by the vectors of its cells

The vectors of the strands below a coupon of an upright graph are the vectors of their cells, and
those above the coupon are covectors. So the weight of the coupon is a trace through the rows of its
cells.

## Main results

* `FurtherTheory.GraphHQFT.couponWeight_stripStrand`: the weight of a coupon.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Grading DefectTQFT HQFT HQFT.StateSum
open FieldTheoryResults.SurgeryHQFT FurtherTheory.GraphHQFT.RibbonGraph
open FieldTheoryResults.CouponRows (Cell)
open FurtherTheorems.GraphHQFT (strandVector strandCovector rowVector rowCovector
  halfStrand_comp_eq_strandVector comp_asOutput_halfStrand_eq_strandCovector)
open _root_.StateSum (scalarTraceForm)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C]
  {γ : Grading G C} [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]
  (hγ : γ.IsGFusion k) {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  (hS : IsGCentreConstruction γ (Crossing.structure' (k := k) hγ.anchor cr)) {ι : Type}
  {V : ι → γ.GCentre} {J : Type*} {T : J → C} {deg : J → G}
  (hT : ∀ {j g}, γ.component g (T j) ↔ deg j = g) {hi lo : ι → J}
  {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)
  {v : ∀ c top, Fin ((Γ.legs c top).length + 1) → J} {z : Γ.Leg → Cell J ℕ}
  (hz : ∀ l, (z l).side = v l.1 l.2.1 l.2.2.succ) {lab : Γ.Leg → G × ι}
  {U : Γ.Leg → γ.GCentre} {V₀ : Fin Γ.arcs → γ.GCentre} (hV : ∀ l, V₀ l.tip.1 = V (lab l).2)
  (θ₀ : ∀ l, U l ≅ ((Crossing.structure' (k := k) hγ.anchor cr).action.F (lab l).1).obj
    (V₀ l.tip.1))
  {κ : ∀ (l : Γ.Leg) (A : C),
    A ⊗ (GCentre.forget γ).obj (signed (l.tip.2 != false) (V₀ l.tip.1)) ⟶
      (GCentre.forget γ).obj (signed (l.tip.2 != false) (U l)) ⊗ A}
  (hκ : ∀ l A (hA : γ.component (lab l).1 A),
    κ l A = (hS.inverseBraiding hA (signed (l.tip.2 != false) (V₀ l.tip.1))).hom ≫
      (signedIso ((Crossing.structure' (k := k) hγ.anchor cr).action.F (lab l).1) (θ₀ l)
        (rfl : (l.tip.2 != false) = (l.tip.2 != false))).inv.f ▷ A)
  (hκ' : ∀ l A, ¬ γ.component (lab l).1 A → κ l A = 0)
  (θ : ∀ l, signed (l.tip.2 != l.2.1) (U l) ≅
    ((Crossing.structure' (k := k) hγ.anchor cr).action.F (lab l).1).obj (V (lab l).2))
  (hθ : ∀ l, (θ l).hom ≍ (θ₀ l).hom) {m : Fin Γ.arcs → ℕ} {n : ι → ℕ}
  (hn : ∀ l, n (lab l).2 = m l.tip.1)
  (hlo : ∀ a, γ.component 1 (T (lo a)))

include h hT hV hκ hκ' hθ hn

/-- **The vector of a strand below a coupon** is that of its cell. -/
theorem stripStrand_comp_eq (c : Fin Γ.coupons) (j : Fin (Γ.legs c false).length) :
    stripStrand k (GCentre.forget γ) T v z (fun l => hi (lab l).2) (fun l => lo (lab l).2) U V₀ κ
        rises m ⟨c, false, j⟩ ≫ (θ ⟨c, false, j⟩).hom.f ▷ T (v c false j.succ) =
      strandVector cr (fun a b c n => vec k (T b) (T a ⊗ T c) n) (fun _ _ _ n => covec k _ _ n)
          (fun a => vec k (T (hi a)) ((V a).1 ⊗ T (lo a)) (n a) ≫ ((V a).2.β _ (hlo a)).hom)
          (lab ⟨c, false, j⟩) (v c false j.castSucc) (z ⟨c, false, j⟩) ≫
        _ ◁ eqToHom (congrArg T (hz ⟨c, false, j⟩)) := by
  refine halfStrand_comp_eq_strandVector (T := T) (k := k) hγ hS hT (h.tip_leg_snd c false j)
    (lab ⟨c, false, j⟩) (hV ⟨c, false, j⟩) (θ₀ ⟨c, false, j⟩) (hκ ⟨c, false, j⟩)
    (hκ' ⟨c, false, j⟩) (θ ⟨c, false, j⟩) (hθ ⟨c, false, j⟩) (hlo _) ?_ (fun o => ?_)
    (hz ⟨c, false, j⟩)
  · rw [hn]
  · refine (h.rises_leg c false j _).trans ?_
    cases o <;> rfl

/-- **The covector of a strand above a coupon** is that of its cell. -/
theorem comp_asOutput_stripStrand_eq
    (hF : ∀ g, IsPivotalFunctor ((Crossing.structure' (k := k) hγ.anchor cr).action.F g))
    (c : Fin Γ.coupons) (j : Fin (Γ.legs c true).length) :
    (θ ⟨c, true, j⟩).inv.f ▷ T (v c true j.succ) ≫ asOutput (GCentre.forget γ) (U ⟨c, true, j⟩) _
        (stripStrand k (GCentre.forget γ) T v z (fun l => hi (lab l).2) (fun l => lo (lab l).2) U V₀
          κ rises m ⟨c, true, j⟩) =
      _ ◁ eqToHom (congrArg T (hz ⟨c, true, j⟩).symm) ≫
        strandCovector cr (fun a b c n => vec k (T b) (T a ⊗ T c) n) (fun _ _ _ n => covec k _ _ n)
          (fun a => ((V a).2.β _ (hlo a)).inv ≫ covec k (T (hi a)) ((V a).1 ⊗ T (lo a)) (n a))
          (lab ⟨c, true, j⟩) (v c true j.castSucc) (z ⟨c, true, j⟩) := by
  refine comp_asOutput_halfStrand_eq_strandCovector (T := T) (k := k) hγ hS hT hF
    (h.tip_leg_snd c true (j.cast (h.2 c).1)) (lab ⟨c, true, j⟩) (hV ⟨c, true, j⟩)
    (θ₀ ⟨c, true, j⟩) (hκ ⟨c, true, j⟩) (hκ' ⟨c, true, j⟩) (θ ⟨c, true, j⟩) (hθ ⟨c, true, j⟩)
    (hlo _) ?_ (fun o => ?_) (hz ⟨c, true, j⟩).symm
  · rw [hn]
  · refine (h.rises_leg c true (j.cast (h.2 c).1) _).trans ?_
    cases o <;> rfl

include hz in
/-- **The weight of a coupon** is a trace through the rows of its cells. -/
theorem couponWeight_stripStrand [DecidableEq J]
    (hF : ∀ g, IsPivotalFunctor ((Crossing.structure' (k := k) hγ.anchor cr).action.F g))
    (c : Fin Γ.coupons) (h₀ : v c true 0 = v c false 0)
    (h₁ : v c false (Fin.last _) = v c true (Fin.last _))
    {f : tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
      tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (U ⟨c, true, i⟩)}
    {f' : rowObj (Crossing.structure' hγ.anchor cr) V (List.ofFn fun j => lab ⟨c, false, j⟩) ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V
        (List.ofFn fun j => lab ⟨c, true, j.cast (h.2 c).1.symm⟩)}
    (hf : f ≫ (rowIso (Crossing.structure' hγ.anchor cr) V (h.2 c).1
        (l := fun j => lab ⟨c, true, j.cast (h.2 c).1.symm⟩) fun i => θ ⟨c, true, i⟩).hom =
      (rowIso (Crossing.structure' hγ.anchor cr) V rfl
        (l := fun j => lab ⟨c, false, j⟩) fun i => θ ⟨c, false, i⟩).hom ≫ f') :
    couponWeight k (GCentre.forget γ) f (fun l => T (v c false l)) (fun l => T (v c true l))
        (fun j => stripStrand k (GCentre.forget γ) T v z (fun l => hi (lab l).2)
          (fun l => lo (lab l).2) U V₀ κ rises m ⟨c, false, j⟩)
        (fun j => asOutput (GCentre.forget γ) _ _ (stripStrand k (GCentre.forget γ) T v z
          (fun l => hi (lab l).2) (fun l => lo (lab l).2) U V₀ κ rises m ⟨c, true, j⟩)) =
      scalarTraceForm k (T (v c false 0)) (rowVector (Crossing.structure' hγ.anchor cr) V T
          (strandVector cr (fun a b c n => vec k (T b) (T a ⊗ T c) n) (fun _ _ _ n => covec k _ _ n)
            fun a => vec k (T (hi a)) ((V a).1 ⊗ T (lo a)) (n a) ≫ ((V a).2.β _ (hlo a)).hom)
          (v c false (Fin.last _)) _ (v c false 0) (List.ofFn fun j => z ⟨c, false, j⟩) ≫
        f'.f ▷ _ ≫ rowCovector (Crossing.structure' hγ.anchor cr) V T
          (strandCovector cr (fun a b c n => vec k (T b) (T a ⊗ T c) n)
            (fun _ _ _ n => covec k _ _ n)
            fun a => ((V a).2.β _ (hlo a)).inv ≫ covec k (T (hi a)) ((V a).1 ⊗ T (lo a)) (n a))
          (v c false (Fin.last _)) _ (v c false 0)
          (List.ofFn fun j : Fin (Γ.legs c false).length =>
            z ⟨c, true, j.cast (h.2 c).1.symm⟩)) :=
  couponWeight_eq_row (T := T) (h.2 c).1 f hf h₀ h₁ (fun j => hz ⟨c, false, j⟩)
    (fun j => (hz ⟨c, true, j⟩).symm)
    (stripStrand_comp_eq (T := T) (hi := hi) (lo := lo) hγ hS hT h hz hV θ₀ hκ hκ' θ hθ hn hlo c)
    (comp_asOutput_stripStrand_eq (T := T) (hi := hi) (lo := lo) hγ hS hT h hz hV θ₀ hκ hκ' θ hθ hn
      hlo hF c)

end FurtherTheory.GraphHQFT

end
