/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Slot

/-!
# The morphisms of the coupons of a graph without one coupon

When a new coupon is erased, its morphism is composed with that of the coupon next to it.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.hom_heq`: the other coupons keep their morphisms.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.exists_comp_placeHom_heq`: the morphism of the coupon
  below the erased one.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.exists_placeHom_comp_heq`: that of the coupon above
  it.
-/

open Set CategoryTheory MonoidalCategory TensorCat FurtherTheory.GraphHQFT RibbonGraphB
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace UprightGraph.Refinement.ColouringIso

variable {V W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W}
  {F : Γ'.Refinement Γ j} {X : Type v'} [TopologicalSpace X] {x : X} {g' : C(↥Γ'.supportᶜ, X)}
  {g : C(↥Γ.supportᶜ, X)} {hg : Agree j g' g} {k : Type w} [Field k] {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {u' : Γ'.Colouring φ g' S}
  {u : Γ.Colouring φ g S} (κ : F.ColouringIso hg u' u)

theorem exists_transfer_eq {a b : G × Γ'.Arc} (h : under F hg u' u a = under F hg u' u b)
    (hab : a = b) : ∃ E, κ.transfer κ h = eqToIso E := by
  subst hab
  exact ⟨rfl, by simp [transfer]⟩

theorem transfer_symm {a b : G × Γ'.Arc} (h : under F hg u' u a = under F hg u' u b) :
    (κ.transfer κ h).symm = κ.transfer κ h.symm := by
  ext
  simp [transfer]

end UprightGraph.Refinement.ColouringIso

namespace CutGraph.IsErasable

variable {V W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} {e : Bool}
  (h : Γ.IsErasable D e) {X : Type v'} [TopologicalSpace X] {x : X}
  {g : C(↥Γ.toUpright.supportᶜ, X)} {g₁ : C(↥h.erase.toUpright.supportᶜ, X)}
  (hg : UprightGraph.Refinement.Agree id g g₁)
  {k : Type w} [Field k] {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {u : Γ.toUpright.Colouring φ g S}

theorem arcElem_eq_one {s : Γ.Strand} {r : h.erase.Strand} (hs : h.oldStrand r = s)
    (hr : h.refinement.arc s = r) (ρ) :
    h.refinement.arcElem hg φ hr (ρ s) (h.track hg ρ r) = 1 := by
  subst hs
  exact h.arcElem_track hg ρ φ r

/-- A strand at a coupon that keeps its colour. -/
theorem label_eq {top : Bool} {c : Fin h.erase.coupons} {i : Fin (h.erase.size c)}
    (hs : h.oldStrand (h.erase.legStrand top ⟨c, i⟩) = Γ.legStrand top ⟨Γ.keep D c, i⟩) :
    h.label hg u top ⟨c, i⟩ = u.label top ⟨(Γ.keep D c).1, i⟩ :=
  Prod.ext ((h.elem_eq hg u.track u.couponTrack φ top c i).trans
    ((congrArg (_ * ·) (h.arcElem_eq_one hg hs _ u.track)).trans (mul_one _))) hs

/-- No strand of the new graph has the colour of the strand between the erased coupon and the coupon
next to it. -/
theorem oldStrand_ne (r : h.erase.Strand) : h.oldStrand r ≠ Γ.legStrand e (Γ.first D) := by
  intro hr
  rw [h.legStrand_first r.1.2, oldStrand] at hr
  have hr := (Γ.strand_eq_iff.1 hr).1.trans (Γ.strand_eq_iff.1 rfl).1.symm
  cases e
  · exact h.old_false_ne _ hr
  · exact (h.keepArc (h.restPerm r.1.1)).2 (Γ.perm.symm.injective hr)

theorem oldStrand_joined {c : Fin h.erase.coupons} {i : Fin (h.erase.size c)}
    (hs : Γ.legStrand (!e) ⟨Γ.keep D c, i⟩ = Γ.legStrand e (Γ.first D)) :
    h.oldStrand (h.erase.legStrand (!e) ⟨c, i⟩) = Γ.legStrand (!e) (Γ.first D) :=
  (h.oldStrand_legStrand (!e) c i).elim (fun h' => (h.oldStrand_ne _ (h'.trans hs)).elim)
    fun h' => h'.2.2

theorem notMem_range_coupon : D ∉ range h.refinement.coupon := fun ⟨c, hc⟩ => (Γ.keep D c).2 hc

theorem arcElem_strand {s s' : Γ.Strand} {r : h.erase.Strand} (hs : s = s')
    (hr : h.refinement.arc s = r) (hr' : h.refinement.arc s' = r)
    (ρ : ∀ r, Path.Homotopic.Quotient x (g (Γ.toUpright.front r 1)))
    (ρ₁ : Path.Homotopic.Quotient x (g₁ (h.erase.toUpright.front r 1))) :
    h.refinement.arcElem hg φ hr (ρ s) ρ₁ = h.refinement.arcElem hg φ hr' (ρ s') ρ₁ := by
  subst hs
  rfl

/-- The elements of the erased coupon. -/
theorem label_mul {r : h.erase.Strand} (top top' : Bool)
    (h₁ : h.refinement.arc (Γ.legStrand top (Γ.first D)) = r)
    (h₀ : h.refinement.arc (Γ.legStrand top' (Γ.first D)) = r)
    (ρ₁ : Path.Homotopic.Quotient x (g₁ (h.erase.toUpright.front r 1))) :
    (u.label top (Γ.first D)).1 * h.refinement.arcElem hg φ h₁ (u.track _) ρ₁ =
      (u.label top' (Γ.first D)).1 * h.refinement.arcElem hg φ h₀ (u.track _) ρ₁ := by
  have key := h.refinement.elem_mul_arcElem_inserted hg φ h.notMem_range_coupon (r := r)
    ⟨0, Γ.size_pos D⟩ ⟨0, Γ.size_pos D⟩
  cases top <;> cases top'
  exacts [rfl, (key h₀ h₁ _ _ _ _).symm, key h₁ h₀ _ _ _ _, rfl]

/-- The strand between a coupon and the erased one. -/
theorem label_joined {c : Fin h.erase.coupons} {i : Fin (h.erase.size c)}
    (hs : Γ.legStrand (!e) ⟨Γ.keep D c, i⟩ = Γ.legStrand e (Γ.first D))
    (hu : (u.label (!e) ⟨(Γ.keep D c).1, i⟩).1 = (u.label e (Γ.first D)).1) :
    h.label hg u (!e) ⟨c, i⟩ = u.label (!e) (Γ.first D) := by
  have hs' := h.oldStrand_joined hs
  have hr := h.refinement.arc_leg (!e) c i
  have h₀ := (congrArg h.refinement.arc hs.symm).trans hr
  have h₁ := (congrArg h.refinement.arc hs'.symm).trans (h.arc_oldStrand _)
  refine Prod.ext ((h.elem_eq hg u.track u.couponTrack φ (!e) c i).trans ?_) hs'
  refine (congrArg₂ (· * ·) hu (h.arcElem_strand hg hs hr h₀ u.track _)).trans ?_
  refine (h.label_mul hg e (!e) h₀ h₁ _).trans ?_
  exact (congrArg (_ * ·) (h.arcElem_eq_one hg hs' h₁ u.track)).trans (mul_one _)

theorem label_eq_of_ne {c : Fin h.erase.coupons} {i i' : Fin (h.erase.size c)}
    (hs : Γ.legStrand (!e) ⟨Γ.keep D c, i⟩ = Γ.legStrand e (Γ.first D)) (hi : i' ≠ i) :
    h.label hg u (!e) ⟨c, i'⟩ = u.label (!e) ⟨(Γ.keep D c).1, i'⟩ :=
  h.label_eq hg ((h.oldStrand_legStrand _ c i').resolve_right fun h' => hi (eq_of_heq
    (Sigma.mk.inj_iff.1 (Γ.toUpright.injective_leg _ (h'.2.1.trans hs.symm))).2))

theorem label_eq_of_forall_ne {c : Fin h.erase.coupons}
    (hc : ∀ i, Γ.legStrand (!e) ⟨Γ.keep D c, i⟩ ≠ Γ.legStrand e (Γ.first D)) (top : Bool)
    (i : Fin (h.erase.size c)) :
    h.label hg u top ⟨c, i⟩ = u.label top ⟨(Γ.keep D c).1, i⟩ :=
  h.label_eq hg ((h.oldStrand_legStrand top c i).resolve_right fun h' => by
    obtain ⟨rfl, h', -⟩ := h'
    exact hc i h')

theorem label_eq_of_top (a : h.erase.Arc) :
    h.label hg u e a = u.label e ⟨(Γ.keep D a.1).1, a.2⟩ :=
  h.label_eq hg ((h.oldStrand_legStrand _ a.1 a.2).resolve_right fun h' => by simpa using h'.1)

section Coarsen

variable {Δ : UprightGraph V} {j : V.W → W.W} (F : Γ.toUpright.Refinement Δ j)
  (hD : D ∉ range F.coupon) {g₀ : C(↥Δ.supportᶜ, X)} {hg₀ : UprightGraph.Refinement.Agree j g g₀}
  (hg₁ : UprightGraph.Refinement.Agree j g₁ g₀) {u₀ : Δ.Colouring φ g₀ S}
  (κ : F.ColouringIso hg₀ u u₀)

/-- The morphism of a coupon that is not next to the erased one. -/
theorem hom_heq {c : Fin h.erase.coupons}
    (hc : ∀ i, Γ.legStrand (!e) ⟨Γ.keep D c, i⟩ ≠ Γ.legStrand e (Γ.first D)) :
    (h.colouring hg F hD hg₁ κ).hom c ≍ u.hom (Γ.keep D c).1 :=
  have hl := h.label_eq_of_forall_ne (u := u) hg hc
  heq_of_comp_eq (exists_tensorIso_eq _ fun i => κ.exists_transfer_eq _ (hl _ i))
    (exists_tensorIso_eq _ fun i => κ.exists_transfer_eq _ (hl _ i)) (h.hom_comp hg F hD hg₁ κ c)

/-- The morphism of the erased coupon. -/
def lone : u.labelObj (u.label false (Γ.first D)) ≅ u.labelObj (u.label true (Γ.first D)) :=
  κ.transfer κ (UprightGraph.Refinement.ColouringIso.under_inserted hD _)

variable {F hD}

theorem transfer_heq {a b a' b' : G × Γ.Strand}
    (hab : UprightGraph.Refinement.ColouringIso.under F hg₀ u u₀ a =
      UprightGraph.Refinement.ColouringIso.under F hg₀ u u₀ b) (hab') (ha : a = a') (hb : b = b') :
    (κ.transfer κ hab).hom ≍ (κ.transfer κ (a₁ := a') (a := b') hab').hom := by
  subst ha hb
  rfl

theorem placeHom_heq {V : Γ.Strand → C} {r₁ r₂ : List (G × Γ.Strand)} {a b a' b' : G × Γ.Strand}
    (ha : a = a') (hb : b = b') {f : (S.action.F a.1).obj (V a.2) ⟶ (S.action.F b.1).obj (V b.2)}
    {f' : (S.action.F a'.1).obj (V a'.2) ⟶ (S.action.F b'.1).obj (V b'.2)} (hf : f ≍ f') :
    placeHom S V r₂ f r₁ ≍ placeHom S V r₂ f' r₁ := by
  subst ha hb hf
  rfl

end Coarsen

section Lower

variable {h : Γ.IsErasable D false} {g₁ : C(↥h.erase.toUpright.supportᶜ, X)}
  (hg : UprightGraph.Refinement.Agree id g g₁)
  {Δ : UprightGraph V} {j : V.W → W.W} (F : Γ.toUpright.Refinement Δ j)
  (hD : D ∉ range F.coupon) {g₀ : C(↥Δ.supportᶜ, X)} {hg₀ : UprightGraph.Refinement.Agree j g g₀}
  (hg₁ : UprightGraph.Refinement.Agree j g₁ g₀) {u₀ : Δ.Colouring φ g₀ S}
  (κ : F.ColouringIso hg₀ u u₀)

/-- **The morphism of the erased coupon after that of the coupon below it.** -/
theorem exists_comp_placeHom_heq {c : Fin h.erase.coupons} {i : Fin (h.erase.size c)}
    (hs : Γ.legStrand true ⟨Γ.keep D c, i⟩ = Γ.legStrand false (Γ.first D))
    (hu : (u.label true ⟨(Γ.keep D c).1, i⟩).1 = (u.label false (Γ.first D)).1) :
    ∃ r₁ r₂, List.ofFn (fun i => u.label true ⟨(Γ.keep D c).1, i⟩) =
        r₁ ++ u.label false (Γ.first D) :: r₂ ∧
      List.ofFn (fun i => h.label hg u true ⟨c, i⟩) = r₁ ++ u.label true (Γ.first D) :: r₂ ∧
      r₁.length = i ∧ ∀ f : DefectTQFT.rowObj S u.colour
          (List.ofFn fun i => u.label false ⟨(Γ.keep D c).1, i⟩) ⟶
        DefectTQFT.rowObj S u.colour (r₁ ++ u.label false (Γ.first D) :: r₂),
          f ≍ u.hom (Γ.keep D c).1 → f ≫ placeHom S u.colour r₂ (lone F hD κ).hom r₁ ≍
            (h.colouring hg F hD hg₁ κ).hom c := by
  have hx : u.label true ⟨(Γ.keep D c).1, i⟩ = u.label false (Γ.first D) := Prod.ext hu hs
  have hy := h.label_joined hg hs hu
  obtain ⟨r₁, r₂, h₁, h₂, h₃, h₄⟩ := exists_placeHom_heq (S := S) (V := u.colour)
    (l := fun i => u.label true ⟨(Γ.keep D c).1, i⟩) (l' := fun i => h.label hg u true ⟨c, i⟩)
    (fun i' => κ.transfer κ (h.under_old hg F hD hg₁ κ true c i').symm) i fun i' hi =>
      ⟨(h.label_eq_of_ne hg hs hi).symm, κ.exists_transfer_eq _ (h.label_eq_of_ne hg hs hi).symm⟩
  refine ⟨r₁, r₂, h₁.trans (congrArg (r₁ ++ · :: r₂) hx),
    h₂.trans (congrArg (r₁ ++ · :: r₂) hy), h₃, fun f hf => heq_comp_of_comp_eq
      (exists_tensorIso_eq _ fun i => κ.exists_transfer_eq _ (h.label_eq_of_top hg ⟨c, i⟩))
      (h.hom_comp hg F hD hg₁ κ c) (tensorObj_eq_rowObj S _ _)
      ((tensorObj_eq_rowObj S _ _).trans (congrArg (DefectTQFT.rowObj S _)
        (h₁.trans (congrArg (r₁ ++ · :: r₂) hx))))
      ((tensorObj_eq_rowObj S _ _).trans (congrArg (DefectTQFT.rowObj S _)
        (h₂.trans (congrArg (r₁ ++ · :: r₂) hy)))) hf ?_⟩
  refine (heq_of_eq (congrArg Iso.hom ((tensorIso_symm _).trans (congrArg (tensorIso (𝟭 C) rfl)
    (funext fun i' => κ.transfer_symm _))))).trans (h₄.trans ?_)
  exact placeHom_heq hx hy (transfer_heq κ _ _ hx hy)

end Lower

section Upper

variable {h : Γ.IsErasable D true} {g₁ : C(↥h.erase.toUpright.supportᶜ, X)}
  (hg : UprightGraph.Refinement.Agree id g g₁)
  {Δ : UprightGraph V} {j : V.W → W.W} (F : Γ.toUpright.Refinement Δ j)
  (hD : D ∉ range F.coupon) {g₀ : C(↥Δ.supportᶜ, X)} {hg₀ : UprightGraph.Refinement.Agree j g g₀}
  (hg₁ : UprightGraph.Refinement.Agree j g₁ g₀) {u₀ : Δ.Colouring φ g₀ S}
  (κ : F.ColouringIso hg₀ u u₀)

/-- **The morphism of the erased coupon before that of the coupon above it.** -/
theorem exists_placeHom_comp_heq {c : Fin h.erase.coupons} {i : Fin (h.erase.size c)}
    (hs : Γ.legStrand false ⟨Γ.keep D c, i⟩ = Γ.legStrand true (Γ.first D))
    (hu : (u.label false ⟨(Γ.keep D c).1, i⟩).1 = (u.label true (Γ.first D)).1) :
    ∃ r₁ r₂, List.ofFn (fun i => u.label false ⟨(Γ.keep D c).1, i⟩) =
        r₁ ++ u.label true (Γ.first D) :: r₂ ∧
      List.ofFn (fun i => h.label hg u false ⟨c, i⟩) = r₁ ++ u.label false (Γ.first D) :: r₂ ∧
      r₁.length = i ∧ ∀ f : DefectTQFT.rowObj S u.colour (r₁ ++ u.label true (Γ.first D) :: r₂) ⟶
        DefectTQFT.rowObj S u.colour (List.ofFn fun i => u.label true ⟨(Γ.keep D c).1, i⟩),
          f ≍ u.hom (Γ.keep D c).1 → placeHom S u.colour r₂ (lone F hD κ).hom r₁ ≫ f ≍
            (h.colouring hg F hD hg₁ κ).hom c := by
  have hx : u.label false ⟨(Γ.keep D c).1, i⟩ = u.label true (Γ.first D) := Prod.ext hu hs
  have hy := h.label_joined hg hs hu
  obtain ⟨r₁, r₂, h₂, h₁, h₃, h₄⟩ := exists_placeHom_heq (S := S) (V := u.colour)
    (l := fun i => h.label hg u false ⟨c, i⟩) (l' := fun i => u.label false ⟨(Γ.keep D c).1, i⟩)
    (fun i' => κ.transfer κ (h.under_old hg F hD hg₁ κ false c i')) i fun i' hi =>
      ⟨h.label_eq_of_ne hg hs hi, κ.exists_transfer_eq _ (h.label_eq_of_ne hg hs hi)⟩
  exact ⟨r₁, r₂, h₁.trans (congrArg (r₁ ++ · :: r₂) hx),
    h₂.trans (congrArg (r₁ ++ · :: r₂) hy), h₃, fun f hf => comp_heq_of_comp_eq
      (exists_tensorIso_eq _ fun i => κ.exists_transfer_eq _ (h.label_eq_of_top hg ⟨c, i⟩))
      (h.hom_comp hg F hD hg₁ κ c)
      ((tensorObj_eq_rowObj S _ _).trans (congrArg (DefectTQFT.rowObj S _)
        (h₂.trans (congrArg (r₁ ++ · :: r₂) hy))))
      ((tensorObj_eq_rowObj S _ _).trans (congrArg (DefectTQFT.rowObj S _)
        (h₁.trans (congrArg (r₁ ++ · :: r₂) hx)))) (tensorObj_eq_rowObj S _ _) hf
      (h₄.trans (placeHom_heq hy hx (transfer_heq κ _ _ hy hx)))⟩

end Upper

end CutGraph.IsErasable

end FurtherTheorems.GraphHQFT

end
