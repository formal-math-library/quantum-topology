/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Hom

/-!
# Rows of strands at the coupons of a graph without one coupon

In a graph with cut arcs the morphisms of coupons run between rows of strands.  When a new coupon is
erased, these rows and morphisms are those of the old graph, for old names of the strands, but the
morphism of the coupon next to the erased one is composed with that of the erased one.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.exists_comp_heq`: the coupon below the erased one.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.exists_heq_comp`: the coupon above the erased one.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {X : Type v'} [TopologicalSpace X] {x : X}
  {k : Type w} [Field k] {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C}

theorem exists_baseRowIso_eq {g : C(↥Γ.supportᶜ, X)}
    (ρ : ∀ r, Path.Homotopic.Quotient x (Γ.uprightMap g (Γ.toUpright.front r 1))) (U : Γ.Strand → C)
    {c : Fin Γ.coupons} (τ : Path.Homotopic.Quotient x
      (Γ.uprightMap g (Γ.toUpright.couponFront c (unitHalf, unitHalf)))) (top : Bool)
    {a : Fin (Γ.size c) → G} (ha : ∀ i, UprightGraph.elem (Γ := Γ.toUpright)
      (g := Γ.uprightMap g) (top := top) (a := ⟨c, i⟩) φ τ (ρ _) = a i) :
    ∃ E, baseRowIso (S := S) ρ U τ top ha = eqToIso E :=
  exists_rowIso_eq S U rfl (l := fun i => (a i, Γ.legStrand top ⟨c, i⟩)) fun i =>
    congrArg (fun b => (S.action.F b).obj (U (Γ.legStrand top ⟨c, i⟩))) (ha i)

namespace Colouring

variable {g : C(↥Γ.supportᶜ, X)} (u : Γ.Colouring S φ g)

theorem ofFn_label_false (c : Fin Γ.coupons) :
    List.ofFn (fun i => u.toUpright.label false ⟨c, i⟩) = u.inputs c :=
  congrArg List.ofFn (funext fun i => Prod.ext (u.elem_false c i) rfl)

theorem ofFn_label_true (c : Fin Γ.coupons) :
    List.ofFn (fun i => u.toUpright.label true ⟨c, i⟩) = u.outputs c :=
  congrArg List.ofFn (funext fun i => Prod.ext (u.elem_true c i) rfl)

theorem toUpright_hom_heq (c : Fin Γ.coupons) : u.toUpright.hom c ≍ u.hom c := by
  have aux : ∀ {Y Y' Z Z' : C} {α : Y ≅ Z} {β : Y' ≅ Z'} {f : Z ⟶ Z'} (_ : ∃ E, α = eqToIso E)
      (_ : ∃ E, β = eqToIso E), α.hom ≫ f ≫ β.inv ≍ f := by
    rintro _ _ _ _ _ _ f ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    simp
  exact aux (exists_baseRowIso_eq _ _ _ _ _) (exists_baseRowIso_eq _ _ _ _ _)

end Colouring

namespace IsErasable

variable {D : Fin Γ.coupons} {e : Bool} {g : C(↥Γ.supportᶜ, X)}

section Lone

variable (h : Γ.IsErasable D e) {V : HQFT.Cobordism.{0} 2} {Δ : UprightGraph V} {j : V.W → W.W}
  {F : Γ.toUpright.Refinement Δ j} (hD : D ∉ range F.coupon) {g₀ : C(↥Δ.supportᶜ, X)}
  {hg₀ : UprightGraph.Refinement.Agree j (Γ.uprightMap g) g₀} {u₀ : Δ.Colouring φ g₀ S}
  {u : Γ.Colouring S φ g} (κ : F.ColouringIso hg₀ u.toUpright u₀)

include h in
/-- The row and the morphism of the erased coupon. -/
theorem placeHom_lone_heq : u.inputs D = [u.toUpright.label false (Γ.first D)] ∧
    u.outputs D = [u.toUpright.label true (Γ.first D)] ∧
      placeHom S u.colour [] (lone F hD κ).hom [] ≍ u.hom D := by
  have hs : ∀ i : Fin (Γ.size D), i = ⟨0, Γ.size_pos D⟩ := fun i =>
    eq_of_heq (Sigma.mk.inj_iff.1 (h.eq_first (a := ⟨D, i⟩) rfl)).2
  obtain ⟨r₁, r₂, h₁, h₂, h₃, h₄⟩ := exists_placeHom_heq (S := S) (V := u.colour)
    (l := fun i : Fin (Γ.size D) => u.toUpright.label false ⟨D, i⟩)
    (l' := fun i : Fin (Γ.size D) => u.toUpright.label true ⟨D, i⟩)
    (fun i => κ.transfer κ (UprightGraph.Refinement.ColouringIso.under_inserted hD i))
    ⟨0, Γ.size_pos D⟩ fun i hi => (hi (hs i)).elim
  obtain rfl := List.eq_nil_of_length_eq_zero h₃
  obtain rfl : r₂ = [] := List.eq_nil_of_length_eq_zero (Nat.succ_inj.1
    ((congrArg List.length h₁).symm.trans (List.length_ofFn.trans h.size_eq)))
  refine ⟨(u.ofFn_label_false D).symm.trans h₁, (u.ofFn_label_true D).symm.trans h₂, ?_⟩
  refine h₄.symm.trans (HEq.trans ?_ (u.toUpright_hom_heq D))
  exact heq_of_eq ((κ.hom_inserted D hD).trans (congrArg (fun θ => (tensorIso (𝟭 C) rfl θ).hom)
    (funext fun i => κ.slotIso_eq hD i))).symm

end Lone

section Erased

variable {h : Γ.IsErasable D e} {g₁ : C(↥h.erase.supportᶜ, X)}
  {hg : UprightGraph.Refinement.Agree id (Γ.uprightMap g) (h.erase.uprightMap g₁)}
  {V : HQFT.Cobordism.{0} 2} {Δ : UprightGraph V} {j : V.W → W.W}
  {F : Γ.toUpright.Refinement Δ j} {hD : D ∉ range F.coupon} {g₀ : C(↥Δ.supportᶜ, X)}
  {hg₀ : UprightGraph.Refinement.Agree j (Γ.uprightMap g) g₀}
  {hg₁ : UprightGraph.Refinement.Agree j (h.erase.uprightMap g₁) g₀} {u₀ : Δ.Colouring φ g₀ S}
  {u : Γ.Colouring S φ g} {κ : F.ColouringIso hg₀ u.toUpright u₀} {u₁ : h.erase.Colouring S φ g₁}
  (hu₁ : u₁.toUpright = h.colouring hg F hD hg₁ κ)

include hu₁

theorem colour_eq : (fun r => u.colour (h.oldStrand r)) = u₁.colour :=
  (congrArg UprightGraph.Colouring.colour hu₁).symm

theorem map_ofFn_label (top : Bool) (c : Fin h.erase.coupons) :
    (List.ofFn fun i => u₁.toUpright.label top ⟨c, i⟩).map (Prod.map id h.oldStrand) =
      List.ofFn fun i => h.label hg u.toUpright top ⟨c, i⟩ :=
  (congrArg (fun w => List.map (Prod.map id h.oldStrand)
    (List.ofFn fun i => w.label top ⟨c, i⟩)) hu₁).trans List.map_ofFn

theorem map_inputs (c : Fin h.erase.coupons) : (u₁.inputs c).map (Prod.map id h.oldStrand) =
    List.ofFn fun i => h.label hg u.toUpright false ⟨c, i⟩ :=
  (congrArg (List.map _) (u₁.ofFn_label_false c)).symm.trans (map_ofFn_label hu₁ false c)

theorem map_outputs (c : Fin h.erase.coupons) : (u₁.outputs c).map (Prod.map id h.oldStrand) =
    List.ofFn fun i => h.label hg u.toUpright true ⟨c, i⟩ :=
  (congrArg (List.map _) (u₁.ofFn_label_true c)).symm.trans (map_ofFn_label hu₁ true c)

theorem colouring_hom_heq (c : Fin h.erase.coupons) :
    (h.colouring hg F hD hg₁ κ).hom c ≍ u₁.hom c := by
  rw [← hu₁]
  exact u₁.toUpright_hom_heq c

/-- **A coupon that is not next to the erased one.** -/
theorem inputs_eq {c : Fin h.erase.coupons}
    (hc : ∀ i, Γ.legStrand (!e) ⟨Γ.keep D c, i⟩ ≠ Γ.legStrand e (Γ.first D)) :
    u.inputs (Γ.keep D c) = (u₁.inputs c).map (Prod.map id h.oldStrand) ∧
      u.outputs (Γ.keep D c) = (u₁.outputs c).map (Prod.map id h.oldStrand) ∧
        u.hom (Γ.keep D c) ≍ u₁.hom c :=
  have hl := h.label_eq_of_forall_ne (u := u.toUpright) hg hc
  ⟨(u.ofFn_label_false _).symm.trans ((congrArg List.ofFn (funext (hl false))).symm.trans
      (map_inputs hu₁ c).symm),
    (u.ofFn_label_true _).symm.trans ((congrArg List.ofFn (funext (hl true))).symm.trans
      (map_outputs hu₁ c).symm),
    (u.toUpright_hom_heq _).symm.trans ((h.hom_heq hg F hD hg₁ κ hc).symm.trans
      (colouring_hom_heq hu₁ c))⟩

end Erased

section Lower

variable {h : Γ.IsErasable D false} {g₁ : C(↥h.erase.supportᶜ, X)}
  {hg : UprightGraph.Refinement.Agree id (Γ.uprightMap g) (h.erase.uprightMap g₁)}
  {V : HQFT.Cobordism.{0} 2} {Δ : UprightGraph V} {j : V.W → W.W}
  {F : Γ.toUpright.Refinement Δ j} {hD : D ∉ range F.coupon} {g₀ : C(↥Δ.supportᶜ, X)}
  {hg₀ : UprightGraph.Refinement.Agree j (Γ.uprightMap g) g₀}
  {hg₁ : UprightGraph.Refinement.Agree j (h.erase.uprightMap g₁) g₀} {u₀ : Δ.Colouring φ g₀ S}
  {u : Γ.Colouring S φ g} {κ : F.ColouringIso hg₀ u.toUpright u₀} {u₁ : h.erase.Colouring S φ g₁}
  (hu₁ : u₁.toUpright = h.colouring hg F hD hg₁ κ)

include hu₁

/-- **The coupon below the erased one.** -/
theorem exists_comp_heq {c : Fin h.erase.coupons} {i : Fin (h.erase.size c)}
    (hs : Γ.legStrand true ⟨Γ.keep D c, i⟩ = Γ.legStrand false (Γ.first D))
    (hu : u.outElem (Γ.keep D c) i = u.inElem D ⟨0, Γ.size_pos D⟩) :
    ∃ (a b : G × Γ.Strand) (r₁ r₂ : List (G × Γ.Strand))
      (θ : (S.action.F a.1).obj (u.colour a.2) ⟶ (S.action.F b.1).obj (u.colour b.2)),
      (u.inputs D = [a] ∧ u.outputs D = [b] ∧ placeHom S u.colour [] θ [] ≍ u.hom D) ∧
      (u.inputs (Γ.keep D c) = (u₁.inputs c).map (Prod.map id h.oldStrand) ∧
        u.outputs (Γ.keep D c) = r₁ ++ a :: r₂ ∧
        (u₁.outputs c).map (Prod.map id h.oldStrand) = r₁ ++ b :: r₂ ∧ r₁.length = i) ∧
      ∀ f : rowObj S u.colour (u.inputs (Γ.keep D c)) ⟶ rowObj S u.colour (r₁ ++ a :: r₂),
        f ≍ u.hom (Γ.keep D c) → f ≫ placeHom S u.colour r₂ θ r₁ ≍ u₁.hom c := by
  have hl : (fun i => h.label hg u.toUpright false ⟨c, i⟩) =
      fun i => u.toUpright.label false ⟨(Γ.keep D c).1, i⟩ :=
    funext fun i => h.label_eq_of_top hg ⟨c, i⟩
  obtain ⟨r₁, r₂, h₁, h₂, h₃, h₄⟩ := exists_comp_placeHom_heq hg F hD hg₁ κ hs
    ((u.elem_true _ i).trans (hu.trans (u.elem_false D _).symm))
  refine ⟨u.toUpright.label false (Γ.first D), u.toUpright.label true (Γ.first D), r₁, r₂,
    (lone F hD κ).hom, h.placeHom_lone_heq hD κ, ⟨(u.ofFn_label_false _).symm.trans
      ((congrArg List.ofFn hl).symm.trans (map_inputs hu₁ c).symm),
        (u.ofFn_label_true _).symm.trans h₁, (map_outputs hu₁ c).trans h₂, h₃⟩, ?_⟩
  rw [← u.ofFn_label_false]
  exact fun f hf => (h₄ f (hf.trans (u.toUpright_hom_heq _).symm)).trans (colouring_hom_heq hu₁ c)

end Lower

section Upper

variable {h : Γ.IsErasable D true} {g₁ : C(↥h.erase.supportᶜ, X)}
  {hg : UprightGraph.Refinement.Agree id (Γ.uprightMap g) (h.erase.uprightMap g₁)}
  {V : HQFT.Cobordism.{0} 2} {Δ : UprightGraph V} {j : V.W → W.W}
  {F : Γ.toUpright.Refinement Δ j} {hD : D ∉ range F.coupon} {g₀ : C(↥Δ.supportᶜ, X)}
  {hg₀ : UprightGraph.Refinement.Agree j (Γ.uprightMap g) g₀}
  {hg₁ : UprightGraph.Refinement.Agree j (h.erase.uprightMap g₁) g₀} {u₀ : Δ.Colouring φ g₀ S}
  {u : Γ.Colouring S φ g} {κ : F.ColouringIso hg₀ u.toUpright u₀} {u₁ : h.erase.Colouring S φ g₁}
  (hu₁ : u₁.toUpright = h.colouring hg F hD hg₁ κ)

include hu₁

/-- **The coupon above the erased one.** -/
theorem exists_heq_comp {c : Fin h.erase.coupons} {i : Fin (h.erase.size c)}
    (hs : Γ.legStrand false ⟨Γ.keep D c, i⟩ = Γ.legStrand true (Γ.first D))
    (hu : u.inElem (Γ.keep D c) i = u.outElem D ⟨0, Γ.size_pos D⟩) :
    ∃ (a b : G × Γ.Strand) (r₁ r₂ : List (G × Γ.Strand))
      (θ : (S.action.F a.1).obj (u.colour a.2) ⟶ (S.action.F b.1).obj (u.colour b.2)),
      (u.inputs D = [a] ∧ u.outputs D = [b] ∧ placeHom S u.colour [] θ [] ≍ u.hom D) ∧
      (u.inputs (Γ.keep D c) = r₁ ++ b :: r₂ ∧
        (u₁.inputs c).map (Prod.map id h.oldStrand) = r₁ ++ a :: r₂ ∧
        u.outputs (Γ.keep D c) = (u₁.outputs c).map (Prod.map id h.oldStrand) ∧ r₁.length = i) ∧
      ∀ f : rowObj S u.colour (r₁ ++ b :: r₂) ⟶ rowObj S u.colour (u.outputs (Γ.keep D c)),
        f ≍ u.hom (Γ.keep D c) → placeHom S u.colour r₂ θ r₁ ≫ f ≍ u₁.hom c := by
  have hl : (fun i => h.label hg u.toUpright true ⟨c, i⟩) =
      fun i => u.toUpright.label true ⟨(Γ.keep D c).1, i⟩ :=
    funext fun i => h.label_eq_of_top hg ⟨c, i⟩
  obtain ⟨r₁, r₂, h₁, h₂, h₃, h₄⟩ := exists_placeHom_comp_heq hg F hD hg₁ κ hs
    ((u.elem_false _ i).trans (hu.trans (u.elem_true D _).symm))
  refine ⟨u.toUpright.label false (Γ.first D), u.toUpright.label true (Γ.first D), r₁, r₂,
    (lone F hD κ).hom, h.placeHom_lone_heq hD κ, ⟨(u.ofFn_label_false _).symm.trans h₁,
      (map_inputs hu₁ c).trans h₂, (u.ofFn_label_true _).symm.trans
        ((congrArg List.ofFn hl).symm.trans (map_outputs hu₁ c).symm), h₃⟩, ?_⟩
  rw [← u.ofFn_label_true]
  exact fun f hf => (h₄ f (hf.trans (u.toUpright_hom_heq _).symm)).trans (colouring_hom_heq hu₁ c)

end Upper

end IsErasable

end FurtherTheorems.GraphHQFT.CutGraph

end
