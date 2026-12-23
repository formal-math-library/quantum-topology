/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.All
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Composed.Gluing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.CompositionIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.PortionColouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.SeamColours

/-!
# Composed coloured upright graphs are glued from two

Beads are put on all arcs of a composed graph and of its two parts, and then the joins are erased.
What is left is glued from both parts with beads.

## Main results

* `FurtherTheorems.GraphHQFT.UprightBordism.Composition.exists_gluing`: the glued graph.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightBordism.Composition

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N L : LabelledSurface S φ} {P₀ : UprightBordism M N} {P₁ : UprightBordism N L}
  {P : UprightBordism M L} (C : P₀.Composition P₁ P)

include C

/-- **A composed coloured graph is glued from two**, up to beads and joins. -/
theorem exists_gluing : ∃ (P₀' : UprightBordism M N) (P₁' : UprightBordism N L)
    (P' Q : UprightBordism M L), P₀'.graph.IsTied ∧ P₁'.graph.IsTied ∧ Q.graph.IsTied ∧
      Nonempty (P₀'.Refinement P₀) ∧ Nonempty (P₁'.Refinement P₁) ∧ Nonempty (P'.Refinement P) ∧
        Nonempty (P'.Refinement Q) ∧ Nonempty (P₀'.Gluing P₁' Q) := by
  obtain ⟨A₀, A₁, b, h₀, h₁⟩ := C.isComposed.exists_bisections
  set K := range (Sum.elim C.left.coupon C.right.coupon)
  obtain ⟨T, E, hT, hE, H⟩ := b.isTied.exists_erased (X := X) (φ := φ) (S := S) (Sum.inl '' Kᶜ)
    (by
      rintro _ ⟨c, hc, rfl⟩
      exact C.isComposed.size_join c hc)
    (by
      rintro _ ⟨c, -, rfl⟩ i
      refine ⟨.inr (P.graph.leg false ⟨c, i⟩), ?_, (0 : Fin 1), rfl⟩
      rintro ⟨_, -, h⟩
      exact Sum.inl_ne_inr h)
  have e₀ : C.left.Erased A₀ b K (j := .refl _ _ _) E :=
    ⟨h₀, C.isComposed.isOn, fun c => ⟨.inl c, rfl⟩, hE⟩
  have e₁ : C.right.Erased A₁ b K (j := .refl _ _ _) E :=
    ⟨h₁, C.isComposed.isOn', fun c => ⟨.inr c, rfl⟩, hE⟩
  have hr : ∀ r, .inr r ∈ range E.coupon := fun r => hE ▸ fun ⟨_, _, h⟩ => Sum.inl_ne_inr h
  set D₀ := C.toComposition.meets.embedding e₀ e₁ (P.space.orientation.isPreserving_id)
  set D₁ := C.toComposition.meets_symm.embedding e₁ e₀ (P.space.orientation.isPreserving_id)
  obtain ⟨g, hg₀, hg₁, hg⟩ := C.toComposition.exists_map (b := b) D₀ D₁ (fun _ => rfl) fun _ => rfl
  obtain ⟨u, ⟨κ⟩⟩ := H hg (P.bisected b).colouring (by
    rintro _ ⟨c, hc, rfl⟩
    exact C.isIso_hom (P.bisectedRefinement b) hc)
  have f₀ : C.left.Embedded A₀ b E D₀ := ⟨fun _ => rfl, fun _ => rfl, e₀.coupon_eq,
    fun x => e₀.piece_level x (by norm_num) (by norm_num)⟩
  have f₁ : C.right.Embedded A₁ b E D₁ := ⟨fun _ => rfl, fun _ => rfl, e₁.coupon_eq,
    fun x => e₁.piece_level x (by norm_num) (by norm_num)⟩
  obtain ⟨κ₀, hκ₀⟩ := f₀.exists_colouringIso hg₀ C.isoLeft (P₀.bisectedRefinement A₀).colouringIso
    (P.bisectedRefinement b).colouringIso κ
  obtain ⟨κ₁, hκ₁⟩ := f₁.exists_colouringIso hg₁ C.isoRight (P₁.bisectedRefinement A₁).colouringIso
    (P.bisectedRefinement b).colouringIso κ
  refine ⟨P₀.bisected A₀, P₁.bisected A₁, P.bisected b, P.erased E hr hg κ, A₀.isTied, A₁.isTied,
    hT, ⟨P₀.bisectedRefinement A₀⟩, ⟨P₁.bisectedRefinement A₁⟩, ⟨P.bisectedRefinement b⟩,
    ⟨P.erasedRefinement E hr hg κ⟩, ⟨C.gluing (R₀ := P₀.bisectedRefinement A₀)
      (R₁ := P₁.bisectedRefinement A₁) (R := P.bisectedRefinement b)
      (E := P.erasedRefinement E hr hg κ) {
        left := D₀
        right := D₁
        isGlued := C.isComposed.isGlued (P.space.orientation.isPreserving_id) C.toComposition.meets
          C.toComposition.meets_symm e₀ e₁
        left_inl := C.left_inl
        right_inr := C.right_inr
        left_inr := C.left_inr
        map_left := hg₀
        map_right := hg₁ } κ₀ κ₁ (π₀ := fun x => (C.left.arc x.1, x.2))
      (π₁ := fun x => (C.right.arc x.1, x.2)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) hκ₀ hκ₁ ?_ ?_ ?_ ?_ ?_⟩⟩
  · exact fun a => Prod.ext (C.toComposition.arc_inl a) rfl
  · exact fun a => Prod.ext (C.toComposition.arc_inr a) rfl
  · intro a i
    obtain ⟨_, _, H, -⟩ := C.exists_hom_eq a
    exact Prod.ext (H i).choose (Bool.not_not _).symm
  · intro a i
    obtain ⟨_, _, -, H, -⟩ := C.exists_hom_eq a
    exact Prod.ext (H i).choose rfl
  · rintro a h
    exact hE.subset h ⟨_, C.range_join.subset (mem_range_self a), rfl⟩

end FurtherTheorems.GraphHQFT.UprightBordism.Composition

end
