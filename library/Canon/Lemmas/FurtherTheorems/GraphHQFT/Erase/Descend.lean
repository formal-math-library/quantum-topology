/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Strands
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Descend

/-!
# Erased coupons that carry isomorphisms

If a coupon with one input and one output carries an isomorphism, then the colouring of a graph with
cut arcs is that of the graph without the coupon.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.exists_colouring`: the colouring of the graph without
  the coupon.
-/

open Set CategoryTheory MonoidalCategory TensorCat FurtherTheory.GraphHQFT RibbonGraphB
open scoped unitInterval

universe w w' v' v u

noncomputable section

/-- An isomorphism over `c` is one over `b`, moved by `a`. -/
theorem TensorCat.GroupAction.exists_compIso_refl_eq {G : Type w'} [Group G] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] (T : GroupAction G C) {a b c : G} (h : a * b = c)
    {Y Z : C} (f : (T.F a).obj Y ≅ (T.F c).obj Z) :
    ∃ κ : Y ≅ (T.F b).obj Z, T.compIso h (Iso.refl _) κ = f := by
  refine ⟨(T.F a).preimageIso (f ≪≫ ((T.mulIso h).app Z).symm), ?_⟩
  ext
  simp [compIso, transIso]

namespace FurtherTheorems.GraphHQFT

/-- A morphism of tensor products with one factor. -/
theorem exists_tensorIso_eq_of_one {C : Type u} [Category.{v} C] [MonoidalCategory C] {n : ℕ}
    (hn : n = 1) {Y Y' : Fin n → C}
    (f : FurtherTheory.GraphHQFT.tensorObj Y ⟶ FurtherTheory.GraphHQFT.tensorObj Y')
    (hf : IsIso f) :
    ∃ θ : ∀ i, Y i ≅ Y' i, (tensorIso (𝟭 C) (Y := Y') rfl θ).hom = f := by
  subst hn
  let f' : Y 0 ⊗ 𝟙_ C ⟶ Y' 0 ⊗ 𝟙_ C := f
  have : IsIso f' := hf
  let θ : Y 0 ≅ Y' 0 := (ρ_ (Y 0)).symm ≪≫ asIso f' ≪≫ ρ_ (Y' 0)
  refine ⟨fun | 0 => θ, (congrArg Iso.hom (tensorIso_succ _)).trans ?_⟩
  have h : θ.hom ▷ 𝟙_ C = f' := by
    rw [← cancel_mono (ρ_ (Y' 0)).hom, rightUnitor_naturality]
    simp [θ]
  exact (tensorHom_id _ _).trans h

/-- A family with given members at two places. -/
theorem exists_forall_eq {A : Type*} {P : A → Type*} {a b : A} (hab : a ≠ b)
    (h : ∀ c ≠ a, Nonempty (P c)) (p : P a) (q : P b) : ∃ f : ∀ c, P c, f a = p ∧ f b = q := by
  classical
  have h' : ∀ c, Nonempty (P c) := fun c => if hc : c = a then ⟨hc ▸ p⟩ else h c hc
  exact ⟨Function.update (Function.update (fun c => (h' c).some) a p) b q, by simp [hab], by simp⟩

namespace UprightGraph.Refinement

variable {V W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W}
  (E : Γ'.Refinement Γ j) {X : Type v'} [TopologicalSpace X] {x : X}
  {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)} (hg : Agree j g' g)
  {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}
  {ρ' : ∀ r, Path.Homotopic.Quotient x (g' (Γ'.front r 1))}
  {ρ : ∀ r, Path.Homotopic.Quotient x (g (Γ.front r 1))} {U' : Γ'.Arc → C} {U : Γ.Arc → C}
  {τ' : ∀ c, Path.Homotopic.Quotient x (g' (Γ'.couponFront c (unitHalf, unitHalf)))}

/-- The isomorphisms of the colours may be changed at one arc of a new coupon, so that they give a
given isomorphism there. -/
theorem exists_slotIso_eq {c : Γ'.Coupon} (hc : c ∉ range E.coupon) (i : Fin (Γ'.size c))
    (hi : Γ'.leg false ⟨c, i⟩ ≠ Γ'.leg true ⟨c, i⟩) (e : Bool)
    (κ : ∀ r ≠ Γ'.leg e ⟨c, i⟩, Nonempty (U' r ≅
      (S.action.F (E.arcElem hg φ rfl (ρ' r) (ρ (E.arc r)))).obj (U (E.arc r))))
    (θ : (S.action.F (elem φ (a := ⟨c, i⟩) (τ' c) (ρ' (Γ'.leg false ⟨c, i⟩)))).obj
        (U' (Γ'.leg false ⟨c, i⟩)) ≅
      (S.action.F (elem φ (a := ⟨c, i⟩) (τ' c) (ρ' (Γ'.leg true ⟨c, i⟩)))).obj
        (U' (Γ'.leg true ⟨c, i⟩))) :
    ∃ κ : ∀ r, U' r ≅ (S.action.F (E.arcElem hg φ rfl (ρ' r) (ρ (E.arc r)))).obj (U (E.arc r)),
      E.slotIso hg (τ' := τ') κ hc i rfl (E.arc_inserted c hc i i) = θ := by
  have key : ∀ (r' : Γ'.Arc) {r : Γ.Arc} (hr : E.arc r' = r), ∃ T :
      (U' r' ≅ (S.action.F (E.arcElem hg φ rfl (ρ' r') (ρ (E.arc r')))).obj (U (E.arc r'))) ≃
        (U' r' ≅ (S.action.F (E.arcElem hg φ hr (ρ' r') (ρ r))).obj (U r)),
      ∀ κ, E.arcIso hg κ hr = T (κ r') := by
    rintro r' _ rfl
    exact ⟨.refl _, fun κ => rfl⟩
  have h₁ := E.arc_inserted c hc i i
  obtain ⟨T₀, hT₀⟩ := key (Γ'.leg false ⟨c, i⟩) rfl
  obtain ⟨T₁, hT₁⟩ := key _ h₁
  cases e
  · obtain ⟨κ₁⟩ := κ _ hi.symm
    obtain ⟨f, hf⟩ := S.action.exists_compIso_refl_eq rfl (θ ≪≫ S.action.compIso
      (E.elem_mul_arcElem_inserted hg φ hc i i h₁ rfl _ _ _ _) (Iso.refl _) (T₁ κ₁))
    obtain ⟨κ, hκ, hκ'⟩ := exists_forall_eq hi κ (T₀.symm f) κ₁
    refine ⟨κ, ?_⟩
    rw [slotIso, hT₀, hT₁, hκ, hκ', T₀.apply_symm_apply, hf]
    simp
  · obtain ⟨κ₀⟩ := κ _ hi
    obtain ⟨f, hf⟩ := S.action.exists_compIso_refl_eq
      (E.elem_mul_arcElem_inserted hg φ hc i i h₁ rfl (τ' c) (ρ' _) (ρ' _) (ρ _))
      (θ.symm ≪≫ S.action.compIso rfl (Iso.refl _) (T₀ κ₀))
    obtain ⟨κ, hκ, hκ'⟩ := exists_forall_eq hi.symm κ (T₁.symm f) κ₀
    refine ⟨κ, ?_⟩
    rw [slotIso, hT₀, hT₁, hκ, hκ', T₁.apply_symm_apply, hf]
    simp

end UprightGraph.Refinement

namespace CutGraph.IsErasable

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} {e : Bool}
  (h : Γ.IsErasable D e) {X : Type v'} [TopologicalSpace X] {x : X}
  {g : C(↥Γ.toUpright.supportᶜ, X)} {g₁ : C(↥h.erase.toUpright.supportᶜ, X)}
  (hg : UprightGraph.Refinement.Agree id g g₁)
  {k : Type w} [Field k] {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} (u : Γ.toUpright.Colouring φ g S)

/-- **If the erased coupon carries an isomorphism, then the colouring is that of the graph without
the coupon.** -/
theorem exists_colouring (hu : IsIso (u.hom D)) :
    ∃ u₁ : h.erase.toUpright.Colouring φ g₁ S, Nonempty (h.refinement.ColouringIso hg u u₁) := by
  have hD := h.notMem_range_coupon
  have key : ∀ r {r₁} (hr : h.refinement.arc r = r₁)
      (_ : u.colour r ≅ (S.action.F (h.refinement.arcElem hg φ hr (u.track r)
        (h.track hg u.track r₁))).obj (u.colour (h.oldStrand r₁))),
      Nonempty (u.colour r ≅ (S.action.F (h.refinement.arcElem hg φ rfl (u.track r)
        (h.track hg u.track (h.refinement.arc r)))).obj
          (u.colour (h.oldStrand (h.refinement.arc r)))) := by
    rintro r _ rfl f
    exact ⟨f⟩
  have hne : ∀ r ≠ Γ.legStrand e (Γ.first D), Nonempty (u.colour r ≅
      (S.action.F (h.refinement.arcElem hg φ rfl (u.track r)
        (h.track hg u.track (h.refinement.arc r)))).obj
          (u.colour (h.oldStrand (h.refinement.arc r)))) := fun r hr => by
    obtain ⟨r, rfl⟩ := h.range_oldStrand.superset hr
    exact key _ (h.arc_oldStrand r) ((S.action.unitIso.app _).symm ≪≫
      (S.action.congrIso (h.arcElem_track hg u.track φ r).symm).app _)
  have hi : Γ.legStrand false (Γ.first D) ≠ Γ.legStrand true (Γ.first D) := by
    have := h.legStrand_first_ne
    cases e
    exacts [this.symm, this]
  obtain ⟨θ, hθ⟩ := exists_tensorIso_eq_of_one h.size_eq (u.hom D) hu
  obtain ⟨κ, hκ⟩ := h.refinement.exists_slotIso_eq hg (ρ' := u.track) (ρ := h.track hg u.track)
    (U' := u.colour) (U := fun r => u.colour (h.oldStrand r)) (τ' := u.couponTrack) hD
    ⟨0, Γ.size_pos D⟩ hi e hne (θ _)
  have e : θ = fun i => h.refinement.slotIso hg (τ' := u.couponTrack)
      (ρ := h.track hg u.track) (U := fun r => u.colour (h.oldStrand r)) κ hD i rfl
        (h.refinement.arc_inserted D hD i i) := by
    refine funext fun i => ?_
    obtain rfl : i = ⟨0, Γ.size_pos D⟩ := Fin.ext (by have := h.size_eq; omega)
    exact hκ.symm
  refine ⟨h.refinement.descend hg (fun r => ⟨_, h.arc_oldStrand r⟩) u (h.track hg u.track)
    (h.couponTrack hg u.couponTrack) (U := fun r => u.colour (h.oldStrand r)) κ,
      ⟨h.refinement.descendIso hg (fun r => ⟨_, h.arc_oldStrand r⟩) u (h.track hg u.track)
        (h.couponTrack hg u.couponTrack) (U := fun r => u.colour (h.oldStrand r)) κ ?_⟩⟩
  intro c hc
  obtain rfl := eq_of_notMem hc
  rw [← hθ, e]
  rfl

end CutGraph.IsErasable

end FurtherTheorems.GraphHQFT

end
