/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ConjugateDress
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeSum

/-!
# The matrices of conjugated coloured cobordisms

When a closed part of a coloured cobordism is conjugated by an element of the group, the entries of
its matrix do not change.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_entry_conjugateOn`: the entries for a choice.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Same.exists_conjugateOn`: isomorphic coloured
  cobordisms have isomorphic conjugates.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum TopologicalSpace
open FurtherTheorems.GraphHQFT (Region)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre}

section

variable {φ : FundamentalGroup.Concat X x ≃* G} {M N : ColouredSurface S φ}
  {P Q : ColouredCobordism M N} (κ : G) {D : Clopens P.space.W}
  (hD : Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W))

/-- A coloured cobordism over the conjugated graph whose ends keep their colours. -/
theorem eq_conjugateOn {s t} (h : P.CarriesEnds ⟨P.toColouredXGraph.conjugateOn κ D, s, t⟩ id
    fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) :
    ⟨P.toColouredXGraph.conjugateOn κ D, s, t⟩ = P.conjugateOn κ hD := by
  obtain rfl := P.source.eq_conjugateOn κ hD h.1
  obtain rfl := P.target.eq_conjugateOn κ hD h.2
  rfl

/-- Isomorphic coloured cobordisms have isomorphic conjugates. -/
theorem Same.exists_conjugateOn (h : P.Same Q) : ∃ (D' : Clopens Q.space.W)
    (hD' : Disjoint (D' : Set Q.space.W) ((𝓡∂ (2 + 1)).boundary Q.space.W)),
      (P.conjugateOn κ hD).Same (Q.conjugateOn κ hD') := by
  obtain ⟨f, hf⟩ := h
  let D' : Clopens Q.space.W := ⟨f.toDiffeomorph.symm ⁻¹' D,
    D.isClopen.preimage f.toDiffeomorph.symm.continuous⟩
  have hw : ∀ w, f.toDiffeomorph w ∈ D' ↔ w ∈ D := fun w => by
    show f.toDiffeomorph.symm (f.toDiffeomorph w) ∈ D ↔ _
    rw [Diffeomorph.symm_apply_apply]
  have hD' : Disjoint (D' : Set Q.space.W) ((𝓡∂ (2 + 1)).boundary Q.space.W) := by
    refine disjoint_left.2 fun w hw hb => disjoint_left.1 hD hw ?_
    rw [← f.toDiffeomorph.symm.image_boundary (by simp)]
    exact mem_image_of_mem _ hb
  exact ⟨D', hD', f.conjugateOn κ hw, ColouredSurface.EndIso.carries_conjugate hf.1 κ hw hD hD',
    ColouredSurface.EndIso.carries_conjugate hf.2 κ hw hD hD'⟩

end

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre] {T : PointedEilenbergMacLaneOne G X x}
  {M N : ColouredSurface S T.fundamentalGroupEquiv} {P : ColouredCobordism M N} {a : Frame M}
  {b : Frame N} (κ : G) {D : Clopens P.space.W}
  (hD : Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W))
  {hS : IsGCentreConstruction γ S} {R : Reps k γ} [Nonempty R.Label] (hR : IsStandard hS R)
  (hP : P.graph.IsTied)

include hR hP

/-- **The entries of the matrix do not change** when a closed part is conjugated. -/
theorem exists_entry_conjugateOn (ha : P.source.Fits a) (hb : P.target.Fits b) :
    ∃ (d : P.Choice a b) (d' : (P.conjugateOn κ hD).Choice a b), d'.entry hS R = d.entry hS R := by
  classical
  obtain ⟨d⟩ := P.nonempty_choice a b
  let φ := T.fundamentalGroupEquiv
  obtain ⟨c, hc⟩ : ∃ c : Path x x, φ (.mk c) = (conjugationMap φ κ).1 := by
    obtain ⟨c, hc⟩ := Quotient.exists_rep (φ.symm (conjugationMap φ κ).1).unop.toPath
    exact ⟨c, (congrArg φ (congrArg (fun e => MulOpposite.op (FundamentalGroup.fromPath e))
      hc)).trans (φ.apply_symm_apply _)⟩
  let l : ↥P.graph.supportᶜ → Path x x := fun q =>
    if q ∈ P.offGraph D ∧ ∃ e, q = P.graph.copy e then c else .refl x
  have hl : ∀ e, P.graph.copy e ∈ P.offGraph D → φ (.mk (l (P.graph.copy e))) = φ (.mk c) :=
    fun e he => congrArg (fun l => φ (.mk l)) (if_pos ⟨he, e, rfl⟩)
  let d' := d.conjugateOn κ hD hl
  have hu : ∀ e, φ (.mk (l (P.graph.copy e))) = (d.unturn κ D e)⁻¹ := fun e => by
    obtain ⟨τ, -⟩ := Path.Homotopic.Quotient.mk_surjective (d.track e)
    have he := mem_clopens_iff τ (P.offGraph D) 1
    rw [τ.target] at he
    rw [Choice.unturn, inv_inv]
    by_cases h : P.graph.copy e ∈ P.offGraph D
    · rw [hl e h, hc, show GGraph.side D (d.point e) = true from decide_eq_true (he.1 h)]
      rfl
    · rw [show l (P.graph.copy e) = .refl x from if_neg fun h' => h h'.1,
        show GGraph.side D (d.point e) = false from decide_eq_false (mt he.2 h)]
      exact map_one φ
  refine ⟨d, d', ?_⟩
  ext j i
  refine congrArg (HMul.hMul _) ?_
  have h₁ := Choice.sum_gauge (P := P.conjugateOn κ hD) hR hP ha hb (D := d'.gdress)
    (d'.exists_component_mid hS) d' hu (fun q hq => if_neg fun h => h.2.elim hq) j i
  rw [d'.toDress_gdress hS] at h₁
  refine h₁.symm.trans ((d.sum_conjugateOn κ hD hl (d.isRegular_region hP ha hb)
    hR.isGFusion hR.categoryDim_ne_zero hc (fun q hq => if_neg fun h => hq h.1) ?_).trans ?_)
  · have hw : d.region.IsWeight R fun χ s => ((d'.gdress.gauge (d.unturn κ D)).toDress hS).weight
        d.rises (Sum.elim (fun _ => false) fun _ => true) (Sum.elim (fun m => i.2 m) fun n => j.2 n)
          R d.sheet χ s := fun _ _ _ _ hχ hs =>
      Dress.weight_congr _ _ _ _ R (fun c => hχ (.inl c)) fun c => hs (.inl c)
    have hw := Region.IsWeight.frozen_mul (P := d.region) (Sum.inr ∘ Sum.inr) j.1
      (Region.IsWeight.frozen_mul (Sum.inr ∘ Sum.inl) i.1 hw)
    simp only [← mul_assoc] at hw
    exact hw
  · refine congrArg (d.region.sum φ R) (funext₂ fun χ s => congrArg (HMul.hMul _) ?_)
    rw [← d.toDress_gdress hS]
    have := M.finite_marks.to_subtype
    have := N.finite_marks.to_subtype
    exact ((d.conjugateIso κ hD hl hS).weight_eq P.bijective_endOf hR.isGFusion R _ _ (fun _ => rfl)
      (fun _ _ => rfl) fun _ => rfl).symm

end FurtherTheory.GraphHQFT.ColouredCobordism

end
