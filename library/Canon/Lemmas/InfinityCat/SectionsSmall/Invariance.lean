import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SmallModelHomotopy
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces

/-!
# Small fillers are invariant under equivalence and kept by small products

An equivalence reflects homotopy relative to boundaries, so small fillers of its target give small
fillers of its source; in a product homotopies are formed factor by factor.

## Main results

* `InfinityCat.HasSmallFillers.of_isEquivalence`: small fillers along an equivalence.
* `InfinityCat.HasSmallFillers.pi`, `InfinityCat.HasSmallFillers.prod`: small fillers of small
  products.
* `InfinityCat.HasSmallFillers.of_full_mono`: small fillers of a full simplicial subset.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- Small fillers of the target of an equivalence give small fillers of its source. -/
theorem HasSmallFillers.of_isEquivalence {F : X ⟶ Y} (hY : HasSmallFillers.{w} Y)
    (hF : IsEquivalence F) : HasSmallFillers.{w} X := by
  obtain ⟨hXq, hYq, G, ⟨η, hη₀, hη₁, hη⟩, -⟩ := hF
  intro n σ
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hA : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ A.obj (op ⦋0⦌) := fun v => by
    simp [A, boundary_obj_eq_univ]
  refine (hY n (σ ≫ F)).of_injective hA (fun f _ => f ≫ F)
    (fun f hf => by rw [← Category.assoc, hf]) fun f f' hf hf' h => ?_
  obtain ⟨H, H₀, H₁, HA⟩ := h.comp G
  have hedge : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      Nonempty (Edge.mk' (homotopyTrace ((f' ▷ Δ[1]) ≫ η) v)).InvStruct := fun v => by
    obtain ⟨I⟩ := (hη (f'.app _ v)).nonempty_invStruct
    exact ⟨I.ofEq (homotopyTrace_whiskerRight f' η v).symm⟩
  obtain ⟨L, hLA, hL₀, hL₁, -⟩ := exists_square_one A
    ((fst (A : SSet.{u}) Δ[1] ▷ Δ[1]) ≫ (σ ▷ Δ[1]) ≫ η) ((f ▷ Δ[1]) ≫ η) ((f' ▷ Δ[1]) ≫ η) H
    (by rw [← comp_whiskerRight_assoc, ι₀_fst, id_whiskerRight, Category.id_comp,
      ← comp_whiskerRight_assoc, hf])
    (by rw [← comp_whiskerRight_assoc, ι₁_fst, id_whiskerRight, Category.id_comp,
      ← comp_whiskerRight_assoc, hf'])
    (by
      rw [ι₁_comp_assoc, ι₁_comp_assoc, hη₁, HA, ← hf]
      simp only [A, Category.assoc])
    (by rw [H₀, ι₁_comp_assoc, hη₁, Category.assoc])
    (by rw [H₁, ι₁_comp_assoc, hη₁, Category.assoc])
    fun m b _ => hedge _
  refine ⟨ι₀ ≫ L, ?_, ?_, ?_⟩
  · rw [← ι₀_comp_assoc, hL₀, ι₀_comp_assoc, hη₀, Category.comp_id]
  · rw [← ι₀_comp_assoc, hL₁, ι₀_comp_assoc, hη₀, Category.comp_id]
  · rw [← ι₀_comp_assoc, hLA, ι₀_comp_assoc, ι₀_comp_assoc, hη₀, Category.comp_id, hf]

/-- Small products of simplicial sets with small fillers have small fillers. -/
theorem HasSmallFillers.pi {ι : Type*} [Small.{w} ι] {Z : ι → SSet.{u}} [HasProduct Z]
    (h : ∀ i, HasSmallFillers.{w} (Z i)) : HasSmallFillers.{w} (∏ᶜ Z) := by
  intro n σ
  choose R hR hRσ hRcov using fun i => h i n (σ ≫ Pi.π Z i)
  have := hR
  refine ⟨Set.range fun r : ∀ i, R i => Pi.lift fun i => (r i).1, small_range _, ?_,
    fun f hf => ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_π, hRσ i _ (r i).2]
  choose r hr H H₀ H₁ HA using fun i => hRcov i (f ≫ Pi.π Z i) (by rw [← Category.assoc, hf])
  refine ⟨_, ⟨fun i => ⟨r i, hr i⟩, rfl⟩, Pi.lift H, ?_, ?_, ?_⟩
  · exact Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_π, H₀]
  · exact Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_π, Pi.lift_π, H₁]
  · exact Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Pi.lift_π, HA]
      simp only [Category.assoc]

/-- The product of two simplicial sets with small fillers has small fillers. -/
theorem HasSmallFillers.prod (hX : HasSmallFillers.{w} X) (hY : HasSmallFillers.{w} Y) :
    HasSmallFillers.{w} (X ⊗ Y) := by
  intro n σ
  obtain ⟨R, hR, hRσ, hRcov⟩ := hX n (σ ≫ fst X Y)
  obtain ⟨S, hS, hSσ, hScov⟩ := hY n (σ ≫ snd X Y)
  refine ⟨Set.range fun r : R × S => lift r.1.1 r.2.1, small_range _, ?_, fun f hf => ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, lift_fst, hRσ _ r.1.2])
      (by rw [Category.assoc, lift_snd, hSσ _ r.2.2])
  obtain ⟨r, hr, H, H₀, H₁, HA⟩ := hRcov (f ≫ fst X Y) (by rw [← Category.assoc, hf])
  obtain ⟨s, hs, K, K₀, K₁, KA⟩ := hScov (f ≫ snd X Y) (by rw [← Category.assoc, hf])
  refine ⟨_, ⟨(⟨r, hr⟩, ⟨s, hs⟩), rfl⟩, lift H K, ?_, ?_, ?_⟩
  · rw [comp_lift, H₀, K₀, ← comp_lift, lift_fst_snd, Category.comp_id]
  · rw [comp_lift, H₁, K₁]
  · rw [comp_lift, HA, KA, ← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]

/-- Small fillers pass along isomorphisms. -/
theorem HasSmallFillers.of_iso (e : X ≅ Y) (hY : HasSmallFillers.{w} Y) :
    HasSmallFillers.{w} X := by
  intro n σ
  obtain ⟨R, hR, hRσ, hcov⟩ := hY n (σ ≫ e.hom)
  refine ⟨Set.range fun r : R => r.1 ≫ e.inv, small_range _, ?_, fun f hf => ?_⟩
  · rintro _ ⟨r, rfl⟩
    rw [← Category.assoc, hRσ _ r.2, Category.assoc, e.hom_inv_id, Category.comp_id]
  obtain ⟨r, hr, h⟩ := hcov (f ≫ e.hom) (by rw [← Category.assoc, hf])
  refine ⟨_, ⟨⟨r, hr⟩, rfl⟩, ?_⟩
  have h' := h.comp e.inv
  rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h'

/-- A simplicial set included as a full simplicial subset of one with small fillers has small
fillers. -/
theorem HasSmallFillers.of_full_mono (hX : HasSmallFillers.{w} X) (i : Y ⟶ X) [Mono i]
    (hfull : ∀ (d : SimplexCategoryᵒᵖ) (x : X.obj d),
      (∀ v : ⦋0⦌ ⟶ d.unop, ∃ y, i.app _ y = X.map v.op x) → ∃ y, i.app d y = x) :
    HasSmallFillers.{w} Y := by
  have h : InfinityCat.fullSubcomplex X {x | ∃ y, i.app _ y = x} = Subcomplex.range i := by
    refine le_antisymm (fun d x hx => hfull d x hx) ?_
    rintro d _ ⟨y, rfl⟩ v
    exact ⟨Y.map v.op y, NatTrans.naturality_apply i v.op y⟩
  have h' := hX.fullSubcomplex {x | ∃ y, i.app _ y = x}
  rw [h] at h'
  exact of_iso (asIso (Subcomplex.toRange i)) h'

end InfinityCat
