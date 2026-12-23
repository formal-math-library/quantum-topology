/-
Flat pieces with moved vertices.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FoamCategories.Lasagna.FoamMapMoved
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamMapPoints
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRenamed

/-!
# Flat pieces with moved vertices

A bijection of space that fixes the two planes, the collars and the triangles that reach out of a
disc moves a foam of a flat step to one with the same map, whose piece in the disc is the moved
piece.  So a flat piece may have its inner vertices moved, as long as it stays in space.

* `FloerLinks.MorseFlat.IsCollarFixed`: the collars do not move.
* `FloerLinks.MorseFlat.movedBetween`: the moved foam.
* `FloerLinks.MorseFlat.foamMap_movedBetween`: it has the same map.
* `FloerLinks.MorseFlat.isRealizedBy_movedBetween`: it is realised by the moved piece.
-/

open GlFoam GlFoam.Triangulation FoamCat Set

noncomputable section

namespace FloerLinks.MorseFlat

variable {Γ Γ' : PlaneWeb} {N : ℕ}

/-- The map fixes all outside the open slab and the vertices of some collars of the foam. -/
structure IsCollarFixed (W : FoamBetween Γ Γ') (φ : Space ≃ Space) : Prop where
  /-- Nothing moves outside the open slab. -/
  fix_planes : ∀ v : Space, v.2 ≤ 0 ∨ 1 ≤ v.2 → φ v = v
  /-- A lower collar does not move. -/
  fix_lower : ∃ ε ∈ Ioo (0 : ℝ) 1, W.toFoam.HasLowerCollar Γ ε ∧
    ∀ e j k, φ (collarFan (Γ.head e) (Γ.tail e) 0 ε j k) = collarFan (Γ.head e) (Γ.tail e) 0 ε j k
  /-- An upper collar does not move. -/
  fix_upper : ∃ ε ∈ Ioo (0 : ℝ) 1, W.toFoam.HasUpperCollar Γ' ε ∧
    ∀ e j k, φ (collarFan (Γ'.tail e) (Γ'.head e) 1 (1 - ε) j k) =
      collarFan (Γ'.tail e) (Γ'.head e) 1 (1 - ε) j k

namespace IsCollarFixed

variable {W : FoamBetween Γ Γ'} {φ : Space ≃ Space} (h : IsCollarFixed W φ)
include h

/-- Heights in the slab stay in it, and only the planes go to the planes. -/
theorem eq_of_planes {v : Space} (hv : (φ v).2 ≤ 0 ∨ 1 ≤ (φ v).2) : φ v = v :=
  φ.injective (h.fix_planes _ hv)

theorem mem_slab {v : Space} (hv : v.2 ∈ Icc (0 : ℝ) 1) : (φ v).2 ∈ Icc (0 : ℝ) 1 := by
  by_contra hn
  rw [mem_Icc, not_and_or, not_le, not_le] at hn
  rw [h.eq_of_planes (hn.imp le_of_lt le_of_lt)] at hn
  exact hn.elim (fun a => a.not_ge hv.1) fun a => a.not_ge hv.2

end IsCollarFixed

variable (W : FoamBetween Γ Γ') (φ : Space ≃ Space)

/-- The foam with its vertices moved. -/
def movedBetween (h : IsCollarFixed W φ) (he : W.toFoam.IsEmbedded φ) : FoamBetween Γ Γ' where
  toFoam := W.toFoam.mapPoints φ.injective
  decoration f := W.decoration (compFacet φ.injective f)
  embedded := by
    obtain ⟨-, h₂, h₃, h₄⟩ := he
    refine ⟨Function.injective_id.injOn, h₂, fun t t' => ?_, fun s hs => h₄ s
      ((isThick_comp φ.injective W.prev s).1 hs)⟩
    simp only [Function.id_comp, image_id]
    show convexHull ℝ (range (φ ∘ W.vertex t)) ∩ convexHull ℝ (range (φ ∘ W.vertex t')) ⊆
      convexHull ℝ (range (φ ∘ W.vertex t) ∩ range (φ ∘ W.vertex t'))
    rw [range_comp φ (W.vertex t), range_comp φ (W.vertex t'), ← image_inter φ.injective]
    rw [← range_comp, ← range_comp]
    exact h₃ t t'
  mem_slab v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact h.mem_slab (W.mem_slab _ (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩))
  lower_collar := by
    obtain ⟨ε, hε, ⟨fan, hfan, hrange⟩, hfix⟩ := h.fix_lower
    refine ⟨ε, hε, fan, fun e j => ⟨(hfan e j).1, ?_⟩, fun t k hk => hrange t k ?_⟩
    · obtain ⟨r, hr⟩ := (hfan e j).2
      exact ⟨r, fun k => show φ _ = _ by rw [hr k, hfix]⟩
    · change (φ (W.vertex t k)).2 = 0 at hk
      rwa [h.eq_of_planes (Or.inl hk.le)] at hk
  upper_collar := by
    obtain ⟨ε, hε, ⟨fan, hfan, hrange⟩, hfix⟩ := h.fix_upper
    refine ⟨ε, hε, fan, fun e j => ⟨(hfan e j).1, ?_⟩, fun t k hk => hrange t k ?_⟩
    · obtain ⟨r, hr⟩ := (hfan e j).2
      exact ⟨r, fun k => show φ _ = _ by rw [hr k, hfix]⟩
    · change (φ (W.vertex t k)).2 = 1 at hk
      rwa [h.eq_of_planes (Or.inr hk.ge)] at hk
  boundary_mem_planes s hs := by
    have hs' : IsBoundary W.vertex s := by
      exact (congrArg Finset.card (sidesAlong_comp φ.injective s)).symm.trans hs
    show (φ (tail W.vertex s)).2 = 0 ∧ (φ (head W.vertex s)).2 = 0 ∨
      (φ (tail W.vertex s)).2 = 1 ∧ (φ (head W.vertex s)).2 = 1
    rcases W.boundary_mem_planes s hs' with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨by rw [h.fix_planes _ (.inl a.le), a], by rw [h.fix_planes _ (.inl b.le), b]⟩
    · exact .inr ⟨by rw [h.fix_planes _ (.inr a.ge), a], by rw [h.fix_planes _ (.inr b.ge), b]⟩

/-- **The moved foam has the same map.** -/
theorem foamMap_movedBetween (h : IsCollarFixed W φ) (he : W.toFoam.IsEmbedded φ) :
    StateSpace.foamMap N ℤ (movedBetween W φ h he) = StateSpace.foamMap N ℤ W := by
  refine (foamMap_eq_of_relabelling φ h.fix_planes (W.toFoam.mapPointsRelabelling φ.injective)
    (W' := movedBetween W φ h he) (fun _ _ => rfl) fun c => ?_).symm
  refine Foam.Relabelling.numerator_colouringEquiv _ (fun f => ?_) c
  induction f using Quot.inductionOn with
  | h t => exact (MvPolynomial.rename_id_apply (W.decoration (W.toFoam.facet t)).1).symm

/-- The piece with moved vertices. -/
def movedTerm (T : LocalTerm N) (φ : Space ≃ Space) : LocalTerm N :=
  (T.coeff, (fun p => (φ ∘ p.1, p.2)) '' T.pieces, T.dots)

theorem mem_support_movedTerm {T : LocalTerm N} {x : Space} :
    x ∈ (movedTerm T φ).support ↔ ∃ p ∈ T.pieces, x ∈ convexHull ℝ (range (φ ∘ p.1)) := by
  simp only [LocalTerm.support, mem_iUnion₂]
  exact ⟨fun ⟨_, ⟨q, hq, e⟩, hx⟩ => by subst e; exact ⟨q, hq, hx⟩,
    fun ⟨q, hq, hx⟩ => ⟨_, ⟨⟨q, hq, rfl⟩, hx⟩⟩⟩

variable {W φ} {U : Set (ℝ × ℝ)} {T : LocalTerm N}

/-- **The moved foam is the moved piece and walls.** -/
theorem isRealizedBy_movedBetween (h : IsCollarFixed W φ) (he : W.toFoam.IsEmbedded φ)
    (hT : T.IsRealizedBy U W) (hdots : T.dots = []) (hU : Convex ℝ U)
    (hmem : ∀ t k, (φ (W.vertex t k)).1 ∈ U ↔ (W.vertex t k).1 ∈ U)
    (hout : ∀ t, (∃ i, (W.vertex t i).1 ∉ U) → ∀ k, φ (W.vertex t k) = W.vertex t k) :
    (movedTerm T φ).IsRealizedBy U (movedBetween W φ h he) := by
  obtain ⟨hpieces, hwalls, hcover, -, site, hsite, hdec⟩ := hT
  refine ⟨?_, fun t ht => ?_, fun x hx => ?_,
    fun d hd => absurd ((show (movedTerm T φ).dots = [] from hdots) ▸ hd) (List.not_mem_nil), ?_⟩
  · refine Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩
      rw [hpieces] at hq
      obtain ⟨t, r, hall, h₁, h₂⟩ := hq
      exact ⟨t, r, fun i => (hmem t i).2 (hall i),
        show φ ∘ q.1 = _ by rw [h₁]; rfl, h₂.trans rfl⟩
    · rintro ⟨t, r, hall, h₁, h₂⟩
      refine ⟨(fun i => W.vertex t (i + r), W.thickness (W.toFoam.facet t)), ?_,
        Prod.ext h₁.symm h₂.symm⟩
      rw [hpieces]
      exact ⟨t, r, fun i => (hmem t i).1 (hall i), rfl, rfl⟩
  · obtain ⟨i, hi⟩ := ht
    change (φ (W.vertex t i)).1 ∉ U at hi
    replace hi : (W.vertex t i).1 ∉ U := fun a => hi ((hmem t i).2 a)
    have e : (movedBetween W φ h he).vertex t = W.vertex t := funext (hout t ⟨i, hi⟩)
    rw [e]
    exact hwalls t ⟨i, hi⟩
  · obtain ⟨t, ht⟩ := mem_iUnion.1 (hcover hx)
    refine mem_iUnion.2 ⟨t, ?_⟩
    have hoff : ∃ i, (W.vertex t i).1 ∉ U := by
      by_contra hn
      push Not at hn
      refine hx.1.2 ((convexHull_min (t := Prod.fst ⁻¹' U) ?_ ?_ ht : x ∈ Prod.fst ⁻¹' U))
      · rintro _ ⟨i, rfl⟩; exact hn i
      · exact hU.linear_preimage (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
    have e : (movedBetween W φ h he).vertex t = W.vertex t := funext (hout t hoff)
    rw [e]
    exact ht
  · show HasDots (movedBetween W φ h he) T.dots
    have hlen : T.dots.length = 0 := by rw [hdots]; rfl
    refine ⟨fun k => absurd k.2 (by omega), fun k => absurd k.2 (by omega), fun f => ?_⟩
    have hone : (W.decoration (compFacet φ.injective f) :
        MvPolynomial (Fin (W.thickness (compFacet φ.injective f))) ℤ) = 1 :=
      (hdec _).trans (Finset.prod_eq_one fun k _ => absurd k.2 (by omega))
    exact hone.trans (Finset.prod_eq_one fun k _ => absurd k.2 (by omega)).symm

variable {D D' : DrawnDiagram} {d : ℤ}

/-- **A flat piece with moved vertices.** -/
theorem isFlatMap_moved {F : GradedChainMap N D D' d} (hF : IsFlatMap U T F)
    (hmove : ∀ r r' (W : FoamBetween (D.resolution r) (D'.resolution r')),
      F.component r r' = StateSpace.foamMap N ℤ W → T.IsRealizedBy U W →
      IsCollarFixed W φ ∧ W.toFoam.IsEmbedded φ ∧
      (∀ t k, (φ (W.vertex t k)).1 ∈ U ↔ (W.vertex t k).1 ∈ U) ∧
      ∀ t, (∃ i, (W.vertex t i).1 ∉ U) → ∀ k, φ (W.vertex t k) = W.vertex t k) :
    IsFlatMap U (movedTerm T φ) F := by
  obtain ⟨m, hA, hc, hc', hcoeff, hdots, hone, hcomp⟩ := hF
  refine ⟨m, hA, hc, hc', hcoeff, hdots, ?_, fun r r' => ⟨(hcomp r r').1, fun hrs => ?_⟩⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hone q hq
  · obtain ⟨W, hW, hfW⟩ := (hcomp r r').2 hrs
    obtain ⟨h, he, hmem, hout⟩ := hmove r r' W hfW hW
    exact ⟨movedBetween W φ h he, isRealizedBy_movedBetween h he hW hdots hA.1.convex hmem hout,
      by rw [foamMap_movedBetween, hfW]⟩

end FloerLinks.MorseFlat

end
