/-
Stabilisations in regions with basepoints keep diagrams nice.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Punctured

/-!
# Nice stabilisations

A polygon whose closure lies in an open subspace is a polygon with as many corners there.  So a
stabilisation at a point of a region with a basepoint keeps a diagram nice: the other regions
only move.

## Main results

* `FloerAnalysis.INV.isPolygonRegion_preimage_iff`: polygons in an open subspace.
-/

open Set Function Metric Topology Filter Manifold3 HeegaardFloer
open scoped ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.INV

open _root_.FloerAnalysis

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {g : Z → X} {A B R : Set X}

/-- A crossing chart of an open subspace is one of the space, with the same quarters. -/
theorem exists_crossingChart_push (hg : IsOpenEmbedding g) {p : Z}
    {c : OpenPartialHomeomorph (univ : Set Z) ℂ}
    (hc : IsCrossingChart univ (g ⁻¹' A) (g ⁻¹' B) p c) :
    ∃ c' : OpenPartialHomeomorph (univ : Set X) ℂ, IsCrossingChart univ A B (g p) c' ∧
      ∀ j, cornerSet c' j = g '' cornerSet c j := by
  have : Nonempty Z := ⟨p⟩
  refine ⟨(Homeomorph.Set.univ X).toOpenPartialHomeomorph.trans
    (hg.toOpenPartialHomeomorph.symm.trans
      ((Homeomorph.Set.univ Z).symm.toOpenPartialHomeomorph.trans c)),
    ⟨?_, ?_, fun z hz => hc.2.2 z hz⟩, fun j => ?_⟩
  · rw [← hc.1]
    ext z
    simp
  · rw [← hc.2.1]
    rfl
  · unfold cornerSet
    rw [image_image]
    rfl

/-- A crossing with a quarter in a set lies in its closure. -/
theorem mem_closure_of_cornerSet_subset {p : X} {c : OpenPartialHomeomorph (univ : Set X) ℂ}
    (hc : IsCrossingChart univ A B p c) {j : ZMod 4} (hd : cornerSet c j ⊆ R) : p ∈ closure R := by
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  have h0 : (0 : ℂ) ∈ c.target := hc.1 ▸ mem_ball_self one_pos
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1
    ((continuous_subtype_val.continuousAt.comp (c.continuousAt_symm h0)).preimage_mem_nhds
      (show N ∈ 𝓝 ((c.symm 0 : (univ : Set X)) : X) by rwa [hc.2.1]))
  obtain ⟨z, hz, hzr⟩ := exists_mem_sector_inter_ball j hr
  exact ⟨_, hrN hzr, hd ⟨z, hz, rfl⟩⟩

/-- A component off two sets that lies in an open subspace is one there. -/
theorem preimage_component (hg : IsOpenEmbedding g) {x : Z}
    (hR : R = connectedComponentIn (univ \ (A ∪ B)) (g x)) (hx : g x ∈ R) (hsub : R ⊆ range g) :
    g ⁻¹' R = connectedComponentIn (univ \ (g ⁻¹' A ∪ g ⁻¹' B)) x := by
  have hmem : x ∈ univ \ (g ⁻¹' A ∪ g ⁻¹' B) := by
    have := connectedComponentIn_subset _ _ (hR ▸ hx)
    exact ⟨mem_univ _, this.2⟩
  refine subset_antisymm ?_ ?_
  · refine IsPreconnected.subset_connectedComponentIn ?_ hx fun y hy => ⟨mem_univ _, ?_⟩
    · exact (hR ▸ isPreconnected_connectedComponentIn : IsPreconnected R).preimage_of_isOpenMap
        hg.injective hg.isOpenMap hsub
    · exact (connectedComponentIn_subset _ _ (hR ▸ hy : g y ∈ _)).2
  · rw [← image_subset_iff, hR]
    refine (isPreconnected_connectedComponentIn.image g
      hg.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem g (mem_connectedComponentIn hmem)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨mem_univ _, (connectedComponentIn_subset _ _ hy).2⟩

/-- **Polygons in an open subspace.**  A region whose closure lies in an open subspace is a
polygon with `n` corners exactly when it is one there. -/
theorem isPolygonRegion_preimage_iff (hg : IsOpenEmbedding g) {x : Z}
    (hR : R = connectedComponentIn (univ \ (A ∪ B)) (g x)) (hx : g x ∈ R)
    (hcl : closure R ⊆ range g) (hchart : ∀ p ∈ A ∩ B, ∃ c, IsCrossingChart univ A B p c) {n : ℕ} :
    IsPolygonRegion univ A B n R ↔ IsPolygonRegion univ (g ⁻¹' A) (g ⁻¹' B) n (g ⁻¹' R) := by
  classical
  have hsub : R ⊆ range g := subset_closure.trans hcl
  have hchartZ : ∀ q ∈ g ⁻¹' A ∩ g ⁻¹' B,
      ∃ c, IsCrossingChart univ (g ⁻¹' A) (g ⁻¹' B) q c := fun q hq => by
    obtain ⟨c, hc⟩ := hchart (g q) hq
    exact Surgery.exists_crossingChart_restrict hg hc
  choose cZ hcZ using fun q : (g ⁻¹' A ∩ g ⁻¹' B : Set Z) => hchartZ q q.2
  choose cP hcP hcorner using fun q => exists_crossingChart_push hg (hcZ q)
  choose c₀ hc₀ using fun p : (A ∩ B : Set X) => hchart p p.2
  let ι : (g ⁻¹' A ∩ g ⁻¹' B : Set Z) → (A ∩ B : Set X) := fun q => ⟨g q, q.2⟩
  have hι : Injective ι := fun a b h => Subtype.ext (hg.injective (congrArg Subtype.val h))
  let cX : (A ∩ B : Set X) → OpenPartialHomeomorph (univ : Set X) ℂ :=
    fun p => if h : ∃ q, ι q = p then cP h.choose else c₀ p
  have hcX : ∀ p : (A ∩ B : Set X), IsCrossingChart univ A B p (cX p) := fun p => by
    by_cases h : ∃ q, ι q = p
    · have := hcP h.choose
      simp only [cX, dif_pos h]
      rwa [show (g h.choose : X) = p from congrArg Subtype.val h.choose_spec] at this
    · simp only [cX, dif_neg h]
      exact hc₀ p
  have hcXι : ∀ q, cX (ι q) = cP q := fun q => by
    have h : ∃ q', ι q' = ι q := ⟨q, rfl⟩
    simp only [cX, dif_pos h, hι h.choose_spec]
  have hcount : {d : (A ∩ B : Set X) × ZMod 4 | cornerSet (cX d.1) d.2 ⊆ R} =
      Prod.map ι id '' {d : (g ⁻¹' A ∩ g ⁻¹' B : Set Z) × ZMod 4 |
        cornerSet (cZ d.1) d.2 ⊆ g ⁻¹' R} := by
    ext ⟨p, j⟩
    constructor
    · intro hd
      obtain ⟨q, hq⟩ := hcl (mem_closure_of_cornerSet_subset (hcX p) hd)
      have hq' : q ∈ g ⁻¹' A ∩ g ⁻¹' B := by
        refine ⟨?_, ?_⟩ <;> simp only [mem_preimage, hq]
        exacts [p.2.1, p.2.2]
      have hp' : ι ⟨q, hq'⟩ = p := Subtype.ext hq
      refine ⟨(⟨q, hq'⟩, j), ?_, Prod.ext hp' rfl⟩
      subst hp'
      simp only [mem_ofPred_eq, hcXι, hcorner] at hd
      exact image_subset_iff.1 hd
    · rintro ⟨⟨q, j'⟩, hd, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      show cornerSet (cX (ι q)) j' ⊆ R
      rw [hcXι, hcorner]
      exact image_subset_iff.2 hd
  have hhom : Nonempty (R ≃ₜ ball (0 : ℂ) 1) ↔ Nonempty ((g ⁻¹' R) ≃ₜ ball (0 : ℂ) 1) := by
    let e : (g ⁻¹' R) ≃ₜ R := (hg.isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr (image_preimage_eq_of_subset hsub))
    exact ⟨fun ⟨f⟩ => ⟨e.trans f⟩, fun ⟨f⟩ => ⟨e.symm.trans f⟩⟩
  have hcomp := preimage_component hg hR hx hsub
  have hxoff : g x ∈ univ \ (A ∪ B) := connectedComponentIn_subset _ _ (hR ▸ hx)
  rw [isPolygonRegion_iff_forall, isPolygonRegion_iff_forall, hhom]
  constructor
  · rintro ⟨-, hh, -, hn⟩
    refine ⟨⟨x, hxoff, hcomp⟩, hh, hchartZ, fun c hc => ?_⟩
    rw [encard_corner_eq ⟨x, hcomp⟩ hc hcZ, ← (hι.prodMap injective_id).encard_image, ← hcount]
    exact hn cX hcX
  · rintro ⟨-, hh, -, hn⟩
    refine ⟨⟨g x, hxoff, hR⟩, hh, hchart, fun c hc => ?_⟩
    rw [encard_corner_eq ⟨g x, hR⟩ hc hcX, hcount, (hι.prodMap injective_id).encard_image]
    exact hn cZ hcZ

end FurtherProofs.RationalSurgery.FloerAnalysis.INV

end
