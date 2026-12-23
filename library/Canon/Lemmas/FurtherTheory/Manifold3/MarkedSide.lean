/-
A side with a disc on it is no part of a fibred submanifold.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.DiscSide
import Canon.Lemmas.FurtherTheory.Manifold3.EssentialAnnuli
import Canon.Lemmas.FurtherTheory.Manifold3.FibredPieces
import Canon.Lemmas.FurtherTheory.Manifold3.MarkedPair
import Canon.Lemmas.FurtherTheory.Manifold3.ThickAnnulusPieces

/-!
# Marked sides

Let `T` be a part of the boundary that meets the surface `P` in a disc and in curves on the rim of
`P`.  No essential annulus ends on `T`, since its boundary circles are not trivial.  So `T` lies in
one piece of a fibred submanifold or misses it.  In a Seifert fibred piece the disc would be a union
of fibres, and in an interval bundle it would be joined to all the rest of `P`.  So fibred
submanifolds miss `T`.

## Main results

* `FurtherTheory.disjoint_of_isFibredSubmanifold`.
* `FurtherTheory.not_isProductRegion_of_isPreconnected`.
-/

open Set Metric Topology TopManifold Manifold3
open scoped unitInterval

namespace FurtherTheory

variable {M : Type} [TopologicalSpace M] {P C T D : Set M}

/-- Essential annuli miss a marked side. -/
theorem disjoint_of_isEssentialAnnulus (hT : T ⊆ boundary 3 M)
    (hTP : T ∩ P ⊆ D ∪ closure (boundary 3 M \ P)) (hD : IsClosed D) (hPD : IsClosed (P \ D))
    (e : ↥D ≃ₜ closedBall (0 : ℂ) 1) {A : Set M} (hA : IsEssentialAnnulus P A) : Disjoint T A := by
  obtain ⟨c, hc, rfl, hends, hinj, -⟩ := hA
  refine disjoint_left.2 ?_
  rintro _ hx ⟨p, rfl⟩
  have hs : ∀ z, c ((z, p.2), 0) ∈ P \ closure (boundary 3 M \ P) := fun z => by
    rcases (mem_boundary_iff_of_neighbourhood hc p 0).1 (hT hx) with h | h <;> rw [h]
    exacts [(hends z).1, (hends z).2]
  have hxD : c (p, 0) ∈ D := (hTP ⟨hx, (hs p.1).1⟩).resolve_right (hs p.1).2
  have hc0 : Continuous c := hc.continuous
  refine false_of_isPi1Injective_annulus (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)) hinj e p.2
    fun z => ?_
  refine ((isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_range (f := fun z => c ((z, p.2), 0)) (by fun_prop)) D (P \ D) hD hPD
    (range_subset_iff.2 fun z => ?_) ?_).resolve_right fun h => (h ⟨p.1, rfl⟩).2 hxD) ⟨z, rfl⟩
  · by_cases h : c ((z, p.2), 0) ∈ D
    exacts [Or.inl h, Or.inr ⟨(hs z).1, h⟩]
  · exact eq_empty_of_forall_notMem fun y hy => hy.2.2.2 hy.2.1

/-- **A marked side is no part of a fibred submanifold**, if it meets `P` outside the disc in two
points that are not joined in `P`. -/
theorem disjoint_of_isFibredSubmanifold (hC : IsFibredSubmanifold P C) (hT : T ⊆ boundary 3 M)
    (hTc : IsPreconnected T) (hTP : T ∩ P ⊆ D ∪ closure (boundary 3 M \ P)) (hD : IsClosed D)
    (hPD : IsClosed (P \ D)) (hDT : D ⊆ T) (hDP : D ⊆ P) (e : ↥D ≃ₜ closedBall (0 : ℂ) 1) {x y : M}
    (hx : x ∈ T ∩ (P \ D)) (hy : y ∈ T ∩ (P \ D))
    (hxy : ∀ K ⊆ P, IsPreconnected K → x ∈ K → y ∉ K) : Disjoint T C := by
  by_contra hne
  obtain ⟨t, ht, htC⟩ := not_disjoint_iff.1 hne
  -- the side lies in one piece
  have hfr : Disjoint T (frontier C) := by
    obtain ⟨𝒜, h𝒜, -, hfr⟩ := hC.2.2.2
    rw [hfr, disjoint_iUnion₂_right]
    exact fun A hA => disjoint_of_isEssentialAnnulus hT hTP hD hPD e (h𝒜 A hA)
  have hTC : T ⊆ C := by
    refine (hTc.subset_left_of_subset_union isOpen_interior hC.1.isOpen_compl
      (disjoint_left.2 fun z hz h => h (interior_subset hz)) (fun z hz => ?_) ⟨t, ht, ?_⟩).trans
      interior_subset
    · by_cases h : z ∈ C
      · exact Or.inl (by_contra fun hi => disjoint_left.1 hfr hz ⟨subset_closure h, hi⟩)
      · exact Or.inr h
    · exact by_contra fun hi => disjoint_left.1 hfr ht ⟨subset_closure htC, hi⟩
  set W := connectedComponentIn C t
  have hTW : T ⊆ W := hTc.subset_connectedComponentIn ht hTC
  have hside : ∀ K ⊆ P, IsPreconnected K → (K ∩ D).Nonempty → K ⊆ D := fun K hK hKc hKD => by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hKc D (P \ D) hD hPD (fun z hz => ?_)
      (eq_empty_of_forall_notMem fun z hz => hz.2.2.2 hz.2.1)).resolve_right fun h =>
      hKD.elim fun z hz => (h hz.1).2 hz.2
    by_cases h : z ∈ D
    exacts [Or.inl h, Or.inr ⟨hK hz, h⟩]
  rcases hC.2.2.1 t htC with ⟨τ, h, hτ, hne, hh, hcl, h1, hinj, hr⟩ | ⟨S, hS⟩
  · have hinv : ∀ z, τ (τ z) = z := fun z => by
      have h2 : h (τ z, 0) = h (z, 0) := ((hinj z (τ z) 0 0).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm
      exact (((hinj _ _ _ _).1 h2).2.resolve_left (hne z)).2.symm
    -- the segments that start or end in the disc
    let B : Set ↥(W ∩ P) := {z | (z : M) ∈ D ∨ (τ z : M) ∈ D}
    have hB : IsClosed B :=
      (hD.preimage continuous_subtype_val).union (hD.preimage (by fun_prop))
    have hBc : IsClosed Bᶜ := by
      have h2 : Bᶜ = {z : ↥(W ∩ P) | (z : M) ∈ P \ D ∧ (τ z : M) ∈ P \ D} := by
        ext z
        exact ⟨fun hz => ⟨⟨z.2.2, fun h => hz (Or.inl h)⟩, ⟨(τ z).2.2, fun h => hz (Or.inr h)⟩⟩,
          fun hz h => h.elim hz.1.2 hz.2.2⟩
      exact h2 ▸ (hPD.preimage continuous_subtype_val).inter (hPD.preimage (by fun_prop))
    let d : M := e.symm ⟨0, mem_closedBall_self zero_le_one⟩
    have hd : d ∈ D := Subtype.coe_prop _
    have hdW : d ∈ W ∩ P := ⟨hTW (hDT hd), hDP hd⟩
    have key : ∀ z, h z ∈ h '' (Prod.fst ⁻¹' B) → z.1 ∈ B := fun z ⟨w, hw, hwz⟩ => by
      rcases ((hinj _ _ _ _).1 hwz).2 with h2 | ⟨-, h2⟩
      · exact h2 ▸ hw
      · rw [h2]
        exact hw.symm.imp id fun h3 => (hinv w.1).symm ▸ h3
    have hall : ∀ z, z ∈ B := fun z => by
      refine key (z, 1) ((isPreconnected_iff_subset_of_disjoint_closed.1
        isPreconnected_connectedComponentIn _ (h '' (Prod.fst ⁻¹' Bᶜ))
        (hcl _ (hB.preimage continuous_fst)) (hcl _ (hBc.preimage continuous_fst))
        (fun v hv => ?_) (eq_empty_of_forall_notMem ?_)).resolve_right (fun h2 => ?_)
        ((h1 z).symm ▸ z.2.1))
      · obtain ⟨w, rfl⟩ := hr.superset hv
        by_cases hw : w.1 ∈ B
        exacts [Or.inl ⟨w, hw, rfl⟩, Or.inr ⟨w, hw, rfl⟩]
      · rintro _ ⟨-, hv, ⟨w, hw, rfl⟩⟩
        exact hw (key w hv)
      · obtain ⟨w, hw, hwd⟩ := h2 (show d ∈ W from hdW.1)
        refine hw (key w ⟨(⟨d, hdW⟩, 1), Or.inl hd, ?_⟩)
        rw [h1, hwd]
    -- the disc is joined to the two points of the side
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    let f : closedBall (0 : ℂ) 1 → M := fun z =>
      τ ⟨e.symm z, hTW (hDT (e.symm z).2), hDP (e.symm z).2⟩
    have hf : ∀ z ∈ T ∩ (P \ D), z ∈ range f := fun z hz => by
      let w : ↥(W ∩ P) := ⟨z, hTW hz.1, hz.2.1⟩
      have hw : (τ w : M) ∈ D := (hall w).resolve_left hz.2.2
      refine ⟨e ⟨τ w, hw⟩, ?_⟩
      simp only [f, e.symm_apply_apply]
      exact congrArg Subtype.val (hinv w)
    exact hxy (range f) (range_subset_iff.2 fun z => (τ _).2.2) (isPreconnected_range (by fun_prop))
      (hf x hx) (hf y hy)
  · -- the fibres through the disc stay in it
    have e' : ↥(W ∩ D) ≃ₜ closedBall (0 : ℂ) 1 :=
      (Homeomorph.setCongr (inter_eq_right.2 (hDT.trans hTW))).trans e
    refine false_of_seifertFibration_disc S (fun a b hab ha => ?_) e'
    obtain ⟨f⟩ := S.isCircle _ (S.fibres.mem_classes a)
    refine hside _ ?_ (isPreconnected_range (f := fun w => ((f.symm w).1 : M)) (by fun_prop))
      ⟨a, ⟨f ⟨a, S.fibres.refl a⟩, by simp⟩, ha⟩ ⟨f ⟨b, S.fibres.symm hab⟩, by simp⟩
    rintro _ ⟨w, rfl⟩
    exact (hS a _ (S.fibres.symm (f.symm w).2)).1 (hDP ha)

/-- A fibred submanifold with connected frontier and connected rest has no product region. -/
theorem not_isProductRegion_of_isPreconnected (hP : IsIncompressiblePair P)
    (hC : IsFibredSubmanifold P C) (h1 : IsPreconnected (closure Cᶜ))
    (h2 : IsPreconnected (frontier C)) (R : Set M) : ¬ IsProductRegion P C R := fun hR => by
  refine not_isPreconnected_of_isProductRegion hR ?_
  obtain ⟨g, -, hg, -⟩ := id hR
  have hx : g ((1, 0), 0) ∈ R := hg.subset ⟨_, rfl⟩
  have h3 := component_eq_of_isProductRegion hP hC hR hx
  have hxC : g ((1, 0), 0) ∈ closure Cᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, h3.symm ▸ hx⟩
  have h4 : C ∩ closure Cᶜ = frontier C := by
    rw [frontier_eq_closure_inter_closure, hC.1.closure_eq]
  rwa [← h3, Subset.antisymm (connectedComponentIn_subset _ _)
    (h1.subset_connectedComponentIn hxC subset_rfl), inter_comm, h4]

end FurtherTheory
