/-
Lemmas only: a pair of families in subordinate position has a top generator.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.CrossedComplement
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ReadExchanges

/-!
# The top generator of a pair in subordinate position

Let two systems of circles of an admissible diagram with one basepoint be in subordinate position
with one meridian.  The circles of the second system other than the partner of the meridian are
homotopic to their partners, so up to isotopies and handleslides the two systems differ by the
exchange of the meridian for a dual circle, and the diagram has a top generator.

## Main results

* `FurtherProofs.ContactClass.holds_of_hasSubordinatePosition`: other properties.
* `FurtherProofs.ContactClass.hasTopClass_of_hasSubordinatePosition`: the top generator.
-/

open scoped Manifold ContDiff ENNReal
open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FurtherProofs.FloerNaturality Sutured.Slides
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper)

noncomputable section

namespace FurtherProofs.ContactClass

open BasedSurface

section Exchange

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {b c : Fin d → Circle → S}
  {w : S} {σ : Equiv.Perm (Fin d)} {l : Fin d}

/-- The first system with the partner of the meridian in place of the meridian is a system. -/
theorem isSystem_update [RiemannSurface S] [CompactSpace S] (hb : MOV.IsSystem {w} b)
    (hc : MOV.IsSystem {w} c)
    (hdis : ∀ i j, j ≠ σ i → Disjoint (range (b i)) (range (c j)))
    (hone : (range (b l) ∩ range (c (σ l))).ncard = 1)
    (htr : ∀ u v, b l u = c (σ l) v →
      ((starRingEnd ℂ) (velocity (b l) u) * velocity (c (σ l)) v).im ≠ 0) :
    MOV.IsSystem {w} (update b l (c (σ l))) := by
  have hbf := Diag.isCurveFamily_of_isSmoothEmbedding hb.isSmoothEmbedding hb.disjoint
  have hcl : ∀ i, i ≠ l → Disjoint (range (b i)) (range (c (σ l))) := fun i hi =>
    hdis i _ (σ.injective.ne hi.symm)
  have hu : ∀ {i}, i ≠ l → update b l (c (σ l)) i = b i := fun hi => update_of_ne hi _ _
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_, ?_⟩
  · rcases eq_or_ne i l with rfl | hi
    · rw [update_self]
      exact hc.isSmoothEmbedding _
    · rw [hu hi]
      exact hb.isSmoothEmbedding i
  · show Disjoint (range (update b l (c (σ l)) i)) (range (update b l (c (σ l)) j))
    rcases eq_or_ne i l with rfl | hi
    · rw [update_self, hu hij.symm]
      exact (hcl j hij.symm).symm
    · rcases eq_or_ne j l with rfl | hj
      · rw [update_self, hu hi]
        exact hcl i hi
      · rw [hu hi, hu hj]
        exact hb.disjoint hij
  · rcases eq_or_ne i l with rfl | hi
    · rw [update_self]
      exact hc.disjoint_avoid _
    · rw [hu hi]
      exact hb.disjoint_avoid i
  -- the complement of the two circles and the others is connected, and dense in that sought
  set A : Set S := ⋃ i ∈ {i | i ≠ l}, range (b i)
  have hA : IsClosed A := (toFinite _).isClosed_biUnion fun i _ => hbf.isClosed_range i
  have hAl : ∀ e : Circle → S, ⋃ i, range (update b l e i) = A ∪ range e := fun e => by
    ext x
    simp only [A, mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨i, hi⟩
      rcases eq_or_ne i l with rfl | hil
      · exact .inr (by rwa [update_self] at hi)
      · exact .inl ⟨i, hil, by rwa [update_of_ne hil] at hi⟩
    · rintro (⟨i, hil, hi⟩ | hx)
      · exact ⟨i, by rwa [update_of_ne hil]⟩
      · exact ⟨l, by rwa [update_self]⟩
  have hAb : ⋃ i, range (b i) = A ∪ range (b l) := by
    rw [← hAl, update_eq_self]
  have h := isPreconnected_compl_union_crossing (hb.isSmoothEmbedding l)
    (hc.isSmoothEmbedding (σ l)) hone htr hA
    (disjoint_iUnion₂_right.2 fun i hi => hb.disjoint (Ne.symm hi))
    (disjoint_iUnion₂_right.2 fun i hi => (hcl i hi).symm) (hAb ▸ hb.isPreconnected_compl)
  rw [hAl]
  refine h.subset_closure (compl_subset_compl.2 (union_subset_union_right _ subset_union_right)) ?_
  refine ((FloerAnalysis.dense_compl_iUnion_range hbf).open_subset_closure_inter
    (hA.union ((isCompact_range (hc.isSmoothEmbedding (σ l)).isEmbedding.continuous).isClosed)
      ).isOpen_compl).trans (closure_mono fun x hx h => ?_)
  rw [hAb] at hx
  rcases h with h | h | h
  exacts [hx.1 (.inl h), hx.2 (.inr h), hx.1 (.inr h)]

/-- Circles that are homotopic to their partners are related to them. -/
theorem areEquivalentFamilies_update [RiemannSurface S] (hS : Surface.IsOfType S d 0 0)
    (hb : MOV.IsSystem {w} b) (hc : MOV.IsSystem {w} c)
    (hu : MOV.IsSystem {w} (update b l (c (σ l))))
    (hF : ∀ i ≠ l, ∃ F : unitInterval × Circle → S, Continuous F ∧ (∀ u, F (0, u) = b i u) ∧
      Injective (fun u => F (1, u)) ∧ (range fun u => F (1, u)) = range (c (σ i))) :
    have : Nonempty S := ⟨w⟩
    AreEquivalentFamilies w (update b l (c (σ l))) c := by
  have : Nonempty S := ⟨w⟩
  refine areEquivalentFamilies_of_isKilledBy hS hu hc (fun j => ?_) fun i => ?_
  · obtain ⟨i, rfl⟩ := σ.surjective j
    rcases eq_or_ne i l with rfl | hi
    · have := isKilledBy_self (fun k => range (update b i (c (σ i)) k)) i
      rwa [update_self] at this
    · obtain ⟨F, hF, h0, h1, hr⟩ := hF i hi
      intro G _ φ hφ hA
      have h : Killed φ (range (update b l (c (σ l)) i)) := hA i
      rw [update_of_ne hi, ← funext h0] at h
      exact hr ▸ h.of_homotopy hφ hF ((by fun_prop : Continuous fun u => F (1, u)).isClosedEmbedding
        h1).isEmbedding
  · rcases eq_or_ne i l with rfl | hi
    · rw [update_self]
      exact isKilledBy_self (fun k => range (c k)) _
    · obtain ⟨F, hF, h0, h1, hr⟩ := hF i hi
      rw [update_of_ne hi]
      intro G _ φ hφ hA
      have h := Killed.of_homotopy hφ
        (K := fun p : unitInterval × Circle => F (unitInterval.symm p.1, p.2)) (by fun_prop)
        (by simpa [h0] using (hb.isSmoothEmbedding i).isEmbedding) (by simpa [hr] using hA (σ i))
      simpa [h0] using h

/-- A system of circles, read on a based surface, is a complete system of a handlebody. -/
theorem exists_isCompleteSystem_of_isSystem {F : BasedSurface} {e : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (hd : 0 < d) (hS : Surface.IsOfType S d 0 0) (hb : MOV.IsSystem {w} b) (hw : e w = F.point)
    {x : Fin d → SimpleClosedCurve (𝓡 2) F} (hx : ∀ i, (x i).range = e '' range (b i)) :
    ∃ X : Body F, X.IsCompleteSystem x := by
  have hU : (⋃ i, (x i).range)ᶜ = e '' (⋃ i, range (b i))ᶜ := by
    rw [iUnion_congr hx, ← image_iUnion]
    exact (image_compl_eq e.bijective).symm
  obtain ⟨X, hX⟩ := Body.exists_isOfSystem (F := F) (a := x) (fun i j hij => by
      show Disjoint (x i).range (x j).range
      rw [hx, hx]
      exact disjoint_image_of_injective e.injective (hb.disjoint hij))
    (fun i => by
      rw [hx, ← hw]
      rintro ⟨y, hy, h⟩
      exact disjoint_left.1 (hb.disjoint_avoid i) hy (e.injective h))
    (hU ▸ ⟨⟨e w, w, fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hb.disjoint_avoid i) hi rfl, rfl⟩,
      hb.isPreconnected_compl.image _ e.continuous.continuousOn⟩)
  exact ⟨X, hd, hS.of_homeomorph e.toHomeomorph, hX⟩

end Exchange

variable {E : PointedDiagram}

/-- **An admissible pair in subordinate position** has each property that handles and changes of
circles keep. -/
theorem holds_of_hasSubordinatePosition {Q : ∀ D : PointedDiagram, Fin D.k → Prop}
    (hQ : IsKeptByHandles Q) (hQ' : IsKeptByChanges Q) (hk : E.k = 1) (hE : E.IsAdmissible)
    (m : Fin E.k) (hs : HasSubordinatePosition E.lower E.upper (E.w m) 1) : Q E m := by
  have : CompactSpace E.Surface := E.isOfType.compactSpace
  have : ConnectedSpace E.Surface := E.isOfType.connectedSpace
  have hdg : E.genus = E.d := by
    have := E.d_add_one
    omega
  obtain ⟨σ, L, hL, hdis, hone, htwo⟩ := hs
  obtain ⟨l, rfl⟩ := Finset.card_eq_one.1 hL
  have hb : MOV.IsSystem {E.w m} E.lower := range_w_eq_singleton hk E.w m ▸
    (isDiagramFamily_iff_isSystem hk).1 (isDiagramFamily_lower E)
  have hc : MOV.IsSystem {E.w m} E.upper := range_w_eq_singleton hk E.w m ▸
    (isDiagramFamily_iff_isSystem hk).1 (isDiagramFamily_upper E)
  have hone := hone l (Finset.mem_singleton_self l)
  have hu := isSystem_update hb hc hdis hone fun u v e => E.transverse _ _ u v e
  have he := areEquivalentFamilies_update (hdg ▸ E.isOfType) hb hc hu fun i hi => by
    obtain ⟨-, F, hF, h0, h1, hr, -⟩ := htwo i (by simpa using hi)
    exact ⟨F, hF, h0, h1, hr⟩
  obtain ⟨F, d, hd⟩ := BasedSurface.exists_isReadOn (E.w m)
  let C : MinusParity.Target := { Surface := E.Surface }
  have hr : ∀ {e : Circle → E.Surface} (h : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ e),
      (MinusParity.circleCurve (C := C) d.symm h).range = d '' range e := fun h => by
    rw [← MinusParity.image_range_circleCurve (C := C) d.symm h, ← image_comp]
    simp
  have hread : ∀ {γ : CircleFamily E} (hγ : MOV.IsSystem {E.w m} γ), ∃ X : Body F,
      X.IsCompleteSystem fun i => MinusParity.circleCurve (C := C) d.symm
        (hγ.isSmoothEmbedding i) := fun hγ =>
    exists_isCompleteSystem_of_isSystem E.d_pos (hdg ▸ E.isOfType) hγ hd.map_point fun i => hr _
  obtain ⟨X, hX⟩ := hread hb
  obtain ⟨Y, hY⟩ := hread hu
  have hex : IsExchangeSystem Y X Y _ _ := {
    left := hX
    right := hY
    disjoint := fun i j hij => by
      rw [hr, hr]
      refine disjoint_image_of_injective d.injective ?_
      rcases eq_or_ne j l with rfl | hj
      · rw [update_self]
        exact hdis i _ (σ.injective.ne hij.symm)
      · rw [update_of_ne hj]
        exact hb.disjoint hij
    exchange := fun i => by
      rcases eq_or_ne i l with rfl | hi
      · refine .inr ⟨hY.isOfSystem.2.2.2.2.1 i, ?_, ?_⟩
        · refine MinusParity.isTransverse_circleCurve (C := C) d.symm _ _ fun s t h => ?_
          rw [update_self] at h ⊢
          exact E.transverse _ _ s t h
        · obtain ⟨q, hq⟩ := ncard_eq_one.1 hone
          refine ⟨d q, ?_⟩
          rw [hr, hr, update_self]
          exact (image_inter d.injective).symm.trans ((congrArg _ hq).trans image_singleton)
      · left
        rw [hr, hr, update_of_ne hi] }
  exact hex.holds_of_isAdmissible hQ hQ' hk hd ⟨_, hX, fun i => hr _⟩ ⟨_, hY, fun i => hr _⟩
    hb.isSmoothEmbedding hu.isSmoothEmbedding .refl he hE

/-- **A pair in subordinate position has a top generator**, when it is admissible. -/
theorem hasTopClass_of_hasSubordinatePosition [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : E.k = 1)
    (hE : E.IsAdmissible) (m : Fin E.k)
    (hs : HasSubordinatePosition E.lower E.upper (E.w m) 1) : HasTopClass E m :=
  holds_of_hasSubordinatePosition isKeptByHandles_hasTopClass isKeptByChanges_hasTopClass hk hE m hs

end FurtherProofs.ContactClass

end
