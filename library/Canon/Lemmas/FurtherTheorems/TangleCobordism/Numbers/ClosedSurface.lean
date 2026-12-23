/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.SeifertOpens
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Numbers.Boundary
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Numbers.Ends
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Part
import Canon.Lemmas.SkeinStructure.Guts.CollaredPiece

/-!
# The Euler characteristic of a closed tangle cobordism

A tangle cobordism is closed to a link cobordism by the exterior of its first tangle.  The exterior
has as many arcs as the tangle, and each of them meets the tangle in two end points, at all times.
So the Euler characteristic decreases by the number of arcs.

## Main results

* `FurtherTheorems.TangleCobordism.eulerCharacteristic_closedSurface`
* `FurtherTheorems.TangleCobordism.degreeShift_eq`: the degree of a tangle cobordism.
-/

open Set Topology AlgebraicTopology
open scoped Manifold unitInterval

namespace FurtherTheorems.TangleCobordism

open TangleB (openBox)

open TangleMovie (longCarrier)

variable {k l k' l' : ℕ} {T₀ : TangleB k l} {T₁ : TangleB k' l'}
  (S : TangleMovie.TangleCobordism T₀ T₁)

/-- Near the end points the surface of a tangle cobordism does not depend on the time, and the rest
of it keeps away from them. -/
theorem exists_isClosed_surface : ∃ δ ∈ Ioo (0 : ℝ) (1 / 2),
    (∀ p, p.2 ∈ Icc (-δ) 0 → endMap T₀ p ∈ S.surface) ∧
    ∃ M : Set ((ℝ × ℝ × ℝ) × ℝ), IsClosed M ∧
      S.surface ⊆ endMap T₀ '' (univ ×ˢ Ioc (-δ) 0) ∪ M ∧
      ∀ p, p.2 ∈ Ioo (-δ) δ → endMap T₀ p ∉ M := by
  have h₀ := hasRays_left S
  obtain ⟨K, hK, hKc, hs⟩ := S.side'
  have hU : IsOpen (⋂ i : Fin k, ⋂ b : Fin 2, (fun d => T₀.arc i (endPar b d)) ⁻¹' Kᶜ) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun b =>
      hKc.isClosed.isOpen_compl.preimage (continuous_arc_endPar T₀ i b)
  have hU0 : (0 : ℝ) ∈ ⋂ i : Fin k, ⋂ b : Fin 2, (fun d => T₀.arc i (endPar b d)) ⁻¹' Kᶜ := by
    refine mem_iInter.2 fun i => mem_iInter.2 fun b hi => ?_
    obtain ⟨t, ht, e, -⟩ := exists_arc_endPar_eq h₀ i b
    have h1 : T₀.arc i (endPar b 0) ∈ openBox T₀.width T₀.height := hK hi
    rw [e] at h1
    exact (arc_mem_closure_diff_openBox T₀ i ht).2 h1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 hU0
  have hδ : min (ε / 2) (1 / 4) ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (half_pos hε) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hδε : min (ε / 2) (1 / 4) < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  set δ := min (ε / 2) (1 / 4)
  have hnK : ∀ i b, ∀ d ∈ Icc (-δ) δ, T₀.arc i (endPar b d) ∉ K := fun i b d hd =>
    mem_iInter.1 (mem_iInter.1 (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hd.1, hd.2])) i) b
  have hpar : ∀ (b : Fin 2), ∀ d ∈ Icc (-δ) 0, endPar b d ∈ Icc (0 : ℝ) 1 := fun b d hd => by
    fin_cases b <;> simp [endPar] <;> constructor <;> linarith [hd.1, hd.2, hδ.2]
  refine ⟨δ, hδ, ?_, (K ∪ ((⋃ i, T₀.arc i '' Icc δ (1 - δ)) ∪ ⋃ j, range (T₀.circle j))) ×ˢ univ,
    ?_, ?_, ?_⟩
  · rintro ⟨⟨i, b, u⟩, d⟩ hd
    have h1 : T₀.arc i (endPar b d) ∈ T₀.carrier :=
      Or.inl (mem_iUnion.2 ⟨i, _, hpar b d hd, rfl⟩)
    have h2 := (h₀.mem_carrier_iff _).1 h1
    exact ⟨(hs _ (hnK i b d ⟨hd.1, hd.2.trans hδ.1.le⟩) _).2 h2.1, h2.2, u.2⟩
  · have hcirc : ∀ j, IsCompact (range (T₀.circle j)) := fun j =>
      (T₀.circle_periodic j).image_Icc one_pos 0 ▸
        isCompact_Icc.image (T₀.circle_contDiff j).continuous
    exact ((hKc.union ((isCompact_iUnion fun i => isCompact_Icc.image
      (T₀.arc_contDiff i).continuous).union (isCompact_iUnion hcirc))).isClosed).prod isClosed_univ
  · rintro ⟨x, u⟩ ⟨hx, hb, hu⟩
    by_cases hxK : x ∈ K
    · exact Or.inr ⟨Or.inl hxK, trivial⟩
    rcases (h₀.mem_carrier_iff _).2 ⟨(hs x hxK u).1 hx, hb⟩ with h1 | h1
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 h1
      rcases lt_or_ge s δ with h2 | h2
      · refine Or.inl ⟨((i, 0, ⟨u, hu⟩), -s), ⟨trivial, by linarith, by linarith [hs.1]⟩, ?_⟩
        exact Prod.ext (congrArg (T₀.arc i) (by simp [endPar])) rfl
      rcases lt_or_ge (1 - δ) s with h3 | h3
      · refine Or.inl ⟨((i, 1, ⟨u, hu⟩), s - 1), ⟨trivial, by linarith, by linarith [hs.2]⟩, ?_⟩
        exact Prod.ext (congrArg (T₀.arc i) (by simp [endPar])) rfl
      · exact Or.inr ⟨Or.inr (Or.inl (mem_iUnion.2 ⟨i, s, ⟨h2, h3⟩, rfl⟩)), trivial⟩
    · exact Or.inr ⟨Or.inr (Or.inr h1), trivial⟩
  · rintro ⟨⟨i, b, u⟩, d⟩ hd ⟨h1 | h1 | h1, -⟩
    · exact hnK i b d ⟨hd.1.le, hd.2.le⟩ h1
    · obtain ⟨i', s, hs, h2⟩ := mem_iUnion.1 h1
      rw [(h₀.arc_injective h2).2] at hs
      fin_cases b <;> simp [endPar] at hs <;> linarith [hs.1, hs.2, hd.1, hd.2]
    · obtain ⟨j, t, h2⟩ := mem_iUnion.1 h1
      exact h₀.arc_ne_circle _ _ _ _ h2.symm

/-- The surface of a tangle cobordism together with the exterior of its first tangle at all
times. -/
def closedSurface : Set ((ℝ × ℝ × ℝ) × ℝ) := S.surface ∪ exterior T₀ ×ˢ Icc 0 1

theorem isClosed_surface : IsClosed S.surface :=
  S.isClosed'.inter (isClosed_closure.prod isClosed_Icc)

theorem isClosed_exterior (h₀ : HasRays T₀) :
    IsClosed (exterior T₀ ×ˢ Icc (0 : ℝ) 1 : Set ((ℝ × ℝ × ℝ) × ℝ)) :=
  range_exteriorMap h₀ ▸ (isCompact_range (continuous_exteriorMap T₀)).isClosed

/-- **The surface of a tangle cobordism and the exterior meet in collared segments.** -/
theorem exists_isCollaredPiece : ∃ c : (Fin k × (Fin 2 × I)) × ℝ → closedSurface S,
    SkeinStructure.Guts.IsCollaredPiece (Subtype.val ⁻¹' S.surface) c ∧
      closure (Subtype.val ⁻¹' S.surface : Set (closedSurface S))ᶜ =
        Subtype.val ⁻¹' (exterior T₀ ×ˢ Icc (0 : ℝ) 1) := by
  have h₀ := hasRays_left S
  obtain ⟨δ, hδ, hmem, M, hM, hSM, hcM⟩ := exists_isClosed_surface S
  obtain ⟨M', hM', hEM, hcM'⟩ := exists_isClosed_exterior h₀ hδ
  obtain ⟨hφ, hφr⟩ := isEmbedding_shrink hδ.1
  have hφm : ∀ s, shrink δ s ∈ Ioo (-δ) δ := fun s => hφr ▸ mem_range_self s
  have hφ0 : ∀ s, shrink δ s ≤ 0 ↔ s ≤ 0 := fun s => by
    have h := (strictMono_shrink hδ.1).le_iff_le (a := s) (b := 0)
    rwa [shrink_zero] at h
  have hext : ∀ p, p.2 ∈ Icc (0 : ℝ) δ → endMap T₀ p ∈ exterior T₀ ×ˢ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨arc_endPar_mem_exterior h₀ _ _ ⟨hp.1, hp.2.trans (by linarith [hδ.2])⟩, p.1.2.2.2⟩
  have hnS : ∀ p, 0 < p.2 → endMap T₀ p ∉ S.surface := fun p hp h =>
    arc_endPar_notMem h₀ _ _ hp h.2.1
  have hW : ∀ p, p.2 ∈ Ioo (-δ) δ → endMap T₀ p ∈ closedSurface S := fun p hp => by
    rcases le_or_gt p.2 0 with h | h
    · exact Or.inl (hmem p ⟨hp.1.le, h⟩)
    · exact Or.inr (hext p ⟨h.le, hp.2.le⟩)
  let c : (Fin k × (Fin 2 × I)) × ℝ → closedSurface S := fun p =>
    ⟨endMap T₀ (p.1, shrink δ p.2), hW _ (hφm p.2)⟩
  have hcS : ∀ k t, c (k, t) ∈ (Subtype.val ⁻¹' S.surface : Set (closedSurface S)) ↔ t ≤ 0 :=
    fun k t => by
      refine ⟨fun h => (hφ0 t).1 (not_lt.1 fun h1 => hnS _ h1 h), fun h => ?_⟩
      exact hmem (k, shrink δ t) ⟨(hφm t).1.le, (hφ0 t).2 h⟩
  -- the collar is an open subset
  have hemb : IsEmbedding c := by
    let j : (Fin k × (Fin 2 × I)) × Icc (-δ) δ → (ℝ × ℝ × ℝ) × ℝ := fun p => endMap T₀ (p.1, p.2)
    have hj : IsClosedEmbedding j := Continuous.isClosedEmbedding
      ((continuous_endMap T₀).comp (by fun_prop)) fun p q h => by
        have h1 := eq_of_endMap_eq h₀ (p := (p.1, (p.2 : ℝ))) (p' := (q.1, (q.2 : ℝ)))
          (by linarith [p.2.2.1, hδ.2]) (by linarith [q.2.2.1, hδ.2]) h
        exact Prod.ext (Prod.ext_iff.1 h1).1 (Subtype.ext (Prod.ext_iff.1 h1).2)
    have hφ' : IsEmbedding fun s => (⟨shrink δ s, Ioo_subset_Icc_self (hφm s)⟩ : Icc (-δ) δ) :=
      hφ.codRestrict _ _
    exact (hj.isEmbedding.comp (IsEmbedding.id.prodMap hφ')).codRestrict _ _
  have hrange : range c = (Subtype.val ⁻¹' (M ∪ M'))ᶜ := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨p, hp⟩ h
      obtain rfl : endMap T₀ (p.1, shrink δ p.2) = x := congrArg Subtype.val hp
      exact h.elim (hcM _ (hφm _)) (hcM' _ (hφm _))
    · intro h
      have key : ∃ p : (Fin k × (Fin 2 × I)) × ℝ, p.2 ∈ Ioo (-δ) δ ∧ endMap T₀ p = x := by
        rcases hx with hx | hx
        · obtain ⟨p, hp, e⟩ := (hSM hx).resolve_right fun h' => h (Or.inl h')
          exact ⟨p, ⟨hp.2.1, hp.2.2.trans_lt hδ.1⟩, e⟩
        · obtain ⟨p, hp, e⟩ := (hEM hx).resolve_right fun h' => h (Or.inr h')
          exact ⟨p, ⟨(neg_neg_iff_pos.2 hδ.1).trans_le hp.2.1, hp.2.2⟩, e⟩
      obtain ⟨⟨q, d⟩, hd, rfl⟩ := key
      obtain ⟨s, rfl⟩ : d ∈ range (shrink δ) := hφr ▸ hd
      exact ⟨(q, s), rfl⟩
  have hopen : IsOpenEmbedding c := ⟨hemb, hrange ▸
    ((hM.union hM').preimage continuous_subtype_val).isOpen_compl⟩
  -- the two parts meet in the middle of the collar
  have hmid : ∀ x : closedSurface S, x.1 ∈ S.surface → x.1 ∈ exterior T₀ ×ˢ Icc (0 : ℝ) 1 →
      ∃ q, c (q, 0) = x := fun x hx hx' => by
    obtain ⟨i, b, h⟩ := exists_eq_arc_endPar h₀ hx'.1 hx.2.1
    refine ⟨(i, b, ⟨x.1.2, hx'.2⟩), Subtype.ext (Prod.ext ?_ rfl)⟩
    show T₀.arc i (endPar b (shrink δ 0)) = x.1.1
    rw [shrink_zero, h]
  have hmid' : ∀ q, c (q, 0) ∈ closure (Subtype.val ⁻¹' S.surface : Set (closedSurface S))ᶜ :=
    fun q => by
      have h1 : Continuous fun s : ℝ => c (q, s) := hopen.continuous.comp (by fun_prop)
      refine closure_mono ?_ (image_closure_subset_closure_image h1
        (mem_image_of_mem _ (show (0 : ℝ) ∈ closure (Ioi 0) by simp)))
      rintro _ ⟨s, hs, rfl⟩ h
      exact not_le.2 hs ((hcS q s).1 h)
  have hclos : closure (Subtype.val ⁻¹' S.surface : Set (closedSurface S))ᶜ =
      Subtype.val ⁻¹' (exterior T₀ ×ˢ Icc (0 : ℝ) 1) := by
    refine subset_antisymm (closure_minimal (fun x hx => x.2.resolve_left hx)
      ((isClosed_exterior h₀).preimage continuous_subtype_val)) fun x hx => ?_
    by_cases h : x.1 ∈ S.surface
    · obtain ⟨q, rfl⟩ := hmid x h hx
      exact hmid' q
    · exact subset_closure h
  have hY : IsClosed (Subtype.val ⁻¹' S.surface : Set (closedSurface S)) :=
    (isClosed_surface S).preimage continuous_subtype_val
  refine ⟨c, ⟨hY, hopen, ?_, hcS⟩, hclos⟩
  rw [frontier_eq_closure_inter_closure, hY.closure_eq]
  refine subset_antisymm (fun x hx => hmid x hx.1 ((Set.ext_iff.1 hclos x).1 hx.2)) ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨(hcS q 0).2 le_rfl, hmid' q⟩

/-- **The Euler characteristic of a closed tangle cobordism** is that of the cobordism minus the
number of arcs. -/
theorem eulerCharacteristic_closedSurface {N : ℕ} (h : IsHomologyFinite (closedSurface S) N) :
    eulerCharacteristic (closedSurface S) = eulerCharacteristic S.surface - k := by
  obtain ⟨c, hc, hclos⟩ := exists_isCollaredPiece S
  have hI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨f1, e1⟩ := (isHomologyFinite_of_contractibleSpace (X := I)).fin_prod 2
  obtain ⟨f2, e2⟩ := f1.fin_prod k
  have h1 := hc.eulerCharacteristic_add (h.mono (Nat.le_add_right N (1 + 2 + k)))
    (f2.mono (Nat.le_add_left _ N))
  have e3 := eulerCharacteristic_eq_of_homeomorph (Knot.preimageValHomeomorph
    (subset_union_left : S.surface ⊆ closedSurface S))
  have e4 := eulerCharacteristic_eq_of_homeomorph (Knot.preimageValHomeomorph
    (subset_union_right : exterior T₀ ×ˢ Icc (0 : ℝ) 1 ⊆ closedSurface S))
  rw [eulerCharacteristic_exterior (hasRays_left S)] at e4
  rw [e1, BordismB.eulerCharacteristic_eq_one_of_contractibleSpace I] at e2
  rw [hclos, e2] at h1
  refine h1.trans ((congrArg (· - (k : ℤ) * ((2 : ℕ) * 1)) (congrArg₂ (· + ·) e3 e4)).trans ?_)
  push_cast
  ring

variable {m m' : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}

/-- The surface of a closed tangle cobordism consists of the surface of the cobordism and of the
exterior. -/
theorem nonempty_homeomorph_closedSurface {E : Knot.LinkCobordism L L'}
    (hE : IsClosedPart T₀ S.carrier 0 1 E) : Nonempty (closedSurface S ≃ₜ E.surface) := by
  have hD : IsEmbedding TangleB.toDiagramSpace :=
    (LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 TangleB.toDiagramSpace_injective :
        TangleB.toDiagramSpaceL.toLinearMap.ker = ⊥)).isEmbedding
  have hs : ∀ y, ∃ x, TangleB.toDiagramSpace x = y := fun y =>
    ⟨(y 0, -y 2, y 1), by
      ext i
      fin_cases i <;> simp [TangleB.toDiagramSpace_apply_zero, TangleB.toDiagramSpace_apply_one,
        TangleB.toDiagramSpace_apply_two]⟩
  refine ⟨((hD.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr ?_)⟩
  ext ⟨y, u⟩
  obtain ⟨x, rfl⟩ := hs y
  have key : u ∈ Icc (0 : ℝ) 1 → ((x, u) ∈ closedSurface S ↔
      (TangleB.toDiagramSpace x, u) ∈ E.carrier) := fun hu => by
    rw [hE u hu, sub_zero, one_mul, zero_add]
    exact ⟨fun h => h.imp (fun h => ⟨h.1, h.2.1⟩) fun h => h.1,
      fun h => h.imp (fun h => ⟨h.1, h.2, hu⟩) fun h => ⟨h, hu⟩⟩
  constructor
  · rintro ⟨⟨⟨x', u'⟩, hp⟩, h⟩
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
    obtain rfl := TangleB.toDiagramSpace_injective h1
    have hu : u' ∈ Icc (0 : ℝ) 1 := hp.elim (fun h => h.2.2) fun h => h.2
    exact ⟨(key hu).1 hp, hu⟩
  · rintro ⟨h, hu⟩
    exact ⟨⟨(x, u), (key hu).2 h⟩, rfl⟩

/-- **The degree of a tangle cobordism** is that of the Euler characteristic of the closed
cobordism. -/
theorem degreeShift_eq (n : ℕ) {E : Knot.LinkCobordism L L'}
    (hE : IsClosedPart T₀ S.carrier 0 1 E) :
    S.degreeShift n = (n - 1) * eulerCharacteristic E.surface := by
  obtain ⟨e⟩ := nonempty_homeomorph_closedSurface S hE
  obtain ⟨cs, hm, -⟩ := E.exists_chartedSpace
  let _ := cs
  have _ := hm
  have : CompactSpace E.surface := isCompact_iff_compactSpace.1 E.isCompact'
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) E.surface
  rw [← eulerCharacteristic_eq_of_homeomorph e,
    eulerCharacteristic_closedSurface S (hN.of_homeomorph e.symm)]
  rfl

end FurtherTheorems.TangleCobordism
