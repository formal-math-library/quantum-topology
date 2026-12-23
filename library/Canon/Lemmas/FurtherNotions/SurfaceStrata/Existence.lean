/-
Every surface made of discs and annuli is presented by a list.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Composite
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Coordinate
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Reading
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Rims

/-!
# The list of a surface

Every surface in `G(α, β)` is presented by a list of its cells: number the special points, and read
the words of the components along the boundary circles.

## Main results

* `FurtherNotions.SurfaceStrata.exists_presents`: the list.
-/

open ComplementaryLemmas.GluingStage ChainFactorization Set

noncomputable section

namespace FurtherNotions.SurfaceStrata

variable {L : Type*} {α β : OpenClosedBoundary L} {S : BorderedNodalSurface α β}

/-- The numbers of the special points and two more for each hole. -/
def number (S : BorderedNodalSurface α β) : Special S ⊕ Fin S.holes × Bool → ℕ := Encodable.encode

/-- Different points have different numbers. -/
theorem number_injective : Function.Injective (number S) := Encodable.encode_injective

/-- The numbers that belong to a hole. -/
def numbers (S : BorderedNodalSurface α β) (i : Fin S.holes) : Set ℕ :=
  number S '' {x | x.elim (fun s => (place S s).1) Prod.fst = i}

/-- Different holes have different numbers. -/
theorem disjoint_numbers {i j : Fin S.holes} (h : i ≠ j) : Disjoint (numbers S i) (numbers S j) :=
  (disjoint_image_iff number_injective).2 (disjoint_left.2 fun _ hi hj => h (hi.symm.trans hj))

/-- A special point at the beginning of a boundary circle is the first one. -/
theorem IsRim.exists_cons {i : Fin S.holes} {ζ : Circle} {w : List (Special S)}
    (h : IsRim S i ζ w) {s : Special S} (hs : place S s = (i, ζ)) : ∃ w', w = s :: w' := by
  have hmem : s ∈ w := (h.2 s).2 (congrArg Prod.fst hs)
  have h0 : Circle.angleDiff ζ ζ = 0 := by simp [Circle.angleDiff]
  rcases w with - | ⟨t, w⟩
  · simp at hmem
  · rcases List.mem_cons.1 hmem with rfl | hmem
    · exact ⟨w, rfl⟩
    · have := List.rel_of_pairwise_cons h.1 hmem
      rw [hs, h0] at this
      exact absurd (Circle.angleDiff_nonneg _ _) this.not_ge

/-- Each component has a hole with the items that describe the component, and their slots belong to
this hole. -/
theorem exists_describes (h : S.IsCellular) (brane : Fin S.holes → Circle → L) (x : S.carrier) :
    ∃ i, S.coords.point i ∈ connectedComponent x ∧ ∃ l,
      Describes S (number S ∘ .inl) brane i l ∧ l.slots.Nodup ∧ ∀ a ∈ l.slots, a ∈ numbers S i := by
  obtain ⟨i, -, hi⟩ := exists_free_hole S x
  have hinj : Function.Injective (number S ∘ .inl) := number_injective.comp Sum.inl_injective
  have hs {i s} (h : (place S s).1 = i) : number S (.inl s) ∈ numbers S i := ⟨_, h, rfl⟩
  have hb (i b) : number S (.inr (i, b)) ∈ numbers S i := ⟨_, rfl, rfl⟩
  have hne (i) : number S (.inr (i, false)) ≠ number S (.inr (i, true)) := fun h => by
    simpa using number_injective h
  obtain ⟨hg, h1 | ⟨⟨_, ⟨c, rfl⟩, hc⟩, hann⟩ | hex⟩ := h i
  · have hd : BoundsDisc S.coords i := ⟨hg, fun j hj =>
      congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 h1).1.elim ⟨j, hj⟩
        ⟨i, mem_connectedComponent⟩)⟩
    obtain ⟨- | ⟨s, w⟩, hw⟩ := exists_isRim S i 1
    · exact ⟨i, hi, _, .freeDisc hd hw, by simp [CellList.slots, CellItem.word]⟩
    · refine ⟨i, hi, _, .disc hd hw, ?_⟩
      have e : CellList.slots (α := α) (β := β)
          [.disc ((s :: w).map (letter S (number S ∘ .inl) brane))] =
            (s :: w).map (number S ∘ .inl) := by
        simp [CellList.slots, CellItem.word, letter, Function.comp_def]
      rw [e]
      exact ⟨hw.nodup.map hinj, fun a ha => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        exact hs ((hw.2 t).1 ht)⟩
  · have key {A B : Set S.carrier} (e : A = B) (hA : RiemannSurface.IsAnnulusOfModulus
        (⟨interior (A ∩ S.coords.surface), isOpen_interior⟩ : TopologicalSpace.Opens S.carrier) 1) :
        RiemannSurface.IsAnnulusOfModulus
          (⟨interior (B ∩ S.coords.surface), isOpen_interior⟩ : TopologicalSpace.Opens S.carrier)
            1 := e ▸ hA
    obtain ⟨i', ζ, hcut⟩ := exists_isCutEnd (key (connectedComponent_eq hc) hann)
    have hi' : S.coords.point i' ∈ connectedComponent x := by
      rw [connectedComponent_eq hi, connectedComponent_eq hc,
        ← connectedComponent_eq ((hcut.1 _).2 (.inr rfl))]
      exact mem_connectedComponent
    obtain ⟨w, hw⟩ := exists_isRim S i' ζ
    by_cases hζ : (i', ζ) ∈ range (place S)
    · obtain ⟨s, hs'⟩ := hζ
      obtain ⟨w, rfl⟩ := hw.exists_cons hs'
      refine ⟨i', hi', _, .annulus hcut hw (congrArg Prod.snd hs'), ?_⟩
      have e : CellList.slots (α := α) (β := β)
          [.annulus c ((s :: w).map (letter S (number S ∘ .inl) brane))] =
            (s :: w).map (number S ∘ .inl) := by
        simp [CellList.slots, CellItem.word, letter, Function.comp_def]
      rw [e]
      exact ⟨hw.nodup.map hinj, fun a ha => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        exact hs ((hw.2 t).1 ht)⟩
    · refine ⟨i', hi', _, .freeAnnulus hcut hw hζ (.inl rfl)
        (a := number S (.inr (i', false))) (b := number S (.inr (i', true))), ?_⟩
      have e : CellList.slots (α := α) (β := β) [.annulus c ((number S (.inr (i', false)),
          some (brane i' ζ)) :: w.map (letter S (number S ∘ .inl) brane)),
          .edge (number S (.inr (i', false))) (number S (.inr (i', true))),
          .disc [(number S (.inr (i', true)), some (brane i' ζ))]] =
            (.inr (i', false) :: (w.map .inl ++ [.inr (i', true)])).map (number S) := by
        simp [CellList.slots, CellItem.word, letter, Function.comp_def]
      rw [e]
      refine ⟨List.Nodup.map number_injective ?_, fun a ha => ?_⟩
      · simp [List.nodup_append, hw.nodup.map Sum.inl_injective]
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at ht
        obtain rfl | ⟨s, hs', rfl⟩ | rfl := ht
        exacts [hb i' _, hs ((hw.2 s).1 hs'), hb i' _]
  · obtain ⟨⟨j, hj⟩, ⟨k, hk⟩, hjk, -⟩ := Nat.card_eq_two_iff.1 hex.2.1
    obtain ⟨j, hij, hj⟩ : ∃ j ≠ i, S.coords.point j ∈ connectedComponent (S.coords.point i) := by
      by_cases hji : j = i
      · exact ⟨k, fun hki => hjk (Subtype.ext (hji.trans hki.symm)), hk⟩
      · exact ⟨j, hji, hj⟩
    refine ⟨i, hi, _, .exceptional hex hij hj (.inl rfl)
      (a := number S (.inr (i, false))) (b := number S (.inr (i, true))), ?_, ?_⟩
    · simpa [CellList.slots, CellItem.word] using hne i
    · simpa [CellList.slots, CellItem.word] using ⟨hb i false, hb i true⟩

/-- **Every surface made of discs and annuli is presented by a list.** -/
theorem exists_presents (h : S.IsCellular) : ∃ l, Presents S l := by
  classical
  have hafter (i ζ) : ∃ l, i ∉ range S.closedOut → After (fun η => S.label (i, η)) ζ l := by
    by_cases hi : i ∈ range S.closedOut
    · exact ⟨S.label (i, ζ), fun h => absurd hi h⟩
    · obtain ⟨l, hl⟩ := exists_after (eventually_label S hi ζ)
      exact ⟨l, fun _ => hl⟩
  choose brane hbrane using hafter
  choose f hf items hitems hnodup hmem using fun κ : ConnectedComponents S.carrier =>
    exists_describes h brane κ.out
  let c : Fin S.holes → ConnectedComponents S.carrier := fun i => .mk (S.coords.point i)
  have hcf (κ) : c (f κ) = κ :=
    (ConnectedComponents.coe_eq_coe'.2 (hf κ)).trans (Quotient.out_eq κ)
  let hole : Finset (Fin S.holes) := Finset.univ.filter (· ∈ range f)
  let slot : Special S → ℕ := number S ∘ .inl
  let edge (k : Fin S.nodes) : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
    (Fin β.numOpen) := .edge (slot (.inr (.inr (k, true)))) (slot (.inr (.inr (k, false))))
  let l : CellList α β := hole.toList.flatMap (items ∘ c) ++ (List.finRange _).map edge ++
    (List.finRange _).map (fun o => .openIn o (slot (.inl o))) ++
      (List.finRange _).map fun o => .openOut o (slot (.inr (.inl o)))
  refine ⟨l, ⟨slot, brane, hole, items ∘ c, edge, ?_, fun i hi ζ => hbrane i ζ hi, fun x => ?_,
    fun i hi => ?_, fun k => .inl rfl, ?_⟩⟩
  · have e : l.slots = hole.toList.flatMap fun i => CellList.slots (items (c i)) := by
      simp [l, edge, CellList.slots, CellItem.word, List.flatMap_map, List.map_flatMap,
        List.flatMap_assoc]
    rw [e, List.nodup_flatMap]
    refine ⟨fun i _ => hnodup _, hole.nodup_toList.imp_of_mem fun hi hj hij => ?_⟩
    obtain ⟨κ, rfl⟩ := (Finset.mem_filter.1 (Finset.mem_toList.1 hi)).2
    obtain ⟨κ', rfl⟩ := (Finset.mem_filter.1 (Finset.mem_toList.1 hj)).2
    simp only [Function.onFun, hcf]
    exact fun a ha ha' => disjoint_left.1 (disjoint_numbers hij) (hmem κ a ha) (hmem κ' a ha')
  · refine ⟨f (.mk x), ⟨by simp [hole], ConnectedComponents.coe_eq_coe'.1 (hcf _)⟩, ?_⟩
    rintro i ⟨hi, hix⟩
    obtain ⟨κ, rfl⟩ := (Finset.mem_filter.1 hi).2
    exact congrArg f ((hcf κ).symm.trans (ConnectedComponents.coe_eq_coe'.2 hix))
  · obtain ⟨κ, rfl⟩ := (Finset.mem_filter.1 hi).2
    rw [Function.comp_apply, hcf κ]
    exact hitems κ
  · simp only [l, ← Multiset.coe_add, sum_singleton, ← Multiset.coe_bind, Finset.coe_toList]
    rfl

end FurtherNotions.SurfaceStrata
