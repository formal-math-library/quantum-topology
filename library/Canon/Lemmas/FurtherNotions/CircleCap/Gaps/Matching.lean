/-
Surfaces with several rims, up to quasi-isomorphism.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Gaps.Thin
import Canon.Lemmas.FurtherNotions.CircleCap.Matching
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Range

/-!
# Surfaces with several rims, up to quasi-isomorphism

The surfaces with several rims are paired by the edge that cuts off the first gap between the
corners on the rims.  So their chains are quasi-isomorphic to those of the surfaces without gaps.

## Main definitions

* `FurtherNotions.CircleCap.IsRimKind`: kinds of surfaces to which the pairing restricts.
* `FurtherNotions.CircleCap.IsMarked`: the slots of the rims.
* `FurtherNotions.CircleCap.thinChains`: the chains of the surfaces without gaps.

## Main results

* `FurtherNotions.CircleCap.isPairing_isMarked`: the pairing.
* `FurtherNotions.CircleCap.isHomologyIso_thinChains`: the quasi-isomorphism.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization ChainFactorization.CellItem List
open ChainFactorization.CellList (boundaryChain)

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {J : Set (Fin β.numOpen)} {T : CellList α β → Prop} {l : CellList α β} {s : J → ℕ}

/-- A kind of surfaces with the rims in `J` that does not change when a disc is cut, or when an edge
on one of the rims is taken out. -/
structure IsRimKind (J : Set (Fin β.numOpen)) (T : CellList α β → Prop) : Prop where
  isInvariant : IsInvariant T
  hasRims {l : CellList α β} (h : T l) : HasRims l J
  cut {l l' : CellList α β} {p q : ℕ} (hl : l.IsNodal) (h : IsContraction l l' p q) (h' : T l') :
    T l
  merge {l l' : CellList α β} {p q : ℕ} (hl : l.IsNodal) (h : IsContraction l l' p q)
    (hp : ∃ s ∈ outSlots l J, p ∈ rim l.next l.opposite s) (h' : T l) : T l'

/-- A stable surface of a kind with the outgoing intervals `i` at the slots `s i`. -/
structure IsMarked (T : CellList α β → Prop) (l : CellList α β) (s : J → ℕ) : Prop where
  isNodal : l.IsNodal
  isStable : l.IsStable
  openOut_mem : ∀ i : J, openOut i.1 (s i) ∈ l
  kind : T l

/-- The slots of the marking. -/
theorem IsMarked.range_eq (h : IsMarked T l s) : Set.range s = outSlots l J := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.2, h.openOut_mem i⟩
  · rintro ⟨o, ho, hx⟩
    exact ⟨⟨o, ho⟩, h.isNodal.openOut_inj (h.openOut_mem ⟨o, ho⟩) hx⟩

/-- The slots of the marking are no ends of edges. -/
theorem IsMarked.ne_of_isChord {σ τ : Perm ℕ} {p q b c : ℕ} (h : IsMarked T l s)
    (hC : IsChord σ τ l.next l.opposite p q b c) (i : J) : s i ≠ p ∧ s i ≠ q := by
  have hs := h.isNodal.opposite_eq_self (h.openOut_mem i) rfl
  exact ⟨fun e => hC.ne'.1 (by rw [← hC.opposite_p, ← e, hs]),
    fun e => hC.ne'.1 (by rw [← hC.opposite_q, ← e, hs])⟩

/-- There are finitely many corners on the rims. -/
theorem IsMarked.finite_rimCorners (h : IsMarked T l s) :
    (rimCorners l.next l.opposite s).Finite := by
  rw [show rimCorners l.next l.opposite s = ⋃ i, rim l.next l.opposite (s i) by
    ext; simp [rimCorners]]
  exact Set.finite_iUnion fun i => finite_rim h.isNodal _

variable (hT : IsRimKind J T)

include hT

omit [CharZero K] in
/-- **The pairing at several rims.** -/
theorem isPairing_isMarked : IsPairing K d (fun l (s : J → ℕ) => IsMarked T l s)
    (fun l s r => IsCutOff l.next l.opposite s r) (fun l s b c => IsUncut l.next l.opposite s b c)
    fun l s =>
      {x ∈ rimCorners l.next l.opposite s | l.next x ∈ rimCorners l.next l.opposite s}.ncard where
  isNodal hl := hl.isNodal
  isStable hl := hl.isStable
  marking_unique hl hl' :=
    funext fun i => hl.isNodal.openOut_inj (hl.openOut_mem i) (hl'.openOut_mem i)
  of_isSame h hl := ⟨h.right, h.isStable_iff.1 hl.isStable,
    fun i => (h.openOut_mem_iff _ _).1 (hl.openOut_mem i), hT.isInvariant.congr h.next_eq
      h.opposite_eq (fun o s => (h.openOut_mem_iff o s).symm)
      (fun o s => (h.openIn_mem_iff o s).symm) hl.kind⟩
  rename f hl := ⟨hl.isNodal.map_slots f, isStable_map_slots hl.isNodal hl.isStable f,
    fun i => List.mem_map.2 ⟨_, hl.openOut_mem i, rfl⟩,
    hT.isInvariant.map_slots hl.isNodal f hl.kind⟩
  edge_of_isSame h _ hr := by rwa [h.next_eq, h.opposite_eq]
  edge_rename f _ hr := hr.rename (next_map _ f) (opposite_map _ f)
  edge_unique _ hr hr' := hr.unique hr'
  not_sameCycle hl hr := hr.not_sameCycle (opposite_opposite hl.isNodal)
    fun i => hl.isNodal.opposite_eq_self (hl.openOut_mem i) rfl
  missing_of_isSame h _ hv := by rwa [h.next_eq, h.opposite_eq]
  sameCycle _ hv := hv.sameCycle.1
  corners_ne _ hv := hv.sameCycle.2
  mem_cut hA hB h hl := by
    have hT' := hT.cut h (isContraction_joined h) hl.kind
    obtain ⟨x, x', A, rfl⟩ := exists_eq_cons_cons hA
    obtain ⟨y, y', B, rfl⟩ := exists_eq_cons_cons hB
    exact ⟨h, (isStable_cut_iff h).2 hl.isStable, fun i => by simpa using hl.openOut_mem i, hT'⟩
  mem_merge hA hB h hp := by
    have hT' := hT.merge h.isNodal (isContraction_joined h.isNodal) (by
      rw [← h.range_eq, Set.exists_range_iff]
      exact hp.2.isFirst.prop) h.kind
    obtain ⟨x, x', A, rfl⟩ := exists_eq_cons_cons hA
    obtain ⟨y, y', B, rfl⟩ := exists_eq_cons_cons hB
    exact ⟨isNodal_merge h.isNodal, (isStable_cut_iff h.isNodal).1 h.isStable,
      fun i => by simpa using h.openOut_mem i, hT'⟩
  missing_iff hl ht h := isUncut_iff h (ht.ne_of_isChord h) (exists_next_pow_eq _)
    (exists_walk_pow_eq hl.isNodal)
  rank_lt hl hv ht h hbc hcb hr hl' hv' h' := hv.ncard_lt h (ht.ne_of_isChord h)
    (exists_next_pow_eq _) hbc hcb hr h' (ht.ne_of_isChord h') hv' hl.finite_rimCorners
    hl'.finite_rimCorners

/-- The first gap is cut off or not, or the ribbon graph is thin. -/
theorem IsMarked.cases (h : IsMarked T l s) : (∃ r, IsCutOff l.next l.opposite s r) ∨
    (∃ b c, IsUncut l.next l.opposite s b c) ∨
      IsThin l.next l.opposite (rimCorners l.next l.opposite s) := by
  by_cases hb : ∃ e b, IsGap l.next l.opposite (rimCorners l.next l.opposite s) e b
  · obtain ⟨e, b, hb⟩ := hb
    obtain ⟨e, he⟩ : ∃ e, IsFirstGap l.next l.opposite s e :=
      IsHead.exists_of_mem (exists_walk_pow_eq h.isNodal) hb.mem ⟨b, hb⟩
    obtain ⟨b, hb⟩ := he.prop
    by_cases hbe : l.next b = e
    · subst hbe
      exact .inl ⟨b, he, hb⟩
    · exact .inr (.inl ⟨b, e, he, hb, hbe⟩)
  · push Not at hb
    refine .inr (.inr (IsRims.isThin ?_ (opposite_opposite h.isNodal) (exists_next_pow_eq l) hb))
    rw [h.range_eq]
    exact hT.hasRims h.kind

variable (K d) in
omit hT in
/-- The chains of the stable surfaces of a kind in which every disc has at most one corner on the
rims, or two next to a boundary. -/
def thinChains (J : Set (Fin β.numOpen)) (T : CellList α β → Prop) :
    Submodule K (SurfaceChains K d α β) :=
  chainsOf K d fun l (s : J → ℕ) =>
    IsMarked T l s ∧ IsThin l.next l.opposite (rimCorners l.next l.opposite s)

variable (hβ : β.numClosed = 0)

include hβ

/-- **They are a subcomplex.** -/
theorem boundary_mem_thinChains {x : SurfaceChains K d α β} (hx : x ∈ thinChains K d J T) :
    boundaryChain K d α β x ∈ thinChains K d J T := by
  refine (chainsOf_le_iff (N := (thinChains K d J T).comap (boundaryChain K d α β))).2
    (fun l s hl => ?_) hx
  obtain ⟨p, q, hpq, hp, hq⟩ := exists_fresh l
  rw [Submodule.mem_comap]
  refine boundary_mem hl.1.isNodal hβ hpq hp hq fun pre post P B Q e hc => ?_
  subst e
  obtain ⟨h₁, _, _, _, _, -, -, h₂⟩ :=
    (isPairing_isMarked (K := K) (d := d) hT).exists_isChord hl.1 hpq hp hq hc
  exact chainClass_mem_chainsOf ⟨h₁, hl.2.cut h₂ (h₁.ne_of_isChord h₂)⟩

/-- **The surfaces with a partner cancel.** -/
theorem isHomologyIso_thinChains (ε : ℤˣ) {N S : Submodule K (SurfaceChains K d α β)}
    (hS : S = chainsOf K d fun l (s : J → ℕ) => IsMarked T l s) (hN : N = thinChains K d J T)
    (h₁ : ∀ x ∈ N, (((ε : ℤ) : K) • boundaryChain K d α β) x ∈ N)
    (h₂ : ∀ x ∈ S, (((ε : ℤ) : K) • boundaryChain K d α β) x ∈ S) (h : N ≤ S) :
    IsHomologyIso (LinearMap.restrict _ h₁) (LinearMap.restrict _ h₂) (Submodule.inclusion h) := by
  subst hS
  refine (isPairing_isMarked hT).isHomologyIso hβ (ι := N.subtype) ε (fun _ => rfl)
    N.subtype_injective (fun x => ?_) (chainsOf_le_iff.2 fun l s hl => ?_)
  · refine (chainsOf_le_iff.2 fun l s hl => ?_ : thinChains K d J T ≤ _) (hN ▸ x.2)
    exact chainClass_mem_chainsOf ⟨hl.1, fun r hr => hl.2.not_isGap hr.2⟩
  · rcases hl.1.cases hT with ⟨r, hr⟩ | hv | ht
    · exact absurd hr (hl.2 r)
    · exact Submodule.mem_sup_left (chainClass_mem_chainsOf ⟨hl.1, hv⟩)
    · rw [Submodule.range_subtype, hN]
      exact Submodule.mem_sup_right (chainClass_mem_chainsOf ⟨hl.1, ht⟩)

end FurtherNotions.CircleCap

end
