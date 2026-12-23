/-
The chains of surfaces with a rim, up to quasi-isomorphism.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.CutRim
import Canon.Lemmas.FurtherNotions.CircleCap.Edge
import Canon.Lemmas.FurtherNotions.CircleCap.Matching
import Canon.Lemmas.FurtherNotions.CircleCap.Rank
import Canon.Lemmas.FurtherNotions.CircleCap.Rename

/-!
# The chains of surfaces with a rim

The surfaces with an interval alone on its boundary circle are paired by the edge near that circle.
So a complex that contains those without partner, up to those where the edge is missing, is
quasi-isomorphic to the chains of all surfaces with a rim.

## Main definitions

* `FurtherNotions.CircleCap.IsKept`: properties of surfaces to which the pairing restricts.

## Main results

* `FurtherNotions.CircleCap.isPairing_hasRim`: the pairing.
* `FurtherNotions.CircleCap.isHomologyIso_rimChains`: the quasi-isomorphism.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization ChainFactorization.CellItem FurtherTheory.Costello List
open ChainFactorization.CellList (boundaryChain)

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {o : Fin β.numOpen} {T : CellList α β → Prop} {l : CellList α β} {s : ℕ}

/-- Renaming the slots keeps stability. -/
theorem isStable_map_slots (hl : l.IsNodal) (hs : l.IsStable) (f : Perm ℕ) :
    CellList.IsStable (l.map (mapSlots f) : CellList α β) := by
  rw [isStable_iff (hl.map_slots f)]
  rintro ⟨a, t, y, hp⟩
  exact (isStable_iff hl).1 hs ⟨_, _, _, map_mapSlots_symm f l ▸ hp.rename f.symm⟩

/-- Rims after renaming. -/
theorem HasRim.rename (h : HasRim l o s) (f : Perm ℕ) : HasRim (l.map (mapSlots f)) o (f s) where
  isNodal := h.isNodal.map_slots f
  isStable := isStable_map_slots h.isNodal h.isStable f
  openOut_mem := List.mem_map.2 ⟨_, h.openOut_mem, rfl⟩
  isAlone := h.isAlone.rename (next_map l f) (opposite_map l f)

/-- Discs joined to another disc by an edge are no strips. -/
theorem next_next_ne (hl : l.IsNodal) (hs : l.IsStable) (hβ : β.numClosed = 0) {a : ℕ}
    (ha : ¬ l.next.SameCycle a (l.opposite a)) : l.next (l.next a) ≠ a := by
  obtain ⟨la, lb, x, x', y, y', A, B, R, h⟩ := exists_isSame_edge (K := ℤ) (d := 0) hl hs hβ ha
  have hn := h.right.nodup_slots
  have hD : disc ((a, la) :: x :: x' :: A) ∈
      joined a (l.opposite a) la lb (x :: x' :: A) (y :: y' :: B) R := by simp
  rw [← h.next_eq, CellList.next_of_infix hn hD (.refl _) (infix_double (A := []) rfl),
    CellList.next_of_infix hn hD (.refl _) (infix_double (A := [(a, la)]) rfl)]
  rintro rfl
  simp [CellList.slots, word] at hn

variable (K d) in
/-- A property of surfaces that does not change when a disc is cut, and that does not change either
when the edge of the pairing is taken out. -/
structure IsKept (o : Fin β.numOpen) (T : CellList α β → Prop) : Prop where
  of_isSame {l l' : CellList α β} (h : IsSame K d l l') (hl : T l) : T l'
  rename {l : CellList α β} {s : ℕ} (f : Perm ℕ) (h : HasRim l o s) (hl : T l) :
    T (l.map (mapSlots f))
  cut {s p q : ℕ} {lp lq : Option L} {A B : List (ℕ × Option L)} {R : CellList α β}
    (hA : 2 ≤ A.length) (hB : 2 ≤ B.length) (h : HasRim (joined p q lp lq A B R) o s)
    (hl : T (disc (A ++ B) :: R)) : T (joined p q lp lq A B R)
  merge {s p q : ℕ} {lp lq : Option L} {A B : List (ℕ × Option L)} {R : CellList α β}
    (hA : 2 ≤ A.length) (hB : 2 ≤ B.length) (h : HasRim (joined p q lp lq A B R) o s)
    (hp : IsPresent (joined p q lp lq A B R).next (joined p q lp lq A B R).opposite s p)
    (hl : T (joined p q lp lq A B R)) : T (disc (A ++ B) :: R)

omit [CharZero K] in
/-- All surfaces. -/
theorem isKept_true (o : Fin β.numOpen) : IsKept K d o fun _ : CellList α β => True where
  of_isSame _ _ := trivial
  rename _ _ _ := trivial
  cut _ _ _ _ := trivial
  merge _ _ _ _ _ := trivial

/-- The slot of a rim is no end of an edge. -/
theorem HasRim.ne_of_isChord {σ τ : Perm ℕ} {p q b c : ℕ} (h : HasRim l o s)
    (hC : IsChord σ τ l.next l.opposite p q b c) : s ≠ p ∧ s ≠ q := by
  have hs := h.isAlone.opposite_self
  exact ⟨fun e => hC.ne'.1 (by rw [← hC.opposite_p, ← e, hs]),
    fun e => hC.ne'.1 (by rw [← hC.opposite_q, ← e, hs])⟩

omit [CharZero K] in
/-- The surfaces without the edge of the pairing. -/
theorem pivotChains_sup_criticalChains : pivotChains K d o T ⊔ criticalChains K d o T =
    chainsOf K d fun l s => (HasRim l o s ∧ T l) ∧ ∀ r, ¬ IsPresent l.next l.opposite s r := by
  refine le_antisymm (sup_le (chainsOf_le_iff.2 fun l s hl => ?_)
    (chainsOf_le_iff.2 fun l s hl => ?_)) (chainsOf_le_iff.2 fun l s hl => ?_)
  · obtain ⟨hl, b, c, hv⟩ := hl
    exact chainClass_mem_chainsOf ⟨hl, fun r => hv.not_isPresent⟩
  · exact chainClass_mem_chainsOf ⟨hl.1, fun r => hl.2.not_isPresent⟩
  · rcases hl.1.1.isAlone.cases (opposite_opposite hl.1.1.isNodal) (exists_next_pow_eq l)
      (exists_walk_pow_eq hl.1.1.isNodal) with ⟨r, hr⟩ | hc | hv
    · exact absurd hr (hl.2 r)
    · exact Submodule.mem_sup_right (chainClass_mem_chainsOf ⟨hl.1, hc⟩)
    · exact Submodule.mem_sup_left (chainClass_mem_chainsOf ⟨hl.1, hv⟩)

omit [CharZero K] in
/-- They have a rim. -/
theorem pivotChains_sup_le : pivotChains K d o T ⊔ criticalChains K d o T ≤ rimChains K d o T :=
  sup_le (chainsOf_and_le _) (chainsOf_and_le _)

variable (hT : IsKept K d o T) (hβ : β.numClosed = 0)

include hT hβ

omit [CharZero K] in
/-- **The pairing at a rim.** -/
theorem isPairing_hasRim : IsPairing K d (fun (l : CellList α β) s => HasRim l o s ∧ T l)
    (fun l s r => IsPresent l.next l.opposite s r)
    (fun l s b c => IsPivot l.next l.opposite s b c) fun l s => rank l.next l.opposite s where
  isNodal hl := hl.1.isNodal
  isStable hl := hl.1.isStable
  marking_unique hl hl' := hl.1.isNodal.openOut_inj hl.1.openOut_mem hl'.1.openOut_mem
  of_isSame h hl := ⟨hl.1.of_isSame h, hT.of_isSame h hl.2⟩
  rename f hl := ⟨hl.1.rename f, hT.rename f hl.1 hl.2⟩
  edge_of_isSame h _ hr := by rwa [h.next_eq, h.opposite_eq]
  edge_rename f _ hr := hr.rename (next_map _ f) (opposite_map _ f)
  edge_unique _ hr hr' := hr.unique hr'
  not_sameCycle hl hr := hr.not_sameCycle_opposite hl.1.isAlone (opposite_opposite hl.1.isNodal)
  missing_of_isSame h _ hv := by rwa [h.next_eq, h.opposite_eq]
  sameCycle _ hv := hv.sameCycle.1
  corners_ne hl hv := ⟨hv.ne hl.1.isAlone.opposite_self (opposite_opposite hl.1.isNodal)
    fun _ => next_next_ne hl.1.isNodal hl.1.isStable hβ, hv.sameCycle.2⟩
  mem_cut hA hB h hl := by
    obtain ⟨x, x', A, rfl⟩ := exists_eq_cons_cons hA
    obtain ⟨y, y', B, rfl⟩ := exists_eq_cons_cons hB
    have h' := (hasRim_cut_iff h).2 hl.1
    exact ⟨h', hT.cut (by simp) (by simp) h' hl.2⟩
  mem_merge hA hB h hp := by
    obtain ⟨x, x', A, rfl⟩ := exists_eq_cons_cons hA
    obtain ⟨y, y', B, rfl⟩ := exists_eq_cons_cons hB
    exact ⟨(hasRim_cut_iff h.1.isNodal).1 h.1, hT.merge (by simp) (by simp) h.1 hp h.2⟩
  missing_iff hl ht h := by
    obtain ⟨h₁, h₂⟩ := ht.1.ne_of_isChord h
    exact ⟨fun hv => hv.isPresent h hl.1.isAlone.opposite_self h₁ h₂, fun hr => hr.isPivot h
      hl.1.isAlone (exists_next_pow_eq _) (exists_walk_pow_eq hl.1.isNodal) h₁ h₂⟩
  rank_lt hl hv ht h hbc hcb hr hl' hv' h' := by
    obtain ⟨h₁, h₂⟩ := ht.1.ne_of_isChord h
    obtain ⟨h₃, h₄⟩ := ht.1.ne_of_isChord h'
    exact hv.rank_lt (opposite_opposite hl.1.isNodal) hl.1.isAlone.opposite_self h h₁ h₂ hbc hcb
      hr h' h₃ h₄ hv' (finite_rim ht.1.isNodal _) (finite_next _ _)

/-- **The surfaces with a partner cancel**: an injective chain map, up to the sign `ε`, whose image
is generated by the surfaces without partner, up to those where the edge of the pairing is missing,
is a quasi-isomorphism to the chains of the surfaces with a rim. -/
theorem isHomologyIso_rimChains {N : Type*} [AddCommGroup N] [Module K N] {dN : N →ₗ[K] N}
    {ι : N →ₗ[K] SurfaceChains K d α β} (ε : ℤˣ)
    (hι : ∀ x, ι (dN x) = (((ε : ℤ) : K) • boundaryChain K d α β) (ι x))
    (hi : Function.Injective ι) (hr : ∀ x, ι x ∈ pivotChains K d o T ⊔ criticalChains K d o T)
    (hc : criticalChains K d o T ≤ pivotChains K d o T ⊔ LinearMap.range ι) :
    IsHomologyIso dN ((((ε : ℤ) : K) • boundaryChain K d α β).restrict fun _ hx =>
        (rimChains K d o T).smul_mem _ ((isPairing_hasRim hT hβ).boundary_mem_chainsOf hβ hx))
      (ι.codRestrict (rimChains K d o T) fun x => pivotChains_sup_le (hr x)) := by
  refine (isPairing_hasRim hT hβ).isHomologyIso hβ ε hι hi (fun x => ?_) ?_
  · rw [← pivotChains_sup_criticalChains]
    exact hr x
  · rw [← pivotChains_sup_criticalChains]
    exact sup_le le_sup_left hc

end FurtherNotions.CircleCap

end
