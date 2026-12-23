/-
The foams between two ladders as a summand of decorations of identity webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.LadderDecomposition

/-!
# Foams between ladders are summands of decorations

Rungs move from one side of a foam to the other, ladders that sort their labels are invertible, and
every ladder between sorted labels splits into cups above caps.  So, up to relations, the group of
foams between two ladders is a direct summand of a finite sum of shifted groups of endomorphisms of
identity webs.

* `FurtherTheory.FreeFoam.Carries`: an additive map between groups of foams that respects degrees
  and relations.
* `FurtherTheory.FreeFoam.IsDecorationSummand`: the notion.
* `FurtherTheory.FreeFoam.isDecorationSummand`: it holds between all ladders.
-/

open PresentedBicategory FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.FreeFoam

variable {m : ℕ} {x y z x' : Option (Labels m)} {u v w u' v' p q Q Q' : List (Rung m)}
  {a b c : Cell m} {d e e' : ℤ}

/-- The map `F` carries the foams from `u` to `v` over `x` to foams from `u'` to `v'` over `x'`,
adds `e` to their degrees and keeps what vanishes by any relations. -/
structure Carries (F : Cell m →+ Cell m) (e : ℤ) (x : Option (Labels m)) (u v : List (Rung m))
    (x' : Option (Labels m)) (u' v' : List (Rung m)) : Prop where
  /-- The ends. -/
  mem_cells : ∀ {c}, c ∈ foamCells x u v → F c ∈ foamCells x' u' v'
  /-- The degrees. -/
  mem_degreePart : ∀ {c d}, c ∈ degreePart d → F c ∈ degreePart (d + e)
  /-- The relations. -/
  mem_ideal : ∀ {R c}, c ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod R x u v →
    F c ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod R x' u' v'

/-- One such map after another. -/
theorem Carries.comp {F G : Cell m →+ Cell m} {x'' : Option (Labels m)} {u'' v'' : List (Rung m)}
    (hG : Carries G e' x' u' v' x'' u'' v'') (hF : Carries F e x u v x' u' v') :
    Carries (G.comp F) (e + e') x u v x'' u'' v'' :=
  ⟨fun h => hG.mem_cells (hF.mem_cells h), fun h => mem_homogeneousPart_of_eq
    (hG.mem_degreePart (hF.mem_degreePart h)) (add_assoc _ _ _),
    fun h => hG.mem_ideal (hF.mem_ideal h)⟩

/-- A foam written between the rungs `p` and `q`, after the foam `a` and before the foam `b`. -/
def place (a : Cell m) (p q : List (Rung m)) (b : Cell m) : Cell m →+ Cell m :=
  (AddMonoidHom.mulRight b).comp
    ((AddMonoidHom.mulLeft a).comp (whisk (G := Gen m) ℤ p q).toRingHom.toAddMonoidHom)

/-- Its value. -/
theorem place_apply : place a p q b c = a * whisk ℤ p q c * b := rfl

/-- Placing a foam between others respects degrees and relations. -/
theorem carries_place {s t : List (Rung m)} (hq : wordAct Rung.act q x' = x)
    (hs : p ++ u ++ q = s) (ht : p ++ v ++ q = t) (ha : a ∈ cellsDeg x' u' s e)
    (hb : b ∈ cellsDeg x' t v' e') : Carries (place a p q b) (e + e') x u v x' u' v' := by
  subst hq hs ht
  exact ⟨fun h => mul_mem_cells (mul_mem_cells ha.1 (whisk_mem_cells p q h)) hb.1,
    fun h => mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart ha.2
      (whisk_mem_homogeneousPart p q h)) hb.2) (by ring),
    fun h => mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' ha.1 (whisk_mem_ideal p q h))
      hb.1⟩

/-- Up to relations, the group of foams from `u` to `v` over `x` is a direct summand of a finite
sum of shifted groups of endomorphisms of identity webs. -/
def IsDecorationSummand (x : Option (Labels m)) (u v : List (Rung m)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ℓ : ι → Labels m) (e : ι → ℤ) (F G : ι → Cell m →+ Cell m),
    (∀ i, Carries (F i) (e i) x u v (some (ℓ i)) [] []) ∧
    (∀ i, Carries (G i) (-e i) (some (ℓ i)) [] [] x u v) ∧
    ∀ c ∈ foamCells x u v, ∑ i, G i (F i c) - c ∈ foamIdeal x u v

/-- A summand of a finite sum of such groups is one. -/
theorem IsDecorationSummand.of_sum {κ : Type} [Fintype κ] {y : κ → Option (Labels m)}
    {s t : κ → List (Rung m)} {e : κ → ℤ} {F G : κ → Cell m →+ Cell m}
    (hF : ∀ k, Carries (F k) (e k) x u v (y k) (s k) (t k))
    (hG : ∀ k, Carries (G k) (-e k) (y k) (s k) (t k) x u v)
    (h : ∀ c ∈ foamCells x u v, ∑ k, G k (F k c) - c ∈ foamIdeal x u v)
    (hS : ∀ k, IsDecorationSummand (y k) (s k) (t k)) : IsDecorationSummand x u v := by
  choose ι hι ℓ e' F' G' hF' hG' h' using hS
  refine ⟨Σ k, ι k, inferInstance, fun i => ℓ i.1 i.2, fun i => e i.1 + e' i.1 i.2,
    fun i => (F' i.1 i.2).comp (F i.1), fun i => (G i.1).comp (G' i.1 i.2),
    fun i => (hF' i.1 i.2).comp (hF i.1), fun i => ?_, fun c hc => ?_⟩
  · have := (hG i.1).comp (hG' i.1 i.2)
    rwa [← neg_add_rev] at this
  rw [Fintype.sum_sigma]
  have e₁ : ∑ k, ∑ i, G k (G' k i (F' k i (F k c))) - ∑ k, G k (F k c) ∈ foamIdeal x u v := by
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← map_sum, ← map_sub]
    exact (hG k).mem_ideal (h' k _ ((hF k).mem_cells hc))
  have := add_mem e₁ (h c hc)
  rwa [sub_add_sub_cancel] at this

/-- A summand of such a group is one. -/
theorem IsDecorationSummand.of_retract {F G : Cell m →+ Cell m}
    (hS : IsDecorationSummand x' u' v') (hF : Carries F e x u v x' u' v')
    (hG : Carries G (-e) x' u' v' x u v)
    (h : ∀ c ∈ foamCells x u v, G (F c) - c ∈ foamIdeal x u v) :
    IsDecorationSummand x u v :=
  .of_sum (κ := Unit) (fun _ => hF) (fun _ => hG) (by simpa using h) fun _ => hS

/-- What vanishes is the empty sum. -/
theorem isDecorationSummand_of_le (h : foamCells x u v ≤ foamIdeal x u v) :
    IsDecorationSummand x u v :=
  ⟨Empty, inferInstance, nofun, nofun, nofun, nofun, nofun, nofun, fun c hc => by
    simpa using h hc⟩

/-- Endomorphisms of identity webs. -/
theorem isDecorationSummand_nil (ℓ : Labels m) : IsDecorationSummand (some ℓ) [] [] := by
  have h : Carries (.id (Cell m)) 0 (some ℓ) [] [] (some ℓ) [] [] :=
    ⟨id, fun h => by simpa using h, id⟩
  exact ⟨Unit, inferInstance, fun _ => ℓ, fun _ => 0, fun _ => .id _, fun _ => .id _, fun _ => h,
    fun _ => by simpa using h, by simp⟩

/-- Other foams before and after keep the labels below. -/
theorem carries_mul (ha : a ∈ cellsDeg x u' u e) (hb : b ∈ cellsDeg x v v' e') :
    Carries (place a [] [] b) (e + e') x u v x u' v' :=
  carries_place rfl (by simp) (by simp) ha hb

namespace IsDecorationSummand

/-- An isomorphic source. -/
theorem of_source_iso (hS : IsDecorationSummand x u' v) (h : LadderIso x u u') :
    IsDecorationSummand x u v := by
  obtain ⟨α, hα, β, hβ, h1, -⟩ := h
  refine hS.of_retract (carries_mul hβ (one_mem_cellsDeg x v))
    (by simpa using carries_mul hα (one_mem_cellsDeg x v)) fun c hc => ?_
  have h : (α * β - 1) * c ∈ foamIdeal x u v := mul_mem_ideal_of_mem_cells h1 hc
  simpa [place_apply, whisk_nil, sub_mul, mul_assoc] using h

/-- An isomorphic target. -/
theorem of_target_iso (hS : IsDecorationSummand x u v') (h : LadderIso x v v') :
    IsDecorationSummand x u v := by
  obtain ⟨α, hα, β, hβ, h1, -⟩ := h
  refine hS.of_retract (carries_mul (one_mem_cellsDeg x u) hα)
    (by simpa using carries_mul (one_mem_cellsDeg x u) hβ) fun c hc => ?_
  have h : c * (α * β - 1) ∈ foamIdeal x u v := mul_mem_ideal_of_mem_cells' hc h1
  simpa [place_apply, whisk_nil, mul_sub, mul_assoc] using h

/-- A source that splits. -/
theorem of_source_splits (hS : IsDecorationSummand x u' v) (h : SplitsTwo x u u') :
    IsDecorationSummand x u v := by
  obtain ⟨p, hp, q, hq, p', hp', q', hq', -, -, -, -, h5⟩ := h
  have h1 := one_mem_cellsDeg x v
  refine .of_sum (κ := Bool) (y := fun _ => x) (s := fun _ => u') (t := fun _ => v)
    (e := fun i => if i then -1 else 1)
    (F := fun i => place (if i then q else q') [] [] 1)
    (G := fun i => place (if i then p else p') [] [] 1) (fun i => ?_) (fun i => ?_)
    (fun c hc => ?_) fun _ => hS
  · cases i
    · simpa using carries_mul hq' h1
    · simpa using carries_mul hq h1
  · cases i
    · simpa using carries_mul hp' h1
    · simpa using carries_mul hp h1
  · have h : (p * q + p' * q' - 1) * c ∈ foamIdeal x u v := mul_mem_ideal_of_mem_cells h5 hc
    simpa [place_apply, whisk_nil, sub_mul, add_mul, mul_assoc] using h

/-- A target that splits. -/
theorem of_target_splits (hS : IsDecorationSummand x u v') (h : SplitsTwo x v v') :
    IsDecorationSummand x u v := by
  obtain ⟨p, hp, q, hq, p', hp', q', hq', -, -, -, -, h5⟩ := h
  have h1 := one_mem_cellsDeg x u
  refine .of_sum (κ := Bool) (y := fun _ => x) (s := fun _ => u) (t := fun _ => v')
    (e := fun i => if i then 1 else -1)
    (F := fun i => place 1 [] [] (if i then p else p'))
    (G := fun i => place 1 [] [] (if i then q else q')) (fun i => ?_) (fun i => ?_)
    (fun c hc => ?_) fun _ => hS
  · cases i
    · simpa using carries_mul h1 hp'
    · simpa using carries_mul h1 hp
  · cases i
    · simpa using carries_mul h1 hq'
    · simpa using carries_mul h1 hq
  · have h : c * (p * q + p' * q' - 1) ∈ foamIdeal x u v := mul_mem_ideal_of_mem_cells' hc h5
    simpa [place_apply, whisk_nil, mul_sub, mul_add, mul_assoc] using h

variable {α : Step m} {ℓ ℓ' : Labels m}

/-- A creation under a ladder. -/
theorem create_mem (hy : wordAct Rung.act u x = some ℓ) :
    foamCell x [] (.create α.reverse) u ∈
      cellsDeg x u (.single α.reverse :: .single α :: u) (unitShift α ℓ) := by
  refine foamCell_mem_cellsDeg rfl (by simp [Piece.cod]) fun ν hν => ?_
  obtain rfl : ℓ = ν := Option.some.inj (hy.symm.trans hν)
  rw [degree_create, α.target_reverse, α.source_reverse, unitShift]
  ring

/-- An annihilation under a ladder that ends as another one with a rung on top. -/
theorem annihilate_mem (hy : wordAct Rung.act u x = some ℓ)
    (h : wordAct Rung.act (.single α :: u) x = wordAct Rung.act v x) :
    foamCell x [] (.annihilate α) v ∈
      cellsDeg x (.single α :: .single α.reverse :: v) v (-unitShift α ℓ) := by
  refine foamCell_mem_cellsDeg (by simp [Piece.dom]) rfl fun ν hν => ?_
  rw [wordAct_cons, hy, hν] at h
  obtain ⟨e1, e2⟩ := act_single_data h
  rw [degree_annihilate, unitShift]
  omega

/-- Ladders with different ends have no foams between them. -/
theorem of_act_ne (h : wordAct Rung.act u x ≠ wordAct Rung.act v x) :
    IsDecorationSummand x u v :=
  isDecorationSummand_of_le fun c hc => by
    rw [eq_zero_of_mem_cells_of_wordAct_ne hc h]
    exact zero_mem _

/-- A rung on top of the source comes from the opposite one on top of the target. -/
theorem cons (hy : wordAct Rung.act u x = some ℓ)
    (hS : IsDecorationSummand x u (.single α.reverse :: v)) :
    IsDecorationSummand x (.single α :: u) v := by
  by_cases hact : wordAct Rung.act (.single α :: u) x = wordAct Rung.act v x
  swap
  · exact of_act_ne hact
  have hF := carries_place (u := .single α :: u) (v := v) (p := [.single α.reverse]) (q := [])
    rfl (by simp) (by simp) (create_mem (α := α) hy) (one_mem_cellsDeg x (.single α.reverse :: v))
  have hG := carries_place (u := u) (v := .single α.reverse :: v) (p := [.single α]) (q := [])
    rfl (by simp) (by simp) (one_mem_cellsDeg x (.single α :: u)) (annihilate_mem hy hact)
  refine hS.of_retract hF (by simpa using hG) fun c hc => ?_
  rw [place_apply, place_apply, one_mul, mul_one]
  exact topMateBack_topMate hc

/-- A rung on top of the target comes from the opposite one on top of the source. -/
theorem uncons (hy : wordAct Rung.act u x = some ℓ)
    (hS : IsDecorationSummand x (.single α :: u) v) :
    IsDecorationSummand x u (.single α.reverse :: v) := by
  by_cases hact : wordAct Rung.act (.single α :: u) x = wordAct Rung.act v x
  swap
  · refine of_act_ne fun h => hact ?_
    rw [hy, wordAct_cons] at h
    rcases hv : wordAct Rung.act v x with _ | ν
    · simp [hv] at h
    rw [hv] at h
    have := act_single_reverse h.symm
    rwa [Step.reverse_reverse, ← hy] at this
  have hF := carries_place (u := .single α :: u) (v := v) (p := [.single α.reverse]) (q := [])
    rfl (by simp) (by simp) (create_mem (α := α) hy) (one_mem_cellsDeg x (.single α.reverse :: v))
  have hG := carries_place (u := u) (v := .single α.reverse :: v) (p := [.single α]) (q := [])
    rfl (by simp) (by simp) (one_mem_cellsDeg x (.single α :: u)) (annihilate_mem hy hact)
  refine hS.of_retract hG (by simpa using hF) fun c hc => ?_
  rw [place_apply, place_apply, one_mul, mul_one]
  exact topMate_topMateBack hc

/-- A rung at the bottom of the source comes from the opposite one at the bottom of the target. -/
theorem concat (h : (Rung.single α).act (some ℓ) = some ℓ')
    (hS : IsDecorationSummand (some ℓ') u (v ++ [.single α.reverse])) :
    IsDecorationSummand (some ℓ) (u ++ [.single α]) v := by
  have hC : foamCell (some ℓ') u (.create α) [] ∈
      cellsDeg (some ℓ') u (u ++ [.single α] ++ [.single α.reverse]) (-unitShift α ℓ) := by
    refine foamCell_mem_cellsDeg (by simp [Piece.dom]) (by simp [Piece.cod]) fun ν hν => ?_
    obtain rfl : ℓ' = ν := Option.some.inj hν
    obtain ⟨e1, e2⟩ := act_single_data h
    rw [degree_create, unitShift]
    omega
  have hA : foamCell (some ℓ) v (.annihilate α.reverse) [] ∈
      cellsDeg (some ℓ) (v ++ [.single α.reverse] ++ [.single α]) v (unitShift α ℓ) := by
    refine foamCell_mem_cellsDeg (by simp [Piece.dom]) (by simp [Piece.cod]) fun ν hν => ?_
    obtain rfl : ℓ = ν := Option.some.inj hν
    rw [degree_annihilate, α.target_reverse, α.source_reverse, unitShift]
    ring
  have hq : wordAct Rung.act [.single α] (some ℓ) = some ℓ' := h
  have hF := carries_place (u := u ++ [.single α]) (v := v) (p := []) (q := [.single α.reverse])
    (act_below h) (by simp) (by simp) hC (one_mem_cellsDeg (some ℓ') (v ++ [.single α.reverse]))
  have hG := carries_place (u := u) (v := v ++ [.single α.reverse]) (p := []) (q := [.single α])
    hq (by simp) (by simp) (one_mem_cellsDeg (some ℓ) (u ++ [.single α])) hA
  refine hS.of_retract hF (by simpa using hG) fun c hc => ?_
  rw [place_apply, place_apply, one_mul, mul_one]
  exact bottomMateBack_bottomMate h hc

/-- Foams are a summand of their copies under an invertible ladder. -/
theorem of_whisk_left (h : InversePair y z Q Q') (hu : wordAct Rung.act u x = y)
    (hS : IsDecorationSummand x (Q ++ u) (Q ++ v)) : IsDecorationSummand x u v := by
  by_cases hv : wordAct Rung.act u x = wordAct Rung.act v x
  swap
  · exact of_act_ne hv
  replace hv := hv.symm.trans hu
  obtain ⟨α, hα, β, hβ, h1, h2⟩ := h.iso
  have hB := whisk_mem_cellsDeg (x := x) [] u (hu.symm ▸ hβ)
  have hA := whisk_mem_cellsDeg (x := x) [] u (hu.symm ▸ hα)
  have hB' := whisk_mem_cellsDeg (x := x) [] v (hv.symm ▸ hβ)
  have hA' := whisk_mem_cellsDeg (x := x) [] v (hv.symm ▸ hα)
  have i1 := whisk_mem_ideal (R := relations) (a := x) [] u (hu.symm ▸ h2)
  have i2 := whisk_mem_ideal (R := relations) (a := x) [] v (hv.symm ▸ h2)
  rw [map_sub, map_mul, map_one] at i1 i2
  simp only [List.nil_append] at hA hB hA' hB' i1 i2
  have hF := carries_place (x' := x) (u := u) (v := v) (p := Q) (q := []) rfl (by simp) (by simp)
    (one_mem_cellsDeg x (Q ++ u)) (one_mem_cellsDeg x (Q ++ v))
  have hG := carries_place (x' := x) (u := Q ++ u) (v := Q ++ v) (p := Q') (q := []) rfl
    (by simp) (by simp) hB hA'
  refine hS.of_retract hF (by simpa using hG) fun c hc => ?_
  have key := whisk_sub_conj_mem hu hα.1 hβ.1 h1 hc
  rw [place_apply, place_apply, one_mul, mul_one, whisk_whisk, List.append_nil]
  generalize PresentedBicategory.whisk ℤ [] u α = A, PresentedBicategory.whisk ℤ [] u β = B,
    PresentedBicategory.whisk ℤ [] v α = A', PresentedBicategory.whisk ℤ [] v β = B',
    PresentedBicategory.whisk ℤ (Q' ++ Q) [] c = W at *
  have e : B * W * A' - c =
      B * (W - A * c * B') * A' + (B * A - 1) * c * (B' * A') + c * (B' * A' - 1) := by
    noncomm_ring
  rw [e]
  exact add_mem (add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hB.1 key) hA'.1)
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells i1 hc) (mul_mem_cells hB'.1 hA'.1)))
    (mul_mem_ideal_of_mem_cells' hc i2)

/-- Foams are a summand of their copies over an invertible ladder. -/
theorem of_whisk_right (h : InversePair z x Q Q')
    (hS : IsDecorationSummand z (u ++ Q) (v ++ Q)) : IsDecorationSummand x u v := by
  obtain ⟨α, hα, β, hβ, h1, h2⟩ := h.iso'
  have hB := whisk_mem_cellsDeg (x := x) u [] hβ
  have hA := whisk_mem_cellsDeg (x := x) u [] hα
  have hB' := whisk_mem_cellsDeg (x := x) v [] hβ
  have hA' := whisk_mem_cellsDeg (x := x) v [] hα
  have i1 := whisk_mem_ideal (R := relations) (a := x) u [] h2
  have i2 := whisk_mem_ideal (R := relations) (a := x) v [] h2
  rw [map_sub, map_mul, map_one] at i1 i2
  simp only [List.append_nil] at hA hB hA' hB' i1 i2
  have hF := carries_place (x' := z) (u := u) (v := v) (p := []) (q := Q) h.act (by simp) (by simp)
    (one_mem_cellsDeg z (u ++ Q)) (one_mem_cellsDeg z (v ++ Q))
  have hG := carries_place (x' := x) (u := u ++ Q) (v := v ++ Q) (p := []) (q := Q') h.act'
    (by simp) (by simp) hB hA'
  refine hS.of_retract hF (by simpa using hG) fun c hc => ?_
  have key := whisk_sub_conj_mem' (wordAct_append_of_eq h.act' h.act) hα.1 hβ.1 h1 hc
  rw [place_apply, place_apply, one_mul, mul_one, whisk_whisk, List.append_nil]
  generalize PresentedBicategory.whisk ℤ u [] α = A, PresentedBicategory.whisk ℤ u [] β = B,
    PresentedBicategory.whisk ℤ v [] α = A', PresentedBicategory.whisk ℤ v [] β = B',
    PresentedBicategory.whisk ℤ [] (Q ++ Q') c = W at *
  have e : B * W * A' - c =
      B * (W - A * c * B') * A' + (B * A - 1) * c * (B' * A') + c * (B' * A' - 1) := by
    noncomm_ring
  rw [e]
  exact add_mem (add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hB.1 key) hA'.1)
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells i1 hc) (mul_mem_cells hB'.1 hA'.1)))
    (mul_mem_ideal_of_mem_cells' hc i2)

/-- An invertible ladder on top of the source comes from its inverse on top of the target. -/
theorem append_left (h : InversePair y z Q Q') (hu : wordAct Rung.act u x = y)
    (hS : IsDecorationSummand x u (Q' ++ v)) : IsDecorationSummand x (Q ++ u) v :=
  of_whisk_left h.symm (wordAct_append_of_eq hu h.act)
    (hS.of_source_iso (by simpa using h.iso.whisk_right u hu))

/-- An invertible ladder on top of the target comes from its inverse on top of the source. -/
theorem unappend_left (h : InversePair y z Q Q') (hu : wordAct Rung.act u x = y)
    (hv : wordAct Rung.act v x = z) (hS : IsDecorationSummand x (Q ++ u) v) :
    IsDecorationSummand x u (Q' ++ v) :=
  of_whisk_left h hu (hS.of_target_iso (by simpa using h.iso'.whisk_right v hv))

/-- An invertible ladder below the source comes from its inverse below the target. -/
theorem append_right (h : InversePair z x Q Q') (hS : IsDecorationSummand x u (v ++ Q')) :
    IsDecorationSummand z (u ++ Q) v :=
  of_whisk_right h.symm (hS.of_source_iso (by simpa using h.iso'.whisk_left u))

end IsDecorationSummand

open IsDecorationSummand

variable {s t : Labels m} {S T : List (Rung m)}

/-- Foams between ladders of cups above caps. -/
theorem isDecorationSummand_normalLadder (hS : NormalLadder s t S) (hT : NormalLadder s t T) :
    IsDecorationSummand (some s) S T := by
  induction h : ones s + ones t using Nat.strong_induction_on generalizing s t S T with
  | _ n ih =>
    cases hS with
    | @cup _ t' C S hC hS =>
      have hlt : ones s + ones t' < n := by have := hC.ones_add_two; omega
      have h' : IsDecorationSummand (some s) S (C ++ T) := by
        rcases exists_push hT hC with ⟨N, hN, hi⟩ | ⟨N, hN, hsp, -⟩
        · exact (ih _ hlt hS hN rfl).of_target_iso hi
        · exact (ih _ hlt hS hN rfl).of_target_splits hsp
      obtain ⟨_, -, i, Q, h1, h2, hQ, rfl, -⟩ := hC
      rw [revWord_append, revWord_singleton]
      refine cons (α := (upStep i).reverse)
        (wordAct_append_of_eq hS.act hQ.inversePair.act') ?_
      rw [Step.reverse_reverse]
      exact append_left hQ.inversePair.symm hS.act (by simpa using h')
    | caps hS =>
      cases hT with
      | @cup _ t' C T hC hT =>
        have hlt : ones s + ones t' < n := by have := hC.ones_add_two; omega
        have h' := ih _ hlt (.caps (hS.cap_top hC)) hT rfl
        obtain ⟨_, -, i, Q, h1, h2, hQ, rfl, -⟩ := hC
        rw [revWord_append, revWord_singleton]
        refine uncons (α := upStep i) hS.act ?_
        exact unappend_left hQ.inversePair
          (wordAct_append_of_eq (u := [_]) hS.act (act_single_melt h2 h1)) hT.act
          (by simpa using h')
      | caps hT =>
        cases hS with
        | nil hs =>
          cases hT with
          | nil _ => exact isDecorationSummand_nil s
          | @cons _ s' _ C w hC hw =>
            have h1 := hC.ones_add_two
            have h2 : ∀ {a b : Labels m} {v : List (Rung m)}, CapLadder a b v →
                ones b ≤ ones a := by
              intro a b v hv
              induction hv with
              | nil _ => rfl
              | cons hC _ ih => have := hC.ones_add_two; omega
            have := h2 hw
            omega
        | @cons _ s' _ C S hC hS =>
          have hlt : ones s' + ones t < n := by have := hC.ones_add_two; omega
          have h' : IsDecorationSummand (some s') S (T ++ revWord C) := by
            rcases exists_push_below hT hC with ⟨N, hN, hi⟩ | ⟨N, hN, hsp, -⟩
            · exact (ih _ hlt (.caps hS) hN rfl).of_target_iso hi
            · exact (ih _ hlt (.caps hS) (.caps hN) rfl).of_target_splits hsp
          obtain ⟨_, -, i, Q, h1, h2, hQ, rfl, -⟩ := hC
          rw [revWord_append, revWord_singleton, ← List.append_assoc] at h'
          rw [← List.append_assoc]
          exact concat (act_single_melt h2 h1) (append_right hQ.inversePair h')

/-- Foams to a ladder that reduces to cups above caps. -/
theorem IsDecorationSummand.of_target_reduces {w : List (Rung m)} (hw : Reduces s t w)
    (h : ∀ N, NormalLadder s t N → IsDecorationSummand (some s) u N) :
    IsDecorationSummand (some s) u w := by
  induction hw with
  | normal hN hi => exact (h _ hN).of_target_iso hi
  | split hsp _ ih => exact ih.of_target_splits hsp

/-- Foams from a ladder that reduces to cups above caps. -/
theorem IsDecorationSummand.of_source_reduces {w : List (Rung m)} (hw : Reduces s t w)
    (h : ∀ N, NormalLadder s t N → IsDecorationSummand (some s) N v) :
    IsDecorationSummand (some s) w v := by
  induction hw with
  | normal hN hi => exact (h _ hN).of_source_iso hi
  | split hsp _ ih => exact ih.of_source_splits hsp

/-- **Foams between all ladders** are a summand of decorations of identity webs. -/
theorem isDecorationSummand (x : Option (Labels m)) (u v : List (Rung m)) :
    IsDecorationSummand x u v := by
  by_cases huv : wordAct Rung.act u x = wordAct Rung.act v x
  swap
  · exact of_act_ne huv
  rcases hu : wordAct Rung.act u x with _ | ℓ'
  · exact isDecorationSummand_of_le fun c hc => mem_foamIdeal_of_none (Or.inl hu) hc
  rcases x with _ | ℓ
  · simp [wordAct_none] at hu
  obtain ⟨s, P, hP⟩ := exists_sorting ℓ
  obtain ⟨t, Q, hQ⟩ := exists_sorting ℓ'
  refine of_whisk_left hQ.inversePair hu (of_whisk_right hP.inversePair.symm ?_)
  exact of_source_reduces (exists_reduces hu hP hQ) fun N hN =>
    of_target_reduces (exists_reduces (huv.symm.trans hu) hP hQ) fun M hM =>
      isDecorationSummand_normalLadder hN hM

end FurtherTheory.FreeFoam
