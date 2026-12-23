/-
The surfaces of two colours in Khovanov's foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovStackColouring

/-!
# The surfaces of two colours

In a coloured foam between two webs every point lies in two of the three surfaces of two colours,
and the points of the singular curves in all three.  So the Euler characteristics of these surfaces
add up to twice that of the foam and the number of singular curves that end in the webs.

## Main results

* `KhovanovFoam.Foam.sum_eulerChar_pairSurface`: the sum.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

/-- Objects lie over points.  If over the points of `M` there are objects of all three colours and
over any other point only objects of one colour, the points under two colours are twice all points
and those of `M`. -/
theorem card_pairs {S β : Type*} [Fintype S] [DecidableEq β] (f : S → β) (k : S → Fin 3)
    {M : Finset β} (hM : ∀ x ∈ M, ∀ i, ∃ s, f s = x ∧ k s = i)
    (hM' : ∀ s s', f s = f s' → k s ≠ k s' → f s ∈ M) :
    ((Finset.univ.filter fun s => k s = 0 ∨ k s = 1).image f).card +
        ((Finset.univ.filter fun s => k s = 0 ∨ k s = 2).image f).card +
        ((Finset.univ.filter fun s => k s = 1 ∨ k s = 2).image f).card =
      2 * (Finset.univ.image f).card + M.card := by
  classical
  have hf : ∀ i j, (Finset.univ.filter fun s => k s = i ∨ k s = j).image f =
      (Finset.univ.image f).filter fun x => ∃ s, f s = x ∧ (k s = i ∨ k s = j) := fun i j => by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨s, h, hx⟩ => ⟨⟨s, hx⟩, s, hx, h⟩, fun ⟨_, s, hx, h⟩ => ⟨s, h, hx⟩⟩
  have hMf : M = (Finset.univ.image f).filter fun x => x ∈ M := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨let ⟨s, hs, _⟩ := hM x h 0; ⟨s, hs⟩, h⟩, And.right⟩
  rw [hf, hf, hf, hMf, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, mul_comm,
    ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
  by_cases h : f s ∈ M
  · have h3 : ∀ i j, ∃ s', f s' = f s ∧ (k s' = i ∨ k s' = j) := fun i j =>
      let ⟨s', hs, hk⟩ := hM _ h i
      ⟨s', hs, Or.inl hk⟩
    simp [h3, h]
  · have h3 : ∀ i j, (∃ s', f s' = f s ∧ (k s' = i ∨ k s' = j)) ↔ k s = i ∨ k s = j := fun i j => by
      refine ⟨fun ⟨s', hs, hk⟩ => ?_, fun hk => ⟨s, rfl, hk⟩⟩
      by_contra hne
      exact h (hM' s s' hs.symm fun e => hne (e ▸ hk))
    simp only [h3, h, if_false]
    have : k s = 0 ∨ k s = 1 ∨ k s = 2 := by omega
    rcases this with h | h | h <;> simp [h]

namespace Web

variable (Γ : Web)

open Classical in
/-- The points at which three segments of a web start. -/
noncomputable def sources : Finset (ℝ × ℝ) :=
  (Finset.univ.image Γ.tail).filter fun p => (Finset.univ.filter fun e => Γ.tail e = p).card = 3

open Classical in
/-- The points at which three segments of a web end. -/
noncomputable def sinks : Finset (ℝ × ℝ) :=
  (Finset.univ.image Γ.head).filter fun p => (Finset.univ.filter fun e => Γ.head e = p).card = 3

variable {Γ} in
theorem mem_sources {p : ℝ × ℝ} :
    p ∈ Γ.sources ↔ (open Classical in Finset.univ.filter fun e => Γ.tail e = p).card = 3 := by
  classical
  rw [sources, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  obtain ⟨e, he⟩ := Finset.card_pos.1 (h.symm ▸ Nat.succ_pos 2 :
    0 < (Finset.univ.filter fun e => Γ.tail e = p).card)
  exact Finset.mem_image.2 ⟨e, Finset.mem_univ e, (Finset.mem_filter.1 he).2⟩

variable {Γ} in
theorem mem_sinks {p : ℝ × ℝ} :
    p ∈ Γ.sinks ↔ (open Classical in Finset.univ.filter fun e => Γ.head e = p).card = 3 := by
  classical
  rw [sinks, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  obtain ⟨e, he⟩ := Finset.card_pos.1 (h.symm ▸ Nat.succ_pos 2 :
    0 < (Finset.univ.filter fun e => Γ.head e = p).card)
  exact Finset.mem_image.2 ⟨e, Finset.mem_univ e, (Finset.mem_filter.1 he).2⟩

/-- A web has as many sources as sinks, and its Euler characteristic is minus this number. -/
theorem card_sources : (Γ.sources.card : ℤ) = -Γ.eulerChar ∧
    (Γ.sinks.card : ℤ) = -Γ.eulerChar := by
  classical
  set P := Finset.univ.image Γ.tail ∪ Finset.univ.image Γ.head with hP
  have ht : Γ.numEdges = ∑ p ∈ P, (Finset.univ.filter fun e => Γ.tail e = p).card :=
    (Finset.card_fin _).symm.trans (Finset.card_eq_sum_card_fiberwise fun e _ =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hh : Γ.numEdges = ∑ p ∈ P, (Finset.univ.filter fun e => Γ.head e = p).card :=
    (Finset.card_fin _).symm.trans (Finset.card_eq_sum_card_fiberwise fun e _ =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hd : ∀ p ∈ P, (Finset.univ.filter fun e => Γ.head e = p).card +
      (Finset.univ.filter fun e => Γ.tail e = p).card ≠ 0 := fun p hp h => by
    simp only [Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨e, he, he'⟩ := Finset.mem_image.1 hp
    exacts [h.2 he he', h.1 he he']
  have hs : Γ.sources.card = ∑ p ∈ P,
      if (Finset.univ.filter fun e => Γ.tail e = p).card = 3 then 1 else 0 := by
    rw [← Finset.card_filter]
    refine congrArg Finset.card (Finset.ext fun p => ?_)
    rw [Finset.mem_filter, mem_sources, iff_and_self]
    exact fun h => Finset.mem_union_left _ (Finset.mem_filter.1 (mem_sources.2 h)).1
  have hs' : Γ.sinks.card = ∑ p ∈ P,
      if (Finset.univ.filter fun e => Γ.head e = p).card = 3 then 1 else 0 := by
    rw [← Finset.card_filter]
    refine congrArg Finset.card (Finset.ext fun p => ?_)
    rw [Finset.mem_filter, mem_sinks, iff_and_self]
    exact fun h => Finset.mem_union_right _ (Finset.mem_filter.1 (mem_sinks.2 h)).1
  have key : ∀ p ∈ P, 3 * (if (Finset.univ.filter fun e => Γ.tail e = p).card = 3 then 1 else 0) +
        3 = 2 * (Finset.univ.filter fun e => Γ.tail e = p).card +
          (Finset.univ.filter fun e => Γ.head e = p).card ∧
      3 * (if (Finset.univ.filter fun e => Γ.head e = p).card = 3 then 1 else 0) +
        3 = 2 * (Finset.univ.filter fun e => Γ.head e = p).card +
          (Finset.univ.filter fun e => Γ.tail e = p).card := fun p hp => by
    have h := Γ.degree p
    have h0 := hd p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    split_ifs <;> omega
  have k1 := Finset.sum_congr rfl fun p hp => (key p hp).1
  have k2 := Finset.sum_congr rfl fun p hp => (key p hp).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at k1 k2
  rw [← hs, ← ht, ← hh] at k1
  rw [← hs', ← ht, ← hh] at k2
  rw [eulerChar, ← hP]
  omega

end Web

namespace Foam

variable {Γ₀ Γ₁ : Web} (U : Foam Γ₀ Γ₁)

open Classical in
/-- The points where a singular edge ends and none starts lie over the sources of the top web and
the sinks of the bottom web. -/
theorem ends_sdiff_starts :
    (Finset.univ.filter (IsBinding U.vertex)).image (head U.vertex) \
        (Finset.univ.filter (IsBinding U.vertex)).image (tail U.vertex) =
      Γ₁.sources.image (fun p => (p, (1 : ℝ))) ∪ Γ₀.sinks.image fun p => (p, (0 : ℝ)) := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    not_exists, not_and, Finset.mem_union, Web.mem_sources, Web.mem_sinks]
  have hdeg : ∀ (Γ : Web) p,
      (3 ≤ (Finset.univ.filter fun e => Γ.tail e = p).card →
        (Finset.univ.filter fun e => Γ.tail e = p).card = 3 ∧
          (Finset.univ.filter fun e => Γ.head e = p).card = 0) ∧
      (3 ≤ (Finset.univ.filter fun e => Γ.head e = p).card →
        (Finset.univ.filter fun e => Γ.head e = p).card = 3 ∧
          (Finset.univ.filter fun e => Γ.tail e = p).card = 0) := fun Γ p => by
    have := Γ.degree p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this
    omega
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hno⟩
    by_cases h1 : (head U.vertex s).2 = 1
    · exact Or.inl ⟨_, ((hdeg _ _).1 (U.three_le_tail_top hs h1)).1, Prod.ext rfl h1.symm⟩
    by_cases h0 : (head U.vertex s).2 = 0
    · exact Or.inr ⟨_, ((hdeg _ _).2 (U.three_le_head_bottom hs h0)).1, Prod.ext rfl h0.symm⟩
    exfalso
    have h2 := U.isComplex.card_head_add (C := fun _ => True) (fun _ _ _ _ => Iff.rfl) hs hno
    obtain ⟨x, hx⟩ := Finset.card_pos.1 <| (Finset.card_pos.2 ⟨s, Finset.mem_filter.2
      ⟨mem_sidesAlong.2 rfl, trivial⟩⟩).trans_le ((Nat.le_add_left _ _).trans h2.le)
    obtain ⟨-, ⟨hx, -⟩, hb⟩ := Finset.mem_filter.1 hx
    rcases (U.isBetween.isBoundary_iff x).1 hb with h | h
    exacts [h0 (hx ▸ h.1), h1 (hx ▸ h.1)]
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · have h2 := U.isComplex.balance (C := fun _ => True) (fun _ _ _ _ => Iff.rfl) (p, 1)
      rw [U.card_tail_top (fun _ => True) rfl, U.card_head_top (fun _ => True) rfl] at h2
      simp only [and_true] at h2
      obtain ⟨h3, h4⟩ := (hdeg _ _).1 hp.ge
      obtain ⟨s, hs⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter fun s =>
        head U.vertex s = (p, 1) ∧ IsBinding U.vertex s).card by omega)
      refine ⟨⟨s, (Finset.mem_filter.1 hs).2.2, (Finset.mem_filter.1 hs).2.1⟩, fun s' hs' he => ?_⟩
      have := U.three_le_head_top hs' (by rw [he])
      rw [he] at this
      change 3 ≤ (Finset.univ.filter fun e => Γ₁.head e = p).card at this
      omega
    · have h2 := U.isComplex.balance (C := fun _ => True) (fun _ _ _ _ => Iff.rfl) (p, 0)
      rw [U.card_tail_bottom (fun _ => True) rfl, U.card_head_bottom (fun _ => True) rfl] at h2
      simp only [and_true] at h2
      obtain ⟨h3, h4⟩ := (hdeg _ _).2 hp.ge
      obtain ⟨s, hs⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter fun s =>
        head U.vertex s = (p, 0) ∧ IsBinding U.vertex s).card by omega)
      refine ⟨⟨s, (Finset.mem_filter.1 hs).2.2, (Finset.mem_filter.1 hs).2.1⟩, fun s' hs' he => ?_⟩
      have := U.three_le_tail_bottom hs' (by rw [he])
      rw [he] at this
      change 3 ≤ (Finset.univ.filter fun e => Γ₀.tail e = p).card at this
      omega

open Classical in
/-- The Euler characteristic of the union of the singular curves is minus that of the two webs. -/
theorem card_singular :
    (((Finset.univ.filter (IsBinding U.vertex)).image (tail U.vertex) ∪
        (Finset.univ.filter (IsBinding U.vertex)).image (head U.vertex)).card : ℤ) -
      ((Finset.univ.filter (IsBinding U.vertex)).image (edge U.vertex)).card =
    -Γ₀.eulerChar - Γ₁.eulerChar := by
  have hedge : ((Finset.univ.filter (IsBinding U.vertex)).image (edge U.vertex)).card =
      ((Finset.univ.filter (IsBinding U.vertex)).image (tail U.vertex)).card := by
    have h : ∀ s s', IsBinding U.vertex s → IsBinding U.vertex s' →
        (edge U.vertex s = edge U.vertex s' ↔ tail U.vertex s = tail U.vertex s') :=
      fun s s' hs hs' => ⟨fun h => U.isComplex.singular_parallel _ _ h hs', fun h => by
        rw [edge, edge, h, U.isComplex.singular_out s s' hs hs' h]⟩
    refine Finset.card_bij (fun e he => tail U.vertex (Finset.mem_image.1 he).choose) (fun e he =>
      Finset.mem_image_of_mem _ (Finset.mem_image.1 he).choose_spec.1) (fun e he e' he' hee => ?_)
      fun v hv => ?_
    · have k := (Finset.mem_image.1 he).choose_spec
      have k' := (Finset.mem_image.1 he').choose_spec
      rw [← k.2, ← k'.2]
      exact (h _ _ (Finset.mem_filter.1 k.1).2 (Finset.mem_filter.1 k'.1).2).2 hee
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
      have he := Finset.mem_image_of_mem (edge U.vertex) hs
      have k := (Finset.mem_image.1 he).choose_spec
      exact ⟨_, he, (h _ _ (Finset.mem_filter.1 k.1).2 (Finset.mem_filter.1 hs).2).1 k.2⟩
  have hd : Disjoint (Γ₁.sources.image fun p => (p, (1 : ℝ)))
      (Γ₀.sinks.image fun p => (p, (0 : ℝ))) :=
    Finset.disjoint_left.2 fun v hv hv' => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hv'
      exact zero_ne_one (congrArg Prod.snd hq)
  rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff,
    ends_sdiff_starts, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective Γ₁.sources fun _ _ h => congrArg Prod.fst h,
    Finset.card_image_of_injective Γ₀.sinks fun _ _ h => congrArg Prod.fst h, hedge]
  have h1 := Γ₁.card_sources.1
  have h0 := Γ₀.card_sources.2
  push_cast
  omega

/-- In a coloured foam between two webs the Euler characteristics of the surfaces of two colours add
up to twice that of the foam less those of the webs. -/
theorem sum_eulerChar_pairSurface {c : Fin U.numTriangles → Fin 3} (h : IsColouring U.vertex c) :
    GlFoam.eulerChar U.vertex (pairSurface c 0 1) + GlFoam.eulerChar U.vertex (pairSurface c 0 2) +
        GlFoam.eulerChar U.vertex (pairSurface c 1 2) =
      2 * GlFoam.eulerChar U.vertex Finset.univ - Γ₀.eulerChar - Γ₁.eulerChar := by
  classical
  have hthree : ∀ r, IsBinding U.vertex r → ∀ i, ∃ x, edge U.vertex x = edge U.vertex r ∧
      c x.1 = i := fun r hr i => by
    have hu : (sidesAlong U.vertex r).image (fun x => c x.1) = Finset.univ :=
      Finset.eq_univ_of_card _ <| by
        rw [Finset.card_image_of_injOn fun x hx y hy hxy => ?_,
          show (sidesAlong U.vertex r).card = 3 from hr, Fintype.card_fin]
        have hx' := mem_sidesAlong.1 hx
        have hy' := mem_sidesAlong.1 hy
        exact h.eq_of_isBinding (hx'.trans hy'.symm) ((isBinding_congr hy').2 hr) hxy
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.1 (hu ▸ Finset.mem_univ i)
    exact ⟨x, mem_sidesAlong.1 hx, hx'⟩
  have hV := card_pairs (tail U.vertex) (fun s => c s.1)
    (M := (Finset.univ.filter (IsBinding U.vertex)).image (tail U.vertex) ∪
      (Finset.univ.filter (IsBinding U.vertex)).image (head U.vertex))
    (fun v hv i => by
      rcases Finset.mem_union.1 hv with hv | hv <;> obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv <;>
        obtain ⟨x, hx, hi⟩ := hthree s (Finset.mem_filter.1 hs).2 i
      · exact ⟨x, U.isComplex.singular_parallel _ _ hx (Finset.mem_filter.1 hs).2, hi⟩
      · exact ⟨(x.1, x.2 + 1), U.isComplex.head_eq_of_isBinding hx (Finset.mem_filter.1 hs).2, hi⟩)
    fun s s' hs hne => by
      by_contra hno
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_exists, not_and] at hno
      exact hne (h.eq_of_corner_eq U.isComplex hs fun r hr => ⟨hno.1 r hr, hno.2 r hr⟩)
  have hE := card_pairs (edge U.vertex) (fun s => c s.1)
    (M := (Finset.univ.filter (IsBinding U.vertex)).image (edge U.vertex))
    (fun v hv i => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
      exact hthree s (Finset.mem_filter.1 hs).2 i)
    fun s s' hs hne => by
      have hss : s ≠ s' := fun e => hne (by rw [e])
      have h₂ := U.isComplex.sides_le s
      have h₃ : 1 < (sidesAlong U.vertex s).card :=
        Finset.one_lt_card.2 ⟨s, mem_sidesAlong.2 rfl, s', mem_sidesAlong.2 hs.symm, hss⟩
      have h₄ : (sidesAlong U.vertex s).card ≠ 2 := fun hr => hne ((h s s' hss hs.symm).1 hr).symm
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        show (sidesAlong U.vertex s).card = 3 by omega⟩)
  have hT := card_pairs id c (M := ∅) (fun _ hv => absurd hv (Finset.notMem_empty _))
    fun s s' hs hne => absurd (congrArg c hs) hne
  have hs := U.card_singular
  have himg : ∀ {β : Type} [DecidableEq β] (f : Fin U.numTriangles × Fin 3 → β) i j,
      (pairSurface c i j ×ˢ Finset.univ).image f =
        (Finset.univ.filter fun s : Fin U.numTriangles × Fin 3 => c s.1 = i ∨ c s.1 = j).image f :=
    fun f i j => by
      congr 1
      ext s
      simp [pairSurface]
  have hχ : ∀ i j, GlFoam.eulerChar U.vertex (pairSurface c i j) =
      ((Finset.univ.filter fun s : Fin U.numTriangles × Fin 3 =>
        c s.1 = i ∨ c s.1 = j).image (tail U.vertex)).card -
      ((Finset.univ.filter fun s : Fin U.numTriangles × Fin 3 =>
        c s.1 = i ∨ c s.1 = j).image (edge U.vertex)).card +
      (Finset.univ.filter fun t => c t = i ∨ c t = j).card := fun i j => by
    rw [← himg, ← himg]
    rfl
  have hχ' : GlFoam.eulerChar U.vertex Finset.univ = (Finset.univ.image (tail U.vertex)).card -
      (Finset.univ.image (edge U.vertex)).card + U.numTriangles := by
    rw [GlFoam.eulerChar, Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.image_id, Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hT
  rw [hχ, hχ, hχ, hχ']
  omega

end Foam

end KhovanovFoam
