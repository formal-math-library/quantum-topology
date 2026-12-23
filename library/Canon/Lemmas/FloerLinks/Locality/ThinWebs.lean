/-
The segments of a web of thickness one that leave a set.
-/
import Canon.Lemmas.FloerLinks.Locality.Euler
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackLaws

/-!
# Webs of thickness one outside a set

In a web of thickness one a segment arrives and one leaves at each point, so the segments that
leave a set form circles and arcs, each arc starting where an inner segment ends.  So their ends
less their number, which is the Euler value of their union, is read off the inner segments.

## Main results

* `FloerLinks.Locality.not_isVertex_of_thin`: there is no vertex.
* `FloerLinks.Locality.hasEulerValue_segments`: the value of some segments.
* `FloerLinks.Locality.eulerOf_leaving`: **the segments that leave the set**.
* `FloerLinks.Locality.hasEulerValue_wallSurface`: the value of the strips over them.
-/

open GlFoam GlFoam.Triangulation FoamCat FloerLinks.OneLine Set

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {Γ : PlaneWeb} {U : Set (ℝ × ℝ)} {N : ℕ}

open Classical in
/-- As many segments arrive as leave. -/
theorem card_heads_eq_card_tails (h : ∀ e, Γ.thickness e = 1) (p : ℝ × ℝ) :
    (Finset.univ.filter fun e => Γ.head e = p).card =
      (Finset.univ.filter fun e => Γ.tail e = p).card := by
  simpa [h] using Γ.flow p

open Classical in
/-- One segment arrives at a point and one leaves. -/
theorem card_tails_le_one (h : ∀ e, Γ.thickness e = 1) (p : ℝ × ℝ) :
    (Finset.univ.filter fun e => Γ.tail e = p).card ≤ 1 ∧
      (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card =
        2 * (Finset.univ.filter fun e => Γ.tail e = p).card := by
  have hu : (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card =
      2 * (Finset.univ.filter fun e => Γ.tail e = p).card := by
    rw [Finset.filter_or, Finset.card_union_of_disjoint, card_heads_eq_card_tails h, two_mul]
    exact Finset.disjoint_filter.2 fun e _ h₁ h₂ => Γ.tail_ne_head e (h₁.trans h₂.symm)
  refine ⟨?_, hu⟩
  rcases (Finset.univ.filter fun e => Γ.tail e = p).eq_empty_or_nonempty with h₀ | ⟨e, he⟩
  · simp [h₀]
  · have := Γ.degree p (.inl ⟨e, (Finset.mem_filter.1 he).2⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega

/-- A web of thickness one has no vertex. -/
theorem not_isVertex_of_thin (h : ∀ e, Γ.thickness e = 1) (p : ℝ × ℝ) : ¬ Γ.IsVertex p := by
  classical
  intro hv
  obtain ⟨-, h₂⟩ := card_tails_le_one h p
  have hv' : (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card = 3 := by
    rw [PlaneWeb.IsVertex] at hv
    convert hv
  omega

open Classical in
/-- No two segments of thickness one start, or end, at one point. -/
theorem ends_injective_of_thin (h : ∀ e, Γ.thickness e = 1) :
    Function.Injective Γ.tail ∧ Function.Injective Γ.head := by
  refine ⟨fun e e' he => ?_, fun e e' he => ?_⟩
  · exact Finset.card_le_one.1 (card_tails_le_one h (Γ.tail e)).1 e (by simp) e' (by simp [he])
  · exact Finset.card_le_one.1
      ((card_heads_eq_card_tails h (Γ.head e)).trans_le (card_tails_le_one h _).1)
      e (by simp) e' (by simp [he])

open Classical in
/-- At an end of a segment of thickness one another begins, and conversely. -/
theorem exists_next_of_thin (h : ∀ e, Γ.thickness e = 1) (e : Fin Γ.numEdges) :
    (∃ f, Γ.tail f = Γ.head e) ∧ ∃ f, Γ.head f = Γ.tail e := by
  constructor
  · obtain ⟨f, hf⟩ : (Finset.univ.filter fun f => Γ.tail f = Γ.head e).Nonempty := by
      rw [← Finset.card_pos, ← card_heads_eq_card_tails h]
      exact Finset.card_pos.2 ⟨e, by simp⟩
    exact ⟨f, (Finset.mem_filter.1 hf).2⟩
  · obtain ⟨f, hf⟩ : (Finset.univ.filter fun f => Γ.head f = Γ.tail e).Nonempty := by
      rw [← Finset.card_pos, card_heads_eq_card_tails h]
      exact Finset.card_pos.2 ⟨e, by simp⟩
    exact ⟨f, (Finset.mem_filter.1 hf).2⟩

open Classical in
/-- **The value of some segments**: their ends less their number. -/
theorem hasEulerValue_segments (Γ : PlaneWeb) (S : Finset (Fin Γ.numEdges)) :
    HasEulerValue (⋃ e ∈ S, segment ℝ (Γ.tail e) (Γ.head e)) (Γ.eulerOf S) := by
  set P := S.image Γ.tail ∪ S.image Γ.head with hP
  set K₁ := P.image fun v => ({v} : Finset (ℝ × ℝ))
  set K₂ := S.image fun e => ({Γ.tail e, Γ.head e} : Finset (ℝ × ℝ))
  have hmem : ∀ c ∈ K₁ ∪ K₂, (∃ v ∈ P, c = {v}) ∨ ∃ e ∈ S, c = {Γ.tail e, Γ.head e} :=
      fun c hc => by
    rcases Finset.mem_union.1 hc with hc | hc <;> obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    exacts [.inl ⟨x, hx, rfl⟩, .inr ⟨x, hx, rfl⟩]
  have hend : ∀ e ∈ S, Γ.tail e ∈ P ∧ Γ.head e ∈ P := fun e he =>
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩
  have hP' : ∀ v ∈ P, ∃ e ∈ S, v = Γ.tail e ∨ v = Γ.head e := fun v hv => by
    rcases Finset.mem_union.1 hv with hv | hv <;> obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
    exacts [⟨e, he, .inl rfl⟩, ⟨e, he, .inr rfl⟩]
  have hpair : ∀ e, convexHull ℝ (({Γ.tail e, Γ.head e} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) =
      segment ℝ (Γ.tail e) (Γ.head e) := fun e => by
    rw [Finset.coe_pair, convexHull_pair]
  -- a point of two cells is one of their common corners, or they are one
  have hmeet : ∀ c ∈ K₁ ∪ K₂, ∀ d ∈ K₁ ∪ K₂, c ≠ d → ∀ x ∈ convexHull ℝ (c : Set (ℝ × ℝ)),
      x ∈ convexHull ℝ (d : Set (ℝ × ℝ)) → x ∈ c := by
    intro c hc d hd hne x hxc hxd
    rcases hmem c hc with ⟨v, -, rfl⟩ | ⟨e, -, rfl⟩
    · simpa using hxc
    rw [hpair] at hxc
    rcases hmem d hd with ⟨v, hv, rfl⟩ | ⟨e', -, rfl⟩
    · obtain rfl : x = v := by simpa using hxd
      obtain ⟨f, -, hf⟩ := hP' x hv
      rcases eq_or_ne e f with rfl | hef
      · simpa using hf
      · have hseg : x ∈ segment ℝ (Γ.tail f) (Γ.head f) := by
          rcases hf with hf | hf <;> rw [hf]
          exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
        simpa using (Γ.meet e f hef ⟨hxc, hseg⟩).1
    · rw [hpair] at hxd
      simpa using (Γ.meet e e' (fun he => hne (by rw [he])) ⟨hxc, hxd⟩).1
  have h := hasEulerValue_simplices (K₁ ∪ K₂) (fun h0 => ?_) (fun c hc d hdc hd => ?_)
    fun c hc d hd x hx => ?_
  · have hdisj : Disjoint K₁ K₂ := Finset.disjoint_left.2 fun c h₁ h₂ => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h₁
      obtain ⟨e, -, he⟩ := Finset.mem_image.1 h₂
      have := congrArg Finset.card he
      rw [Finset.card_pair (Γ.tail_ne_head e), Finset.card_singleton] at this
      omega
    have hinj : Set.InjOn (fun e => ({Γ.tail e, Γ.head e} : Finset (ℝ × ℝ))) S := fun e _ e' _ he =>
      Γ.eq_of_ends (Sym2.ext fun v => by
        have := Finset.ext_iff.1 he v
        simpa using this)
    have hset : (⋃ c ∈ K₁ ∪ K₂, convexHull ℝ (c : Set (ℝ × ℝ))) =
        ⋃ e ∈ S, segment ℝ (Γ.tail e) (Γ.head e) := by
      refine subset_antisymm (iUnion₂_subset fun c hc => ?_) (iUnion₂_subset fun e he => ?_)
      · rcases hmem c hc with ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩
        · obtain ⟨e, he, hev⟩ := hP' v hv
          refine subset_iUnion₂_of_subset e he ?_
          rw [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff]
          rcases hev with rfl | rfl
          exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
        · exact subset_iUnion₂_of_subset e he (hpair e).subset
      · exact subset_iUnion₂_of_subset _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)) (hpair e).superset
    rw [hset, Finset.sum_union hdisj, Finset.sum_image fun v _ w _ hvw =>
      Finset.singleton_injective hvw, Finset.sum_image hinj] at h
    convert h using 1
    simp [PlaneWeb.eulerOf, P, Finset.card_pair (Γ.tail_ne_head _), sub_eq_add_neg]
  · rcases hmem ∅ h0 with ⟨v, -, h⟩ | ⟨e, -, h⟩
    exacts [Finset.singleton_ne_empty v h.symm, Finset.insert_ne_empty _ _ h.symm]
  · rcases hmem c hc with ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩
    · rcases Finset.subset_singleton_iff.1 hdc with rfl | rfl
      exacts [absurd rfl hd, hc]
    · have hsub : d = {Γ.tail e, Γ.head e} ∨ d = {Γ.tail e} ∨ d = {Γ.head e} := by
        by_cases h₁ : Γ.tail e ∈ d <;> by_cases h₂ : Γ.head e ∈ d
        · exact .inl (hdc.antisymm (by simp [Finset.insert_subset_iff, h₁, h₂]))
        · refine .inr (.inl (Finset.ext fun v => ⟨fun hv => ?_, fun hv => by simp_all⟩))
          have := hdc hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          exact this.resolve_right fun h => h₂ (h ▸ hv)
        · refine .inr (.inr (Finset.ext fun v => ⟨fun hv => ?_, fun hv => by simp_all⟩))
          have := hdc hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          exact this.resolve_left fun h => h₁ (h ▸ hv)
        · refine absurd (Finset.eq_empty_of_forall_notMem fun v hv => ?_) hd
          have := hdc hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> contradiction
      rcases hsub with rfl | rfl | rfl
      exacts [hc, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hend e he).1),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hend e he).2)]
  · rcases eq_or_ne c d with rfl | hne
    · rw [Finset.inter_self]
      exact hx.1
    · exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_inter.2
        ⟨hmeet c hc d hd hne x hx.1 hx.2, hmeet d hd c hc hne.symm x hx.2 hx.1⟩))

open Classical in
/-- The segments inside a set. -/
theorem mem_inner_ends {Δ : PlaneWeb} (h : innerSegments U Γ = innerSegments U Δ) :
    (Finset.univ.filter fun e => Γ.tail e ∈ U ∧ Γ.head e ∈ U).image Γ.head =
        (Finset.univ.filter fun e => Δ.tail e ∈ U ∧ Δ.head e ∈ U).image Δ.head ∧
      (Finset.univ.filter fun e => Γ.tail e ∈ U ∧ Γ.head e ∈ U).image Γ.tail =
        (Finset.univ.filter fun e => Δ.tail e ∈ U ∧ Δ.head e ∈ U).image Δ.tail := by
  have key : ∀ {A B : PlaneWeb}, innerSegments U A = innerSegments U B → ∀ e, A.tail e ∈ U →
      A.head e ∈ U → ∃ f, B.tail f = A.tail e ∧ B.head f = A.head e := fun {A B} hAB e h₁ h₂ => by
    obtain ⟨f, -, -, hf⟩ : (A.tail e, A.head e, A.thickness e) ∈ innerSegments U B :=
      hAB ▸ ⟨e, h₁, h₂, rfl⟩
    simp only [Prod.mk.injEq] at hf
    exact ⟨f, hf.1.symm, hf.2.1.symm⟩
  constructor <;> refine Finset.ext fun p => ?_ <;>
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] <;>
    constructor <;> rintro ⟨e, ⟨h₁, h₂⟩, rfl⟩
  all_goals first
    | (obtain ⟨f, e₁, e₂⟩ := key h e h₁ h₂
       exact ⟨f, ⟨e₁ ▸ h₁, e₂ ▸ h₂⟩, by assumption⟩)
    | (obtain ⟨f, e₁, e₂⟩ := key h.symm e h₁ h₂
       exact ⟨f, ⟨e₁ ▸ h₁, e₂ ▸ h₂⟩, by assumption⟩)

open Classical in
/-- **The segments that leave the set** have for Euler characteristic the number of ends of inner
segments at which none starts. -/
theorem eulerOf_leaving (h : ∀ e, Γ.thickness e = 1) :
    Γ.eulerOf (Finset.univ.filter fun e => Γ.tail e ∉ U ∨ Γ.head e ∉ U) =
      ((((Finset.univ.filter fun e => Γ.tail e ∈ U ∧ Γ.head e ∈ U).image Γ.head) \
        (Finset.univ.filter fun e => Γ.tail e ∈ U ∧ Γ.head e ∈ U).image Γ.tail).card : ℤ) := by
  obtain ⟨ht, hh⟩ := ends_injective_of_thin h
  set O := Finset.univ.filter fun e => Γ.tail e ∉ U ∨ Γ.head e ∉ U
  set I := Finset.univ.filter fun e => Γ.tail e ∈ U ∧ Γ.head e ∈ U
  have hOI : ∀ e, e ∈ O ↔ e ∉ I := fun e => by
    simp only [O, I, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or]
  have key : O.image Γ.tail \ O.image Γ.head = I.image Γ.head \ I.image Γ.tail := by
    refine Finset.ext fun p => ?_
    simp only [Finset.mem_sdiff, Finset.mem_image, hOI]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hno⟩
      obtain ⟨f, hf⟩ := (exists_next_of_thin h e).2
      exact ⟨⟨f, by_contra fun hfI => hno ⟨f, hfI, hf⟩, hf⟩, fun ⟨g, hg, hge⟩ => he (ht hge ▸ hg)⟩
    · rintro ⟨⟨e, he, rfl⟩, hno⟩
      obtain ⟨f, hf⟩ := (exists_next_of_thin h e).1
      exact ⟨⟨f, fun hfI => hno ⟨f, hfI, hf⟩, hf⟩, fun ⟨g, hg, hge⟩ => hg (hh hge ▸ he)⟩
  rw [PlaneWeb.eulerOf, ← key, ← Finset.sdiff_union_self_eq_union,
    Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.card_image_of_injective O hh]
  push_cast
  ring

open Classical in
/-- The value of the strips over a web coloured by one pigment: that of the segments leaving the
set when the condition holds there, and zero otherwise. -/
theorem hasEulerValue_wallSurface (U : Set (ℝ × ℝ)) (Γ : PlaneWeb)
    {γ : Fin Γ.numEdges → Finset (Fin N)} {a : Fin N} (hγ : ∀ e, γ e = {a})
    (P : Finset (Fin N) → Prop) :
    HasEulerValue (wallSurface U Γ γ P) (if P {a} then
      Γ.eulerOf (Finset.univ.filter fun e => Γ.tail e ∉ U ∨ Γ.head e ∉ U) else 0) := by
  split_ifs with hP
  · have e : wallSurface U Γ γ P = (⋃ e ∈ Finset.univ.filter fun e => Γ.tail e ∉ U ∨ Γ.head e ∉ U,
        segment ℝ (Γ.tail e) (Γ.head e)) ×ˢ Icc (0 : ℝ) 1 := by
      ext x
      simp only [wallSurface, Set.mem_ofPred_eq, mem_prod, mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, exists_prop, hγ, hP]
      exact and_comm
    rw [e]
    exact (hasEulerValue_segments Γ _).prod_Icc zero_le_one
  · have e : wallSurface U Γ γ P = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => by
      obtain ⟨-, e, -, he, -⟩ := hx
      exact hP (hγ e ▸ he)
    rw [e]
    exact HasEulerValue.empty

end FloerLinks.Locality
