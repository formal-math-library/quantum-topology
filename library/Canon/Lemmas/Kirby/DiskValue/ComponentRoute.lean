/-
The ribbons of a closed component that passes through dotted unknots.
-/
import Canon.Lemmas.Kirby.DiskValue.RingRoute
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence

/-!
# The ribbons of a closed component are run one after the other

A closed curve in a ribbon diagram is cut into ribbons by the coupons.  Some of the coupons stand
for dotted unknots, through which the curve passes; at another coupon the curve starts and ends.
Then its ribbons are run one after the other.

## Main definitions

* `Kirby.IsThreaded`: closed curves that pass straight through coupons.

## Main results

* `Kirby.IsThreaded.exists_ringRoute`: the route of a closed component.
-/

open Relation Set RibbonGraphB
open CategoryTheory (Category MonoidalCategory RightRigidCategory)

noncomputable section

namespace Kirby

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {D : Diagram A B} {K : Set (ℝ × ℝ × ℝ)} {rings : Set (Fin D.graph.coupons)}

/-- The closed curve `K` passes straight through the coupons in `rings` of the ribbon diagram `D`,
and it meets another coupon.  Apart from the coupons it consists of ribbons, and these have the same
directions below and above the coupons in `rings`. -/
structure IsThreaded (D : Diagram A B) (K : Set (ℝ × ℝ × ℝ)) (rings : Set (Fin D.graph.coupons)) :
    Prop where
  isPreconnected : IsPreconnected K
  subset_support : K ⊆ D.support
  height_mem : ∀ p ∈ K, p.2.2 ∈ Ioo (0 : ℝ) 1
  subset_or_disjoint : ∀ r, D.strand r '' Icc 0 1 ⊆ K ∨ Disjoint (D.strand r '' Icc 0 1) K
  exists_notMem : ∃ d ∉ rings, ∃ q ∈ unitSquare, D.plaque d q ∈ K
  exists_isBaseAt : ∀ d ∈ rings, ∀ top b x, D.IsBaseAt d top b x → ∃ b', D.IsBaseAt d (!top) b' x
  exists_isBaseAt_of_mem : ∀ d ∈ rings, ∀ q ∈ unitSquare, D.plaque d q ∈ K →
    ∃ b, D.IsBaseAt d false b q.1
  mem_iff : ∀ d ∈ rings, ∀ x ∈ Ioo (0 : ℝ) 1,
    D.plaque d (x, level false) ∈ K ↔ D.plaque d (x, level true) ∈ K
  direction : ∀ d ∈ rings, ∀ x b b', D.IsBaseAt d false b x → D.IsBaseAt d true b' x →
    (b.2 = D.graph.dir b.1 ↔ b'.2 = !D.graph.dir b'.1)

/-- The base `b` of a ribbon is attached at `x` to a base of a coupon. -/
theorem mem_legs_of_isBaseAt {d : Fin D.graph.coupons} {top : Bool} {b : Fin D.graph.ribbons × Bool}
    {x : ℝ} (h : D.IsBaseAt d top b x) : b ∈ D.graph.legs d top := by
  obtain ⟨e, top', h1, h2, h3⟩ := D.strand_plaque b.1 d _ _ (Diagram.level_mem b.2)
    (Diagram.mem_unitSquare_level h.2.1 top) h.2.2
  obtain rfl := Diagram.level_inj h3
  rwa [← Diagram.level_inj h2] at h1

/-- The legs of a coupon are attached to it at some place. -/
theorem exists_isBaseAt_of_mem_legs {d : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} (h : b ∈ D.graph.legs d top) : ∃ x, D.IsBaseAt d top b x := by
  obtain ⟨x, hx, hb⟩ := D.exists_isLegAt h
  exact ⟨x, D.annular_eq_false_of_mem_legs h, hx, hb.1⟩

/-- A base of a ribbon lies at one place of one base of one coupon only. -/
theorem eq_of_isBaseAt {d d' : Fin D.graph.coupons} {top top' : Bool}
    {b : Fin D.graph.ribbons × Bool} {x x' : ℝ} (h : D.IsBaseAt d top b x)
    (h' : D.IsBaseAt d' top' b x') : d = d' ∧ top = top' ∧ x = x' := by
  obtain ⟨rfl, h1⟩ := D.plaque_injective _ _ _ _ (Diagram.mem_unitSquare_level h.2.1 top)
    (Diagram.mem_unitSquare_level h'.2.1 top') (h.2.2.symm.trans h'.2.2)
  exact ⟨rfl, Diagram.level_inj (congrArg Prod.snd h1), congrArg Prod.fst h1⟩

/-- The ribbon `r` ends at a coupon in `rings`, and the ribbon `r'` starts on the other side of this
coupon. -/
def IsNext (D : Diagram A B) (rings : Set (Fin D.graph.coupons)) (r r' : Fin D.graph.ribbons) :
    Prop :=
  ∃ d ∈ rings, ∃ top x, D.IsBaseAt d top (r, D.graph.dir r) x ∧
    D.IsBaseAt d (!top) (r', !D.graph.dir r') x

/-- At most one ribbon follows a given one. -/
theorem IsNext.right_unique {r r' r'' : Fin D.graph.ribbons} (h : IsNext D rings r r')
    (h' : IsNext D rings r r'') : r' = r'' := by
  obtain ⟨d, -, top, x, h1, h2⟩ := h
  obtain ⟨d', -, top', x', h1', h2'⟩ := h'
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_isBaseAt h1 h1'
  exact congrArg Prod.fst (D.leftUnique_isBaseAt _ _ h2 h2')

/-- A ribbon follows one ribbon at most. -/
theorem IsNext.left_unique {r r' r'' : Fin D.graph.ribbons} (h : IsNext D rings r' r)
    (h' : IsNext D rings r'' r) : r' = r'' := by
  obtain ⟨d, -, top, x, h1, h2⟩ := h
  obtain ⟨d', -, top', x', h1', h2'⟩ := h'
  obtain ⟨rfl, h3, rfl⟩ := eq_of_isBaseAt h2 h2'
  obtain rfl : top = top' := by simpa using h3
  exact congrArg Prod.fst (D.leftUnique_isBaseAt _ _ h1 h1')

namespace IsThreaded

variable (h : IsThreaded D K rings)
include h

/-- A set of ribbons that is closed under passing through the coupons in `rings`, and that has no
ends elsewhere, contains no ribbon of the curve. -/
theorem notMem_of_closed {P : Set (Fin D.graph.ribbons)}
    (h₁ : ∀ r ∈ P, ∀ e d top, (r, e) ∈ D.graph.legs d top → d ∈ rings)
    (h₂ : ∀ d ∈ rings, ∀ x b b', D.IsBaseAt d false b x → D.IsBaseAt d true b' x →
      (b.1 ∈ P ↔ b'.1 ∈ P)) {r : Fin D.graph.ribbons} (hr : r ∈ P) :
    ¬D.strand r '' Icc 0 1 ⊆ K := fun hrK => by
  -- the vertical lines in the coupons over the bases of ribbons in a set
  let line : Set (Fin D.graph.ribbons) → Fin D.graph.coupons → Set (ℝ × ℝ × ℝ) := fun Q d =>
    D.plaque d '' (unitSquare ∩ {q | ∃ b, b.1 ∈ Q ∧ D.IsBaseAt d false b q.1})
  have hsq : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hline : ∀ Q d, IsClosed (line Q d) := fun Q d => by
    have hfin : {x | ∃ b, b.1 ∈ Q ∧ D.IsBaseAt d false b x}.Finite := by
      classical
      refine (finite_range fun b : Fin D.graph.ribbons × Bool =>
        if h : ∃ x, D.IsBaseAt d false b x then h.choose else 0).subset ?_
      rintro x ⟨b, -, hb⟩
      have h' : ∃ x, D.IsBaseAt d false b x := ⟨x, hb⟩
      exact ⟨b, (dif_pos h').trans (eq_of_isBaseAt h'.choose_spec hb).2.2⟩
    exact ((hsq.inter_right (hfin.isClosed.preimage continuous_fst)).image
      (D.plaque_contDiff d).continuous).isClosed
  have hstrand : ∀ r, IsClosed (D.strand r '' Icc (0 : ℝ) 1) := fun r =>
    (isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed
  -- a ribbon meets such a line only if it belongs to the same set
  have hsl : ∀ r' d, d ∈ rings → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, ∀ b,
      D.IsBaseAt d false b q.1 → D.strand r' σ = D.plaque d q → (b.1 ∈ P ↔ r' ∈ P) := by
    intro r' d hd σ hσ q hq b hb e
    obtain ⟨e', top, h3, rfl, h4⟩ := D.strand_plaque r' d σ q hσ hq e
    have h5 : D.IsBaseAt d top (r', e') q.1 :=
      ⟨D.annular_eq_false_of_mem_legs h3, hb.2.1, e.trans (congrArg _ (Prod.ext rfl h4))⟩
    cases top
    · rw [D.leftUnique_isBaseAt d false hb h5]
    · exact h₂ d hd _ _ _ hb h5
  obtain ⟨d₀, hd₀, q₀, hq₀, hK₀⟩ := h.exists_notMem
  have hcov : K ⊆ ((⋃ r : P, D.strand r '' Icc 0 1) ∪ ⋃ d : rings, line P d) ∪
      ((⋃ r : (Pᶜ : Set _), D.strand r '' Icc 0 1) ∪ (⋃ d : (ringsᶜ : Set _),
        D.plaque d '' unitSquare) ∪ ⋃ d : rings, line Pᶜ d) := fun p hp => by
    obtain hp' | hp' := h.subset_support hp
    · obtain ⟨r', hr'⟩ := mem_iUnion.1 hp'
      by_cases hP : r' ∈ P
      · exact Or.inl (Or.inl (mem_iUnion.2 ⟨⟨r', hP⟩, hr'⟩))
      · exact Or.inr (Or.inl (Or.inl (mem_iUnion.2 ⟨⟨r', hP⟩, hr'⟩)))
    · obtain ⟨d, q, hq, rfl⟩ := mem_iUnion.1 hp'
      by_cases hd : d ∈ rings
      · obtain ⟨b, hb⟩ := h.exists_isBaseAt_of_mem d hd q hq hp
        by_cases hP : b.1 ∈ P
        · exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨d, hd⟩, q, ⟨hq, b, hP, hb⟩, rfl⟩))
        · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨d, hd⟩, q, ⟨hq, b, hP, hb⟩, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr (mem_iUnion.2 ⟨⟨d, hd⟩, q, hq, rfl⟩)))
  obtain ⟨p, -, hp, hp'⟩ := isPreconnected_closed_iff.1 h.isPreconnected _ _
    ((isClosed_iUnion_of_finite fun r : P => hstrand r).union
      (isClosed_iUnion_of_finite fun d : rings => hline P d))
    (((isClosed_iUnion_of_finite fun r : (Pᶜ : Set _) => hstrand r).union (isClosed_iUnion_of_finite
      fun d : (ringsᶜ : Set _) => (hsq.image (D.plaque_contDiff d).continuous).isClosed)).union
      (isClosed_iUnion_of_finite fun d : rings => hline Pᶜ d)) hcov
    ⟨D.strand r 0, hrK ⟨0, by simp, rfl⟩, Or.inl (mem_iUnion.2 ⟨⟨r, hr⟩, 0, by simp, rfl⟩)⟩
    ⟨_, hK₀, Or.inl (Or.inr (mem_iUnion.2 ⟨⟨d₀, hd₀⟩, q₀, hq₀, rfl⟩))⟩
  simp only [mem_union, mem_iUnion, Subtype.exists, exists_prop] at hp hp'
  obtain ⟨r', hr', σ, hσ, rfl⟩ | ⟨d, hd, q, ⟨hq, b, hb, hb'⟩, rfl⟩ := hp
  · obtain (⟨r'', hr'', σ', hσ', e⟩ | ⟨d, hd, q, hq, e⟩) | ⟨d, hd, q, ⟨hq, b, hb, hb'⟩, e⟩ := hp'
    · exact hr'' ((D.strand_injective _ _ _ _ hσ' hσ e).1 ▸ hr')
    · obtain ⟨e', top, h3, -⟩ := D.strand_plaque r' d σ q hσ hq e.symm
      exact hd (h₁ r' hr' e' d top h3)
    · exact hb ((hsl r' d hd σ hσ q hq b hb' e.symm).2 hr')
  · obtain (⟨r'', hr'', σ', hσ', e⟩ | ⟨d', hd', q', hq', e⟩) |
      ⟨d', hd', q', ⟨hq', b', hb₁, hb₂⟩, e⟩ := hp'
    · exact hr'' ((hsl r'' d hd σ' hσ' q hq b hb' e).1 hb)
    · exact hd' ((D.plaque_injective _ _ _ _ hq' hq e).1 ▸ hd)
    · obtain ⟨rfl, rfl⟩ := D.plaque_injective _ _ _ _ hq' hq e
      exact hb₁ (D.leftUnique_isBaseAt _ _ hb' hb₂ ▸ hb)

/-- The ribbons on the two sides of a coupon in `rings` follow each other. -/
theorem isNext {d : Fin D.graph.coupons} (hd : d ∈ rings) {x : ℝ}
    {b b' : Fin D.graph.ribbons × Bool}
    (hb : D.IsBaseAt d false b x) (hb' : D.IsBaseAt d true b' x) :
    b.2 = D.graph.dir b.1 ∧ b'.2 = (!D.graph.dir b'.1) ∧ IsNext D rings b.1 b'.1 ∨
      b.2 = (!D.graph.dir b.1) ∧ b'.2 = D.graph.dir b'.1 ∧ IsNext D rings b'.1 b.1 := by
  have h1 := h.direction d hd x b b' hb hb'
  obtain ⟨r, e⟩ := b
  obtain ⟨r', e'⟩ := b'
  by_cases he : e = D.graph.dir r
  · have he' := h1.1 he
    dsimp only at he he'
    subst he he'
    exact Or.inl ⟨rfl, rfl, d, hd, false, x, hb, hb'⟩
  · have he' := Bool.eq_not.2 (mt h1.2 he)
    dsimp only at he he'
    rw [Bool.not_not] at he'
    have he := Bool.eq_not.2 he
    subst he he'
    exact Or.inr ⟨rfl, rfl, d, hd, true, x, hb', hb⟩

/-- **The ribbons of the curve do not run in a circle**, as the curve meets a coupon that is not in
`rings`. -/
theorem not_transGen {r : Fin D.graph.ribbons} (hr : D.strand r '' Icc 0 1 ⊆ K) :
    ¬TransGen (IsNext D rings) r r := fun hrr => by
  let P : Set (Fin D.graph.ribbons) :=
    {a | TransGen (IsNext D rings) r a ∧ TransGen (IsNext D rings) a r}
  have hsucc : ∀ a ∈ P, ∃ a' ∈ P, IsNext D rings a a' := fun a ha => by
    obtain ⟨a', h1, h2⟩ := TransGen.head'_iff.1 ha.2
    refine ⟨a', ⟨ha.1.tail h1, ?_⟩, h1⟩
    obtain rfl | h2 := reflTransGen_iff_eq_or_transGen.1 h2
    exacts [hrr, h2]
  have hpred : ∀ a ∈ P, ∃ a' ∈ P, IsNext D rings a' a := fun a ha => by
    obtain ⟨a', h1, h2⟩ := TransGen.tail'_iff.1 ha.1
    refine ⟨a', ⟨?_, ha.2.head h2⟩, h2⟩
    obtain rfl | h1 := reflTransGen_iff_eq_or_transGen.1 h1
    exacts [hrr, h1]
  refine h.notMem_of_closed (P := P) (fun a ha e d top hd => ?_) (fun d hd x b b' hb hb' => ?_)
    (show r ∈ P from ⟨hrr, hrr⟩) hr
  · obtain ⟨x, hx⟩ := exists_isBaseAt_of_mem_legs hd
    by_cases he : e = D.graph.dir a
    · obtain ⟨a', -, d', hd', top', x', h1, -⟩ := hsucc a ha
      subst he
      exact (eq_of_isBaseAt hx h1).1 ▸ hd'
    · obtain ⟨a', -, d', hd', top', x', -, h1⟩ := hpred a ha
      obtain rfl := Bool.eq_not.2 he
      exact (eq_of_isBaseAt hx h1).1 ▸ hd'
  · have key : ∀ a a', IsNext D rings a a' → (a ∈ P ↔ a' ∈ P) := fun a a' h1 => by
      constructor
      · intro ha
        obtain ⟨a'', h2, h3⟩ := hsucc a ha
        rwa [h1.right_unique h3]
      · intro ha
        obtain ⟨a'', h2, h3⟩ := hpred a' ha
        rwa [h1.left_unique h3]
    obtain ⟨-, -, h1⟩ | ⟨-, -, h1⟩ := h.isNext hd hb hb'
    exacts [key _ _ h1, (key _ _ h1).symm]

/-- **The route of a closed component.**  Its ribbons form a curve through the dotted unknots. -/
theorem exists_ringRoute : ∃ ρ : RingRoute D.graph, ρ.rings = rings ∧
    ρ.arcs = {r | D.strand r '' Icc 0 1 ⊆ K} := by
  have hth : ∀ b, ∃ b', ∀ d ∈ rings, ∀ x, D.IsBaseAt d false b x → D.IsBaseAt d true b' x := by
    intro b
    by_cases hb : ∃ d ∈ rings, ∃ x, D.IsBaseAt d false b x
    · obtain ⟨d, hd, x, hb⟩ := hb
      obtain ⟨b', hb'⟩ := h.exists_isBaseAt d hd false b x hb
      refine ⟨b', fun d' _ x' h' => ?_⟩
      obtain ⟨rfl, -, rfl⟩ := eq_of_isBaseAt hb h'
      exact hb'
    · exact ⟨b, fun d hd x h' => absurd ⟨d, hd, x, h'⟩ hb⟩
  choose through hth using hth
  have hmem : ∀ (b : Fin D.graph.ribbons × Bool),
      D.strand b.1 '' Icc 0 1 ⊆ K ↔ D.strand b.1 (level b.2) ∈ K := fun b =>
    ⟨fun h' => h' ⟨_, Diagram.level_mem b.2, rfl⟩, fun h' =>
      (h.subset_or_disjoint b.1).resolve_right
        fun h'' => disjoint_left.1 h'' ⟨_, Diagram.level_mem b.2, rfl⟩ h'⟩
  have harcs : ∀ d ∈ rings, ∀ b ∈ D.graph.legs d false,
      D.strand (through b).1 '' Icc 0 1 ⊆ K ↔ D.strand b.1 '' Icc 0 1 ⊆ K := fun d hd b hb => by
    obtain ⟨x, hx⟩ := exists_isBaseAt_of_mem_legs hb
    rw [hmem, hmem, hx.2.2, (hth b d hd x hx).2.2]
    exact (h.mem_iff d hd x hx.2.1).symm
  have hrank : ∀ r r', D.strand r '' Icc 0 1 ⊆ K → IsNext D rings r r' →
      {a | TransGen (IsNext D rings) a r}.ncard < {a | TransGen (IsNext D rings) a r'}.ncard :=
    fun r r' hr hrr' => ncard_lt_ncard ((ssubset_iff_of_subset fun a ha => ha.tail hrr').2
      ⟨r, .single hrr', h.not_transGen hr⟩)
  refine ⟨⟨rings, through, fun d hd => ?_, {r | D.strand r '' Icc 0 1 ⊆ K}, fun r hr e => ?_,
    harcs, fun r => ({a | TransGen (IsNext D rings) a r}.ncard : ℝ),
    fun d hd b hb hr => ?_⟩, rfl, rfl⟩
  · obtain ⟨xs, hxs, hxs', hx⟩ := D.legs_attached d false
    obtain ⟨ys, hys, hys', hy⟩ := D.legs_attached d true
    have hx' := D.forall₂_isBaseAt d false hxs' hx
    have hy' := D.forall₂_isBaseAt d true hys' hy
    have h1 : ∀ top b x, D.IsBaseAt d top b x → ∃ b', D.IsBaseAt d (!top) b' x :=
      h.exists_isBaseAt d hd
    have h2 : ys = xs := by
      refine hys.eq_of_mem_iff hxs fun y => ⟨fun h' => ?_, fun h' => ?_⟩
      · obtain ⟨b, -, hb⟩ := Diagram.exists_mem_of_forall₂_of_mem_right hy' h'
        obtain ⟨b', hb'⟩ := h1 true b y hb
        exact (List.rel_mem ⟨D.leftUnique_isBaseAt _ false, D.rightUnique_isBaseAt _ false⟩
          hb' hx').1 (mem_legs_of_isBaseAt hb')
      · obtain ⟨b, -, hb⟩ := Diagram.exists_mem_of_forall₂_of_mem_right hx' h'
        obtain ⟨b', hb'⟩ := h1 false b y hb
        exact (List.rel_mem ⟨D.leftUnique_isBaseAt _ true, D.rightUnique_isBaseAt _ true⟩
          hb' hy').1 (mem_legs_of_isBaseAt hb')
    subst h2
    refine List.left_unique_forall₂' (D.leftUnique_isBaseAt _ true) hy' ?_
    rw [List.forall₂_map_left_iff]
    exact hx'.imp fun b x => hth b d hd x
  · obtain h1 | h1 | h1 := D.graph.isFree_or_annular_or_mem_legs (r, e)
    · obtain ⟨top, a, -, -, -, h2, -⟩ := D.free_end (r, e) h1
      have h3 := h.height_mem _ (hr ⟨_, Diagram.level_mem e, rfl⟩)
      rw [h2] at h3
      cases top <;> simp [level] at h3
    · refine absurd hr (h.notMem_of_closed (P := {r}) ?_ ?_ rfl)
      · rintro _ rfl e' d top h2
        exact absurd h2 (D.graph.annular_not_leg _ e' d top h1)
      · intro d hd x b b' hb hb'
        have h2 : ∀ b d top x, D.IsBaseAt d top b x → b.1 ≠ r := by
          rintro b d top x hb rfl
          exact absurd (hb.1.symm.trans h1) (by simp)
        exact iff_of_false (h2 _ _ _ _ hb) (h2 _ _ _ _ hb')
    · exact h1
  · obtain ⟨x, hx⟩ := exists_isBaseAt_of_mem_legs hb
    obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ := h.isNext hd hx (hth b d hd x hx)
    · exact Or.inl ⟨h1, h2, Nat.cast_lt.2 (hrank _ _ hr h3)⟩
    · exact Or.inr ⟨h1, h2, Nat.cast_lt.2 (hrank _ _ ((harcs d hd b hb).2 hr) h3)⟩

end IsThreaded

end Kirby

end
