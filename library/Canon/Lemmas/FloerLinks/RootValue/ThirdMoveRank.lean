/-
The order of the crossings of a third move.
-/
import Canon.Lemmas.FloerLinks.RootValue.ArcRanks

/-!
# The crossings of a third move

Three arcs in a disc with a crossing of each two either give the crossings an order along the
arcs, or go round a triangle.  In the second case the oriented resolution has a circuit that stays
in the disc.  So if every segment of the oriented resolution is linked to one outside, every
resolution is ranked inside the disc.

## Main definitions

* `FloerLinks.RootValue.Precedes`: one crossing comes before another on an arc.

## Main results

* `FloerLinks.RootValue.isRankedInside_of_thirdMove`.
-/

open GlFoam FoamCat Set

namespace FloerLinks.RootValue

set_option maxSynthPendingDepth 3

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}
  {root : Fin D.numEdges → Fin D.numEdges} {pos : Fin D.numEdges → ℕ}

/-- A strand of the crossing. -/
def IsStrand (D : DrawnDiagram) (c : Fin D.numCrossings) (e : Fin D.numEdges) : Prop :=
  e = D.leftStrand c ∨ e = D.rightStrand c

/-- Some strand of the first crossing comes before one of the second on an arc. -/
def Precedes (D : DrawnDiagram) (root : Fin D.numEdges → Fin D.numEdges)
    (pos : Fin D.numEdges → ℕ) (c c' : Fin D.numCrossings) : Prop :=
  ∃ s t, IsStrand D c s ∧ IsStrand D c' t ∧ root s = root t ∧ pos s < pos t

/-- A segment is a strand of one crossing only. -/
theorem IsStrand.unique {c c' : Fin D.numCrossings} {e : Fin D.numEdges} (h : IsStrand D c e)
    (h' : IsStrand D c' e) : c = c' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Sum.inl_injective (D.strands_injective (a₁ := .inl c) (a₂ := .inl c') (h.symm.trans h'))
  · exact absurd (D.strands_injective (a₁ := .inl c) (a₂ := .inr c') (h.symm.trans h')) Sum.inl_ne_inr
  · exact absurd (D.strands_injective (a₁ := .inr c) (a₂ := .inl c') (h.symm.trans h')) Sum.inr_ne_inl
  · exact Sum.inr_injective (D.strands_injective (a₁ := .inr c) (a₂ := .inr c') (h.symm.trans h'))

/-- The arcs of the three crossings of a third move: the two strands of each lie on two arcs and
two crossings share exactly one arc, no arc going through all three. -/
structure IsTriangle (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ)
    (root : Fin D.numEdges → Fin D.numEdges) : Prop where
  /-- The strands of a crossing inside lie on two arcs. -/
  root_ne : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → root (D.leftStrand c) ≠ root (D.rightStrand c)
  /-- Two crossings inside share an arc. -/
  exists_common : ∀ c c' : Fin D.numCrossings, m ≤ (c : ℕ) → m ≤ (c' : ℕ) → c ≠ c' →
    ∃ s t, IsStrand D c s ∧ IsStrand D c' t ∧ root s = root t
  /-- And only one. -/
  common_unique : ∀ c c' : Fin D.numCrossings, m ≤ (c : ℕ) → m ≤ (c' : ℕ) → c ≠ c' →
    ∀ s t s' t', IsStrand D c s → IsStrand D c' t → root s = root t → IsStrand D c s' →
      IsStrand D c' t' → root s' = root t' → s = s' ∧ t = t'
  /-- No arc goes through three crossings. -/
  not_triple : ∀ c c' c'' : Fin D.numCrossings, m ≤ (c : ℕ) → m ≤ (c' : ℕ) → m ≤ (c'' : ℕ) →
    c ≠ c' → c' ≠ c'' → c'' ≠ c → ∀ s t u, IsStrand D c s → IsStrand D c' t →
      IsStrand D c'' u → root s = root t → root t ≠ root u

/-- The strands inside are in the disc. -/
theorem IsStrand.inDisc (hD : FitsDisc D U m) {c : Fin D.numCrossings} (hc : m ≤ (c : ℕ))
    {e : Fin D.numEdges} (h : IsStrand D c e) : InDisc D U e := by
  rcases h with rfl | rfl
  exacts [(inDisc_strands hD hc).1, (inDisc_strands hD hc).2]

/-- Strands of one crossing on one arc are equal. -/
theorem IsTriangle.strand_eq (h : IsTriangle D U m root) {c : Fin D.numCrossings}
    (hc : m ≤ (c : ℕ)) {s s' : Fin D.numEdges} (hs : IsStrand D c s) (hs' : IsStrand D c s')
    (he : root s = root s') : s = s' := by
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
  exacts [rfl, absurd he (h.root_ne c hc), absurd he.symm (h.root_ne c hc), rfl]

/-- **A third move has a triangle.** -/
theorem isTriangle_of_isMoveShape (hD : FitsDisc D U m) (hs : IsMoveShape D U m 3 3)
    (hp : IsArcPlacing D U root pos) : IsTriangle D U m root := by
  classical
  obtain ⟨-, hcard, -, hne, hpair⟩ := hs
  have hin := fun c hc => inDisc_strands (c := c) hD hc
  have root_ne : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) →
      root (D.leftStrand c) ≠ root (D.rightStrand c) := by
    intro c hc he
    have h := hp.sameArc _ _ (hin c hc).1 (hin c hc).2 he
    refine hne (by norm_num) c hc ?_
    rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> rw [hl, hr] at h
    exacts [h, sameArc_symm h]
  let P : Fin D.numCrossings → Finset (Fin D.numEdges) := fun c =>
    {root (D.leftStrand c), root (D.rightStrand c)}
  have hP : ∀ c x, x ∈ P c ↔ ∃ s, IsStrand D c s ∧ root s = x := fun c x => by
    simp only [P, IsStrand, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr rfl, rfl⟩]
    · rintro ⟨s, rfl | rfl, rfl⟩
      exacts [.inl rfl, .inr rfl]
  have hP2 : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → (P c).card = 2 := fun c hc =>
    Finset.card_pair (root_ne c hc)
  have hPE : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) →
      P c ⊆ (discEntries D U).toFinset := by
    intro c hc x hx
    obtain ⟨s, hs, rfl⟩ := (hP c x).1 hx
    exact Set.mem_toFinset.2 (hp.root_mem s (hs.inDisc hD hc))
  have hE : (discEntries D U).toFinset.card = 3 := by
    rw [← Set.ncard_eq_toFinset_card']
    exact hcard
  have over_under : ∀ c, P c = {root (D.overEdge c), root (D.underEdge c)} := fun c => by
    rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> simp only [P, hl, hr]
    exact Finset.pair_comm _ _
  have hPinj : ∀ c c' : Fin D.numCrossings, m ≤ (c : ℕ) → m ≤ (c' : ℕ) → P c = P c' → c = c' := by
    intro c c' hc hc' he
    obtain ⟨ho, hu⟩ := hD.2.2.2 c hc
    obtain ⟨ho', hu'⟩ := hD.2.2.2 c' hc'
    have h2 := hP2 c' hc'
    rw [over_under] at h2
    have hne' : root (D.overEdge c') ≠ root (D.underEdge c') := fun e => by
      rw [e, Finset.pair_eq_singleton, Finset.card_singleton] at h2
      omega
    rw [over_under, over_under] at he
    refine hpair rfl c c' hc hc' ?_
    have m₁ : root (D.overEdge c) ∈
        ({root (D.overEdge c'), root (D.underEdge c')} : Finset _) := he ▸ by simp
    have m₂ : root (D.underEdge c) ∈
        ({root (D.overEdge c'), root (D.underEdge c')} : Finset _) := he ▸ by simp
    have hne'' := hP2 c hc
    rw [over_under] at hne''
    have hne₀ : root (D.overEdge c) ≠ root (D.underEdge c) := fun e => by
      rw [e, Finset.pair_eq_singleton, Finset.card_singleton] at hne''
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at m₁ m₂
    rcases m₁ with e₁ | e₁ <;> rcases m₂ with e₂ | e₂
    · exact absurd (e₁.trans e₂.symm) hne₀
    · exact .inl ⟨hp.sameArc _ _ ho ho' e₁, hp.sameArc _ _ hu hu' e₂⟩
    · exact .inr ⟨hp.sameArc _ _ ho hu' e₁, hp.sameArc _ _ hu ho' e₂⟩
    · exact absurd (e₁.trans e₂.symm) hne₀
  have inter_one : ∀ c c' : Fin D.numCrossings, m ≤ (c : ℕ) → m ≤ (c' : ℕ) → c ≠ c' →
      (P c ∩ P c').card = 1 := by
    intro c c' hc hc' hne'
    have h₁ := Finset.card_union_add_card_inter (P c) (P c')
    have h₂ := Finset.card_le_card (Finset.union_subset (hPE c hc) (hPE c' hc'))
    have h₃ := Finset.card_le_card (Finset.inter_subset_left (s₁ := P c) (s₂ := P c'))
    rw [hE] at h₂
    rw [hP2 c hc, hP2 c' hc'] at h₁
    rw [hP2 c hc] at h₃
    by_contra hcon
    have h4 : (P c ∩ P c').card = 2 := by omega
    refine hne' (hPinj c c' hc hc' ?_)
    have e₁ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := P c) (s₂ := P c'))
      (by rw [h4, hP2 c hc])
    have e₂ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := P c) (s₂ := P c'))
      (by rw [h4, hP2 c' hc'])
    exact e₁.symm.trans e₂
  refine ⟨root_ne, fun c c' hc hc' hne' => ?_,
    fun c c' hc hc' hne' s t s' t' hs ht he hs' ht' he' => ?_,
    fun c c' c'' hc hc' hc'' h₁ h₂ h₃ s t u hs ht hu e₁ e₂ => ?_⟩
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (inter_one c c' hc hc' hne')
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.1 (hx ▸ Finset.mem_singleton_self x : x ∈ P c ∩ P c')
    obtain ⟨s, hs, rfl⟩ := (hP c x).1 hx₁
    obtain ⟨t, ht, h'⟩ := (hP c' _).1 hx₂
    exact ⟨s, t, hs, ht, h'.symm⟩
  · have hone := Finset.card_le_one.1 (inter_one c c' hc hc' hne').le (root s)
      (Finset.mem_inter.2 ⟨(hP c _).2 ⟨s, hs, rfl⟩, (hP c' _).2 ⟨t, ht, he.symm⟩⟩) (root s')
      (Finset.mem_inter.2 ⟨(hP c _).2 ⟨s', hs', rfl⟩, (hP c' _).2 ⟨t', ht', he'.symm⟩⟩)
    have hst : ∀ {b : Fin D.numCrossings} {x y : Fin D.numEdges}, m ≤ (b : ℕ) → IsStrand D b x → IsStrand D b y →
        root x = root y → x = y := fun {b x y} hb hx hy h => by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [rfl, absurd h (root_ne b hb), absurd h.symm (root_ne b hb), rfl]
    exact ⟨hst hc hs hs' hone, hst hc' ht ht' (he.symm.trans (hone.trans he'))⟩
  · set x := root s
    have mem : ∀ b v, IsStrand D b v → root v = x → x ∈ P b := fun b v hv h =>
      (hP b x).2 ⟨v, hv, h⟩
    have key : ∀ b : Fin D.numCrossings, m ≤ (b : ℕ) → x ∈ P b →
        (P b).erase x ⊆ ((discEntries D U).toFinset.erase x) ∧ ((P b).erase x).card = 1 :=
      fun b hb hxb => ⟨Finset.erase_subset_erase x (hPE b hb),
        by rw [Finset.card_erase_of_mem hxb, hP2 b hb]⟩
    obtain ⟨a₁, b₁⟩ := key c hc (mem c s hs rfl)
    obtain ⟨a₂, b₂⟩ := key c' hc' (mem c' t ht e₁.symm)
    obtain ⟨a₃, b₃⟩ := key c'' hc'' (mem c'' u hu (e₁.trans e₂).symm)
    have dis : ∀ b b' : Fin D.numCrossings, m ≤ (b : ℕ) → m ≤ (b' : ℕ) → b ≠ b' → x ∈ P b →
        x ∈ P b' → Disjoint ((P b).erase x) ((P b').erase x) := by
      intro b b' hb hb' hbb hxb hxb'
      refine Finset.disjoint_left.2 fun y hy hy' => (Finset.mem_erase.1 hy).1 ?_
      exact Finset.card_le_one.1 (inter_one b b' hb hb' hbb).le y
        (Finset.mem_inter.2 ⟨(Finset.mem_erase.1 hy).2, (Finset.mem_erase.1 hy').2⟩) x
        (Finset.mem_inter.2 ⟨hxb, hxb'⟩)
    have d₁ := dis c c' hc hc' h₁ (mem c s hs rfl) (mem c' t ht e₁.symm)
    have d₂ := dis c c'' hc hc'' h₃.symm (mem c s hs rfl) (mem c'' u hu (e₁.trans e₂).symm)
    have d₃ := dis c' c'' hc' hc'' h₂ (mem c' t ht e₁.symm) (mem c'' u hu (e₁.trans e₂).symm)
    have hle := Finset.card_le_card (Finset.union_subset (Finset.union_subset a₁ a₂) a₃)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d₂, d₃⟩),
      Finset.card_union_of_disjoint d₁, b₁, b₂, b₃,
      Finset.card_erase_of_mem (hPE c hc (mem c s hs rfl)), hE] at hle
    exact hle.not_gt (by norm_num)

/-- On an arc a segment before another has a next one in the disc. -/
theorem IsArcPlacing.exists_next (hp : IsArcPlacing D U root pos) {e : Fin D.numEdges}
    (he : InDisc D U e) :
    ∀ s, InDisc D U s → root s = root e → pos e < pos s →
      ∃ e', InDisc D U e' ∧ D.tail e' = D.head e := by
  suffices ∀ n s, pos s = n → InDisc D U s → root s = root e → pos e < pos s →
      ∃ e', InDisc D U e' ∧ D.tail e' = D.head e from fun s => this _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs hr hlt
    obtain ⟨-, h | ⟨s', hs', hh⟩⟩ := hp.prev s hs
    · have := (hp.prev e he).1
      omega
    obtain ⟨hr', hpos⟩ := hp.next s' s hs' hs hh
    rcases eq_or_ne (pos s') (pos e) with h | h
    · exact ⟨s, hs, by rw [hh, hp.eq s' e hs' he (hr'.symm.trans hr) h]⟩
    · exact ih (pos s') (Nat.lt_of_succ_le (hpos.ge.trans_eq hn)) s' rfl hs' (hr'.symm.trans hr)
        (lt_of_le_of_ne (Nat.le_of_lt_succ (hlt.trans_le hpos.le)) h.symm)

/-- A closed nonempty set of thin segments inside the disc holds a segment linked to none
outside. -/
theorem exists_not_linked {Γ : PlaneWeb} (hΓ : ∀ e, Γ.thickness e = 1)
    (J : Set (Fin Γ.numEdges)) (hne : J.Nonempty) (hin : ∀ e ∈ J, ¬ LeavesDisc U Γ e)
    (hsucc : ∀ e ∈ J, ∀ e', Γ.tail e' = Γ.head e → e' ∈ J) :
    ∃ e, ¬ ∃ e', Relation.ReflTransGen (Follows Γ) e e' ∧ LeavesDisc U Γ e' := by
  classical
  have out : ∀ e : Fin Γ.numEdges, ∃ e', Γ.tail e' = Γ.head e := by
    intro e
    by_contra h
    push Not at h
    have hf := Γ.flow (Γ.head e)
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun e' => Γ.tail e' = Γ.head e)
      fun e' he' => absurd (Finset.mem_filter.1 he').2 (h e')] at hf
    have := Finset.single_le_sum (f := Γ.thickness) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ e, rfl⟩ :
        e ∈ Finset.univ.filter fun e' => Γ.head e' = Γ.head e)
    have := Γ.thickness_pos e
    omega
  choose next hnext using out
  have inj : ∀ e e', Γ.head e = Γ.head e' → e = e' := by
    intro e e' h
    by_contra hne'
    have h₁ := card_segments_at_le hΓ (Γ.head e)
    have hn : next e ≠ e ∧ next e ≠ e' := ⟨fun q => Γ.tail_ne_head e (by rw [← hnext e, q]),
      fun q => Γ.tail_ne_head e' (by rw [← h, ← hnext e, q])⟩
    have h₂ := Finset.card_le_card (show ({next e, e, e'} : Finset (Fin Γ.numEdges)) ⊆
        Finset.univ.filter fun x => Γ.tail x = Γ.head e ∨ Γ.head x = Γ.head e by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl
      exacts [.inl (hnext e), .inr rfl, .inr h.symm])
    rw [Finset.card_insert_of_notMem (by simp [hn.1, hn.2]), Finset.card_pair hne'] at h₂
    exact h₁.not_gt (Nat.lt_of_succ_le h₂)
  let σ : J → J := fun e => ⟨next e.1, hsucc e.1 e.2 _ (hnext e.1)⟩
  have σinj : Function.Injective σ := fun e e' h => Subtype.ext (inj _ _ (by
    rw [← hnext e.1, ← hnext e'.1, show next e.1 = next e'.1 from congrArg Subtype.val h]))
  have σsurj := Finite.injective_iff_surjective.1 σinj
  have closed : ∀ e ∈ J, ∀ e', Follows Γ e e' → e' ∈ J := by
    rintro e he e' (h | h)
    · exact hsucc e he e' h.symm
    · obtain ⟨⟨e₀, he₀⟩, hσ⟩ := σsurj ⟨e, he⟩
      have : next e₀ = e := congrArg Subtype.val hσ
      rwa [inj e' e₀ (by rw [h, ← hnext e₀, this])]
  obtain ⟨e, he⟩ := hne
  refine ⟨e, fun ⟨e', hp, hl⟩ => hin e' ?_ hl⟩
  clear hl
  induction hp with
  | refl => exact he
  | tail _ hs ih => exact closed _ ih _ hs

/-- The pieces of the oriented smoothing that go from the foot of one strand to the head of the
other. -/
def IsTurn (D : DrawnDiagram) (c : Fin D.numCrossings) (s t : Fin D.numEdges) (k : Fin 8) :
    Prop :=
  (s = D.leftStrand c ∧ t = D.rightStrand c ∧ (k = 0 ∨ k = 2 ∨ k = 7)) ∨
    (s = D.rightStrand c ∧ t = D.leftStrand c ∧ (k = 1 ∨ k = 3 ∨ k = 6))

/-- A piece lies on the circuit through the turns `turn`. -/
def OnCircuit (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (root : Fin D.numEdges → Fin D.numEdges)
    (pos : Fin D.numEdges → ℕ)
    (turn : Fin D.numCrossings → Fin D.numEdges → Fin D.numEdges → Prop)
    (arc : Fin D.numEdges → Fin D.numEdges → Prop) : D.Piece → Prop :=
  Sum.elim (fun e => InDisc D U e ∧
      ∃ t s, arc t s ∧ root e = root t ∧ pos t < pos e ∧ pos e < pos s)
    fun x => ∃ s t, turn x.1 s t ∧ IsTurn D x.1 s t x.2

/-- **No triangle goes round**, if every segment of the oriented resolution is linked outside. -/
theorem not_cyclic (hU : StrictConvex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hD : FitsDisc D U m) (hm : D.numCrossings = m + 3)
    (hp : IsArcPlacing D U root pos) (ht : IsTriangle D U m root)
    (hlink : ∀ e, ∃ e', Relation.ReflTransGen (Follows (D.resolution (orientedState D))) e e' ∧
      LeavesDisc U (D.resolution (orientedState D)) e')
    {a b c : Fin D.numCrossings} (ha : m ≤ (a : ℕ)) (hb : m ≤ (b : ℕ)) (hc : m ≤ (c : ℕ))
    (hab : Precedes D root pos a b) (hbc : Precedes D root pos b c)
    (hca : Precedes D root pos c a) : False := by
  classical
  have irr : ∀ {x : Fin D.numCrossings}, m ≤ (x : ℕ) → ¬ Precedes D root pos x x :=
    fun hx ⟨s, t, hs, ht', hr, hlt⟩ => hlt.ne (congrArg pos (ht.strand_eq hx hs ht' hr))
  have nab : a ≠ b := fun e => irr hb (e ▸ hab)
  have nbc : b ≠ c := fun e => irr hc (e ▸ hbc)
  have nca : c ≠ a := fun e => irr ha (e ▸ hca)
  obtain ⟨ta, sb, hta, hsb, rab, pab⟩ := hab
  obtain ⟨tb, sc, htb, hsc, rbc, pbc⟩ := hbc
  obtain ⟨tc, sa, htc, hsa, rca, pca⟩ := hca
  let turn : Fin D.numCrossings → Fin D.numEdges → Fin D.numEdges → Prop := fun x s t =>
    (x = a ∧ s = sa ∧ t = ta) ∨ (x = b ∧ s = sb ∧ t = tb) ∨ (x = c ∧ s = sc ∧ t = tc)
  let arc : Fin D.numEdges → Fin D.numEdges → Prop := fun t s =>
    (t = ta ∧ s = sb) ∨ (t = tb ∧ s = sc) ∨ (t = tc ∧ s = sa)
  -- the three arcs are different
  have n₁ : root ta ≠ root tb := fun e =>
    ht.not_triple a b c ha hb hc nab nbc nca ta tb sc hta htb hsc e rbc
  have n₂ : root tb ≠ root tc := fun e =>
    ht.not_triple b c a hb hc ha nbc nca nab tb tc sa htb htc hsa e rca
  have n₃ : root tc ≠ root ta := fun e =>
    ht.not_triple c a b hc ha hb nca nab nbc tc ta sb htc hta hsb e rab
  have turn_spec : ∀ {x : Fin D.numCrossings} {s t : Fin D.numEdges}, turn x s t → m ≤ (x : ℕ) ∧ IsStrand D x s ∧ IsStrand D x t ∧
      root s ≠ root t := by
    rintro x s t (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨ha, hsa, hta, fun e => n₃ (rca.trans e)⟩
    · exact ⟨hb, hsb, htb, fun e => n₁ (rab.trans e)⟩
    · exact ⟨hc, hsc, htc, fun e => n₂ (rbc.trans e)⟩
  have three : ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) → x = a ∨ x = b ∨ x = c := by
    intro x hx
    have h₁ := Fin.val_ne_of_ne nab
    have h₂ := Fin.val_ne_of_ne nbc
    have h₃ := Fin.val_ne_of_ne nca
    have := x.2; have := a.2; have := b.2; have := c.2
    rcases (show (x : ℕ) = a ∨ (x : ℕ) = b ∨ (x : ℕ) = c by omega) with h | h | h
    exacts [.inl (Fin.ext h), .inr (.inl (Fin.ext h)), .inr (.inr (Fin.ext h))]
  -- the arc from a turn to the next one
  have arc_spec : ∀ {t s}, arc t s → InDisc D U t ∧ InDisc D U s ∧ root t = root s ∧
      pos t < pos s ∧ (∃ y u, turn y s u) ∧
      ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) → ∀ u, IsStrand D x u → root u = root t → u = t ∨ u = s := by
    rintro t s (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨hta.inDisc hD ha, hsb.inDisc hD hb, rab, pab, ⟨b, tb, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩,
        fun x hx u hu he => ?_⟩
      rcases three x hx with rfl | rfl | rfl
      · exact .inl (ht.strand_eq ha hu hta he)
      · exact .inr (ht.strand_eq hb hu hsb (he.trans rab))
      · exact absurd he.symm (fun e => ht.not_triple a b x ha hb hx nab nbc nca t s u hta hsb hu
          rab (rab.symm.trans e))
    · refine ⟨htb.inDisc hD hb, hsc.inDisc hD hc, rbc, pbc, ⟨c, tc, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩,
        fun x hx u hu he => ?_⟩
      rcases three x hx with rfl | rfl | rfl
      · exact absurd he.symm (fun e => ht.not_triple b c x hb hc hx nbc nca nab t s u htb hsc hu
          rbc (rbc.symm.trans e))
      · exact .inl (ht.strand_eq hb hu htb he)
      · exact .inr (ht.strand_eq hc hu hsc (he.trans rbc))
    · refine ⟨htc.inDisc hD hc, hsa.inDisc hD ha, rca, pca, ⟨a, ta, .inl ⟨rfl, rfl, rfl⟩⟩,
        fun x hx u hu he => ?_⟩
      rcases three x hx with rfl | rfl | rfl
      · exact .inr (ht.strand_eq ha hu hsa (he.trans rca))
      · exact absurd he.symm (fun e => ht.not_triple c a x hc ha hx nca nab nbc t s u htc hsa hu
          rca (rca.symm.trans e))
      · exact .inl (ht.strand_eq hc hu htc he)
  -- after a turn comes its arc
  have arc_of_turn : ∀ {x s t}, turn x s t → ∃ s', arc t s' := by
    rintro x s t (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    exacts [⟨sb, .inl ⟨rfl, rfl⟩⟩, ⟨sc, .inr (.inl ⟨rfl, rfl⟩)⟩, ⟨sa, .inr (.inr ⟨rfl, rfl⟩)⟩]
  set r := orientedState D
  let I := OnCircuit D U root pos turn arc
  -- the piece that starts after a segment of an arc is on the circuit
  have after : ∀ {t s u}, arc t s → InDisc D U u → root u = root t → pos t ≤ pos u →
      pos u < pos s → ∀ y, D.pieceThickness r y ≠ 0 → D.pieceTail y = D.head u → I y := by
    intro t s u hts hu hr h₁ h₂ y hy hty
    obtain ⟨ht₀, hs₀, hts', -, ⟨z, u', hz⟩, honly⟩ := arc_spec hts
    obtain ⟨e', he', htail⟩ := hp.exists_next hu s hs₀ (hts'.symm.trans hr.symm) h₂
    obtain ⟨hre, hpe⟩ := hp.next u e' hu he' htail
    rcases y with e | ⟨x, k⟩
    · have : e = e' := D.tail_injective (hty.trans htail.symm)
      subst this
      refine ⟨he', t, s, hts, hre.trans hr, h₁.trans_lt (Nat.lt_of_succ_le hpe.ge), ?_⟩
      rcases Nat.lt_or_ge (pos e) (pos s) with h | h
      · exact h
      exfalso
      have hes : e = s := hp.eq e s he' hs₀ (hre.trans (hr.trans hts'))
          (Nat.le_antisymm (hpe.trans_le (Nat.succ_le_of_lt h₂)) h)
      subst hes
      obtain ⟨hz₁, hz₂, -, -⟩ := turn_spec hz
      have hplain := D.isPlain_of_present r hy
      rcases hz₂ with h' | h'
      · exact (D.isPlain_iff e).1 hplain (.inl z) h'.symm
      · exact (D.isPlain_iff e).1 hplain (.inr z) h'.symm
    · change D.node x (ladderSource k) = D.head u at hty
      have hk : ladderSource k < 4 := by
        by_contra hk
        exact (D.inner_ne_end x (not_lt.1 hk) u).2 hty
      have hstrand : IsStrand D x e' ∧
          (e' = D.leftStrand x ∧ k = 0 ∨ e' = D.rightStrand x ∧ k = 1) := by
        rcases ladderSource_lt_four k hk with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · have : e' = D.leftStrand x := D.tail_injective (htail.trans hty.symm)
          exact ⟨.inl this, .inl ⟨this, rfl⟩⟩
        · have : e' = D.rightStrand x := D.tail_injective (htail.trans hty.symm)
          exact ⟨.inr this, .inr ⟨this, rfl⟩⟩
      have hx : m ≤ (x : ℕ) := by
        by_contra hx
        obtain ⟨q₁, q₂⟩ := not_inDisc_of_outer hU.convex hint hD (not_le.1 hx)
        rcases D.strands x with ⟨-, hl, hr'⟩ | ⟨-, hl, hr'⟩ <;> rcases hstrand.1 with rfl | rfl <;>
          simp only [hl, hr'] at he'
        exacts [q₁ he', q₂ he', q₂ he', q₁ he']
      obtain rfl | rfl := honly x hx e' hstrand.1 (hre.trans hr)
      · omega
      obtain ⟨hz₁, hz₂, hz₃, hz₄⟩ := turn_spec hz
      obtain rfl := hstrand.1.unique hz₂
      refine ⟨e', u', hz, ?_⟩
      rcases hstrand.2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · refine .inl ⟨h, ?_, .inl rfl⟩
        rcases hz₃ with h' | h'
        · exact absurd (congrArg root (h.trans h'.symm)) hz₄
        · exact h'
      · refine .inr ⟨h, ?_, .inl rfl⟩
        rcases hz₃ with h' | h'
        · exact h'
        · exact absurd (congrArg root (h.trans h'.symm)) hz₄
  -- so the circuit is closed
  have succ : ∀ y, I y → ∀ y', D.pieceThickness r y' ≠ 0 → D.pieceTail y' = D.pieceHead y →
      I y' := by
    intro y hy y' hy' hadj
    rcases y with e | ⟨x, k⟩
    · obtain ⟨he, t, s, hts, hr, h₁, h₂⟩ := hy
      exact after hts he hr h₁.le h₂ y' hy' hadj
    obtain ⟨s, t, hturn, hk⟩ := hy
    change D.pieceTail y' = D.node x (ladderTarget k) at hadj
    have exit : D.node x (ladderTarget k) = D.head t → I y' := fun h => by
      obtain ⟨s', hs'⟩ := arc_of_turn hturn
      obtain ⟨h₁, -, -, h₂, -⟩ := arc_spec hs'
      exact after hs' h₁ rfl le_rfl h₂ y' hy' (hadj.trans h)
    by_cases hk4 : ladderTarget k < 4
    · refine exit ?_
      rcases hk with ⟨-, rfl, rfl | rfl | rfl⟩ | ⟨-, rfl, rfl | rfl | rfl⟩ <;>
        first | rfl | exact absurd hk4 (by decide)
    rcases y' with e' | ⟨x', k'⟩
    · exact absurd hadj.symm (D.inner_ne_end x (not_lt.1 hk4) e').1
    obtain ⟨rfl, hkk⟩ := D.inner_inj (not_lt.1 hk4) hadj.symm
    refine ⟨s, t, hturn, ?_⟩
    have hlab : k' ≠ 4 ∧ k' ≠ 5 := ⟨fun e => hy' (by
      rw [e, pieceThickness_ladder hDu]
      rfl), fun e => hy' (by rw [e, pieceThickness_ladder hDu]; rfl)⟩
    have table : ∀ i j : Fin 8, ladderTarget i = ladderSource j → j ≠ 4 → j ≠ 5 →
        4 ≤ ladderTarget i → ((i = 0 ∨ i = 2 ∨ i = 7) → (j = 0 ∨ j = 2 ∨ j = 7)) ∧
          ((i = 1 ∨ i = 3 ∨ i = 6) → (j = 1 ∨ j = 3 ∨ j = 6)) := by
      decide
    obtain ⟨t₁, t₂⟩ := table k k' hkk hlab.1 hlab.2 (not_lt.1 hk4)
    rcases hk with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    exacts [.inl ⟨h₁, h₂, t₁ h₃⟩, .inr ⟨h₁, h₂, t₂ h₃⟩]
  refine (exists_not_linked (U := U) (Γ := D.resolution r) (thickness_orientedState hDu)
    {i | I (D.pieceAt r i)} ?_ ?_ fun i hi i' hi' =>
      succ _ hi _ (D.pieceThickness_pieceAt r i') hi').elim fun e he => he (hlink e)
  · -- the first turn is there
    have present : ∀ k : Fin 8, k = 0 ∨ k = 1 → D.pieceThickness r (.inr (a, k)) ≠ 0 := by
      rintro k (rfl | rfl) <;> simp [pieceThickness_ladder hDu, ladderLabel, r, orientedState]
    obtain ⟨-, -, -, hne⟩ := turn_spec (.inl ⟨rfl, rfl, rfl⟩ : turn a sa ta)
    rcases hsa with h | h
    · obtain ⟨i, hi⟩ := D.exists_pieceAt (present 0 (.inl rfl))
      refine ⟨i, show I (D.pieceAt r i) from hi ▸ ⟨sa, ta, .inl ⟨rfl, rfl, rfl⟩, .inl ⟨h, ?_, .inl rfl⟩⟩⟩
      rcases hta with h' | h'
      exacts [absurd (congrArg root (h.trans h'.symm)) hne, h']
    · obtain ⟨i, hi⟩ := D.exists_pieceAt (present 1 (.inr rfl))
      refine ⟨i, show I (D.pieceAt r i) from hi ▸ ⟨sa, ta, .inl ⟨rfl, rfl, rfl⟩, .inr ⟨h, ?_, .inl rfl⟩⟩⟩
      rcases hta with h' | h'
      exacts [h', absurd (congrArg root (h.trans h'.symm)) hne]
  · intro i hi
    change I (D.pieceAt r i) at hi
    simp only [LeavesDisc, not_or, not_not]
    change D.pieceTail (D.pieceAt r i) ∈ U ∧ D.pieceHead (D.pieceAt r i) ∈ U
    generalize D.pieceAt r i = y at hi
    rcases y with e | ⟨x, k⟩
    · exact hi.1
    · obtain ⟨s, t, hturn, -⟩ := hi
      obtain ⟨hx, -⟩ := turn_spec hturn
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hD.2.2.2 x hx
      have hsub : convexHull ℝ (corners D x) ⊆ U := convexHull_min (by
        rintro z (rfl | rfl | rfl | rfl) <;> assumption) hU.convex
      exact ⟨hsub (D.node_mem_hull x _), hsub (D.node_mem_hull x _)⟩

open Classical in
/-- **A third move that joins nothing in a circuit is ranked in every resolution.** -/
theorem isRankedInside_of_thirdMove (hU : StrictConvex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hD : FitsDisc D U m) (hs : IsMoveShape D U m 3 3)
    (hlink : ∀ e, ∃ e', Relation.ReflTransGen (Follows (D.resolution (orientedState D))) e e' ∧
      LeavesDisc U (D.resolution (orientedState D)) e')
    (r : D.State) : IsRankedInside U (D.resolution r) := by
  obtain ⟨root, pos, hp⟩ := exists_isArcPlacing hs
  have ht := isTriangle_of_isMoveShape hD hs hp
  let R : Fin D.numCrossings → Fin D.numCrossings → Prop := fun c c' =>
    m ≤ (c : ℕ) ∧ m ≤ (c' : ℕ) ∧ Precedes D root pos c c'
  have irr : ∀ c, ¬ R c c := fun c ⟨hc, _, s, t, hs, ht', hr, hlt⟩ =>
    hlt.ne (congrArg pos (ht.strand_eq hc hs ht' hr))
  have trans : ∀ c₁ c₂ c₃, R c₁ c₂ → R c₂ c₃ → R c₁ c₃ := by
    rintro c₁ c₂ c₃ ⟨h₁, h₂, p₁₂⟩ ⟨-, h₃, p₂₃⟩
    refine ⟨h₁, h₃, ?_⟩
    have n12 : c₁ ≠ c₂ := fun e => irr c₂ ⟨h₂, h₂, e ▸ p₁₂⟩
    have n13 : c₁ ≠ c₃ := by
      rintro rfl
      obtain ⟨s, t, hs₁, ht₁, hr, hlt⟩ := p₁₂
      obtain ⟨s', t', hs₂, ht₂, hr', hlt'⟩ := p₂₃
      obtain ⟨rfl, rfl⟩ := ht.common_unique c₁ c₂ h₁ h₂ n12 s t t' s' hs₁ ht₁ hr ht₂ hs₂ hr'.symm
      omega
    obtain ⟨s, t, hs₁, ht₃, hr⟩ := ht.exists_common c₁ c₃ h₁ h₃ n13
    rcases lt_trichotomy (pos s) (pos t) with h | h | h
    · exact ⟨s, t, hs₁, ht₃, hr, h⟩
    · exact absurd (hp.eq s t (hs₁.inDisc hD h₁) (ht₃.inDisc hD h₃) hr h)
        fun e => n13 (hs₁.unique (e ▸ ht₃))
    · exact (not_cyclic hU hint hDu hD hs.1 hp ht hlink h₁ h₂ h₃ p₁₂ p₂₃
        ⟨t, s, ht₃, hs₁, hr.symm, h⟩).elim
  let ι : Fin D.numCrossings → ℕ := fun c => (Finset.univ.filter fun c' => R c' c).card
  have mono : ∀ c c', R c c' → ι c < ι c' := fun c c' h => Finset.card_lt_card <| by
    refine (Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨c, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, trans x c c' (Finset.mem_filter.1 hx).2 h⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    · exact fun hx => irr c (Finset.mem_filter.1 hx).2
  let K := Finset.univ.sup pos + 2
  have hK : ∀ e, pos e + 2 ≤ K := fun e =>
    Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ e)) 2
  let level : Fin D.numEdges → ℕ := fun e => (Finset.univ.filter fun c : Fin D.numCrossings =>
    m ≤ (c : ℕ) ∧ ∃ s, IsStrand D c s ∧ root s = root e ∧ pos s < pos e).sup fun c => ι c + 1
  let ρ : Fin D.numEdges → ℕ := fun e =>
    if h : ∃ c : Fin D.numCrossings, m ≤ (c : ℕ) ∧ IsStrand D c e then (ι h.choose + 1) * K
    else level e * K + 1 + pos e
  have val : ∀ (c : Fin D.numCrossings) e, m ≤ (c : ℕ) → IsStrand D c e →
      ρ e = (ι c + 1) * K := fun c e hc he => by
    have h : ∃ c : Fin D.numCrossings, m ≤ (c : ℕ) ∧ IsStrand D c e := ⟨c, hc, he⟩
    simp only [ρ, dif_pos h]
    rw [h.choose_spec.2.unique he]
  refine IsSegmentRank.isRankedInside_resolution (m := m) (ρ := ρ)
    ⟨fun e e' he he' h => ?_, fun c hc => ?_⟩ hU hint hD r
  · obtain ⟨hr, hpos⟩ := hp.next e e' he he' h
    by_cases h₁ : ∃ c : Fin D.numCrossings, m ≤ (c : ℕ) ∧ IsStrand D c e <;>
      by_cases h₂ : ∃ c : Fin D.numCrossings, m ≤ (c : ℕ) ∧ IsStrand D c e'
    · obtain ⟨c, hc, hce⟩ := h₁
      obtain ⟨c', hc', hce'⟩ := h₂
      rw [val c e hc hce, val c' e' hc' hce']
      exact Nat.mul_lt_mul_of_pos_right
        (by have := mono c c' ⟨hc, hc', e, e', hce, hce', hr.symm, by omega⟩; omega) (by omega)
    · obtain ⟨c, hc, hce⟩ := h₁
      rw [val c e hc hce, show ρ e' = level e' * K + 1 + pos e' from dif_neg h₂]
      have : ι c + 1 ≤ level e' := Finset.le_sup (f := fun c => ι c + 1) (Finset.mem_filter.2
        ⟨Finset.mem_univ c, hc, e, hce, hr.symm, by omega⟩)
      have := Nat.mul_le_mul_right K this
      omega
    · obtain ⟨c', hc', hce'⟩ := h₂
      rw [val c' e' hc' hce', show ρ e = level e * K + 1 + pos e from dif_neg h₁]
      have : level e ≤ ι c' := Finset.sup_le fun c hc => by
        obtain ⟨-, hc, s, hcs, hrs, hlt⟩ := Finset.mem_filter.1 hc
        exact mono c c' ⟨hc, hc', s, e', hcs, hce', hrs.trans hr.symm, by omega⟩
      have := Nat.mul_le_mul_right K this
      have := hK e
      rw [add_one_mul]
      omega
    · rw [show ρ e = level e * K + 1 + pos e from dif_neg h₁,
        show ρ e' = level e' * K + 1 + pos e' from dif_neg h₂]
      have : level e ≤ level e' := Finset.sup_mono fun c hc => by
        obtain ⟨-, hc, s, hcs, hrs, hlt⟩ := Finset.mem_filter.1 hc
        exact Finset.mem_filter.2 ⟨Finset.mem_univ c, hc, s, hcs, hrs.trans hr.symm, by omega⟩
      have := Nat.mul_le_mul_right K this
      omega
  · rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩
    · rw [val c _ hc (.inl hl.symm), val c _ hc (.inr hr.symm)]
    · rw [val c _ hc (.inr hr.symm), val c _ hc (.inl hl.symm)]

end FloerLinks.RootValue
