/-
Lemmas only: the faces of one sign in a sector split by two colours.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.NegativeSplit

/-!
# A sector split in two colours

An old sector is split by two colours, the new faces of each new sector having one sign.  The
faces of one sign stay chained by edges in four cases: the colour is constant on the sector; the
sector reaches no old sheet; it reaches them on one axis everywhere, with signs constant along the
sheet; or nothing old changes along an axis and the colour depends only on the side there.

## Main results

* `FloerLinks.Lattice.isNegConnectedFrom_split`: the faces of one sign after the split.
-/

open Grid.Cubical

namespace FloerLinks.Lattice

variable {sheets sheets' : Set Square} {neg neg' : Square → Bool} {v : Vertex} {o : Octant}
  {p q : Plane}

/-- The sheets of a sector and their signs do not change along an axis, and none is normal to
it. -/
def IsFlatAlong (sheets : Set Square) (neg : Square → Bool) (v : Vertex) (o : Octant) (q : Plane) :
    Prop :=
  ∀ a, SameSector sheets v o a → ¬IsExposed sheets v a q ∧ ∀ p, IsExposed sheets v a p →
    IsExposed sheets v (a.flip q) p ∧ neg (octantFace v (a.flip q) p) = neg (octantFace v a p)

/-- How two colours may split a sector. -/
def IsPlainSplit (sheets : Set Square) (neg : Square → Bool) (v : Vertex) (o : Octant)
    (colour : Octant → Bool) : Prop :=
  (∀ a, SameSector sheets v o a → colour a = colour o) ∨
    (∀ a p, SameSector sheets v o a → ¬IsExposed sheets v a p) ∨
    (∃ p₀, (∀ a, SameSector sheets v o a → IsExposed sheets v a p₀) ∧
      ∀ q, q ≠ p₀ → IsFlatAlong sheets neg v o q) ∨
    ∃ r, IsFlatAlong sheets neg v o r ∧ ∀ a b, SameSector sheets v o a →
      SameSector sheets v o b → a.side r = b.side r → colour a = colour b

/-- A plain split for one sign is one for the other. -/
theorem IsPlainSplit.not {colour : Octant → Bool} (h : IsPlainSplit sheets neg v o colour) :
    IsPlainSplit sheets (fun s => !neg s) v o colour := by
  have key : ∀ q, IsFlatAlong sheets neg v o q → IsFlatAlong sheets (fun s => !neg s) v o q :=
    fun q hq a ha => ⟨(hq a ha).1, fun p hp =>
      ⟨((hq a ha).2 p hp).1, congrArg (!·) ((hq a ha).2 p hp).2⟩⟩
  rcases h with h | h | ⟨p₀, h₀, h⟩ | ⟨r, hr, h⟩
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl ⟨p₀, h₀, fun q hq => key q (h q hq)⟩)),
    .inr (.inr (.inr ⟨r, key r hr, h⟩))]

/-- Along a flat axis negative faces give negative faces. -/
theorem IsFlatAlong.isNegFace {a : Octant} (h : IsFlatAlong sheets neg v o q)
    (ha : SameSector sheets v o a) (hn : IsNegFace sheets neg v a p) :
    IsNegFace sheets neg v (a.flip q) p := by
  have hqp : p ≠ q := fun e => (h a ha).1 (e ▸ hn.1)
  refine ⟨((h a ha).2 p hn.1).1, ?_⟩
  rw [((h a ha).2 p hn.1).2, hn.2, a.side_flip_of_ne hqp]

/-- A sector in which nothing changes keeps its chains. -/
theorem isNegConnectedFrom_congr (hold : IsNegConnectedFrom sheets neg v o)
    (hexp : ∀ a p, SameSector sheets v o a → IsExposed sheets' v a p → IsExposed sheets v a p)
    (hsub : ∀ a, SameSector sheets' v o a → SameSector sheets v o a)
    (hneg : ∀ a p, SameSector sheets v o a →
      (IsNegFace sheets' neg' v a p ↔ IsNegFace sheets neg v a p)) :
    IsNegConnectedFrom sheets' neg' v o := by
  intro a b p q h h' hn hn'
  have key : ∀ {x}, Relation.ReflTransGen (EdgeJoinedAt sheets neg v) (a, p) x →
      SameSector sheets v o x.1 ∧
        Relation.ReflTransGen (EdgeJoinedAt sheets' neg' v) (a, p) x := by
    intro x hx
    induction hx with
    | refl => exact ⟨hsub a h, .refl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨hy, e, hxe, hye, hsteps⟩ := hxy
      have hys := ih.1.trans (sameSector_of_isEdgeStep hsteps).1
      refine ⟨hys, ih.2.tail ⟨(hneg _ _ hys).2 hy, e, hxe, hye, ?_⟩⟩
      have main : ∀ c, Relation.ReflTransGen (IsEdgeStep sheets v e) x.1 c →
          Relation.ReflTransGen (IsEdgeStep sheets' v e) x.1 c := fun c hc => by
        induction hc with
        | refl => exact .refl
        | @tail c d hxc hcd ihc =>
          obtain ⟨s, hse, hs, rfl⟩ := hcd
          exact ihc.tail ⟨s, hse, fun he => hs (hexp c s
            (ih.1.trans (sameSector_of_isEdgeStep hxc).1) he), rfl⟩
      exact main _ hsteps
  exact (key (hold a b p q (hsub a h) (hsub b h') ((hneg a p (hsub a h)).1 hn)
    ((hneg b q (hsub b h')).1 hn'))).2

/-- **The faces of one sign after a split in two colours.** -/
theorem isNegConnectedFrom_split {colour : Octant → Bool}
    (htame : IsTameColouring sheets v colour) (hsplit : IsSplitAt sheets sheets' v colour)
    (hkeep : ∀ a p, IsExposed sheets v a p → neg' (octantFace v a p) = neg (octantFace v a p))
    (hold : IsNegConnectedFrom sheets neg v o) {w : Bool}
    (hnew : ∀ a p, SameSector sheets' v o a → ¬IsExposed sheets v a p →
      IsExposed sheets' v a p → (IsNegFace sheets' neg' v a p ↔ w = true))
    (hcase : IsPlainSplit sheets neg v o colour) :
    IsNegConnectedFrom sheets' neg' v o := by
  have ha' := htame.isAcuteAt hsplit
  have hsec := fun a => (htame.sameSector_iff hsplit (o := o) (o' := a))
  have holdface : ∀ a p, IsExposed sheets v a p →
      (IsNegFace sheets' neg' v a p ↔ IsNegFace sheets neg v a p) := fun a p he => by
    simp [IsNegFace, he, (hsplit a p).2 (.inl he), hkeep a p he]
  -- no new faces in a sector of one colour
  have const : (∀ a, SameSector sheets v o a → colour a = colour o) →
      IsNegConnectedFrom sheets' neg' v o := fun hc => by
    have hexp : ∀ a p, SameSector sheets v o a → IsExposed sheets' v a p →
        IsExposed sheets v a p := fun a p ha he => by
      by_contra hn
      refine ((hsplit a p).1 he).elim hn fun hne => hne ?_
      rw [hc _ (ha.trans (SameSector.flip hn)), hc a ha]
    exact isNegConnectedFrom_congr hold hexp (fun a ha => ((hsec a).1 ha).1) fun a p ha =>
      ⟨fun h => (holdface a p (hexp a p ha h.1)).1 h, fun h => (holdface a p h.1).2 h⟩
  rcases hcase with hc | hc | ⟨p₀, h₀, hflat⟩ | ⟨r, hr, hside⟩
  · exact const hc
  · exact isNegConnectedFrom_of_uniform ha' fun a b p q h h' hn he =>
      (hnew b q h' (hc b q ((hsec b).1 h').1) he).2
        ((hnew a p h (hc a p ((hsec a).1 h).1) hn.1).1 hn)
  · obtain ⟨y, hy⟩ := exists_plane_ne p₀ p₀
    obtain ⟨z, hz⟩ := exists_plane_ne p₀ y
    refine isNegConnectedFrom_of_flat ha' hz.1.symm hy.1.symm hz.2
      (fun a h => (hsplit a p₀).2 (.inl (h₀ a ((hsec a).1 h).1))) (fun a h h' hn => ?_)
      fun a b p q h h' hp hq hn he => ?_
    · exact (holdface _ _ (h₀ _ ((hsec _).1 h').1)).2 ((hflat z hz.1.symm).isNegFace
        ((hsec a).1 h).1 ((holdface a p₀ (h₀ a ((hsec a).1 h).1)).1 hn))
    · exact (hnew b q h' ((hflat q hq) b ((hsec b).1 h').1).1 he).2
        ((hnew a p h ((hflat p hp) a ((hsec a).1 h).1).1 hn.1).1 hn)
  · by_cases hc : ∀ a, SameSector sheets v o a → colour a = colour o
    · exact const hc
    push Not at hc
    obtain ⟨b, hb, hbne⟩ := hc
    have hlayer : ∀ a, SameSector sheets' v o a ↔
        SameSector sheets v o a ∧ a.side r = o.side r := fun a => by
      rw [hsec]
      refine and_congr_right fun ha => ⟨fun hca => ?_, fun e => hside a o ha .refl e⟩
      by_contra e
      refine hbne ((hside b a hb ha ?_).trans hca)
      have hbo : b.side r ≠ o.side r := fun e' => hbne (hside b o hb .refl e')
      exact (Bool.eq_not_of_ne hbo).trans (Bool.eq_not_of_ne e).symm
    cases w with
    | false =>
      have hkeep' : ∀ a p, IsNegFace sheets neg' v a p ↔ IsNegFace sheets neg v a p :=
        fun a p => and_congr_right fun he => by rw [hkeep a p he]
      refine isNegConnectedFrom_of_layer ha' (isNegConnectedFrom_congr hold (fun _ _ _ h => h)
        (fun _ h => h) fun a p _ => hkeep' a p) (fun a ha => (hr a ha).1)
        (fun a p ha hn => (hkeep' _ p).2 (hr.isNegFace ha ((hkeep' a p).1 hn))) hlayer
        fun a p h => ?_
      by_cases he : IsExposed sheets v a p
      · exact (holdface a p he).trans (hkeep' a p).symm
      · exact ⟨fun hn => absurd ((hnew a p h he hn.1).1 hn) (by simp), fun hn => absurd hn.1 he⟩
    | true =>
      refine isNegConnectedFrom_of_capped ha' (r := r) fun a h => ?_
      obtain ⟨has, har⟩ := (hlayer a).1 h
      have hn := (hr a has).1
      refine (hnew a r h hn ((hsplit a r).2 (.inr fun e => ?_))).2 rfl
      have := (hlayer (a.flip r)).1 ((hsec _).2
        ⟨has.trans (SameSector.flip hn), e.trans ((hsec a).1 h).2⟩)
      simp [har] at this

end FloerLinks.Lattice
