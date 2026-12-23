import Canon.Lemmas.Jacobi.Wheeling.Tree
import Canon.Lemmas.Jacobi.Wheeling.Recolour

/-!
# Merging two free legs in either order

Merging a leg `q` into a leg `p` keeps the leg at the place of `p`, and merging `p` into `q`
keeps it at the place of `q`. When the two legs have free colours, the second diagram, with its
remaining leg moved to the colour of `p`, is the first one with the orientation of the new
vertex reversed; so the two classes are opposite. This gives the facts on the vertex created by
merging the root of a rooted diagram into an end of a strut that are used to compute the graft of
a tree into a wheel.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} [DecidableEq S] {κ : S → SiteKind}

omit [DecidableEq S] in
/-- A leg lies at one site only. -/
theorem mem_legs_iff_eq (X : TangleDiagram S) {l : X.L} {c : S} (hl : l ∈ X.legs c) (s : S) :
    l ∈ X.legs s ↔ s = c :=
  ⟨fun h => by_contra fun hne => X.legs_disjoint s c hne h hl, fun h => h ▸ hl⟩

/-- Merging `q` into `p`, or `p` into `q` and moving the remaining leg to the colour of `p`,
gives diagrams that differ by the orientation of the new vertex, when `p` and `q` have free
colours. -/
theorem iso_fuse_flip_recolour (X : TangleDiagram S) {p q : X.L} (hpq : p ≠ q) (hqp : q ≠ p)
    {cp cq : S} (hp : p ∈ X.legs cp) (hq : q ∈ X.legs cq)
    (hcp : κ cp = SiteKind.asterisk ∨ κ cp = SiteKind.circledAsterisk)
    (hcq : κ cq = SiteKind.asterisk ∨ κ cq = SiteKind.circledAsterisk)
    (T : Finset {l : X.L // l ≠ p}) (hT : ∀ a, a ∈ T ↔ a = ⟨q, hqp⟩) :
    Iso κ (X.fuse p q hpq) (((X.fuse q p hqp).recolour cq cp T).swapSlots none 1 2) := by
  -- the two embeddings of the old half-edges correspond
  have key : ∀ x : HalfEdge X.V X.L,
      halfEdgeEquiv (Equiv.refl (Option X.V)) (flipLegs p q hpq) (fuseEquiv p q hpq (Sum.inl x))
        = Equiv.swap (Sum.inl (none, 1)) (Sum.inl (none, 2)) (fuseEquiv q p hqp (Sum.inl x)) := by
    rintro (⟨v, i⟩ | l)
    · rw [fuseEquiv_inl_inl, fuseEquiv_inl_inl, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl
    · by_cases h1 : l = q
      · subst h1
        rw [fuseEquiv_inl_inr_right, fuseEquiv_inl_inr_left, Equiv.swap_apply_right]
        rfl
      · by_cases h2 : l = p
        · subst h2
          rw [fuseEquiv_inl_inr_left, fuseEquiv_inl_inr_right, Equiv.swap_apply_left]
          rfl
        · rw [fuseEquiv_inl_inr_of_ne p q hpq h1 h2, fuseEquiv_inl_inr_of_ne q p hqp h2 h1,
            Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
          change Sum.inr (flipLegs p q hpq ⟨l, h1⟩) = _
          rw [flipLegs_of_ne p q hpq h1 h2]
  -- the pairing of the second diagram, as a permutation of its half-edges
  have main : ∀ P' : Equiv.Perm (HalfEdge (Option X.V) {l : X.L // l ≠ p}),
      (∀ y, P' (fuseEquiv q p hqp (Sum.inl y)) = fuseEquiv q p hqp (Sum.inl (X.graph.pair y))) →
      P' (Sum.inl (none, 0)) = Sum.inr ⟨q, hqp⟩ →
      (∀ x, Equiv.swap (Sum.inl (none, 1)) (Sum.inl (none, 2))
          (P' (Equiv.swap (Sum.inl (none, 1)) (Sum.inl (none, 2))
            (halfEdgeEquiv (Equiv.refl (Option X.V)) (flipLegs p q hpq)
              (fuseEquiv p q hpq (Sum.inl x)))))
        = halfEdgeEquiv (Equiv.refl (Option X.V)) (flipLegs p q hpq)
            (fuseEquiv p q hpq (Sum.inl (X.graph.pair x)))) ∧
      Equiv.swap (Sum.inl (none, 1)) (Sum.inl (none, 2))
          (P' (Equiv.swap (Sum.inl (none, 1)) (Sum.inl (none, 2)) (Sum.inl (none, 0))))
        = Sum.inr (flipLegs p q hpq ⟨p, hpq⟩) := by
    intro P' hemb h0
    constructor
    · intro x
      rw [key x, Equiv.swap_apply_self, hemb, ← key]
    · have e0 : Equiv.swap (Sum.inl (none, 1)) (Sum.inl (none, 2))
          (Sum.inl (none, 0) : HalfEdge (Option X.V) {l : X.L // l ≠ p}) = Sum.inl (none, 0) :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
      rw [e0, h0, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), flipLegs_self]
  obtain ⟨m1, m2⟩ := main (X.fuse q p hqp).graph.pair (fuse_pair_emb X hqp)
    (fuse_pair_none_zero X hqp)
  -- moving legs does not change the graph
  have hR : ∀ z : HalfEdge (Option X.V) {l : X.L // l ≠ p},
      (((X.fuse q p hqp).recolour cq cp T).swapSlots none 1 2).graph.pair z
        = Equiv.swap (Sum.inl (none, 1)) (Sum.inl (none, 2))
          ((X.fuse q p hqp).graph.pair (Equiv.swap (Sum.inl (none, 1)) (Sum.inl (none, 2)) z)) :=
    fun z => swapSlots_pair (X.fuse q p hqp) none 1 2 z
  refine Iso.of_fuse X hpq (Equiv.refl _) (flipLegs p q hpq) (fun x => ?_) ?_ (fun s => ?_)
  · exact (hR _).trans (m1 x)
  · exact (hR _).trans m2
  · by_cases hs : s = cq ∨ s = cp
    · -- a free colour: the two lists have the same members
      have hκs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk := by
        rcases hs with rfl | rfl
        · exact hcq
        · exact hcp
      have hmem : ∀ a : {l : X.L // l ≠ p},
          a ∈ ((X.fuse q p hqp).recolour cq cp T).legs s
            ↔ a ∈ ((X.fuse p q hpq).legs s).map (flipLegs p q hpq) := by
        intro a
        have e1 : a ∈ ((X.fuse q p hqp).recolour cq cp T).legs s
            ↔ (a.1 ∈ X.legs s ∧ ¬ (s = cq ∧ a = ⟨q, hqp⟩))
              ∨ (s = cp ∧ a.1 ∈ X.legs cq ∧ a = ⟨q, hqp⟩) :=
          ((X.fuse q p hqp).mem_recolourLegs cq cp T s a).trans
            (or_congr
              (and_congr (mem_fuse_legs X hqp s a) (not_congr (and_congr Iff.rfl (hT a))))
              (and_congr Iff.rfl (and_congr (mem_fuse_legs X hqp cq a) (hT a))))
        have e2 : a ∈ ((X.fuse p q hpq).legs s).map (flipLegs p q hpq)
            ↔ ((flipLegs p q hpq).symm a).1 ∈ X.legs s := by
          constructor
          · intro h
            obtain ⟨b, hb, hba⟩ := List.mem_map.mp h
            have hb' : b = (flipLegs p q hpq).symm a := by
              rw [← hba, Equiv.symm_apply_apply]
            exact (mem_fuse_legs X hpq s _).mp (hb' ▸ hb)
          · intro h
            exact List.mem_map.mpr
              ⟨_, (mem_fuse_legs X hpq s _).mpr h, Equiv.apply_symm_apply _ a⟩
        refine e1.trans (Iff.trans ?_ e2.symm)
        by_cases ha : a = ⟨q, hqp⟩
        · subst ha
          have e3 : (flipLegs p q hpq).symm ⟨q, hqp⟩ = ⟨p, hpq⟩ := by
            rw [Equiv.symm_apply_eq, flipLegs_self]
          rw [e3, mem_legs_iff_eq X hq s, mem_legs_iff_eq X hp s]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, -, -⟩)
            · exact absurd ⟨h1, rfl⟩ h2
            · exact h1
          · intro h
            exact Or.inr ⟨h, hq, rfl⟩
        · have hne : a.1 ≠ q := fun h => ha (Subtype.ext h)
          have e3 : (flipLegs p q hpq).symm a = ⟨a.1, hne⟩ := by
            rw [Equiv.symm_apply_eq, flipLegs_of_ne p q hpq hne a.2]
          rw [e3]
          constructor
          · rintro (⟨h1, -⟩ | ⟨-, -, h3⟩)
            · exact h1
            · exact absurd h3 ha
          · intro h
            exact Or.inl ⟨h, fun h' => ha h'.2⟩
      have hperm : (((X.fuse q p hqp).recolour cq cp T).legs s).Perm
          (((X.fuse p q hpq).legs s).map (flipLegs p q hpq)) :=
        (List.perm_ext_iff_of_nodup (((X.fuse q p hqp).recolour cq cp T).legs_nodup s)
          (((X.fuse p q hpq).legs_nodup s).map (flipLegs p q hpq).injective)).mpr hmem
      rcases hκs with h | h <;> rw [h] <;> exact hperm
    · rw [not_or] at hs
      refine SiteKind.SameLegs.of_eq _ ?_
      have hps : p ∉ X.legs s := fun h => hs.2 ((mem_legs_iff_eq X hp s).mp h)
      have hqs : q ∉ X.legs s := fun h => hs.1 ((mem_legs_iff_eq X hq s).mp h)
      exact ((X.fuse q p hqp).recolourLegs_of_ne T hs.1 hs.2).trans
        (filterMap_flipLegs_of_notMem p q hpq (X.legs s) hps hqs)

/-- The diagram with moved legs depends on the set of moved legs only through the legs of the
first colour that it contains. -/
theorem recolour_congr (D : TangleDiagram S) (x y : S) {T T' : Finset D.L}
    (h : ∀ a ∈ D.legs x, a ∈ T ↔ a ∈ T') : D.recolour x y T = D.recolour x y T' := by
  refine mk_legs_congr _ (funext fun s => ?_) ..
  change movedLegs (s = x) (s = y) T (D.legs s) (D.legs x)
    = movedLegs (s = x) (s = y) T' (D.legs s) (D.legs x)
  unfold movedLegs
  congr 1
  · refine List.filter_congr fun a ha => ?_
    by_cases hs : s = x
    · subst hs
      simp [h a ha]
    · simp [hs]
  · split_ifs
    · refine List.filter_congr fun a ha => ?_
      simp [h a ha]
    · rfl

variable {k : Type*} [CommRing k]

/-- Merging `p` into `q` and moving the legs of a set `T` from the colour of `q` to the colour of
`p`, or merging `q` into `p`, gives opposite classes, when `p` and `q` have free colours and
the remaining leg is the only leg of the colour of `q` in `T`. -/
theorem of_recolour_fuse (X : TangleDiagram S) {p q : X.L} (hpq : p ≠ q) (hqp : q ≠ p)
    {cp cq : S} (hp : p ∈ X.legs cp) (hq : q ∈ X.legs cq)
    (hcp : κ cp = SiteKind.asterisk ∨ κ cp = SiteKind.circledAsterisk)
    (hcq : κ cq = SiteKind.asterisk ∨ κ cq = SiteKind.circledAsterisk)
    (T : Finset {l : X.L // l ≠ p}) (hT : ∀ a : {l : X.L // l ≠ p}, a.1 ∈ X.legs cq →
      (a ∈ T ↔ a.1 = q)) :
    TangleSpace.of k κ ((X.fuse q p hqp).recolour cq cp T)
      = - TangleSpace.of k κ (X.fuse p q hpq) := by
  have hT' : ∀ a : {l : X.L // l ≠ p},
      a ∈ (Finset.univ.filter fun b : {l : X.L // l ≠ p} => b.1 = q) ↔ a = ⟨q, hqp⟩ := fun a => by
    rw [Finset.mem_filter, Subtype.ext_iff]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hc : (X.fuse q p hqp).recolour cq cp T
      = (X.fuse q p hqp).recolour cq cp
        (Finset.univ.filter fun b : {l : X.L // l ≠ p} => b.1 = q) :=
    recolour_congr _ cq cp fun a ha =>
      (hT a ((mem_fuse_legs X hqp cq a).mp ha)).trans
        ((hT' a).trans Subtype.ext_iff).symm
  have h := TangleSpace.of_iso (k := k)
    (iso_fuse_flip_recolour (κ := κ) X hpq hqp hp hq hcp hcq _ hT')
  have h2 := TangleSpace.of_swapSlots (k := k) (κ := κ)
    ((X.fuse q p hqp).recolour cq cp
      (Finset.univ.filter fun b : {l : X.L // l ≠ p} => b.1 = q)) none
    (i := 1) (j := 2) (by decide)
  rw [hc]
  exact neg_eq_iff_eq_neg.mp (h2.symm.trans h)

end TangleDiagram

end Jacobi

end
