import Canon.Lemmas.Jacobi.SymmetrizationInjective
import Canon.Lemmas.Jacobi.LinkRelation
import Canon.Lemmas.Jacobi.Wheeling.LinkKernel

/-!
# The symmetrization map onto a circle is injective

The symmetrization map at a site `s` that places the free legs of one colour on a circle is
injective when every other site is a free colour with link relations. For one colour alone this
says that the algebra `B` of open diagrams embeds into the algebra `C` of diagrams on the Wilson
loop; for two colours it is the isomorphism `B(x, y) → C(x | y)` of Bar-Natan, Le and Thurston.

The proof reduces the statement to the Poincaré–Birkhoff–Witt theorem for an interval
(`Jacobi.symmetrizationAt_injective`). In the space of diagrams with a strand at `s` and plain
free colours elsewhere, let `N` be the kernel of the composite of the left inverse of the
symmetrization map onto the strand with the map that imposes the link relations. The
symmetrization of a link relator lies in `N`; as two orderings of the legs on the strand differ
by diagrams with fewer legs there, induction on the number of these legs shows that the link
relators of all diagrams with a strand lie in `N`. Moving the first leg of the strand to its end
changes a diagram by the sum of the diagrams in which this leg is merged into the others on the
strand, which by the Kirchhoff law is minus the sum of the link relators of that leg at the other
sites. Hence the composite descends to the space of diagrams with a circle at `s`, and gives a
left inverse of the symmetrization map onto the circle.

## Main results

* `Jacobi.TangleSpace.linkRelator_mem_of_orderingSum_mem`: a submodule that contains the averages
  of the link relators over the orderings of the legs on a strand contains the link relators.
* `Jacobi.TangleSpace.of_setLegs_rotate_sub_mem`: rotating the legs on a strand changes a diagram
  by link relators at the other sites.
* `Jacobi.TangleSpace.circleLift`: the left inverse of the symmetrization map onto a circle.
* `Jacobi.symmetrizationAt_injective_of_circle`: the symmetrization map onto a circle is
  injective.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

section relators

variable {k : Type*} [CommRing k] {S : Type}

/-- The link relator as the class of a formal combination of diagrams. -/
theorem linkRelator_eq_mk (κ : S → SiteKind) (t : S) (D : TangleDiagram S) (ℓ : D.L) :
    linkRelator (k := k) κ t D ℓ = mk k κ (∑ v : {v : D.L // v ≠ ℓ},
      if v.1 ∈ D.legs t then Finsupp.single (D.fuse v.1 ℓ v.2) (1 : k) else 0) := by
  rw [linkRelator, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rfl
  · exact (map_zero _).symm

/-- Equal diagrams have equal link relators. -/
theorem linkRelator_congr (κ : S → SiteKind) (t : S) {X Y : TangleDiagram S} (h : X = Y)
    {ℓ : X.L} {ℓ' : Y.L} (hℓ : HEq ℓ ℓ') :
    linkRelator (k := k) κ t X ℓ = linkRelator κ t Y ℓ' := by
  subst h
  cases hℓ
  rfl

/-- The link relator of any leg at a site `t` is the link relator of a leg at `t` of another
diagram: the leg can be moved to `t` without changing the diagrams in which it is merged. -/
theorem exists_linkRelator_eq (κ : S → SiteKind) (t : S) (D : TangleDiagram S) (ℓ : D.L) :
    ∃ (D' : TangleDiagram S) (ℓ' : D'.L), ℓ' ∈ D'.legs t ∧
      linkRelator (k := k) κ t D' ℓ' = linkRelator κ t D ℓ := by
  obtain ⟨D', ℓ', hℓ', h⟩ := exists_link_eq (k := k) D t ℓ
  exact ⟨D', ℓ', hℓ', by rw [linkRelator_eq_mk, linkRelator_eq_mk, h]⟩

end relators

section strand

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ : S → SiteKind} {s : S}

omit [DecidableEq S] in
/-- Merging two legs of equal diagrams gives equal diagrams. -/
theorem _root_.Jacobi.TangleDiagram.fuse_congr {X Y : TangleDiagram S} (h : X = Y) {p q : X.L}
    {p' q' : Y.L} (hp : HEq p p') (hq : HEq q q') (hpq : p ≠ q) (hpq' : p' ≠ q') :
    X.fuse p q hpq = Y.fuse p' q' hpq' := by
  subst h
  cases hp
  cases hq
  rfl

/-- STU for two neighbours `a`, `q` of a reordering of the legs on a component of the skeleton:
exchanging them costs the diagram in which they are merged. -/
theorem of_setLegs_swap_sub (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (F : TangleDiagram S) {a q : F.L} {u w : List F.L}
    (h : (u ++ a :: q :: w).Perm (F.legs s)) (haq : a ≠ q) :
    of k κ (F.setLegs s (u ++ a :: q :: w)) - of k κ (F.setLegs s (u ++ q :: a :: w))
      = of k κ ((F.setLegs s (u ++ a :: q :: w)).fuse a q haq) := by
  have hl : (F.setLegs s (u ++ a :: q :: w)).legs s = u ++ a :: q :: w := setLegs_legs_self F h
  have h1 := of_stu (k := k) (κ := κ) (F.setLegs s (u ++ a :: q :: w)) haq hs hl
  rw [setLegs_permLegs_swap F s h] at h1
  exact h1.symm

/-- The link relator at a site `t` of a diagram whose legs at another site `s` are reordered, as
a sum over the legs of the diagram. -/
theorem linkRelator_setLegs (κ : S → SiteKind) (D : TangleDiagram S) {t : S} (hts : t ≠ s)
    (l : List D.L) (ℓ : D.L) :
    linkRelator (k := k) κ t (D.setLegs s l) ℓ = ∑ v : {v : D.L // v ≠ ℓ},
      if v.1 ∈ D.legs t then of k κ ((D.setLegs s l).fuse v.1 ℓ v.2) else 0 := by
  unfold linkRelator
  rw [setLegs_legs_of_ne D l hts]
  rfl

/-- Exchanging two neighbours `p`, `q` on the strand at `s` changes the link relator of a leg
`ℓ` at another site `t` by the link relator of `ℓ` at `t` in the diagram in which `p` and `q`
are merged. -/
theorem linkRelator_setLegs_sub (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (D : TangleDiagram S) {t : S} (hts : t ≠ s) {ℓ : D.L} (hℓ : ℓ ∈ D.legs t)
    {u w : List D.L} {p q : D.L} (hl : (u ++ p :: q :: w).Perm (D.legs s)) (hpq : p ≠ q)
    (hqℓ : q ≠ ℓ) :
    linkRelator (k := k) κ t (D.setLegs s (u ++ p :: q :: w)) ℓ
        - linkRelator κ t (D.setLegs s (u ++ q :: p :: w)) ℓ
      = linkRelator κ t ((D.setLegs s (u ++ p :: q :: w)).fuse p q hpq) ⟨ℓ, hqℓ.symm⟩ := by
  have hl' : (u ++ q :: p :: w).Perm (D.legs s) :=
    ((List.Perm.swap p q w).append_left u).trans hl
  have hp : p ∈ D.legs s := hl.mem_iff.mp (by simp)
  have hq : q ∈ D.legs s := hl.mem_iff.mp (by simp)
  have hℓs : ℓ ∉ D.legs s := fun h => D.legs_disjoint t s hts hℓ h
  have hpℓ : p ≠ ℓ := fun h => hℓs (h ▸ hp)
  have hqt : q ∉ D.legs t := fun h => D.legs_disjoint t s hts h hq
  have hpt : p ∉ D.legs t := fun h => D.legs_disjoint t s hts h hp
  rw [linkRelator_setLegs κ D hts, linkRelator_setLegs κ D hts, ← Finset.sum_sub_distrib]
  have h1t : (D.setLegs s (u ++ p :: q :: w)).legs t = D.legs t := setLegs_legs_of_ne D _ hts
  unfold linkRelator
  symm
  refine Fintype.sum_of_injective
    (fun x : {x : {x : D.L // x ≠ q} // x ≠ ⟨ℓ, hqℓ.symm⟩} =>
      (⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩ : {v : D.L // v ≠ ℓ}))
    (fun a b h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))) _ _ ?_ ?_
  · intro v hv
    have hvq : v.1 = q := by
      by_contra hne
      exact hv ⟨⟨⟨v.1, hne⟩, fun h => v.2 (congrArg Subtype.val h)⟩, rfl⟩
    have e1 : v.1 ∉ D.legs t := by rw [hvq]; exact hqt
    rw [if_neg e1, if_neg e1, sub_zero]
  · intro x
    obtain ⟨⟨v, hvq⟩, hx⟩ := x
    have hvℓ : v ≠ ℓ := fun h => hx (Subtype.ext h)
    have hmem : (⟨v, hvq⟩ : {x : D.L // x ≠ q}) ∈
        ((D.setLegs s (u ++ p :: q :: w)).fuse p q hpq).legs t ↔ v ∈ D.legs t := by
      have h := mem_fuse_legs (D.setLegs s (u ++ p :: q :: w)) hpq t ⟨v, hvq⟩
      rw [h1t] at h
      exact h
    dsimp only
    split_ifs with h1 h2 h2
    · have hvp : v ≠ p := fun h => hpt (h ▸ h2)
      -- the two diagrams in which `ℓ` is merged into `v` differ by an exchange of neighbours
      have f1 : (u ++ p :: q :: w).filterMap (D.keepLeg ℓ)
          = u.filterMap (D.keepLeg ℓ) ++ ⟨p, hpℓ⟩ :: ⟨q, hqℓ⟩ :: w.filterMap (D.keepLeg ℓ) := by
        simp [List.filterMap_append, keepLeg, hpℓ, hqℓ]
      have f2 : (u ++ q :: p :: w).filterMap (D.keepLeg ℓ)
          = u.filterMap (D.keepLeg ℓ) ++ ⟨q, hqℓ⟩ :: ⟨p, hpℓ⟩ :: w.filterMap (D.keepLeg ℓ) := by
        simp [List.filterMap_append, keepLeg, hpℓ, hqℓ]
      have e1 : (D.setLegs s (u ++ p :: q :: w)).fuse v ℓ hvℓ = (D.fuse v ℓ hvℓ).setLegs s
          (u.filterMap (D.keepLeg ℓ) ++ ⟨p, hpℓ⟩ :: ⟨q, hqℓ⟩ :: w.filterMap (D.keepLeg ℓ)) :=
        (setLegs_fuse D s hl v ℓ hvℓ).trans (by rw [f1]; rfl)
      have e2 : (D.setLegs s (u ++ q :: p :: w)).fuse v ℓ hvℓ = (D.fuse v ℓ hvℓ).setLegs s
          (u.filterMap (D.keepLeg ℓ) ++ ⟨q, hqℓ⟩ :: ⟨p, hpℓ⟩ :: w.filterMap (D.keepLeg ℓ)) :=
        (setLegs_fuse D s hl' v ℓ hvℓ).trans (by rw [f2]; rfl)
      have hperm : (u.filterMap (D.keepLeg ℓ) ++ ⟨p, hpℓ⟩ :: ⟨q, hqℓ⟩ ::
          w.filterMap (D.keepLeg ℓ)).Perm ((D.fuse v ℓ hvℓ).legs s) := by
        rw [← f1]
        exact hl.filterMap _
      have hpq' : (⟨p, hpℓ⟩ : {x : D.L // x ≠ ℓ}) ≠ ⟨q, hqℓ⟩ :=
        fun h => hpq (congrArg Subtype.val h)
      have e3 := fuse_congr e1 (p := ⟨p, hpℓ⟩) (q := ⟨q, hqℓ⟩) (p' := ⟨p, hpℓ⟩)
        (q' := ⟨q, hqℓ⟩) HEq.rfl HEq.rfl hpq' hpq'
      rw [e1, e2]
      refine Eq.trans ?_ (of_setLegs_swap_sub hs (D.fuse v ℓ hvℓ) hperm hpq').symm
      exact (of_iso (iso_fuse_fuse_comm κ (D.setLegs s (u ++ p :: q :: w)) hvℓ hpq hvp hvq
        hpℓ.symm hqℓ.symm)).trans (congrArg (of k κ) e3)
    · exact absurd (hmem.mp h1) h2
    · exact absurd (hmem.mpr h2) h1
    · rw [sub_zero]

/-- A submodule of a space of diagrams with a strand at `s` that contains, for every diagram,
the sum over the orderings of the legs on the strand of the link relators at the other sites,
divided by the number of orderings, contains these link relators themselves. Two orderings give
link relators that differ by link relators of diagrams with fewer legs on the strand, so this
follows by induction on the number of these legs. -/
theorem linkRelator_mem_of_orderingSum_mem
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (N : Submodule k (TangleSpace k κ))
    (c : ℕ → k) (hc : ∀ n, c n * (n.factorial : k) = 1)
    (hN : ∀ (D : TangleDiagram S) (t : S) (ℓ : D.L), t ≠ s → ℓ ∈ D.legs t →
      c (D.numLegs s) • ((D.legs s).permutations.map
        fun l => linkRelator (k := k) κ t (D.setLegs s l) ℓ).sum ∈ N)
    (D : TangleDiagram S) {t : S} (hts : t ≠ s) {ℓ : D.L} (hℓ : ℓ ∈ D.legs t) :
    linkRelator κ t D ℓ ∈ N := by
  suffices H : ∀ (n : ℕ) (D : TangleDiagram S) (ℓ : D.L), D.numLegs s = n → ℓ ∈ D.legs t →
      linkRelator (k := k) κ t D ℓ ∈ N from H _ D ℓ rfl hℓ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D ℓ hn hℓ
    have hℓs : ℓ ∉ D.legs s := fun h => D.legs_disjoint t s hts hℓ h
    -- exchanging two neighbours on the strand
    have hadj : ∀ (u w : List D.L) (p q : D.L), (u ++ p :: q :: w).Perm (D.legs s) →
        linkRelator (k := k) κ t (D.setLegs s (u ++ p :: q :: w)) ℓ
          - linkRelator κ t (D.setLegs s (u ++ q :: p :: w)) ℓ ∈ N := by
      intro u w p q hl
      have hpq : p ≠ q := ne_of_perm_legs D hl
      have hq : q ∈ D.legs s := hl.mem_iff.mp (by simp)
      have hqℓ : q ≠ ℓ := fun h => hℓs (h ▸ hq)
      rw [linkRelator_setLegs_sub hs D hts hℓ hl hpq hqℓ]
      refine ih _ ?_ _ _ rfl ?_
      · rw [← hn]
        exact numLegs_setLegs_fuse_lt D hl hpq le_rfl
      · have h := mem_fuse_legs (D.setLegs s (u ++ p :: q :: w)) hpq t ⟨ℓ, hqℓ.symm⟩
        rw [setLegs_legs_of_ne D _ hts] at h
        exact h.mpr hℓ
    -- any two orderings
    have hperm : ∀ l l' : List D.L, l.Perm l' → ∀ u : List D.L, (u ++ l).Perm (D.legs s) →
        linkRelator (k := k) κ t (D.setLegs s (u ++ l)) ℓ
          - linkRelator κ t (D.setLegs s (u ++ l')) ℓ ∈ N := by
      intro l l' h
      induction h with
      | nil =>
        intro u _
        rw [sub_self]
        exact N.zero_mem
      | @cons x l₁ l₂ _ ih' =>
        intro u hu
        have h1 := ih' (u ++ [x]) (by rw [List.append_assoc]; exact hu)
        rw [List.append_assoc, List.append_assoc] at h1
        exact h1
      | swap x y l₁ => exact fun u hu => hadj u l₁ y x hu
      | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
        intro u hu
        have h1 := ih₁ u hu
        have h2 := ih₂ u ((h₁.symm.append_left u).trans hu)
        have h3 := N.add_mem h1 h2
        rwa [sub_add_sub_cancel] at h3
    -- the average over the orderings
    have hsum : ((D.legs s).permutations.map
        fun l => linkRelator (k := k) κ t (D.setLegs s l) ℓ).sum ∈ N := by
      have h := N.smul_mem ((D.numLegs s).factorial : k) (hN D t ℓ hts hℓ)
      rwa [smul_smul, mul_comm, hc, one_smul] at h
    have hdiff : ((D.legs s).permutations.map fun l =>
        linkRelator (k := k) κ t D ℓ - linkRelator κ t (D.setLegs s l) ℓ).sum ∈ N := by
      refine list_sum_mem fun x hx => ?_
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      have h := hperm (D.legs s) l (List.mem_permutations.mp hl).symm [] (List.Perm.refl _)
      rw [List.nil_append, List.nil_append,
        linkRelator_congr κ t (setLegs_self D s) (ℓ := ℓ) (ℓ' := ℓ) HEq.rfl] at h
      exact h
    have htotal := N.add_mem hdiff hsum
    rw [list_sum_map_sub, sub_add_cancel, List.map_const', List.sum_replicate,
      List.length_permutations] at htotal
    have h := N.smul_mem (c (D.numLegs s)) htotal
    rwa [← Nat.cast_smul_eq_nsmul k, smul_smul, show (D.legs s).length = D.numLegs s from rfl,
      hc, one_smul] at h

/-- The same for the link relator of any leg of the diagram, on the strand or not. -/
theorem linkRelator_mem_of_orderingSum_mem'
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (N : Submodule k (TangleSpace k κ))
    (c : ℕ → k) (hc : ∀ n, c n * (n.factorial : k) = 1)
    (hN : ∀ (D : TangleDiagram S) (t : S) (ℓ : D.L), t ≠ s → ℓ ∈ D.legs t →
      c (D.numLegs s) • ((D.legs s).permutations.map
        fun l => linkRelator (k := k) κ t (D.setLegs s l) ℓ).sum ∈ N)
    (D : TangleDiagram S) {t : S} (hts : t ≠ s) (ℓ : D.L) :
    linkRelator κ t D ℓ ∈ N := by
  obtain ⟨D', ℓ', hℓ', h⟩ := exists_linkRelator_eq (k := k) κ t D ℓ
  rw [← h]
  exact linkRelator_mem_of_orderingSum_mem hs N c hc hN D' hts hℓ'

omit [DecidableEq S] in
/-- A sum over the legs that do not lie at the site `s` is the sum, over the other sites that
carry a leg, of the sums over the legs at these sites. -/
theorem exists_sum_legs_eq {M : Type*} [AddCommMonoid M] (F : TangleDiagram S) (s : S) (a : F.L)
    (g : {v : F.L // v ≠ a} → M) :
    ∃ T : Finset S, s ∉ T ∧
      ∑ v : {v : F.L // v ≠ a}, (if v.1 ∈ F.legs s then 0 else g v)
        = ∑ t ∈ T, ∑ v : {v : F.L // v ≠ a}, if v.1 ∈ F.legs t then g v else 0 := by
  classical
  choose σ hσ using F.legs_cover
  have huniq : ∀ (v : F.L) (t : S), v ∈ F.legs t ↔ t = σ v := fun v t =>
    ⟨fun h => by_contra fun hne => F.legs_disjoint t (σ v) hne h (hσ v), fun h => h ▸ hσ v⟩
  refine ⟨(Finset.univ.image σ).erase s, Finset.notMem_erase _ _, ?_⟩
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : ∀ t, (if v.1 ∈ F.legs t then g v else 0) = if t = σ v.1 then g v else 0 := by
    intro t
    by_cases h : t = σ v.1
    · rw [if_pos h, if_pos ((huniq v.1 t).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((huniq v.1 t).mp h'))]
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_ite_eq']
  by_cases hv : v.1 ∈ F.legs s
  · rw [if_pos hv, if_neg]
    rw [Finset.mem_erase]
    exact fun h => h.1 ((huniq v.1 s).mp hv).symm
  · rw [if_neg hv, if_pos]
    rw [Finset.mem_erase]
    exact ⟨fun h => hv ((huniq v.1 s).mpr h.symm),
      Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, rfl⟩⟩

/-- Moving the first leg of a strand to its end changes a diagram by link relators of this leg at
the other sites: by STU the change is the sum of the diagrams in which the leg is merged into the
other legs of the strand, and by the Kirchhoff law this is minus the sum of the diagrams in which
it is merged into the legs at the other sites. -/
theorem of_setLegs_cons_sub_mem [Invertible (2 : k)]
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (N : Submodule k (TangleSpace k κ))
    (hN : ∀ (D : TangleDiagram S) (t : S) (ℓ : D.L), t ≠ s → linkRelator (k := k) κ t D ℓ ∈ N)
    (F : TangleDiagram S) {a : F.L} {r : List F.L} (hperm : (a :: r).Perm (F.legs s)) :
    of k κ (F.setLegs s (a :: r)) - of k κ (F.setLegs s (r ++ [a])) ∈ N := by
  classical
  have hperm' : (r ++ [a]).Perm (F.legs s) := (List.perm_append_singleton a r).trans hperm
  have hnd : (a :: r).Nodup := hperm.nodup_iff.mpr (F.legs_nodup s)
  have har : a ∉ r := (List.nodup_cons.mp hnd).1
  have hslide := of_setLegs_slide (k := k) (κ := κ) F hs a r [] [] (by simpa using hperm)
  simp only [List.nil_append, List.append_nil] at hslide
  rw [hslide]
  set m₀ := r.filterMap (F.keepLeg a) with hm₀
  have hfuse : ∀ v : {v : F.L // v ≠ a},
      (F.setLegs s (r ++ [a])).fuse v.1 a v.2 = F.fuseSetLegs s v.1 a v.2 m₀ := by
    intro v
    rw [setLegs_fuse F s hperm' v.1 a v.2, hm₀]
    congr 1
    simp only [List.filterMap_append, List.filterMap_cons, keepLeg_self, List.filterMap_nil,
      List.append_nil]
  have hmem : ∀ v : {v : F.L // v ≠ a}, v.1 ∈ r ↔ v.1 ∈ F.legs s := fun v => by
    rw [← hperm.mem_iff, List.mem_cons]
    exact ⟨Or.inr, fun h => h.resolve_left v.2⟩
  -- the sum over the legs on the strand, as a sum over all legs
  have e1 : (r.map (slideTerm k κ F s a m₀)).sum = ∑ v : {v : F.L // v ≠ a},
      if v.1 ∈ F.legs s then of k κ ((F.setLegs s (r ++ [a])).fuse v.1 a v.2) else 0 := by
    rw [← List.sum_toFinset _ (List.nodup_cons.mp hnd).2]
    have e2 : ∑ v ∈ r.toFinset, slideTerm k κ F s a m₀ v
        = ∑ v ∈ Finset.univ.filter (· ≠ a), if v ∈ r then slideTerm k κ F s a m₀ v else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨fun e => har (e ▸ h), h⟩, fun h => h.2⟩
    rw [e2, Finset.sum_subtype (Finset.univ.filter (· ≠ a)) (p := (· ≠ a)) (by simp)]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v.1 ∈ r
    · rw [if_pos hv, if_pos ((hmem v).mp hv), slideTerm, dif_pos v.2, hfuse v]
    · rw [if_neg hv, if_neg (fun h => hv ((hmem v).mpr h))]
  -- the Kirchhoff law
  have hk := sum_fuse_eq_zero (k := k) (κ := κ) (F.setLegs s (r ++ [a])) a Set.univ
    (fun _ _ _ _ => Set.mem_univ _)
  have hk' : ∑ v : {v : F.L // v ≠ a}, of k κ ((F.setLegs s (r ++ [a])).fuse v.1 a v.2) = 0 := by
    rw [← hk]
    exact Finset.sum_congr rfl fun v _ => (if_pos (Set.mem_univ _)).symm
  obtain ⟨T, hT, hsplit⟩ := exists_sum_legs_eq F s a
    (fun v => of k κ ((F.setLegs s (r ++ [a])).fuse v.1 a v.2))
  have e3 : - (r.map (slideTerm k κ F s a m₀)).sum = ∑ t ∈ T, ∑ v : {v : F.L // v ≠ a},
      if v.1 ∈ F.legs t then of k κ ((F.setLegs s (r ++ [a])).fuse v.1 a v.2) else 0 := by
    rw [← hsplit, e1, neg_eq_iff_add_eq_zero, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) hk'
    split_ifs
    · rw [add_zero]
    · rw [zero_add]
  rw [e3]
  refine N.sum_mem fun t ht => ?_
  have hts : t ≠ s := fun h => hT (h ▸ ht)
  rw [← linkRelator_setLegs κ F hts]
  exact hN (F.setLegs s (r ++ [a])) t a hts

/-- Rotating the legs on a strand changes a diagram by link relators at the other sites. -/
theorem of_setLegs_rotate_sub_mem [Invertible (2 : k)]
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (N : Submodule k (TangleSpace k κ))
    (hN : ∀ (D : TangleDiagram S) (t : S) (ℓ : D.L), t ≠ s → linkRelator (k := k) κ t D ℓ ∈ N)
    (F : TangleDiagram S) {l : List F.L} (hl : l.Perm (F.legs s)) (n : ℕ) :
    of k κ (F.setLegs s l) - of k κ (F.setLegs s (l.rotate n)) ∈ N := by
  induction n with
  | zero =>
    rw [List.rotate_zero, sub_self]
    exact N.zero_mem
  | succ n ih =>
    have hrot : l.rotate (n + 1) = (l.rotate n).rotate 1 := (List.rotate_rotate l n 1).symm
    rw [hrot]
    have hln : (l.rotate n).Perm (F.legs s) := (List.rotate_perm l n).trans hl
    rcases hl' : l.rotate n with _ | ⟨a, r⟩
    · rw [hl'] at ih
      exact ih
    · rw [hl'] at ih hln
      have h1 := of_setLegs_cons_sub_mem hs N hN F hln
      have h2 := N.add_mem ih h1
      rw [sub_add_sub_cancel] at h2
      rw [List.rotate_cons_succ, List.rotate_zero]
      exact h2

end strand

section circle

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S]

/-- The kinds of the sites when the site `s` is a strand and every other site is a plain free
colour. -/
def strandAmongFree (s : S) : S → SiteKind :=
  Function.update (fun _ => SiteKind.asterisk) s SiteKind.interval

/-- In `strandAmongFree s` the site `s` itself is a strand. -/
theorem strandAmongFree_self (s : S) : strandAmongFree s s = SiteKind.interval :=
  Function.update_self _ _ _

/-- In `strandAmongFree s` every site other than `s` is a plain free colour. -/
theorem strandAmongFree_of_ne {s t : S} (h : t ≠ s) : strandAmongFree s t = SiteKind.asterisk :=
  Function.update_of_ne h _ _

/-- No site of `strandAmongFree s` carries link relations. -/
theorem strandAmongFree_ne_circledAsterisk (s t : S) :
    strandAmongFree s t ≠ SiteKind.circledAsterisk := by
  by_cases h : t = s
  · subst h
    rw [strandAmongFree_self]
    exact fun e => by cases e
  · rw [strandAmongFree_of_ne h]
    exact fun e => by cases e

/-- A colour that is plain or carries link relations is obtained from a plain colour by imposing
link relations or not. -/
theorem linked_of_free {κ : S → SiteKind} {s : S}
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hlink : ∀ t, t ≠ s → κ t = SiteKind.circledAsterisk) (t : S) :
    κ t = (fun _ : S => SiteKind.asterisk) t ∨
      ((fun _ : S => SiteKind.asterisk) t = SiteKind.asterisk ∧
        κ t = SiteKind.circledAsterisk) := by
  by_cases h : t = s
  · subst h
    exact hs.imp id fun h => ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, hlink t h⟩

variable (k) in
/-- The left inverse of the symmetrization map onto a strand at `s`, among plain free colours,
followed by the map that imposes the link relations of the kinds `κ`. -/
def unstrand (s : S) (κ : S → SiteKind)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hlink : ∀ t, t ≠ s → κ t = SiteKind.circledAsterisk) :
    TangleSpace k (strandAmongFree s) →ₗ[k] TangleSpace k κ :=
  (toLinked (k := k) (fun _ => SiteKind.asterisk) κ (linked_of_free hs hlink)).comp
    (pbwLift k s (fun _ => SiteKind.asterisk) (strandAmongFree s) rfl (strandAmongFree_self s)
      (fun _ h => strandAmongFree_of_ne h) (strandAmongFree_ne_circledAsterisk s))

/-- On the symmetrization of a diagram with free legs, the map `unstrand` gives the class of the
diagram. -/
theorem unstrand_orderingSum {s : S} {κ : S → SiteKind}
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hlink : ∀ t, t ≠ s → κ t = SiteKind.circledAsterisk) (D : TangleDiagram S) :
    unstrand k s κ hs hlink
      (((D.numLegs s).factorial : k)⁻¹ • ((D.legs s).permutations.map
        fun l => of k (strandAmongFree s) (D.setLegs s l)).sum) = of k κ D := by
  have h := pbwLift_symmetrizationAt_of (k := k) (s := s) (κ := fun _ => SiteKind.asterisk)
    (κ' := strandAmongFree s) rfl (strandAmongFree_self s) (fun _ h => strandAmongFree_of_ne h)
    (strandAmongFree_ne_circledAsterisk s) D
  have h1 : symmetrizationAt k s (fun _ => SiteKind.asterisk) (strandAmongFree s)
      (Or.inl ⟨rfl, strandAmongFree_self s⟩) (fun _ h => strandAmongFree_of_ne h)
      (of k (fun _ => SiteKind.asterisk) D) =
        ((D.numLegs s).factorial : k)⁻¹ • ((D.legs s).permutations.map
          fun l => of k (strandAmongFree s) (D.setLegs s l)).sum :=
    lift_of _ _ _ _ _ _ D
  rw [h1] at h
  rw [unstrand, LinearMap.comp_apply, h, toLinked_of]

/-- The kernel of `unstrand` contains the averages, over the orderings of the legs on the
strand, of the link relators at the other sites: such an average is the symmetrization of a link
relator of the space with free legs, which vanishes when the link relations are imposed. -/
theorem smul_sum_linkRelator_mem_ker_unstrand {s : S} {κ : S → SiteKind}
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hlink : ∀ t, t ≠ s → κ t = SiteKind.circledAsterisk) (D : TangleDiagram S) {t : S}
    (hts : t ≠ s) {ℓ : D.L} (hℓ : ℓ ∈ D.legs t) :
    ((D.numLegs s).factorial : k)⁻¹ • ((D.legs s).permutations.map
      fun l => linkRelator (k := k) (strandAmongFree s) t (D.setLegs s l) ℓ).sum
        ∈ LinearMap.ker (unstrand k s κ hs hlink) := by
  have hq : ℓ ∉ D.legs s := fun h => D.legs_disjoint t s hts hℓ h
  have key : ∑ v : {v : D.L // v ≠ ℓ}, (if v.1 ∈ D.legs t then
      orderingSum (strandAmongFree s) s (fun n => ((n.factorial : k))⁻¹) (D.fuse v.1 ℓ v.2)
        else 0) = ((D.numLegs s).factorial : k)⁻¹ • ((D.legs s).permutations.map
          fun l => linkRelator (k := k) (strandAmongFree s) t (D.setLegs s l) ℓ).sum := by
    have h1 : ∀ v : {v : D.L // v ≠ ℓ}, (if v.1 ∈ D.legs t then
        orderingSum (strandAmongFree s) s (fun n => ((n.factorial : k))⁻¹) (D.fuse v.1 ℓ v.2)
          else 0) = ((D.numLegs s).factorial : k)⁻¹ • ((D.legs s).permutations.map fun l =>
            if v.1 ∈ D.legs t then of k (strandAmongFree s) ((D.setLegs s l).fuse v.1 ℓ v.2)
              else 0).sum := by
      intro v
      split_ifs
      · exact orderingSum_fuse _ D v.1 ℓ v.2 hq
      · rw [List.sum_map_zero, smul_zero]
    rw [Finset.sum_congr rfl fun v _ => h1 v, ← Finset.smul_sum, finset_sum_list_sum]
    congr 2
    exact List.map_congr_left fun l _ => (linkRelator_setLegs (strandAmongFree s) D hts l ℓ).symm
  rw [LinearMap.mem_ker, ← key, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
    (of_link_of_mem (k := k) (κ := κ) D (hlink t hts) (Or.inr (hlink t hts)) hℓ)
  split_ifs
  · exact unstrand_orderingSum hs hlink (D.fuse v.1 ℓ v.2)
  · exact map_zero _

/-- The kernel of `unstrand` contains the link relators at the sites other than the strand. -/
theorem linkRelator_mem_ker_unstrand {s : S} {κ : S → SiteKind}
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hlink : ∀ t, t ≠ s → κ t = SiteKind.circledAsterisk) (D : TangleDiagram S) (t : S)
    (ℓ : D.L) (hts : t ≠ s) :
    linkRelator (k := k) (strandAmongFree s) t D ℓ ∈ LinearMap.ker (unstrand k s κ hs hlink) :=
  linkRelator_mem_of_orderingSum_mem' (Or.inl (strandAmongFree_self s)) _
    (fun n => ((n.factorial : k))⁻¹)
    (fun n => inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
    (fun D _ _ hts hℓ => smul_sum_linkRelator_mem_ker_unstrand hs hlink D hts hℓ) D hts ℓ

/-- Two diagrams that are identified when the strand at `s` is closed to a circle and link
relations are imposed at the other sites have the same image under `unstrand`. -/
theorem unstrand_of_iso {s : S} {κ κ' : S → SiteKind}
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hlink : ∀ t, t ≠ s → κ t = SiteKind.circledAsterisk) (hs' : κ' s = SiteKind.circle)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) {D E : TangleDiagram S} (h : Iso κ' D E) :
    unstrand k s κ hs hlink (of k (strandAmongFree s) E)
      = unstrand k s κ hs hlink (of k (strandAmongFree s) D) := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  have hrot : (E.legs s).IsRotated ((D.legs s).map g) := by
    have := hlegs s
    rw [hs'] at this
    exact this
  obtain ⟨n, hn⟩ := hrot
  have hL : ((D.legs s).map g).Perm (E.legs s) := hn ▸ List.rotate_perm _ _
  have hiso : Iso (strandAmongFree s) D (E.setLegs s ((D.legs s).map g)) := by
    refine ⟨f, g, hgraph, fun t => ?_⟩
    by_cases ht : t = s
    · subst ht
      rw [strandAmongFree_self, setLegs_legs_self E hL]
      rfl
    · rw [strandAmongFree_of_ne ht, setLegs_legs_of_ne E _ ht]
      have := hlegs t
      rw [hκ t ht, hlink t ht] at this
      exact this
  have h1 := of_setLegs_rotate_sub_mem (k := k) (Or.inl (strandAmongFree_self s))
    (LinearMap.ker (unstrand k s κ hs hlink))
    (fun D t ℓ hts => linkRelator_mem_ker_unstrand hs hlink D t ℓ hts) E (List.Perm.refl _) n
  rw [setLegs_self, hn, LinearMap.mem_ker, map_sub, sub_eq_zero] at h1
  rw [h1, of_iso hiso]

variable (k) in
/-- The left inverse of the symmetrization map that places the free legs of the colour `s` on a
circle, when every other site is a free colour with link relations: a diagram with a circle at
`s` is cut into a diagram with a strand, to which the left inverse of the symmetrization map onto
the strand is applied. -/
def circleLift (s : S) (κ κ' : S → SiteKind)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hlink : ∀ t, t ≠ s → κ t = SiteKind.circledAsterisk) (hs' : κ' s = SiteKind.circle)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) : TangleSpace k κ' →ₗ[k] TangleSpace k κ :=
  lift (fun D => unstrand k s κ hs hlink (of k (strandAmongFree s) D))
    (fun _ _ h => unstrand_of_iso hs hlink hs' hκ h)
    (fun D v i j hij => by
      rw [of_swapSlots D v hij, map_neg])
    (fun D v w hD hvw => by
      rw [of_ihx D hD hvw, map_add])
    (fun D t l₁ l₂ p q hpq ht hl => by
      have hts : t = s := by
        by_contra hne
        rw [hκ t hne, hlink t hne] at ht
        rcases ht with ht | ht <;> cases ht
      subst hts
      rw [of_stu D hpq (Or.inl (strandAmongFree_self t)) hl, map_sub])
    (fun D t ℓ ht _ => by
      have hts : t ≠ s := by
        rintro rfl
        rw [hs'] at ht
        cases ht
      have h := linkRelator_mem_ker_unstrand (k := k) hs hlink D t ℓ hts
      rw [LinearMap.mem_ker, linkRelator, map_sum] at h
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h
      split_ifs
      · rfl
      · exact (map_zero _).symm)

/-- The map `circleLift` undoes the symmetrization map onto the circle on every diagram. -/
theorem circleLift_symmetrizationAt_of {s : S} {κ κ' : S → SiteKind}
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hlink : ∀ t, t ≠ s → κ t = SiteKind.circledAsterisk) (hs' : κ' s = SiteKind.circle)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (D : TangleDiagram S) :
    circleLift k s κ κ' hs hlink hs' hκ
      (symmetrizationAt k s κ κ' (Or.inr ⟨hs, hs'⟩) hκ (of k κ D)) = of k κ D := by
  have h1 : symmetrizationAt k s κ κ' (Or.inr ⟨hs, hs'⟩) hκ (of k κ D) =
      ((D.numLegs s).factorial : k)⁻¹ •
        ((D.legs s).permutations.map fun l => of k κ' (D.setLegs s l)).sum :=
    lift_of _ _ _ _ _ _ D
  rw [h1, map_smul, map_list_sum, List.map_map, ← unstrand_orderingSum hs hlink D, map_smul,
    map_list_sum, List.map_map]
  congr 2
  exact List.map_congr_left fun l _ => lift_of _ _ _ _ _ _ _

/-- The map `circleLift` is a left inverse of the symmetrization map onto the circle. -/
theorem circleLift_comp_symmetrizationAt {s : S} {κ κ' : S → SiteKind}
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hlink : ∀ t, t ≠ s → κ t = SiteKind.circledAsterisk) (hs' : κ' s = SiteKind.circle)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) :
    (circleLift k s κ κ' hs hlink hs' hκ).comp
      (symmetrizationAt k s κ κ' (Or.inr ⟨hs, hs'⟩) hκ) = LinearMap.id :=
  hom_ext fun D => circleLift_symmetrizationAt_of hs hlink hs' hκ D

end circle

end TangleSpace

open TangleSpace

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S]

/-- The symmetrization map at a site `s`, from free legs of one colour to legs on a circle, is
injective when every other site is a free colour with link relations. With no other site this is
the injectivity of the map from the algebra of open diagrams to the algebra of diagrams on the
Wilson loop; with one other colour it is the injectivity of the map from the diagrams of a
two-component link with free legs to the diagrams with one component placed on a circle. -/
theorem symmetrizationAt_injective_of_circle {s : S} {κ κ' : S → SiteKind}
    (hs : (κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (hlink : ∀ t, t ≠ s → κ t = SiteKind.circledAsterisk) :
    Function.Injective (symmetrizationAt k s κ κ' (Or.inr hs) hκ) :=
  Function.LeftInverse.injective (g := circleLift k s κ κ' hs.1 hlink hs.2 hκ) fun x =>
    LinearMap.congr_fun (circleLift_comp_symmetrizationAt hs.1 hlink hs.2 hκ) x

end Jacobi

end
