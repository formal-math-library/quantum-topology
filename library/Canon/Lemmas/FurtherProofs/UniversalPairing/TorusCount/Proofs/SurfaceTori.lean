/-
The tori of a surface: flats, their fibre classes, and the number of those without fibre classes.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.BareTori

/-!
# The tori of a surface

A closed three-manifold is cut along a surface, some of whose components are tori.  The group of
such a torus is a flat.  The fibre classes that belong to it are those which meet another edge at
one of the two sides of the torus.  So the torus is bare if there are no such classes at its sides.

## Main definitions

* `UniversalPairing.sideClasses`: the classes at one side of a torus.
* `UniversalPairing.IsTorusSystem`: representatives of the tori of the surface.

## Main results

* `UniversalPairing.IsSurfaceTree.isFlat_of_isTorusGroup`: the group of a torus is a flat.
* `UniversalPairing.IsSurfaceTree.isFibreClass_map_iff`: the fibre classes at a torus.
* `UniversalPairing.IsSurfaceTree.ncard_bare_edges`: the number of bare tori in the surface.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

attribute [local instance] conjSubgroup

variable {Γ V : Type*} [Group Γ] [MulAction Γ V] {T : SimpleGraph V}

/-- A torus group is not cyclic. -/
theorem IsTorusGroup.not_isCyclic {L : Subgroup Γ} (hL : IsTorusGroup L) : ¬ IsCyclic L := by
  rintro ⟨⟨z, hz⟩, h⟩
  obtain ⟨x, hx, y, hy, hx1, hy1, hxy⟩ := hL.exists_ne
  have key : ∀ x ∈ L, x ≠ 1 → PowerClass.mk x = .mk z := fun x hx hx1 => by
    obtain ⟨n, hn⟩ := h ⟨x, hx⟩
    replace hn : z ^ n = x := congrArg Subtype.val hn
    rw [← hn]
    exact PowerClass.mk_zpow _ fun h0 => hx1 (by rw [← hn, h0, zpow_zero])
  exact hxy ((key x hx hx1).trans (key y hy hy1).symm)

namespace IsSurfaceTree

variable (hT : IsSurfaceTree Γ T) {p q : V}
include hT

/-- The group of a torus fixes only the two ends of the edge. -/
theorem eq_or_eq_of_le (hpq : T.Adj p q) (hL : IsTorusGroup (stabilizer Γ p ⊓ stabilizer Γ q))
    {u : V} (hu : stabilizer Γ p ⊓ stabilizer Γ q ≤ stabilizer Γ u) : u = p ∨ u = q := by
  by_contra! hne
  have key : ∀ {p q : V}, T.Adj p q → IsTorusGroup (stabilizer Γ p ⊓ stabilizer Γ q) →
      stabilizer Γ p ⊓ stabilizer Γ q ≤ stabilizer Γ u →
        ¬ ∃ x, T.Adj p x ∧ x ≠ q ∧ Between T p u x := fun {p q} hpq hL hu ⟨x, hx, hxq, hx'⟩ => by
    obtain ⟨y, hy, z, hz, hy1, hz1, hyz⟩ := hL.exists_ne
    have h1 : ∀ y ∈ stabilizer Γ p ⊓ stabilizer Γ q, y • x = x := fun y hy =>
      smul_eq_of_between hT.isTree hT.adj_smul hy.1 (hu hy) hx'
    exact hyz (hT.mk_eq_mk hpq hx hxq.symm hL hy1 hz1 ⟨hy, h1 y hy⟩ ⟨hz, h1 z hz⟩)
  rcases exists_adj_between_of_adj hT.isTree hpq hne.1 hne.2 with h | h
  · exact key hpq hL hu h
  · rw [inf_comm] at hL hu
    exact key hpq.symm hL hu h

/-- An element cannot carry one end of an edge to the other. -/
theorem smul_ne_of_adj (hpq : T.Adj p q) (g : Γ) : g • p ≠ q := fun e => by
  have h := hT.even_dist g p
  rw [e, dist_eq_one_iff_adj.2 hpq] at h
  exact Nat.not_even_one h

/-- **The group of a torus is a flat.** -/
theorem isFlat_of_isTorusGroup (hpq : T.Adj p q)
    (hL : IsTorusGroup (stabilizer Γ p ⊓ stabilizer Γ q)) :
    IsFlat (stabilizer Γ p ⊓ stabilizer Γ q) where
  centralizer_eq := by
    refine le_antisymm (fun x hx => ?_) fun x hx => Subgroup.mem_centralizer_iff.2 fun y hy =>
      hL.commute hy hx
    rw [Subgroup.mem_centralizer_iff] at hx
    have h1 : ∀ u : V, (∀ y ∈ stabilizer Γ p ⊓ stabilizer Γ q, y • u = u) →
        stabilizer Γ p ⊓ stabilizer Γ q ≤ stabilizer Γ (x • u) := fun u hu y hy => by
      rw [mem_stabilizer_iff, smul_smul, hx y hy, mul_smul, hu y hy]
    exact ⟨(hT.eq_or_eq_of_le hpq hL (h1 p fun y hy => hy.1)).resolve_right
      (hT.smul_ne_of_adj hpq x), (hT.eq_or_eq_of_le hpq hL (h1 q fun y hy => hy.2)).resolve_left
        (hT.smul_ne_of_adj hpq.symm x)⟩
  not_isCyclic := hL.not_isCyclic

/-- A flat that fixes an edge is the group of a torus. -/
theorem eq_of_isFlat_of_le {P : Subgroup Γ} (hP : IsFlat P) (hpq : T.Adj p q)
    (h : P ≤ stabilizer Γ p ⊓ stabilizer Γ q) :
    IsTorusGroup (stabilizer Γ p ⊓ stabilizer Γ q) ∧ P = stabilizer Γ p ⊓ stabilizer Γ q := by
  rcases hT.isTorusGroup_or hpq with hL | hL
  · refine ⟨hL, le_antisymm h fun x hx => ?_⟩
    exact hP.centralizer_eq.le (Subgroup.mem_centralizer_iff.2 fun y hy => hL.commute (h hy) hx)
  · exact absurd (hL P h fun x hx y hy => hP.commute hx hy) hP.not_isCyclic

end IsSurfaceTree

/-- **The classes at one side of an edge**: classes of its group that meet another edge there. -/
def sideClasses {L : Type*} [Group L] (T : SimpleGraph V) (θ : L →* Γ) (p q : V) :
    Set (PowerClass L) :=
  {c | c ≠ .mk 1 ∧ ∃ b, T.Adj p b ∧ b ≠ q ∧ (c.map θ).Meets (stabilizer Γ b)}

/-- **The fibre classes that meet a torus** are those of its two sides. -/
theorem IsSurfaceTree.isFibreClass_map_iff (hT : IsSurfaceTree Γ T) {p q : V} {L : Type*} [Group L]
    {θ : L →* Γ} (hpq : T.Adj p q) (hL : IsTorusGroup (stabilizer Γ p ⊓ stabilizer Γ q))
    (hθ : Injective θ) (hθL : θ.range = stabilizer Γ p ⊓ stabilizer Γ q) {c : PowerClass L} :
    IsFibreClass (c.map θ) ↔ c ∈ sideClasses T θ p q ∪ sideClasses T θ q p := by
  have hc1 : c ≠ .mk 1 ↔ c.map θ ≠ .mk 1 := by
    rw [← (PowerClass.map_injective hθ).ne_iff (y := .mk 1), PowerClass.map_mk, map_one]
  have hcL : (c.map θ).Meets (stabilizer Γ p ⊓ stabilizer Γ q) := by
    rw [← hθL, PowerClass.meets_range]
    exact ⟨c, rfl⟩
  constructor
  · intro hc
    by_contra hno
    rw [Set.mem_union, not_or] at hno
    -- the class lives only at the two ends
    have h1 : ∀ u, (c.map θ).Meets (stabilizer Γ u) → u = p ∨ u = q := fun u hu => by
      by_contra! hne
      have hp : (c.map θ).Meets (stabilizer Γ p) := hcL.imp fun _ h => ⟨h.1.1, h.2⟩
      have hq : (c.map θ).Meets (stabilizer Γ q) := hcL.imp fun _ h => ⟨h.1.2, h.2⟩
      rcases exists_adj_between_of_adj hT.isTree hpq hne.1 hne.2 with
        ⟨x, hx, hxq, hx'⟩ | ⟨x, hx, hxp, hx'⟩
      · exact hno.1 ⟨hc1.2 hc.ne_one, x, hx, hxq, hp.of_between hT.isTree hT.adj_smul hu hx'⟩
      · exact hno.2 ⟨hc1.2 hc.ne_one, x, hx, hxp, hq.of_between hT.isTree hT.adj_smul hu hx'⟩
    have h2 : stabilizer Γ (c.map θ) ≤ stabilizer Γ p ⊓ stabilizer Γ q := fun g hg => by
      have h3 : ∀ u : V, (c.map θ).Meets (stabilizer Γ u) →
          (c.map θ).Meets (stabilizer Γ (g • u)) := fun u hu => by
        have := (PowerClass.meets_stabilizer_smul g).2 hu
        rwa [mem_stabilizer_iff.1 hg] at this
      have h4 := h1 _ (h3 p (hcL.imp fun _ h => ⟨h.1.1, h.2⟩))
      have h5 := h1 _ (h3 q (hcL.imp fun _ h => ⟨h.1.2, h.2⟩))
      exact ⟨h4.resolve_right (hT.smul_ne_of_adj hpq g),
        h5.resolve_left (hT.smul_ne_of_adj hpq.symm g)⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hc.isLarge.exists_not_commute
    exact hxy (hL.commute (mul_mem (h2 hx) (h2 hx)) (mul_mem (h2 hy) (h2 hy)))
  · have key : ∀ {p q : V}, T.Adj p q → IsTorusGroup (stabilizer Γ p ⊓ stabilizer Γ q) →
        (c.map θ).Meets (stabilizer Γ p ⊓ stabilizer Γ q) → c ∈ sideClasses T θ p q →
          IsFibreClass (c.map θ) := fun {p q} hpq hL hcL ⟨hc, b, hb, hbq, hcb⟩ => by
      obtain ⟨l, ⟨⟨hlp, hlq⟩, hlb⟩, e⟩ := hcL.exists_mem_inf hcb
      have hl1 : l ≠ 1 := fun h => hc1.1 hc (by rw [← e, h])
      obtain ⟨x, hx, hqx, hbx, hlx⟩ := hT.exists_third hpq hb hbq.symm hL hl1 hlp hlq hlb
      rw [← e]
      exact hT.isFibreClass_of_adj hpq hb hx hbq.symm hqx hbx hl1 hlp hlq hlb hlx
    rintro (hc | hc)
    · exact key hpq hL hcL hc
    · rw [inf_comm] at hL hcL
      exact key hpq.symm hL hcL hc

/-- **Representatives of the tori** among the edges of a tree, with one end on each side. -/
structure IsTorusSystem {J : Type*} {L : J → Type*} [∀ t, Group (L t)] (T : SimpleGraph V)
    (θ : ∀ t, L t →* Γ) (p q : J → V) : Prop where
  /-- The two vertices are the ends of an edge. -/
  adj (t : J) : T.Adj (p t) (q t)
  /-- The groups of the tori inject. -/
  injective (t : J) : Injective (θ t)
  /-- Their images are the stabilisers of the edges. -/
  range_eq (t : J) : (θ t).range = stabilizer Γ (p t) ⊓ stabilizer Γ (q t)
  /-- They are torus groups. -/
  isTorusGroup (t : J) : IsTorusGroup (stabilizer Γ (p t) ⊓ stabilizer Γ (q t))
  /-- Every edge with a torus group is a translate of one of the edges. -/
  exists_smul_eq ⦃x y : V⦄ : T.Adj x y → IsTorusGroup (stabilizer Γ x ⊓ stabilizer Γ y) →
    ∃ (t : J) (γ : Γ), γ • p t = x ∧ γ • q t = y ∨ γ • p t = y ∧ γ • q t = x
  /-- Different edges are no translates of each other. -/
  eq_of_smul_eq ⦃t t' : J⦄ ⦃γ : Γ⦄ : γ • p t = p t' → γ • q t = q t' → t = t'
  /-- The two ends are on different sides. -/
  smul_ne (t t' : J) (γ : Γ) : γ • p t ≠ q t'

variable {J : Type*} {L : J → Type*} [∀ t, Group (L t)] {θ : ∀ t, L t →* Γ} {p q : J → V}

/-- An element that carries the ends of one torus to those of another one keeps the sides. -/
theorem IsTorusSystem.smul_eq_and (h : IsTorusSystem T θ p q) {t t' : J} {γ : Γ}
    (h1 : γ • p t = p t' ∨ γ • p t = q t') (h2 : γ • q t = p t' ∨ γ • q t = q t') :
    γ • p t = p t' ∧ γ • q t = q t' :=
  ⟨h1.resolve_right (h.smul_ne t t' γ), h2.resolve_left fun e =>
    h.smul_ne t' t γ⁻¹ (inv_smul_eq_iff.2 e.symm)⟩

/-- **The bare tori of the surface.** -/
theorem IsSurfaceTree.ncard_bare_edges (hT : IsSurfaceTree Γ T) (h : IsTorusSystem T θ p q) :
    (orbit Γ '' {P | IsBareTorus P ∧
      ∃ x y : V, T.Adj x y ∧ P ≤ stabilizer Γ x ⊓ stabilizer Γ y}).ncard =
    {t | sideClasses T (θ t) (p t) (q t) = ∅ ∧ sideClasses T (θ t) (q t) (p t) = ∅}.ncard := by
  have hfib : ∀ t (c : PowerClass (L t)), IsFibreClass (c.map (θ t)) ↔ _ := fun t c =>
    hT.isFibreClass_map_iff (h.adj t) (h.isTorusGroup t) (h.injective t) (h.range_eq t)
  symm
  refine Set.ncard_congr (fun t _ => orbit Γ (θ t).range) (fun t ht => ⟨_, ⟨⟨?_, ?_⟩, p t, q t,
    h.adj t, (h.range_eq t).le⟩, rfl⟩) (fun t t' _ _ e => ?_) ?_
  · rw [h.range_eq]
    exact hT.isFlat_of_isTorusGroup (h.adj t) (h.isTorusGroup t)
  · intro c hc hcL
    obtain ⟨c, rfl⟩ := PowerClass.meets_range.1 hcL
    have := (hfib t c).1 hc
    rw [ht.1, ht.2, Set.union_empty] at this
    exact this
  · obtain ⟨γ, hγ⟩ : (θ t').range ∈ orbit Γ (θ t).range := orbit_eq_iff.1 e.symm
    replace hγ : γ • (θ t).range = (θ t').range := hγ
    rw [h.range_eq, h.range_eq, smul_inf_stabilizer] at hγ
    obtain ⟨h1, h2⟩ := h.smul_eq_and
      (hT.eq_or_eq_of_le (h.adj t') (h.isTorusGroup t') (hγ.ge.trans inf_le_left))
      (hT.eq_or_eq_of_le (h.adj t') (h.isTorusGroup t') (hγ.ge.trans inf_le_right))
    exact h.eq_of_smul_eq h1 h2
  · rintro _ ⟨P, ⟨hP, x, y, hxy, hPxy⟩, rfl⟩
    obtain ⟨hL, rfl⟩ := hT.eq_of_isFlat_of_le hP.toIsFlat hxy hPxy
    obtain ⟨t, γ, hγ⟩ := h.exists_smul_eq hxy hL
    have e : γ • (θ t).range = stabilizer Γ x ⊓ stabilizer Γ y := by
      rw [h.range_eq, smul_inf_stabilizer]
      rcases hγ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, inf_comm]
    rw [← e] at hP
    have hP' := hP.smul γ⁻¹
    rw [inv_smul_smul] at hP'
    have hno : ∀ c : PowerClass (L t), ¬ IsFibreClass (c.map (θ t)) := fun c hc =>
      hP'.not_meets _ hc (PowerClass.meets_range.2 ⟨c, rfl⟩)
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · exact Set.eq_empty_of_forall_notMem fun c hc => hno c ((hfib t c).2 (.inl hc))
    · exact Set.eq_empty_of_forall_notMem fun c hc => hno c ((hfib t c).2 (.inr hc))
    · rw [← e, orbit_smul]

end UniversalPairing
