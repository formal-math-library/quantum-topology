/-
The pieces of a closed manifold next to the tori of a part are visible in the part.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.EdgeFields
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Crossing

/-!
# Visible pieces next to the tori of a part

A closed manifold is the union of a part and other parts.  It is cut along the tori of the part and
further tori.  The pieces at the tori of an inner vertex of the part are contained in the part.
Those at the tori of an outer vertex cross the boundary of the part.  So the pieces next to the tori
of the part are visible in the part, except those behind the tori of the boundary.

## Main results

* `UniversalPairing.IsSeamMap.isSideTree`
-/

open Function SimpleGraph MulAction Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {G Γ V U Q W N P : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U]
  [MulAction Γ Q] [MulAction G P] [MulAction Γ N] {f : G →* Γ} {E : EdgeMarks V W} {L : Set V}
  {R : SimpleGraph U} {u : V → V → U} {r : V → Q} {κ : U → Q} {S : SimpleGraph N} {o : N}
  {ε : P → N} {τ : P → V}

/-- **No Klein vertex at the boundary** of a part, if this boundary has infinite index in the group
of the other part. -/
theorem IsSeamMap.not_isKleinVertex_of_infinite {T : SimpleGraph V} (hS : IsSeamMap f T r S o ε τ)
    (h : IsSideMap f T R u r κ) (hR : IsTorusTree Γ R) {a b : V} (hab : T.Adj a b) {e : P}
    (he : τ e = a) (hinf : (orbit (stabilizer Γ (ε e)) o).Infinite) :
    ¬ IsKleinVertex Γ R (u a b) := fun hK => by
  have hadj : PreservesAdj Γ R := fun g _ _ => hR.smul_adj g
  -- an element of the other part keeps the vertex, and it keeps the torus only if it is in the part
  have key (k : stabilizer Γ (ε e)) : k • u a b = u a b := by
    refine h.eq_side_of_isKleinVertex hR.isTree hab hK ?_
    have hk : (k : Γ) • r a = r a := by rw [← he, ← hS.region_eq (mem_stabilizer_iff.1 k.2).symm]
    exact (h.smul_region _ _).trans ((congrArg _ (h.region_side hab)).trans hk)
  have key' {k k' : stabilizer Γ (ε e)} (hk : k • u b a = k' • u b a) : k • o = k' • o := by
    obtain ⟨x, -, hx⟩ := (h.stabilizer_eq hab).le (x := ((k'⁻¹ * k : stabilizer Γ (ε e)) : Γ))
      ⟨key _, (mul_smul k'⁻¹ k _).trans (inv_smul_eq_iff.2 hk)⟩
    have h1 : (k'⁻¹ * k) • o = o := (congrArg (· • o) hx).symm.trans (hS.smul_eq x)
    rwa [mul_smul, inv_smul_eq_iff] at h1
  obtain ⟨z, -, -, hall, -⟩ := hK.exists_exchange hadj (h.adj hab)
  have hall' (k : stabilizer Γ (ε e)) : k • u b a = u b a ∨ k • u b a = z • u b a := by
    have h1 := hadj (k : Γ) (h.adj hab)
    rw [show (k : Γ) • u a b = u a b from key k] at h1
    exact hall _ h1
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hinf.exists_notMem_finite (Set.finite_singleton o)
  obtain ⟨_, ⟨k', rfl⟩, hk'⟩ := hinf.exists_notMem_finite (Set.toFinite {o, k • o})
  have hne {k : stabilizer Γ (ε e)} (hk : k • o ≠ o) : k • u b a = z • u b a :=
    (hall' k).resolve_left fun e => hk ((key' (k' := 1) (e.trans (one_smul _ _).symm)).trans
      (one_smul _ _))
  exact hk' (.inr (key' ((hne fun e => hk' (.inl e)).trans (hne hk).symm)))

/-- **The tree of a part and that of the closed manifold**, when the vertices at the boundary are
known, and the boundary has infinite index in the groups of the other parts. -/
theorem IsSeamMap.isSideTree (hS : IsSeamMap f E.tree r S o ε τ) (h : IsSideMap f E.tree R u r κ)
    (heq : ∀ {m m' : Mark Γ}, (m.footprint f).IsVisible → m'.footprint f = m.footprint f → m' = m)
    (hT : IsTorusTree G E.tree) (hR : IsTorusTree Γ R)
    (hV : ∀ v, IsLatticeVertex Γ R v ∨ (∃ t : Γ, IsSeifertVertex R v t) ∨ IsKleinVertex Γ R v)
    (hKK : ∀ ⦃v w⦄, R.Adj v w → IsKleinVertex Γ R v → ¬ IsKleinVertex Γ R w)
    (hK : ∀ v ∉ E.inner ∪ E.outer, IsKleinVertex G E.tree v)
    (hin : ∀ v ∈ E.inner, v ∉ Set.range τ ∧
      ∃ x y : G, x • v = v ∧ y • v = v ∧ ¬ Commute (x * x) (y * y))
    (hout : ∀ v ∈ E.outer, v ∈ Set.range τ ∧ IsCuspVertex G E.tree v)
    (hB : ∀ e, (orbit (stabilizer Γ (ε e)) o).Infinite)
    (hL : L ⊆ E.outer) (hleaf : ∀ {a b}, E.tree.Adj a b → a ∈ L → b ∈ (E.inner ∪ E.outer) \ L)
    (hnc : ∀ v ∈ E.outer \ L, ∃ x y : G, x • v = v ∧ y • v = v ∧ ¬ Commute x y) :
    IsSideTree f E L R u r κ where
  injective := hS.injective
  eq_of_footprint_eq := heq
  isSideMap := h
  isTorusTree_part := hT
  isTorusTree := hR
  mem_or := hV
  not_isKleinVertex_of_adj := hKK
  isKleinVertex := hK
  not_isKleinVertex {a b} hab ha hK := by
    rcases ha with ha | ha
    · obtain ⟨x, y, hx, hy, hxy⟩ := (hin a ha).2
      have key {x : G} (hx : x • a = a) : f x • r a = r a := by
        rw [← h.region_smul (fun g _ _ => hT.smul_adj g) hab, hx]
      refine hxy (.of_map hS.injective ?_)
      rw [map_mul, map_mul]
      exact h.commute_mul_self hR hab hK (key hx) (key hy)
    · obtain ⟨⟨e, he⟩, -⟩ := hout a ha
      exact hS.not_isKleinVertex_of_infinite h hR hab he (hB e) hK
  isVisible {a b} hab ha m hm := by
    cases m with
    | fibre c hc => exact (h.exists_isEndFootprint (d := (a, b)) hab hm rfl).1.1
    | torus => exact hm.elim
    | rigid K hK =>
      obtain ⟨hl, rfl⟩ := hm
      -- two elements of the piece that belong to the part
      obtain ⟨g, k, hg, hk, hgo, hko, hgk⟩ : ∃ g k : Γ, g • u a b = u a b ∧ k • u a b = u a b ∧
          g • o = o ∧ k • o = o ∧ ¬ Commute g k := by
        rcases ha.1 with h1 | h1
        · have key {g : Γ} (hg : g • u a b = u a b) : g • o = o := by
            by_contra hgo
            obtain ⟨e, he, -⟩ := hS.exists_between h hT.isTree hR.isTree
              (fun g _ _ => hR.smul_adj g) (a := a) (c := a) (g := g)
              (by rw [← h.region_side hab, ← h.smul_region, hg]) hgo
            exact (hin a h1).1 ⟨e, he⟩
          obtain ⟨g, k, hgk⟩ := hl.isUnsplit.exists_not_commute
          exact ⟨g, k, g.2, k.2, key g.2, key k.2, fun e => hgk (Subtype.ext e)⟩
        · obtain ⟨⟨e, he⟩, hc⟩ := hout a h1
          obtain ⟨_, ⟨k, rfl⟩, hko⟩ := (hB e).exists_notMem_finite (Set.finite_singleton o)
          obtain ⟨x, y, hx, hy, hxy⟩ := hnc a ⟨h1, ha.2⟩
          obtain ⟨_, -, g, k, hg, hk, hgo, hko, hgk⟩ := hS.exists_not_commute_of_isLatticeVertex h
            hT hR hab hV hKK hc hl he k.2 hko hx hy hxy
          exact ⟨g, k, hg, hk, hgo.1, hko.1, hgk⟩
      obtain ⟨x, rfl⟩ := hS.range_eq.ge hgo
      obtain ⟨y, rfl⟩ := hS.range_eq.ge hko
      exact ⟨x, hg, y, hk, fun e => hgk (e.map f)⟩
  leaf_subset := hL
  mem_of_adj := hleaf

end UniversalPairing
