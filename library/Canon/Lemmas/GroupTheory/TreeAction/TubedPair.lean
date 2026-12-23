import Canon.Lemmas.GroupTheory.TreeAction.InPieces

/-!
# Handle addition in groups

A group `P`, that of a side, contains a copy of the group `B` of a punctured surface and an
element `t`, that of a tube, which conjugates the loop of one puncture to that of another, and
`π` kills the first loop `r`.  Suppose that `B` is freely indecomposable with respect to its
punctures, that `P` acts freely on the edges of a tree with one orbit of edges, as it does for a
disc of the side, and that the group `G` of the tubed surface moves all vertices of a connected
part that it keeps and in which no other element matches two edges, with finitely generated locally
indicable stabilisers there.  Then the image of `B` fixes a vertex in each tree with free edges on
which the image of `P` acts with the other punctures elliptic, as in the tree of a disc of the side
with the strand filled.

## Main results

* `TreeAction.isInPieces_of_tube`: the cosets of the surface group are the pieces.
* `TreeAction.smul_ne_of_tube`: the relator moves the part.
* `TreeAction.exists_smul_eq_of_tube`
* `TreeAction.exists_smul_eq_map_of_tube`: the image of the group of the tubed surface does not
  split.
-/

open MulAction SimpleGraph TreeSpelling Set

universe u

namespace TreeAction

/-- The cosets of the surface group in the group of the tubed surface, joined along the tube: the
relator keeps the edges and a piece has a fixed vertex as soon as the punctures have. -/
theorem isInPieces_of_tube {P B : Type u} [Group P] [Group B] {r t : P} {β : B →* P}
    (hβ : Function.Injective β) (j j' : B) (hj : β j = r)
    (ht : t * β j' * t⁻¹ = r ∨ t * β j' * t⁻¹ = r⁻¹) (Per : Set B)
    (hpiece : ∀ (Y : Type u) [MulAction B Y] (S : SimpleGraph Y), IsFreeOnEdges B S →
      (∀ b ∈ insert j (insert j' Per), ∃ y : Y, b • y = y) → ∃ y : Y, ∀ b : B, b • y = y) :
    IsInPieces (β.range ⊔ Subgroup.zpowers t) r (β '' Per) := by
  subst hj
  set G := β.range ⊔ Subgroup.zpowers t with hGdef
  have hβG : ∀ c, β c ∈ G := fun c => Subgroup.mem_sup_left ⟨c, rfl⟩
  have htG : t ∈ G := Subgroup.mem_sup_right (Subgroup.mem_zpowers t)
  let rG : G := ⟨β j, hβG j⟩
  let tG : G := ⟨t, htG⟩
  let H : Subgroup G := β.range.subgroupOf G
  -- the graph of the cosets of the surface group
  let Γ : SimpleGraph (G ⧸ H) :=
    SimpleGraph.fromRel fun u u' => ∃ g : G, (g : G ⧸ H) = u ∧ ((g * tG : G) : G ⧸ H) = u'
  have hΓ : Γ.Connected := by
    have hstep : ∀ g : G, Γ.Reachable (g : G ⧸ H) ((g * tG : G) : G ⧸ H) := fun g => by
      by_cases h : (g : G ⧸ H) = ((g * tG : G) : G ⧸ H)
      · rw [h]
      · exact SimpleGraph.Adj.reachable ⟨h, .inl ⟨g, rfl, rfl⟩⟩
    have hall : ∀ x : P, x ∈ G → ∀ (hx : x ∈ G) (g : G),
        Γ.Reachable (g : G ⧸ H) ((g * ⟨x, hx⟩ : G) : G ⧸ H) := by
      intro x hxG
      rw [hGdef, ← Subgroup.closure_eq β.range, Subgroup.zpowers_eq_closure,
        ← Subgroup.closure_union] at hxG
      induction hxG using Subgroup.closure_induction with
      | mem y hy =>
        intro hx g
        rcases hy with hy | hy
        · rw [QuotientGroup.eq.2 (show g⁻¹ * (g * ⟨y, hx⟩) ∈ H by
            rw [inv_mul_cancel_left]; exact hy)]
        · obtain rfl : y = t := hy
          exact hstep g
      | one => intro hx g; rw [show (⟨1, hx⟩ : G) = 1 from rfl, mul_one]
      | mul y z hy hz ihy ihz =>
        intro hx g
        have hyG : y ∈ G := by
          rwa [hGdef, ← Subgroup.closure_eq β.range, Subgroup.zpowers_eq_closure,
            ← Subgroup.closure_union]
        have hzG : z ∈ G := by
          rwa [hGdef, ← Subgroup.closure_eq β.range, Subgroup.zpowers_eq_closure,
            ← Subgroup.closure_union]
        have := (ihy hyG g).trans (ihz hzG (g * ⟨y, hyG⟩))
        rwa [mul_assoc] at this
      | inv y hy ih =>
        intro hx g
        have hyG : y ∈ G := by simpa using G.inv_mem hx
        have := (ih hyG (g * ⟨y⁻¹, hx⟩)).symm
        rwa [mul_assoc, show (⟨y⁻¹, hx⟩ : G) * ⟨y, hyG⟩ = 1 from Subtype.ext (inv_mul_cancel y),
          mul_one] at this
    refine { preconnected := fun u u' => ?_, nonempty := ⟨((1 : G) : G ⧸ H)⟩ }
    induction u using QuotientGroup.induction_on with | _ g =>
    induction u' using QuotientGroup.induction_on with | _ g' =>
    have := hall (g⁻¹ * g' : G) (g⁻¹ * g').2 (g⁻¹ * g').2 g
    rwa [mul_inv_cancel_left] at this
  have hkeep : ∀ ⦃u u'⦄, Γ.Adj u u' → ∃ g : G, g • u = u ∧ g • u' = u' ∧
      ∃ c : G, (MonoidHom.id G) g = c * rG * c⁻¹ ∨ (MonoidHom.id G) g = c * rG⁻¹ * c⁻¹ := by
    have key : ∀ g : G, (g * rG * g⁻¹) • (g : G ⧸ H) = (g : G ⧸ H) ∧
        (g * rG * g⁻¹) • ((g * tG : G) : G ⧸ H) = ((g * tG : G) : G ⧸ H) := fun g => by
      refine ⟨QuotientGroup.eq.2 ?_, QuotientGroup.eq.2 ?_⟩
      · show (g * rG * g⁻¹ * g)⁻¹ * g ∈ H
        rw [show (g * rG * g⁻¹ * g)⁻¹ * g = rG⁻¹ by group]
        exact H.inv_mem ⟨j, rfl⟩
      · show (g * rG * g⁻¹ * (g * tG))⁻¹ * (g * tG) ∈ H
        rw [show (g * rG * g⁻¹ * (g * tG))⁻¹ * (g * tG) = tG⁻¹ * rG⁻¹ * tG by group]
        show t⁻¹ * (β j)⁻¹ * t ∈ β.range
        rcases ht with h | h
        · exact ⟨j'⁻¹, by rw [map_inv, ← h]; group⟩
        · refine ⟨j', ?_⟩
          rw [← h]
          group
    rintro u u' ⟨-, ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩⟩
    exacts [⟨_, (key g).1, (key g).2, g, .inl rfl⟩, ⟨_, (key g).2, (key g).1, g, .inl rfl⟩]
  refine ⟨hβG j, G ⧸ H, inferInstance, Γ, hΓ, hkeep, fun u Y _ S hS hYP hYr => ?_⟩
  induction u using QuotientGroup.induction_on with | _ g =>
  refine exists_smul_eq_of_coset hβ hβG _ hpiece hS (fun c hc => ?_) g
  rcases hc with rfl | rfl | hc
  · obtain ⟨y, hy⟩ := hYr 1
    refine ⟨y, ?_⟩
    rwa [show (1 : G) * rG * 1⁻¹ = ⟨β c, hβG c⟩ from Subtype.ext (by simp [rG])] at hy
  · obtain ⟨y, hy⟩ := hYr tG⁻¹
    refine ⟨y, ?_⟩
    rcases ht with h | h
    · rwa [show tG⁻¹ * rG * tG⁻¹⁻¹ = ⟨β c, hβG c⟩ from Subtype.ext (by
        show t⁻¹ * β j * t⁻¹⁻¹ = β c
        rw [← h]; group)] at hy
    · rw [show (⟨β c, hβG c⟩ : G) = (tG⁻¹ * rG * tG⁻¹⁻¹)⁻¹ from Subtype.ext (by
        show β c = (t⁻¹ * β j * t⁻¹⁻¹)⁻¹
        rw [show β j = (β j)⁻¹⁻¹ from (inv_inv _).symm, ← h]; group), inv_smul_eq_iff, hy]
  · exact hYP ⟨β c, hβG c⟩ ⟨c, hc, rfl⟩

/-- **The relator moves the part.** If the group of the tubed surface fixes no vertex of a
connected part that it keeps, and the other punctures fix vertices there, then the relator fixes
none. -/
theorem smul_ne_of_tube {P B : Type u} [Group P] [Group B] {r t : P} (hr : r ≠ 1) {β : B →* P}
    (hβ : Function.Injective β) (j j' : B) (hj : β j = r)
    (ht : t * β j' * t⁻¹ = r ∨ t * β j' * t⁻¹ = r⁻¹) (Per : Set B)
    (hpiece : ∀ (Y : Type u) [MulAction B Y] (S : SimpleGraph Y), IsFreeOnEdges B S →
      (∀ b ∈ insert j (insert j' Per), ∃ y : Y, b • y = y) → ∃ y : Y, ∀ b : B, b • y = y)
    {V : Type u} [MulAction P V] {T : SimpleGraph V} (hT : IsFreeOnEdges P T) {W : Set V}
    (hWc : (T.induce W).Preconnected)
    (hGW : ∀ g ∈ β.range ⊔ Subgroup.zpowers t, ∀ v ∈ W, g • v ∈ W)
    (hmove : ∀ v ∈ W, ∃ g ∈ β.range ⊔ Subgroup.zpowers t, g • v ≠ v)
    (hPer : ∀ c ∈ Per, ∃ v ∈ W, β c • v = v) (v : V) (hv : v ∈ W) : r • v ≠ v :=
  (isInPieces_of_tube hβ j j' hj ht Per hpiece).smul_ne hr hT hWc hGW hmove
    (forall_mem_image.2 hPer) v hv

/-- **Handle addition in groups, for the image.** The image of the group of the tubed surface fixes
a vertex in each tree with free edges on which it acts with the other punctures elliptic. -/
theorem exists_smul_eq_map_of_tube {P P' B : Type u} [Group P] [Group P'] [Group B] (π : P →* P')
    {r t : P} (hker : π.ker ≤ Subgroup.normalClosure {r}) (hπr : π r = 1) (hr : r ≠ 1)
    {β : B →* P} (hβ : Function.Injective β) (j j' : B) (hj : β j = r)
    (ht : t * β j' * t⁻¹ = r ∨ t * β j' * t⁻¹ = r⁻¹) (Per : Set B)
    (hpiece : ∀ (Y : Type u) [MulAction B Y] (S : SimpleGraph Y), IsFreeOnEdges B S →
      (∀ b ∈ insert j (insert j' Per), ∃ y : Y, b • y = y) → ∃ y : Y, ∀ b : B, b • y = y)
    {V : Type u} [MulAction P V] {T : SimpleGraph V} (hT : IsFreeOnEdges P T) {W : Set V}
    (hWc : (T.induce W).Preconnected)
    (hGW : ∀ g ∈ β.range ⊔ Subgroup.zpowers t, ∀ v ∈ W, g • v ∈ W)
    {a b : V} (hab : T.Adj a b) (ha : a ∈ W) (hb : b ∈ W)
    (hone : ∀ ⦃x y⦄, T.Adj x y → ∃ p : P, s(p • a, p • b) = s(x, y))
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ p : P, p • x ∈ W → p • y ∈ W →
      p ∈ β.range ⊔ Subgroup.zpowers t)
    (hfg : ∀ v ∈ W, (stabilizer ↥(β.range ⊔ Subgroup.zpowers t) v).FG)
    (hloc : ∀ v ∈ W, IsLocallyIndicable (stabilizer ↥(β.range ⊔ Subgroup.zpowers t) v))
    (hmove : ∀ v ∈ W, ∃ g ∈ β.range ⊔ Subgroup.zpowers t, g • v ≠ v)
    (hPer : ∀ c ∈ Per, ∃ v ∈ W, β c • v = v)
    {V' : Type u} [MulAction ↥((β.range ⊔ Subgroup.zpowers t).map π) V'] {T' : SimpleGraph V'}
    (hT' : IsFreeOnEdges ↥((β.range ⊔ Subgroup.zpowers t).map π) T')
    (hPer' : ∀ c ∈ Per, ∀ q : ↥((β.range ⊔ Subgroup.zpowers t).map π), (q : P') = π (β c) →
      ∃ w : V', q • w = w) :
    ∃ w : V', ∀ q : ↥((β.range ⊔ Subgroup.zpowers t).map π), q • w = w :=
  (isInPieces_of_tube hβ j j' hj ht Per hpiece).exists_smul_eq_map π hker hπr hr hT hWc hGW hab ha
    hb hone hW hfg hloc hmove (forall_mem_image.2 hPer) hT' (forall_mem_image.2 hPer')

/-- **Handle addition in groups.** -/
theorem exists_smul_eq_of_tube {P P' B : Type u} [Group P] [Group P'] [Group B] (π : P →* P')
    {r t : P} (hker : π.ker ≤ Subgroup.normalClosure {r}) (hπr : π r = 1) (hr : r ≠ 1)
    {β : B →* P} (hβ : Function.Injective β) (j j' : B) (hj : β j = r)
    (ht : t * β j' * t⁻¹ = r ∨ t * β j' * t⁻¹ = r⁻¹) (Per : Set B)
    (hpiece : ∀ (Y : Type u) [MulAction B Y] (S : SimpleGraph Y), IsFreeOnEdges B S →
      (∀ b ∈ insert j (insert j' Per), ∃ y : Y, b • y = y) → ∃ y : Y, ∀ b : B, b • y = y)
    {V : Type u} [MulAction P V] {T : SimpleGraph V} (hT : IsFreeOnEdges P T) {W : Set V}
    (hWc : (T.induce W).Preconnected)
    (hGW : ∀ g ∈ β.range ⊔ Subgroup.zpowers t, ∀ v ∈ W, g • v ∈ W)
    {a b : V} (hab : T.Adj a b) (ha : a ∈ W) (hb : b ∈ W)
    (hone : ∀ ⦃x y⦄, T.Adj x y → ∃ p : P, s(p • a, p • b) = s(x, y))
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ p : P, p • x ∈ W → p • y ∈ W →
      p ∈ β.range ⊔ Subgroup.zpowers t)
    (hfg : ∀ v ∈ W, (stabilizer ↥(β.range ⊔ Subgroup.zpowers t) v).FG)
    (hloc : ∀ v ∈ W, IsLocallyIndicable (stabilizer ↥(β.range ⊔ Subgroup.zpowers t) v))
    (hmove : ∀ v ∈ W, ∃ g ∈ β.range ⊔ Subgroup.zpowers t, g • v ≠ v)
    (hPer : ∀ c ∈ Per, ∃ v ∈ W, β c • v = v)
    {V' : Type u} [MulAction P' V'] {T' : SimpleGraph V'} (hT' : IsFreeOnEdges P' T')
    (hPer' : ∀ c ∈ Per, ∃ w : V', π (β c) • w = w) :
    ∃ w : V', ∀ c : B, π (β c) • w = w := by
  obtain ⟨w, hw⟩ := exists_smul_eq_map_of_tube π hker hπr hr hβ j j' hj ht Per hpiece hT hWc hGW
    hab ha hb hone hW hfg hloc hmove hPer (T' := T') (hT' := ⟨hT'.isTree,
      fun q x y h => hT'.adj (q : P') h, fun q x y h hq => Subtype.ext (hT'.eq_one h hq)⟩)
    fun c hc q hq => (hPer' c hc).imp fun w hw => show (q : P') • w = w from hq.symm ▸ hw
  exact ⟨w, fun c => hw ⟨π (β c), Subgroup.mem_map_of_mem π (Subgroup.mem_sup_left ⟨c, rfl⟩)⟩⟩

end TreeAction
