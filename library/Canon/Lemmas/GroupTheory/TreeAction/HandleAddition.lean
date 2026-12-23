import Canon.Lemmas.GroupTheory.TreeAction.OneRelator

/-!
# The group theory of handle addition

Let a group `A`, that of a surface, act on a connected graph, that of the pieces of the surface cut
along a curve, and map onto a group `G`, its image in a manifold, so that `r`, the image of the
curve, is not `1` and every adjacency is kept by an element going to a conjugate of `r`. Suppose
that the image of each piece, with the conjugates of `r` and a peripheral set as boundary, is
freely indecomposable, and that `G` acts freely on the edges of a tree, with finitely generated
locally indicable stabilisers and elliptic peripheral elements, without a fixed vertex, as it does
when the surface has a compressing disc. Then `G` fixes a vertex in each tree on which only the
normal closure of `r` keeps an edge, `r` moves nothing and the peripheral elements are elliptic, as
the tree of a compressing disc after the handle addition would be.

## Main results

* `TreeAction.IsFreeOnEdges.eq_of_smul_eq`: a nontrivial element fixes at most one vertex.
* `TreeAction.exists_smul_eq_of_pieces`: a relator fixing a vertex makes the group fix one.
* `TreeAction.exists_smul_eq_of_handleAddition`
-/

open MulAction SimpleGraph TreeSpelling

universe u v

namespace TreeAction

variable {G : Type u} [Group G]

/-- A nontrivial element fixes at most one vertex. -/
theorem IsFreeOnEdges.eq_of_smul_eq {V : Type v} [MulAction G V] {T : SimpleGraph V}
    (hT : IsFreeOnEdges G T) {g : G} (hg : g ≠ 1) {x y : V} (hx : g • x = x) (hy : g • y = y) :
    x = y := by
  classical
  by_contra hne
  obtain ⟨p, hp⟩ := (hT.isTree.connected.preconnected x y).exists_isPath
  have hq : ((p.map ⟨(g • ·), fun h => hT.adj g h⟩).copy hx hy).IsPath :=
    (Walk.isPath_copy _ hx hy).2 (hp.map (MulAction.injective g))
  have heq := (hT.isTree.existsUnique_path x y).unique hq hp
  obtain ⟨z, h, q, rfl⟩ := Walk.exists_eq_cons_of_ne hne p
  have h1 := congrArg Walk.support heq
  simp only [Walk.map_cons, Walk.support_copy, Walk.support_cons] at h1
  have hz : g • z = z := by
    have h2 := congrArg (fun l => l[1]?) h1
    simpa [Walk.support_map, List.getElem?_map] using h2
  exact hg (hT.eq_one h (by rw [hx, hz]))

variable {A : Type*} [Group A] {U : Type*} [MulAction A U] {Γ : SimpleGraph U} (ψ : A →* G)
  {r : G} (Per : Set G)

/-- If the images of the pieces are indecomposable then a relator fixing a vertex makes the whole
group fix one. -/
theorem exists_smul_eq_of_pieces (hΓ : Γ.Connected) (hψ : Function.Surjective ψ) (hr : r ≠ 1)
    (hkeep : ∀ ⦃u u'⦄, Γ.Adj u u' →
      ∃ a : A, a • u = u ∧ a • u' = u' ∧ ∃ c : G, ψ a = c * r * c⁻¹ ∨ ψ a = c * r⁻¹ * c⁻¹)
    (hpiece : ∀ (u : U) (Y : Type u) [MulAction G Y] (S : SimpleGraph Y), IsFreeOnEdges G S →
      (∀ g ∈ Per, ∃ y : Y, g • y = y) → (∀ c : G, ∃ y : Y, (c * r * c⁻¹) • y = y) →
      ∃ y : Y, ∀ a : A, a • u = u → ψ a • y = y)
    {Y : Type u} [MulAction G Y] {S : SimpleGraph Y} (hS : IsFreeOnEdges G S)
    (hPer : ∀ g ∈ Per, ∃ y : Y, g • y = y) {y₀ : Y} (hy₀ : r • y₀ = y₀) :
    ∃ z : Y, ∀ g : G, g • z = z := by
  choose m hm using fun u => hpiece u Y S hS hPer fun c => ⟨c • y₀, by simp [mul_smul, hy₀]⟩
  have hstep : ∀ ⦃u u'⦄, Γ.Adj u u' → m u = m u' := by
    intro u u' h
    obtain ⟨a, hau, hau', c, hc⟩ := hkeep h
    refine hS.eq_of_smul_eq (g := ψ a) ?_ (hm u a hau) (hm u' a hau')
    rcases hc with hc | hc <;> simp [hc, hr]
  have hconst : ∀ u u', m u = m u' := fun u u' => by
    obtain ⟨p⟩ := hΓ.preconnected u u'
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hstep h).trans ih
  obtain ⟨u⟩ := hΓ.nonempty
  refine ⟨m u, fun g => ?_⟩
  obtain ⟨a, rfl⟩ := hψ g
  by_cases hu : ∃ u', Γ.Adj u u'
  · obtain ⟨u', h⟩ := hu
    obtain ⟨b, hb, -, c, hc⟩ := hkeep h
    have hb1 : ψ b ≠ 1 := by rcases hc with hc | hc <;> simp [hc, hr]
    refine hS.eq_of_smul_eq (g := ψ (a * b * a⁻¹)) (by simpa using hb1) ?_ ?_
    · rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul, hm u b hb]
    · rw [hconst u (a • u)]
      exact hm _ _ (by simp [mul_smul, hb])
  · refine hm u a ?_
    obtain ⟨p⟩ := hΓ.preconnected u (a • u)
    by_contra hne
    obtain ⟨u', h, -⟩ := Walk.exists_eq_cons_of_ne (Ne.symm hne) p
    exact hu ⟨u', h⟩

/-- **The group theory of handle addition.** -/
theorem exists_smul_eq_of_handleAddition {V W : Type u} [MulAction G V] [MulAction G W]
    {T : SimpleGraph V} {T' : SimpleGraph W} (hΓ : Γ.Connected) (hψ : Function.Surjective ψ)
    (hr : r ≠ 1)
    (hkeep : ∀ ⦃u u'⦄, Γ.Adj u u' →
      ∃ a : A, a • u = u ∧ a • u' = u' ∧ ∃ c : G, ψ a = c * r * c⁻¹ ∨ ψ a = c * r⁻¹ * c⁻¹)
    (hpiece : ∀ (u : U) (Y : Type u) [MulAction G Y] (S : SimpleGraph Y), IsFreeOnEdges G S →
      (∀ g ∈ Per, ∃ y : Y, g • y = y) → (∀ c : G, ∃ y : Y, (c * r * c⁻¹) • y = y) →
      ∃ y : Y, ∀ a : A, a • u = u → ψ a • y = y)
    (hT : IsFreeOnEdges G T) (R : List (V × V))
    (hR : ∀ ⦃x y⦄, T.Adj x y → ∃ p ∈ R, ∃ g : G, s(g • p.1, g • p.2) = s(x, y))
    (hfg : ∀ v : V, (stabilizer G v).FG) (hloc : ∀ v : V, IsLocallyIndicable (stabilizer G v))
    (hPer : ∀ g ∈ Per, ∃ v : V, g • v = v) (hmove : ∀ v : V, ∃ g : G, g • v ≠ v)
    (hT' : T'.IsTree) (hadj' : ∀ (g : G) ⦃x y⦄, T'.Adj x y → T'.Adj (g • x) (g • y))
    (hrW : ∀ w : W, r • w = w)
    (hedge' : ∀ ⦃g : G⦄ ⦃x y⦄, T'.Adj x y → s(g • x, g • y) = s(x, y) →
      g ∈ Subgroup.normalClosure ({r} : Set G))
    (hPer' : ∀ g ∈ Per, ∃ w : W, g • w = w) :
    ∃ w : W, ∀ g : G, g • w = w := by
  refine hT.exists_smul_eq_of_oneRelator R hR hfg hloc (fun v hv => ?_) Per hPer hT' hadj' hrW
    hedge' hPer' fun Y _ S hS hYP y hy =>
      exists_smul_eq_of_pieces ψ Per hΓ hψ hr hkeep hpiece hS hYP hy
  obtain ⟨z, hz⟩ := exists_smul_eq_of_pieces ψ Per hΓ hψ hr hkeep hpiece hT hPer hv
  obtain ⟨g, hg⟩ := hmove z
  exact hg (hz g)

end TreeAction
