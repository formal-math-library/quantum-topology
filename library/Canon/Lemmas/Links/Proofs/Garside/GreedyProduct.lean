import Canon.Lemmas.Links.Proofs.Garside.GarsideSystem
import Canon.Lemmas.Links.Proofs.Garside.GreedyStep

/-!
# Greedy multiplication of simple braids on tables

The algorithm of Thurston, ElRifai and Morton passes a simple positive braid through a list of
simple braids. `Published.Garside.IsGreedyProduct` says what comes out, in any monoid with a Garside
element. `Braid.WordAlgorithm.cascade` computes it on lists of integers: a simple braid is
determined by its permutation `v` of the strands, and it is stored as the table of the values of
`v`. The two agree.

## Main definitions

* `Published.Links.GreedyProduct.table`: the table of the permutation of a positive braid.

## Main results

* `Published.Links.GreedyProduct.isGreedyProduct_permBraid_iff`: the passage through a list of
  permutation braids.
* `Published.Links.GreedyProduct.existsUnique_table`: the tables are those of the simple braids.
* `Published.Links.GreedyProduct.isGreedyProduct_iff_cascade`: the passage through a list of simple
  braids on tables.
-/

namespace Published.Links.GreedyProduct

open Braid Garside.Perm Braid.WordAlgorithm Published.Garside

variable {m : ℕ} {M : Type*} [Monoid M] {σ : Fin m → M} {len : M → ℕ}
  {ρ : M →* Equiv.Perm (Fin (m + 1))}

/-- In a Garside system, passing a permutation braid through a list of permutation braids in the
sense of `Published.Garside.IsGreedyProduct` gives the permutation braids of the passage on
permutations. -/
theorem isGreedyProduct_permBraid_iff (h : GarsideSystem σ len ρ) (γ : Equiv.Perm (Fin (m + 1)))
    (L : List (Equiv.Perm (Fin (m + 1)))) {l : List M} :
    IsGreedyProduct (fundamental σ) (permBraid σ γ) (L.map (permBraid σ)) l ↔
      l = (cascadePerm permStep γ L).map (permBraid σ) := by
  induction L generalizing γ l with
  | nil =>
    constructor
    · rintro ⟨⟩
      rfl
    · rintro rfl
      exact .nil _
  | cons π L ih =>
    constructor
    · rintro (_ | ⟨hstep, hprod⟩)
      obtain ⟨rfl, rfl⟩ := (GreedyStep.isGreedyStep_permBraid_iff h γ π).1 hstep
      rw [(ih _).1 hprod]
      rfl
    · rintro rfl
      exact .cons ((GreedyStep.isGreedyStep_permBraid_iff h γ π).2 ⟨rfl, rfl⟩) ((ih _).2 rfl)

variable (m) in
/-- The positive braids form a Garside system. -/
theorem garsideSystem_positiveBraidMonoid :
    GarsideSystem (PositiveBraidMonoid.σ (n := m + 1))
      (fun x => Multiplicative.toAdd (PositiveBraidMonoid.length (m + 1) x))
      ((BraidGroup.toPerm (m + 1)).comp (PositiveBraidMonoid.toBraidGroup (m + 1))) :=
  GarsideSystem.garsideSystem_iff_exists_mulEquiv.2
    ⟨MulEquiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The fundamental element of the positive braids is the Garside element. -/
theorem fundamental_eq {Δ : PositiveBraidMonoid (m + 1)}
    (hΔ : PositiveBraidMonoid.toBraidGroup (m + 1) Δ = garside (m + 1)) :
    fundamental (PositiveBraidMonoid.σ (n := m + 1)) = Δ := by
  refine PositiveBraidMonoid.injective_of_map_σ (PositiveBraidMonoid.toBraidGroup (m + 1))
    PositiveBraidMonoid.toBraidGroup_σ ?_
  rw [hΔ, ← fundamental_posGen, fundamental, fundamental, permBraid, permBraid, map_list_prod,
    Submonoid.coe_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => PositiveBraidMonoid.toBraidGroup_σ i)

/-- The table of a positive braid: the values of its permutation of the strands. -/
noncomputable def table (x : PositiveBraidMonoid (m + 1)) : List ℤ :=
  permTable (BraidGroup.toPerm (m + 1) (PositiveBraidMonoid.toBraidGroup (m + 1) x))

/-- The table of a permutation braid is that of its permutation. -/
theorem table_permBraid (v : Equiv.Perm (Fin (m + 1))) :
    table (permBraid PositiveBraidMonoid.σ v) = permTable v :=
  congrArg permTable ((garsideSystem_positiveBraidMonoid m).perm_permBraid v)

/-- The numbers `0, …, m` in any order are the table of exactly one simple braid. -/
theorem existsUnique_table {Δ : PositiveBraidMonoid (m + 1)}
    (hΔ : PositiveBraidMonoid.toBraidGroup (m + 1) Δ = garside (m + 1)) {x : List ℤ}
    (hx : IsTable (m + 1) x) : ∃! a, a ∣ Δ ∧ table a = x := by
  obtain rfl := fundamental_eq hΔ
  have h := garsideSystem_positiveBraidMonoid m
  obtain ⟨v, rfl⟩ := hx.exists_eq_permTable
  refine ⟨permBraid _ v, ⟨h.dvd_fundamental_iff.2 ⟨v, rfl⟩, table_permBraid v⟩, ?_⟩
  rintro a ⟨ha, hav⟩
  obtain ⟨w, rfl⟩ := h.dvd_fundamental_iff.1 ha
  rw [permTable_injective ((table_permBraid w).symm.trans hav)]

/-- **The greedy products agree.** For a simple positive braid `a` and a list `l` of simple braids,
passing `a` through `l` in the sense of `Published.Garside.IsGreedyProduct` gives the list `l'`
exactly when the entries of `l'` are simple braids and `Braid.WordAlgorithm.cascade` turns the table
of `a` and those of the entries of `l` into the tables of the entries of `l'`. -/
theorem isGreedyProduct_iff_cascade {Δ : PositiveBraidMonoid (m + 1)}
    (hΔ : PositiveBraidMonoid.toBraidGroup (m + 1) Δ = garside (m + 1))
    {a : PositiveBraidMonoid (m + 1)} {l l' : List (PositiveBraidMonoid (m + 1))} (ha : a ∣ Δ)
    (hl : ∀ b ∈ l, b ∣ Δ) :
    IsGreedyProduct Δ a l l' ↔
      (∀ b ∈ l', b ∣ Δ) ∧ cascade (table a) (l.map table) = l'.map table := by
  obtain rfl := fundamental_eq hΔ
  have h := garsideSystem_positiveBraidMonoid m
  -- a list of simple braids is a list of permutation braids
  have hlift {l : List (PositiveBraidMonoid (m + 1))} :
      (∀ b ∈ l, b ∣ fundamental PositiveBraidMonoid.σ) ↔
        ∃ L : List (Equiv.Perm (Fin (m + 1))), L.map (permBraid PositiveBraidMonoid.σ) = l := by
    rw [← Set.mem_range, Set.range_list_map]
    exact forall₂_congr fun _ _ => h.dvd_fundamental_iff
  have htable (L : List (Equiv.Perm (Fin (m + 1)))) :
      (L.map (permBraid PositiveBraidMonoid.σ)).map table = L.map permTable := by
    rw [List.map_map]
    exact List.map_congr_left fun v _ => table_permBraid v
  obtain ⟨γ, rfl⟩ := h.dvd_fundamental_iff.1 ha
  obtain ⟨L, rfl⟩ := hlift.1 hl
  rw [isGreedyProduct_permBraid_iff h, hlift, htable, table_permBraid, cascade_permTable]
  constructor
  · rintro rfl
    exact ⟨⟨_, rfl⟩, (htable _).symm⟩
  · rintro ⟨⟨L', rfl⟩, he⟩
    rw [htable] at he
    rw [List.map_injective_iff.2 permTable_injective he]

end Published.Links.GreedyProduct
