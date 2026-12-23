/-
The numbered graphs that differ by their numbers.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.GraphAutomorphisms

/-!
# The numberings of a graph

A numbered graph with `a` and `b` vertices and `e` covers has `a! b! e! / k` numberings, where `k`
is the number of its automorphisms.

## Main definitions

* `GromovWitten.FixedMaps.NumberedGraph.renumber`: the graph with new numbers.

## Main results

* `GromovWitten.FixedMaps.NumberedGraph.card_range_renumber`: the number of numberings.
* `GromovWitten.FixedMaps.NumberedGraph.mem_range_renumber_iff`: graphs that give the same map.
* `GromovWitten.FixedMaps.finsum_numberedGraph`: sums over the numbered graphs.
-/

open Set GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ Γ' Γ'' : FixedGraph g d h a b e} {m m' m'' : Fin n → Fin a ⊕ Fin b}
  {ρ σ : Renumbering a b e}

/-- A numbered graph is determined by its genera, its degrees and the ends of its covers. -/
theorem eq_of_slotVertex_eq (hs : slotVertex Γ m = slotVertex Γ' m') (hg : Γ.genus = Γ'.genus)
    (hd : Γ.degree = Γ'.degree) : Γ = Γ' ∧ m = m' := by
  have hends : Γ.ends = Γ'.ends := funext fun k => Prod.ext
    (Sum.inl_injective (congrFun hs (.inl (k, false))))
    (Sum.inr_injective (congrFun hs (.inl (k, true))))
  have hleg : Γ.leg = Γ'.leg := funext fun y => by
    simpa [slotVertex] using congrFun hs (.inr (y.castAdd n))
  have hm : m = m' := funext fun y => by simpa [slotVertex] using congrFun hs (.inr (y.natAdd h))
  cases Γ
  cases Γ'
  simp_all

namespace IsRenumbering

/-- The new graph is determined by the new numbers. -/
theorem target_eq (hρ : IsRenumbering ρ Γ m Γ' m') (hσ : IsRenumbering ρ Γ m Γ'' m'') :
    Γ' = Γ'' ∧ m' = m'' :=
  eq_of_slotVertex_eq
    (funext (ρ.slot.surjective.forall.2 fun x => (hρ.slotVertex x).trans (hσ.slotVertex x).symm))
    (funext (ρ.vertex.surjective.forall.2 fun v => (hρ.genus v).trans (hσ.genus v).symm))
    (funext (ρ.2.2.surjective.forall.2 fun k => (hρ.degree k).trans (hσ.degree k).symm))

theorem exists_slot (hρ : IsRenumbering ρ Γ m Γ' m')
    (hm : ∀ v, IsPoint Γ m v → ∃ s, FixedMaps.slotVertex Γ m (.inl s) = v) (v : Fin a ⊕ Fin b)
    (hv : IsPoint Γ' m' v) : ∃ s, FixedMaps.slotVertex Γ' m' (.inl s) = v := by
  obtain ⟨v, rfl⟩ := ρ.vertex.surjective v
  obtain ⟨s, rfl⟩ := hm v (hρ.isPoint_iff.1 hv)
  exact ⟨_, hρ.slotVertex (.inl s)⟩

end IsRenumbering

namespace NumberedGraph

variable (Γ : NumberedGraph g h n d)

/-- The graph with new numbers. -/
def renumber (ρ : Renumbering Γ.a Γ.b Γ.e) : NumberedGraph g h n d where
  graph := (exists_isRenumbering ρ Γ.graph Γ.mark).choose
  mark := (exists_isRenumbering ρ Γ.graph Γ.mark).choose_spec.choose
  exists_slot := (exists_isRenumbering ρ Γ.graph Γ.mark).choose_spec.choose_spec.exists_slot
    Γ.exists_slot

theorem isRenumbering_renumber (ρ : Renumbering Γ.a Γ.b Γ.e) :
    IsRenumbering ρ Γ.graph Γ.mark (Γ.renumber ρ).graph (Γ.renumber ρ).mark :=
  (exists_isRenumbering ρ Γ.graph Γ.mark).choose_spec.choose_spec

variable {Γ}

/-- A renumbering to another graph. -/
theorem renumber_eq {G : FixedGraph g d h Γ.a Γ.b Γ.e} {m : Fin n → Fin Γ.a ⊕ Fin Γ.b}
    (hm : ∀ v, IsPoint G m v → ∃ s, slotVertex G m (.inl s) = v) {ρ : Renumbering Γ.a Γ.b Γ.e}
    (hρ : IsRenumbering ρ Γ.graph Γ.mark G m) : Γ.renumber ρ = ⟨G, m, hm⟩ := by
  obtain ⟨rfl, rfl⟩ := hρ.target_eq (Γ.isRenumbering_renumber ρ)
  rfl

theorem renumber_eq_iff {ρ σ : Renumbering Γ.a Γ.b Γ.e} :
    Γ.renumber ρ = Γ.renumber σ ↔ ρ⁻¹ * σ ∈ Γ.automorphisms := by
  constructor
  · intro h
    obtain ⟨-, -, -, hG, hm⟩ := NumberedGraph.mk.inj h
    have hG : (Γ.renumber σ).graph = (Γ.renumber ρ).graph := (eq_of_heq hG).symm
    have hm : (Γ.renumber σ).mark = (Γ.renumber ρ).mark := (eq_of_heq hm).symm
    have hσ := Γ.isRenumbering_renumber σ
    rw [hG, hm] at hσ
    exact (Γ.isRenumbering_renumber ρ).symm.mul hσ
  · intro h
    have hσ := (Γ.isRenumbering_renumber ρ).mul h
    rw [mul_inv_cancel_left] at hσ
    exact (renumber_eq (Γ := Γ) (Γ.renumber ρ).exists_slot hσ).symm

open scoped Nat in
/-- **The number of numberings** of a graph, times the number of its automorphisms. -/
theorem card_range_renumber :
    Nat.card (range Γ.renumber) * Nat.card Γ.automorphisms = Γ.a ! * Γ.b ! * Γ.e ! := by
  have h : Setoid.ker Γ.renumber = QuotientGroup.leftRel Γ.automorphisms := Setoid.ext fun ρ σ =>
    renumber_eq_iff.trans QuotientGroup.leftRel_apply.symm
  rw [← Nat.card_congr (Setoid.quotientKerEquivRange Γ.renumber), h]
  refine (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm.trans ?_
  simp [Fintype.card_perm, mul_assoc]

/-- **The same map** is glued from curves with new numbers. -/
theorem glue_renumber (ρ : Renumbering Γ.a Γ.b Γ.e) (y : Γ.Space) :
    (Γ.renumber ρ).glue ((Γ.isRenumbering_renumber ρ).homeomorph y) = Γ.glue y :=
  Subtype.ext (glueMap_homeomorph Γ.exists_slot (Γ.renumber ρ).exists_slot _ y)

/-- Graphs that give the same map differ by their numbers. -/
theorem mem_range_renumber_iff {Γ' : NumberedGraph g h n d} {y : Γ.Space} :
    Γ' ∈ range Γ.renumber ↔ ∃ y', Γ'.glue y' = Γ.glue y := by
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ⟨_, glue_renumber ρ y⟩
  · rintro ⟨y', hy⟩
    obtain ⟨G, m, hm⟩ := Γ'
    have hy : glueMap Γ.exists_slot y = glueMap hm y' := (congrArg Subtype.val hy).symm
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_glueMap_eq hy
    obtain ⟨ρ, hρ, -⟩ := (glueMap_eq_iff Γ.exists_slot hm).1 hy
    exact ⟨ρ, renumber_eq hm hρ⟩

end NumberedGraph

open scoped Classical Nat in
/-- **A sum over the numbered graphs** in which every graph is divided by the number of its
renumberings. -/
theorem finsum_numberedGraph (f : NumberedGraph g h n d → ℂ) :
    ∑ᶠ Γ, f Γ / (Γ.a ! * Γ.b ! * Γ.e !) =
      sumFixedGraph g d h fun {a b _} Γ => ∑ m : Fin n → Fin a ⊕ Fin b,
        if hm : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v then f ⟨Γ, m, hm⟩ else 0 := by
  have := Fintype.ofFinite (NumberedGraph g h n d)
  rw [finsum_eq_sum_of_fintype, sumFixedGraph]
  simp_rw [← Fintype.sum_prod_type', Finset.sum_div, Finset.sum_sigma']
  refine Finset.sum_of_injOn (fun Γ => ⟨Γ.e, Γ.a, Γ.b, Γ.graph, Γ.mark⟩) ?_ ?_ ?_ ?_
  · rintro ⟨Γ, m, hm⟩ - ⟨Γ', m', hm'⟩ - h
    cases h
    rfl
  · intro Γ _
    have := card_le_of_fixedGraph Γ.graph
    simp
    omega
  · rintro ⟨e, a, b, Γ, m⟩ - h
    rw [dif_neg fun hm => h ⟨⟨Γ, m, hm⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩, zero_div]
  · intro Γ _
    rw [dif_pos Γ.exists_slot]
    norm_cast

end GromovWitten.FixedMaps
