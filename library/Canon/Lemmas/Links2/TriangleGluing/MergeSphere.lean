import Canon.Lemmas.Links2.TriangleGluing.Count
import Canon.Lemmas.Links2.TriangleGluing.Merge
import Canon.Published2.TriangleGluing.Sphere

/-!
# The surface after the 3-1 move

* `CanMerge.card_eq`: the move removes one vertex, three edges and two triangles.
* `CanMerge.isSphere_iff`: the surface is a sphere before the move exactly when it is one after it.
-/

universe u

namespace Published2.TriangleGluing

variable {τ : Type u} {g : TriangleGluing τ} {t : Fin 3 → τ} {e : Fin 3 → Equiv.Perm (Fin 3)}

/-- The move removes one vertex, three edges and two triangles. -/
theorem CanMerge.card_eq [Finite τ] (h : g.CanMerge t e) :
    Nat.card g.Vertex = Nat.card (merge h).Vertex + 1 ∧
      Nat.card g.Edge = Nat.card (merge h).Edge + 3 ∧
      Nat.card τ = Nat.card (Option {x // x ∉ Set.range t}) + 2 := by
  classical
  have h1 : Nat.card τ = Nat.card (Option {x // x ∉ Set.range t}) + 2 := by
    rw [Finite.card_option, ← Nat.card_congr (Equiv.Set.sumCompl (Set.range t)), Nat.card_sum,
      Nat.card_range_of_injective h.injective, Nat.card_fin]
    exact add_comm _ _
  have h2 := g.two_mul_card_edge
  have h3 := (merge h).two_mul_card_edge
  have := (merge h).finite_vertex
  refine ⟨?_, by omega, h1⟩
  rw [← Nat.card_congr h.vertexEquiv, Finite.card_option]

/-- Two parts of the large triangle are joined by a chain of adjacent triangles. -/
theorem CanMerge.reflTransGen_part (h : g.CanMerge t e) (k l : Fin 3) :
    Relation.ReflTransGen g.Adjacent (t k) (t l) := by
  obtain rfl | hkl := eq_or_ne k l
  · exact .refl
  · exact .single ⟨e k l, congrArg Prod.fst (h.partner_eq k l hkl)⟩

open Classical in
/-- Any two triangles are joined by a chain of adjacent triangles before the move exactly when they
are so after it. -/
theorem CanMerge.connected_iff (h : g.CanMerge t e) :
    (∀ x y, Relation.ReflTransGen (merge h).Adjacent x y) ↔
      ∀ x y, Relation.ReflTransGen g.Adjacent x y := by
  -- the new triangle that contains an old one
  let q (x : τ) : Option {x // x ∉ Set.range t} :=
    if hx : x ∈ Set.range t then none else some ⟨x, hx⟩
  have hq (s) : q (sideBefore t e s).1 = s.1 := by
    obtain ⟨_ | x, i⟩ := s
    · exact dif_pos ⟨i, rfl⟩
    · exact dif_neg x.2
  -- an old triangle in a new one
  let r (x : Option {x // x ∉ Set.range t}) : τ := x.elim (t 0) Subtype.val
  have hqr' (x) : q (r x) = x := by
    obtain _ | x := x
    · exact dif_pos ⟨0, rfl⟩
    · exact dif_neg x.2
  have hr (s) : Relation.ReflTransGen g.Adjacent (r s.1) (sideBefore t e s).1 ∧
      Relation.ReflTransGen g.Adjacent (sideBefore t e s).1 (r s.1) := by
    obtain ⟨_ | x, i⟩ := s
    · exact ⟨h.reflTransGen_part 0 i, h.reflTransGen_part i 0⟩
    · exact ⟨.refl, .refl⟩
  refine ⟨fun hc x y => ?_, fun hc x y => ?_⟩
  · have hqr (x : τ) : ∃ s, (sideBefore t e s).1 = x := by
      by_cases hx : x ∈ Set.range t
      · obtain ⟨k, rfl⟩ := hx
        exact ⟨(none, k), rfl⟩
      · exact ⟨(some ⟨x, hx⟩, 0), rfl⟩
    obtain ⟨s, rfl⟩ := hqr x
    obtain ⟨s', rfl⟩ := hqr y
    refine (hr s).2.trans (.trans (Relation.ReflTransGen.lift' r ?_ _ _ (hc s.1 s'.1)) (hr s').1)
    rintro x _ ⟨i, rfl⟩
    refine (hr (x, i)).1.trans (.trans (.single ⟨(sideBefore t e (x, i)).2, ?_⟩)
      (hr ((merge h).partner (x, i))).2)
    rw [Prod.mk.eta, sideBefore_partner]
  · have h1 : Relation.ReflTransGen (merge h).Adjacent (q (r x)) (q (r y)) := ?_
    · rwa [hqr', hqr'] at h1
    refine Relation.ReflTransGen.lift' q ?_ _ _ (hc _ _)
    rintro x _ ⟨i, rfl⟩
    change Relation.ReflTransGen _ (q x) (q (g.partner (x, i)).1)
    obtain ⟨s, hs⟩ | ⟨k, l, hkl, hs⟩ := exists_sideBefore_eq_or (t := t) (e := e) (x, i)
    · obtain rfl : _ = x := congrArg Prod.fst hs
      rw [← hs, ← sideBefore_partner h, hq, hq]
      exact .single ⟨s.2, rfl⟩
    · rw [hs, h.partner_eq k l hkl, show q (t l) = none from dif_pos ⟨l, rfl⟩,
        show q x = none from dif_pos ⟨k, (congrArg Prod.fst hs).symm⟩]

/-- **The 3-1 move does not change whether the surface is a sphere.** -/
theorem CanMerge.isSphere_iff (h : g.CanMerge t e) : (merge h).IsSphere ↔ g.IsSphere := by
  classical
  have hf (hf : Finite (Option {x // x ∉ Set.range t})) : Finite τ := by
    have : Finite ↑(Set.range t)ᶜ :=
      .of_injective (β := Option {x // x ∉ Set.range t}) some (Option.some_injective _)
    exact .of_equiv _ (Equiv.Set.sumCompl (Set.range t))
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    have := hf h1
    obtain ⟨h5, h6, h7⟩ := h.card_eq
    exact ⟨this, ⟨t 0⟩, h.connected_iff.1 h3, by omega⟩
  · rintro ⟨h1, -, h3, h4⟩
    obtain ⟨h5, h6, h7⟩ := h.card_eq
    exact ⟨inferInstance, ⟨none⟩, h.connected_iff.2 h3, by omega⟩

end Published2.TriangleGluing
