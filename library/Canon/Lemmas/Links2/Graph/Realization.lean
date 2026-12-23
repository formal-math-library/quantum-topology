import Canon.Published2.GraphRealization.Space

/-!
# Points and maps of the geometric realization of a graph

## Main results

* `Published2.Graph.Realization.isOpen_iff`, `continuous_iff`: the topology in terms of the edges.
* `Published2.Graph.Realization.lift`: a map out of the realization.
* `Published2.Graph.Realization.vertex_injective`, `edgePoint_eq_edgePoint_iff`: which points are
  equal.
-/

open Set unitInterval

namespace Published2.Graph.Realization

variable {V L : Type*} {Γ : LinkGraph V L}

theorem edgePoint_zero (e : L) : edgePoint Γ e 0 = vertex Γ (Γ.source e) :=
  Quot.sound (.inl ⟨e, rfl, rfl⟩)

theorem edgePoint_reverse (e : L) (t : I) : edgePoint Γ (Γ.reverse e) (σ t) = edgePoint Γ e t :=
  (Quot.sound (.inr ⟨e, t, rfl, rfl⟩)).symm

theorem edgePoint_one (e : L) : edgePoint Γ e 1 = vertex Γ (Γ.target e) := by
  rw [← edgePoint_reverse, symm_one, edgePoint_zero, LinkGraph.source, Γ.reverse_reverse]

/-- Every point is a vertex or lies on an edge. -/
theorem exists_eq (x : Realization Γ) : (∃ v, vertex Γ v = x) ∨ ∃ e t, edgePoint Γ e t = x := by
  obtain ⟨v | ⟨e, t⟩, rfl⟩ := Quot.exists_rep x
  · exact .inl ⟨v, rfl⟩
  · exact .inr ⟨e, t, rfl⟩

/-- A set is open if and only if it meets every edge in an open set. -/
theorem isOpen_iff {U : Set (Realization Γ)} : IsOpen U ↔ ∀ e, IsOpen (edgePoint Γ e ⁻¹' U) := by
  let : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  have h : IsOpen U ↔ IsOpen (Quot.mk (RealizationGlue Γ) ⁻¹' U) :=
    (isQuotientMap_quot_mk (r := RealizationGlue Γ)).isOpen_preimage.symm
  rw [h, isOpen_sum_iff, isOpen_sigma_iff]
  exact ⟨fun h e => h.2 e, fun h => ⟨isOpen_discrete _, h⟩⟩

/-- A map is continuous if and only if it is continuous on every edge. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : Realization Γ → X} :
    Continuous f ↔ ∀ e, Continuous fun t => f (edgePoint Γ e t) := by
  simp only [continuous_def, isOpen_iff]
  exact ⟨fun h e U hU => h U hU e, fun h U hU e => h e U hU⟩

theorem continuous_edgePoint (e : L) : Continuous (edgePoint Γ e) :=
  continuous_iff.1 continuous_id e

/-- The map out of the geometric realization that is given by `f` on the vertices and by `g` on the
edges. -/
def lift {X : Type*} [TopologicalSpace X] (f : V → X) (g : L → I → X)
    (h0 : ∀ e, g e 0 = f (Γ.source e)) (hr : ∀ e t, g (Γ.reverse e) (σ t) = g e t)
    (hg : ∀ e, Continuous (g e)) : C(Realization Γ, X) where
  toFun := Quot.lift (Sum.elim f fun p => g p.1 p.2) fun _ _ h => by
    rcases h with ⟨e, rfl, rfl⟩ | ⟨e, t, rfl, rfl⟩
    · exact h0 e
    · exact (hr e t).symm
  continuous_toFun := continuous_iff.2 hg

section Lift

variable {X : Type*} [TopologicalSpace X] {f : V → X} {g : L → I → X}
    {h0 : ∀ e, g e 0 = f (Γ.source e)} {hr : ∀ e t, g (Γ.reverse e) (σ t) = g e t}
    {hg : ∀ e, Continuous (g e)}

@[simp]
theorem lift_vertex (v : V) : lift f g h0 hr hg (vertex Γ v) = f v := rfl

@[simp]
theorem lift_edgePoint (e : L) (t : I) : lift f g h0 hr hg (edgePoint Γ e t) = g e t := rfl

end Lift

/-! ### Equality of points -/

open Classical in
/-- A vertex, or an interior point of an edge together with its description on the reverse edge. -/
private noncomputable def place (Γ : LinkGraph V L) : Realization Γ → V ⊕ Sym2 (L × I) :=
  Quot.lift (Sum.elim Sum.inl fun p =>
    if p.2 = 0 then .inl (Γ.source p.1) else if p.2 = 1 then .inl (Γ.target p.1)
      else .inr s((p.1, p.2), (Γ.reverse p.1, σ p.2))) fun _ _ h => by
    rcases h with ⟨e, rfl, rfl⟩ | ⟨e, t, rfl, rfl⟩
    · simp
    · by_cases h0 : t = 0
      · simp [h0, LinkGraph.source]
      · by_cases h1 : t = 1
        · simp [h1, LinkGraph.source, Γ.reverse_reverse]
        · have h0' : σ t ≠ 0 := fun h => h1 (by simpa using congrArg σ h)
          have h1' : σ t ≠ 1 := fun h => h0 (by simpa using congrArg σ h)
          simp [h0, h1, h0', h1', Γ.reverse_reverse, Sym2.eq_swap]

private theorem place_edgePoint {e : L} {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    place Γ (edgePoint Γ e t) = .inr s((e, t), (Γ.reverse e, σ t)) :=
  (if_neg h0).trans (if_neg h1)

/-- Different vertices are different points. -/
theorem vertex_injective : Function.Injective (vertex Γ) := fun v w h =>
  Sum.inl_injective (congrArg (place Γ) h : (Sum.inl v : V ⊕ Sym2 (L × I)) = .inl w)

/-- An interior point of an edge is no vertex. -/
theorem edgePoint_ne_vertex {e : L} {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) (v : V) :
    edgePoint Γ e t ≠ vertex Γ v := fun h => by
  have h2 := (place_edgePoint (Γ := Γ) (e := e) h0 h1).symm.trans (congrArg (place Γ) h)
  exact Sum.inr_ne_inl h2

/-- An interior point of an edge lies on no other edge than its reverse. -/
theorem edgePoint_eq_edgePoint_iff {e e' : L} {t t' : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    edgePoint Γ e t = edgePoint Γ e' t' ↔ e' = e ∧ t' = t ∨ e' = Γ.reverse e ∧ t' = σ t := by
  constructor
  · intro h
    have h0' : t' ≠ 0 := fun ht => by
      rw [ht, edgePoint_zero] at h
      exact edgePoint_ne_vertex h0 h1 _ h
    have h1' : t' ≠ 1 := fun ht => by
      rw [ht, edgePoint_one] at h
      exact edgePoint_ne_vertex h0 h1 _ h
    have h2 := congrArg (place Γ) h
    rw [place_edgePoint h0 h1, place_edgePoint h0' h1'] at h2
    have h3 := Sum.inr_injective h2
    rcases Sym2.eq_iff.1 h3 with ⟨h4, -⟩ | ⟨-, h4⟩
    · exact .inl ⟨(Prod.mk.inj h4).1.symm, (Prod.mk.inj h4).2.symm⟩
    · exact .inr ⟨(Prod.mk.inj h4).1.symm, (Prod.mk.inj h4).2.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (edgePoint_reverse e t).symm

end Published2.Graph.Realization
